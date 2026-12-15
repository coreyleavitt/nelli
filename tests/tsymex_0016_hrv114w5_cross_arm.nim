## RFC-0016 slice 114w5: a guarded flatMap's gate may be reachable only
## through ANOTHER arm's layout. The flip is a case split over the arms: the
## recorded arm's query first (unchanged when it is satisfiable), then each
## other arm in arm order, with the first draw constrained to select it
## (every earlier guard false and defined, its own true; a bool first draw is
## the selector itself) and the dependent draws bound under that arm's layout.
## Tests: bool reach, int reach, an infeasible twin, a three-arm chain, and
## the recorded arm winning without an extra query.

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import nelli/smt/transparency

var gateHit = false

proc gate60(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 60: gateHit = true
  else: discard "miss"

proc gate5(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 5: gateHit = true
  else: discard "miss"

template runSeed(strat, prop, corp: untyped): FuzzReport =
  block:
    gateHit = false
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[corp]), assist = assist)

template runPlain(strat, prop, corp: untyped): FuzzReport =
  block:
    gateHit = false
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[corp]))

proc oneB(b: bool, a: int): seq[ChoiceNode] =
  @[booleanChoice(b, 0.5), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

proc oneI(y, a: int): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

suite "114w5: the flip may select another arm of a guarded flatMap":
  test "bool: recorded b = true, the gate needs the else arm":
    let strat = booleans().flatMap(proc(b: bool): auto =
      (if b: lists(integers(0, 100000).filter(proc(x: int): bool = x < 10), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x > 50), 0, 6)))
    let r = runSeed(strat, gate60, oneB(true, 5))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    # the other arm was reached through a cross-arm query
    check r.stats.concolicYield.flip.crossArmSolves > 0
    # the control: the fuzzer alone does not reach it
    discard runPlain(strat, gate60, oneB(true, 5))
    check not gateHit

  test "int: recorded y = 5, the gate needs the arm y >= 100 selects":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      (if y < 100: lists(integers(0, 100000).filter(proc(x: int): bool = x < 10), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x > 50), 0, 6)))
    let r = runSeed(strat, gate60, oneI(5, 5))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gate60, oneI(5, 5))
    check not gateHit

  test "an infeasible twin: no arm yields the gate, nothing is claimed":
    let sb = booleans().flatMap(proc(b: bool): auto =
      (if b: lists(integers(0, 100000).filter(proc(x: int): bool = x < 10), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x < 20), 0, 6)))
    let rb = runSeed(sb, gate60, oneB(true, 5))
    check rb.coverageHits == 1
    check not gateHit
    check rb.stats.concolicYield.unsat > 0
    let si = integers(0, 100).flatMap(proc(y: int): auto =
      (if y < 100: lists(integers(0, 100000).filter(proc(x: int): bool = x < 10), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x < 20), 0, 6)))
    let ri = runSeed(si, gate60, oneI(5, 5))
    check ri.coverageHits == 1
    check not gateHit
    check ri.stats.concolicYield.unsat > 0

  test "three arms: only the last works, so y must leave both earlier guards":
    # arms: y < 20, y < 80, else. The gate (element 60) needs the else arm:
    # `not (y < 20) and not (y < 80)`, y in 80..100.
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      (if y < 20: lists(integers(0, 100000).filter(proc(x: int): bool = x < 10), 0, 6)
       elif y < 80: lists(integers(0, 100000).filter(proc(x: int): bool = x < 10), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x > 50), 0, 6)))
    let r = runSeed(strat, gate60, oneI(5, 5))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gate60, oneI(5, 5))
    check not gateHit

  test "unit: the recorded arm is tried first; an alternative only after UNSAT":
    # y < 100 selects the list of elements < 10; else the list of elements
    # > 50. The recorded trace is y = 5 with four elements (the fourth is 9).
    # Flip branch 1 (`s[3] == K`): K = 5 is reachable inside the recorded arm,
    # so no alternative is queried; K = 60 is not, so exactly the else arm is.
    proc layout(): ConcolicLayout =
      let lt10 = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoLt, lit: 10)
      let gt50 = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoGt, lit: 50)
      ConcolicLayout(kind: clThen, parts: @[
        ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[]),
        ConcolicLayout(kind: clList, listMax: 6, parts: @[
          ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64,
                         lConjuncts: @[lt10], lHasDom: true, lLo: 0'i64,
                         lHi: 100000'i64)]),
        ConcolicLayout(kind: clList, listMax: 6, parts: @[
          ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64,
                         lConjuncts: @[gt50], lHasDom: true, lLo: 0'i64,
                         lHi: 100000'i64)])],
        guards: @[@[GuardOp(kind: gkPred,
                            pred: PredicateSpec(a: 1, b: 0, op: poLt,
                                                lit: 100))]])
    var trace = @[integerChoice(5, 0, 100, 0)]
    for k in 0 ..< 4:
      trace.add booleanChoice(true, 0.9)
      trace.add integerChoice(if k == 3: 9 else: 5, 0, 100000, 0)
    trace.add booleanChoice(false, 0.9)
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: layout())]
    let near = concolicFlip(gate5, trace, b, 1)
    check near.outcome == cfoSolvedExact
    check near.flipCounters.crossArmSolves == 0
    let far = concolicFlip(gate60, trace, b, 1)
    check far.outcome == cfoSolvedExact
    check far.flipCounters.crossArmSolves == 1
    check far.coverage == ccoIntendedCovered
