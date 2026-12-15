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

  test "the recorded arm, when satisfiable, wins: one query per flip":
    # the gate (element 5 at index 3) is reachable inside the recorded arm; the
    # other arm (x > 50) cannot make it, so trying it first would cost a query.
    let strat = booleans().flatMap(proc(b: bool): auto =
      (if b: lists(integers(0, 100000).filter(proc(x: int): bool = x < 10), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x > 50), 0, 6)))
    let r = runSeed(strat, gate5, oneB(true, 9))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    check r.stats.concolicYield.unsat == 0
    check r.stats.concolicYield.flip.solvesRun == r.stats.concolicYield.solvedExact
