## RFC-0016 slice 114w': the binder-conjunct forms 114w left free. An element
## filter on the outer `flatMap` draw is now also stated when
##  - the `flatMap` is GUARDED (an `if`/`else` over the parameter): the first
##    draw stays PINNED to its recorded value (the arm bound is the one it
##    selects), the conjunct is stated against that pinned draw;
##  - the comparison is `!=` (typed AST: `not (x == y)`);
##  - the filters are a chain (`.filter(p1).filter(p2)`), one conjunct each;
##  - an affine `map` sits before or after the filter (the conjunct is over the
##    MAPPED value `a*x + b`, restated over the raw draw).
## Every infeasible twin claims nothing: `unsat > 0` (not merely "no gate
## hit": a relaxed or dropped conjunct is replayed and rejected, which also
## leaves the gate unhit).

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import nelli/smt/transparency

var gateHit = false

proc gate50000(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 50000: gateHit = true
  else: discard "miss"

proc gate70000(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 70000: gateHit = true
  else: discard "miss"

proc gateBelow10(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] < 10: gateHit = true
  else: discard "miss"

proc gate71(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 71: gateHit = true
  else: discard "miss"

proc gate5(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 5: gateHit = true
  else: discard "miss"

proc gate6(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 6: gateHit = true
  else: discard "miss"

proc gate101(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 101: gateHit = true
  else: discard "miss"

proc gate99(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 99: gateHit = true
  else: discard "miss"

proc gate203(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 203: gateHit = true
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

proc one(y, a: int, lo = 0, hi = 100): seq[ChoiceNode] =
  @[integerChoice(y, lo, hi, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

suite "114w': a guarded flatMap, the first draw pinned":
  test "an arm's element filter on the parameter grows the list to a gate":
    # y recorded 70 selects the `y > 50` arm (x > y). Before this slice the
    # arm's element was free, so the list never grew (coverageHits 1).
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      (if y > 50: lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6)
       else: lists(integers(0, 100000), 0, 6)))
    let r = runSeed(strat, gate50000, one(70, 900))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    # the fuzzer alone does not reach it
    discard runPlain(strat, gate50000, one(70, 900))
    check not gateHit

  test "an infeasible twin claims nothing (y pinned 70, every element above it)":
    # Slice 114w5 lets a flip select another arm, so the `else` arm is
    # constrained too (every element above 50): the gate `< 10` stays
    # infeasible in both arms, and the twin below stays reachable.
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      (if y > 50: lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x > 50), 0, 6)))
    let r = runSeed(strat, gateBelow10, one(70, 900))
    check r.coverageHits == 1
    check not gateHit
    check r.stats.concolicYield.unsat > 0
    # the twin a pinned y admits is reached: an element above 70
    let t = runSeed(strat, gate71, one(70, 900))
    check t.coverageHits == 2
    check gateHit

  test "unit: the pinned first draw makes the second decision cfoUnsat":
    # Guards present: the first draw is pinned to 70, so x > y means x > 70;
    # an unpinned first draw would be lowered to admit s[3] < 10. The else
    # arm's elements exceed 50 too (114w5: a flip may select that arm).
    let conj = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoGt, lit: 0,
                                refKind: crBinder, refA: 1)
    let lay = ConcolicLayout(kind: clThen, parts: @[
      ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[]),
      ConcolicLayout(kind: clList, listMax: 4, parts: @[
        ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[conj],
                       lHasDom: true, lLo: 0'i64, lHi: 100000'i64)]),
      ConcolicLayout(kind: clList, listMax: 4, parts: @[
        ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64,
                       lConjuncts: @[ConcolicConjunct(drawIndex: 0, a: 1, b: 0,
                                                      op: ccoGt, lit: 50)],
                       lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])],
      guards: @[@[GuardOp(kind: gkPred,
                          pred: PredicateSpec(a: 1, b: 0, op: poGt, lit: 50))]])
    let trace = one(70, 900)
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: lay)]
    let r1 = concolicFlip(gateBelow10, trace, b, 0)
    check r1.coverage == ccoIntendedCovered
    let r2 = concolicFlip(gateBelow10, r1.materialized, b, 1)
    check r2.outcome == cfoUnsat

suite "114w': != through not":
  test "x != y and not (x == y) both state the conjunct":
    let s1 = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x != y), 0, 6))
    let r1 = runSeed(s1, gate50000, one(3, 900))
    check r1.coverageHits == 2
    check r1.stats.concolicYield.intendedCovered > 0
    check gateHit
    let s2 = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = not (x == y)), 0, 6))
    let r2 = runSeed(s2, gate50000, one(3, 900))
    check r2.coverageHits == 2
    check r2.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "an infeasible twin: y can only be 5, so no element is 5":
    let strat = integers(5, 5).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x != y), 0, 6))
    let corpus = one(5, 900, 5, 5)
    let r = runSeed(strat, gate5, corpus)
    check r.coverageHits == 1
    check not gateHit
    check r.stats.concolicYield.unsat > 0
    let t = runSeed(strat, gate6, corpus)
    check t.coverageHits == 2
    check gateHit

suite "114w': a filter chain":
  test "two filters are a conjunction: the second bounds the gate":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x > y)
                               .filter(proc(x: int): bool = x < 60000), 0, 6))
    let r = runSeed(strat, gate50000, one(3, 900))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    # 70000 meets x > y but not x < 60000: claims nothing
    let t = runSeed(strat, gate70000, one(3, 900))
    check t.coverageHits == 1
    check not gateHit
    check t.stats.concolicYield.unsat > 0

suite "114w': an affine map around the filter":
  test "the filter applies to the mapped value 2*x+1":
    # y is 100 only: v = 2*x+1 > 100 means x >= 50, so v = 101 is reachable
    # and v = 99 is not (a filter stated over the raw draw would get both
    # wrong: x > 100 admits neither).
    let strat = integers(100, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).map(proc(x: int): int = 2 * x + 1)
                               .filter(proc(v: int): bool = v > y), 0, 6))
    let corpus = one(100, 900, 100, 100)
    let r = runSeed(strat, gate101, corpus)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    let t = runSeed(strat, gate99, corpus)
    check t.coverageHits == 1
    check not gateHit
    check t.stats.concolicYield.unsat > 0

  test "a map after the filter: the filter is over the raw draw":
    let strat = integers(100, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x > y)
                               .map(proc(x: int): int = 2 * x + 1), 0, 6))
    let r = runSeed(strat, gate203, one(100, 900, 100, 100))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
