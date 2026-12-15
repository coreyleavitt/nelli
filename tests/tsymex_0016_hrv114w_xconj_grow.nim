## RFC-0016 slice 114w: an element filter on an OUTER draw. A `flatMap` whose
## dependent strategy is a list of `integers(..).filter(x => x <op> y)`, `y`
## the `flatMap` parameter, states the filter as a conjunct against the first
## draw's ONE shared solver variable, for every recorded and every grown slot
## (`crBinder`). The first draw is then free to move with the elements, so a
## flip is solved jointly: it can lower `y` to admit an element, not just
## pick elements against `y`'s recorded value. A filter the assist cannot state
## linearly stays free and claims nothing.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

var gateHit = false
  ## the gate's own branch ran: `coverageHits` alone also counts the
  ## `s.len >= 4` decision's other side, which a flip reaches without the filter

proc gateTail(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 50000: gateHit = true
  else: discard "miss"

proc gateHead5(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[0] == 5: gateHit = true
  else: discard "miss"

proc gateSecond5(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[1] == 5: gateHit = true
  else: discard "miss"

proc gateBelow10(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] < 10: gateHit = true
  else: discard "miss"

proc gateAny(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] > 3: gateHit = true
  else: discard "miss"

template runSeed(strat, prop, corp: untyped): FuzzReport =
  block:
    gateHit = false
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[corp]), assist = assist)

proc one(y, a: int): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

proc two(y, a, b: int): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(true, 0.9),
    integerChoice(b, 0, 100000, 0), booleanChoice(false, 0.9)]

proc wide(y: int, xs: seq[int]): seq[ChoiceNode] =
  result = @[integerChoice(y, 0, 100000, 0)]
  for x in xs:
    result.add booleanChoice(true, 0.9)
    result.add integerChoice(x, 0, 100000, 0)
  result.add booleanChoice(false, 0.9)

suite "114w: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "114w: an element filter on the outer flatMap draw":
  test "a list grown past the recorded one reaches a gate over its tail":
    # Before this slice the element was free: the assist claimed nothing
    # (coverageHits 1, intendedCovered 0, 60 iterations).
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6))
    let r = runSeed(strat, gateTail, one(3, 900))
    check r.iterations == 60
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "the affine form x >= y + k is stated the same way":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x >= y + 7), 0, 6))
    let r = runSeed(strat, gateTail, one(3, 900))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "an infeasible twin reaches nothing (every element must exceed y >= 10)":
    let strat = integers(10, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6))
    let corpus = @[integerChoice(20, 10, 100, 0), booleanChoice(true, 0.9),
                   integerChoice(900, 0, 100000, 0), booleanChoice(false, 0.9)]
    let r = runSeed(strat, gateBelow10, corpus)
    check r.iterations == 60
    check r.coverageHits == 1
    check not gateHit
    # twin: a gate the same elements can take is reached.
    let t = runSeed(strat, gateAny, corpus)
    check t.coverageHits == 2
    check gateHit
    check t.stats.concolicYield.intendedCovered > 0

  test "a grown slot's conjunct is kept: an infeasible second decision claims nothing":
    # The first decision grows the list to 4 under the filter; the second
    # wants s[3] < 10 (the last grown slot, whose conjunct is the last one stated, so
    # no bounded relaxation can drop it by accident) where every element must exceed y >= 10. The twin
    # without the conjunct reaches it.
    proc layoutOf(withConj: bool): ConcolicLayout =
      let conj = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoGt, lit: 0,
                                  refKind: crBinder, refA: 1)
      ConcolicLayout(kind: clThen, parts: @[
        ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[]),
        ConcolicLayout(kind: clList, listMax: 4, parts: @[
          ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64,
                         lConjuncts: (if withConj: @[conj] else: @[]),
                         lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])])
    let trace = @[integerChoice(20, 10, 100, 0), booleanChoice(true, 0.9),
                  integerChoice(900, 0, 100000, 0), booleanChoice(false, 0.9)]
    for withConj in [true, false]:
      let b = @[ConcolicParamBinding(kind: cbLayout, layout: layoutOf(withConj))]
      let r1 = concolicFlip(gateBelow10, trace, b, 0)
      check r1.coverage == ccoIntendedCovered
      let r2 = concolicFlip(gateBelow10, r1.materialized, b, 1)
      if withConj:
        # UNSAT, not a relaxed solve that the replay then calls unrelated
        check r2.outcome == cfoUnsat
        check r2.coverage != ccoIntendedCovered
      else: check r2.coverage == ccoIntendedCovered

suite "114w: the outer draw is solved jointly":
  test "a gate pinning an element moves y with it":
    # Each element must equal y + 1 (a filter no random draw meets, and no
    # boundary mutation of y alone can), y is recorded as 50000, and the gate
    # needs s[0] == 5: only y = 4 with every element 5 satisfies it. A conjunct
    # against y's recorded value could not be met.
    let strat = integers(0, 100000).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x == y + 1), 0, 6))
    let r = runSeed(strat, gateHead5, wide(50000, @[50001]))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "the same over a second recorded element, shared with the first":
    let strat = integers(0, 100000).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x == y + 1), 0, 6))
    let r = runSeed(strat, gateSecond5, wide(50000, @[50001, 50001]))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit

suite "114w: shapes the assist cannot state stay free":
  test "a non-linear comparison with the outer draw claims nothing":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x * y > 3), 0, 6))
    let r = runSeed(strat, gateTail, one(3, 900))
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
    check not gateHit
