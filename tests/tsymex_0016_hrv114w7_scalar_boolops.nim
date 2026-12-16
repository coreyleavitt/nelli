## RFC-0016 slice 114w6': a boolean filter (`and`, `or`, `not` over linear
## comparisons) on a top-level scalar draw, or on a `flatMap`'s first draw, is
## stated as the same clause list (CNF) the element filters of 114w6 use. The
## gates are chosen so the solver's natural pick violates the filter.

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

var gateHit = false

proc gateHigh(x: int) {.cover.} =
  # the natural pick (51) is rejected by the filter; only the 50000 band is
  # feasible (off any generator bound, so the plain fuzzer cannot luck in)
  if x > 50: gateHit = true
  else: discard "miss"

proc gateWin(x: int) {.cover.} =
  # the natural pick (30000) is rejected by `x > 30000`; the seed (30099) is
  # far from the gate band
  if x >= 30000 and x < 30010: gateHit = true
  else: discard "miss"

proc gateMid(x: int) {.cover.} =
  # the natural pick (6) lies in the excluded band; only 50..59 is feasible
  if x > 5 and x < 60: gateHit = true
  else: discard "miss"

proc gateHighL(s: seq[int]) {.cover.} =
  # only a first draw in the 50000 band lets an element exceed 50000
  if s.len >= 1 and s[0] > 50000: gateHit = true
  else: discard "miss"

proc gate500(x: int) {.cover.} =
  if x == 500: gateHit = true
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

proc sc(a: int): seq[ChoiceNode] = @[integerChoice(a, 0, 100000, 0)]

proc lst(y, a: int): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100000, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

suite "114w6': boolean scalar filters":
  test "a scalar or reaches the far disjunct":
    let strat = integers(0, 100000).filter(
      proc(x: int): bool = x < 10 or (x > 50000 and x < 50010))
    let r = runSeed(strat, gateHigh, sc(5))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gateHigh, sc(5))
    check not gateHit

  test "a scalar and-window reaches a value inside it":
    let strat = integers(0, 100000).filter(
      proc(x: int): bool = x > 30000 and x < 30100)
    let r = runSeed(strat, gateWin, sc(30099))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gateWin, sc(30099))
    check not gateHit

  test "a scalar not over an and is De Morgan'd":
    let strat = integers(0, 100000).filter(
      proc(x: int): bool = not (x > 5 and x < 50))
    let r = runSeed(strat, gateMid, sc(70))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gateMid, sc(70))
    check not gateHit

  test "a flatMap first-draw or and a binder element filter are stated jointly":
    let strat = integers(0, 100000).filter(
      proc(y: int): bool = y < 10 or (y > 50000 and y < 50010)).flatMap(
        proc(y: int): auto =
          lists(integers(0, 100000).filter(
            proc(x: int): bool = x > y and x < y + 10), 0, 6))
    let r = runSeed(strat, gateHighL, lst(5, 8))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gateHighL, lst(5, 8))
    check not gateHit

  test "an infeasible scalar disjunction claims nothing":
    let strat = integers(0, 100000).filter(
      proc(x: int): bool = x < 10 or (x > 50000 and x < 50010))
    let r = runSeed(strat, gate500, sc(5))
    check not gateHit
    check r.stats.concolicYield.unsat > 0
