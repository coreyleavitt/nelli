## RFC-0016 slice 114w6'': a `flatMap`'s first draw stays free whenever every
## clause of its own filter can be stated, guarded flatMap or not, over its own
## variable or an enclosing binder's. A clause that cannot be stated (a call)
## keeps the pin. Gates sit off every generator bound.

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

var gateHit = false

proc gateFar(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] > 60000: gateHit = true
  else: discard "miss"

proc gateNear(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] < 18: gateHit = true
  else: discard "miss"

proc gateTop(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] > 70000: gateHit = true
  else: discard "miss"

proc gate50k(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] > 50000: gateHit = true
  else: discard "miss"

proc gateMid(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] > 50: gateHit = true
  else: discard "miss"

proc isBigY(y: int): bool = y > 60000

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

proc lst(y, a: int): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100000, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

proc nested(y, x, a: int): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100000, 0), integerChoice(x, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(a, 0, 100000, 0),
    booleanChoice(false, 0.9)]

suite "114w6'': a free first draw states its own filter":
  test "two runs of one guarded strategy in one binary both reach":
    # The second layout was computed with the first's `flatMapBinder` still
    # set, so its first draw lost its filter and the bind declined.
    let strat = integers(0, 100000).filter(
      proc(y: int): bool = y < 10 or (y > 60000 and y < 60050)).flatMap(
        proc(y: int): auto =
          (if y >= 50000:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 10), 0, 6)
           else:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 12), 0, 6)))
    let a = runSeed(strat, gateFar, lst(5, 8))
    check a.coverageHits == 2
    check a.stats.concolicYield.intendedCovered > 0
    check gateHit
    let b = runSeed(strat, gateNear, lst(60010, 60015))
    check b.coverageHits == 2
    check b.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "a guarded first draw with a filter: the far band and the then-arm":
    let strat = integers(0, 100000).filter(
      proc(y: int): bool = y < 10 or (y > 60000 and y < 60050)).flatMap(
        proc(y: int): auto =
          (if y >= 50000:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 10), 0, 6)
           else:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 12), 0, 6)))
    let r = runSeed(strat, gateFar, lst(5, 8))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gateFar, lst(5, 8))
    check not gateHit

  test "a guarded first draw with a filter: the else-arm needs the near band":
    let strat = integers(0, 100000).filter(
      proc(y: int): bool = y < 10 or (y > 60000 and y < 60050)).flatMap(
        proc(y: int): auto =
          (if y >= 50000:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 10), 0, 6)
           else:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 12), 0, 6)))
    let r = runSeed(strat, gateNear, lst(60010, 60015))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gateNear, lst(60010, 60015))
    check not gateHit

  test "an inner first draw filtered by an outer binder moves with it":
    let strat = integers(0, 100000).flatMap(proc(y: int): auto =
      integers(0, 100000).filter(
        proc(x: int): bool = x > y and x < y + 20).flatMap(
          proc(x: int): auto =
            lists(integers(0, 100000).filter(
              proc(e: int): bool = e > x and e < x + 10), 0, 6)))
    let r = runSeed(strat, gate50k, nested(5, 10, 12))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gate50k, nested(5, 10, 12))
    check not gateHit

  test "an infeasible guarded twin claims unsat":
    let strat = integers(0, 100000).filter(
      proc(y: int): bool = y < 10 or (y > 60000 and y < 60050)).flatMap(
        proc(y: int): auto =
          (if y >= 61000:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 10), 0, 6)
           else:
             lists(integers(0, 100000).filter(
               proc(x: int): bool = x > y and x < y + 12), 0, 6)))
    let r = runSeed(strat, gateTop, lst(5, 8))
    check not gateHit
    check r.stats.concolicYield.unsat > 0

  test "a call in the first-draw filter keeps the pin":
    let strat = integers(0, 100000).filter(
      proc(y: int): bool = isBigY(y) and y < 60050).flatMap(
        proc(y: int): auto =
          lists(integers(0, 100000).filter(
            proc(x: int): bool = x > y and x < y + 10), 0, 6))
    let r = runSeed(strat, gateMid, lst(60001, 60005))
    check gateHit
    let t = runSeed(strat, gateTop, lst(60001, 60005))
    check not gateHit
    check t.stats.concolicYield.unsat == 0
