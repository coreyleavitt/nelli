## RFC-0016 slice 114w6: an element filter that is a boolean formula over
## linear comparisons (`and`, `or`, `not`, literal or on the outer `flatMap`
## draw) is stated as a clause list (CNF): `not` pushed to the comparisons by
## De Morgan, `or` a clause of alternatives, `and` more clauses. A formula with
## a call (or any non-linear leaf) still declines. Every infeasible twin
## claims nothing (`unsat > 0`).

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

var gateHit = false

proc gate1005(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] == 1005: gateHit = true
  else: discard "miss"

proc gate1000(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] == 1000: gateHit = true
  else: discard "miss"

proc gateHigh(s: seq[int]) {.cover.} =
  # a bare `> 50`: the solver's natural pick (51) is a value the filter
  # rejects, only the far disjunct (> 99990) is feasible
  if s.len >= 1 and s[0] > 50: gateHit = true
  else: discard "miss"

proc gate999(s: seq[int]) {.cover.} =
  # the natural pick (1000) is rejected by `x > 1000`; the seed (1001) is not
  # in the gate, so the gate is a real target
  if s.len >= 1 and s[0] >= 1000 and s[0] != 1001: gateHit = true
  else: discard "miss"

proc gateMid(s: seq[int]) {.cover.} =
  # the natural pick (6) lies in the excluded band; only 50..59 is feasible
  if s.len >= 1 and s[0] > 5 and s[0] < 60: gateHit = true
  else: discard "miss"

proc gate60(s: seq[int]) {.cover.} =
  if s.len >= 1 and s[0] == 60: gateHit = true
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

proc lst(a: int): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(a, 0, 100000, 0),
    booleanChoice(false, 0.9)]

proc one(y, a: int): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

proc isBig(x: int): bool = x > 1000

suite "114w6: boolean element filters":
  test "a literal and-window reaches an element inside it":
    let strat = lists(integers(0, 100000).filter(
      proc(x: int): bool = x > 1000 and x < 1010), 0, 6)
    let r = runSeed(strat, gate999, lst(1001))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gate999, lst(1001))
    check not gateHit

  test "a literal or reaches the far disjunct":
    let strat = lists(integers(0, 100000).filter(
      proc(x: int): bool = x < 10 or x > 99990), 0, 6)
    let r = runSeed(strat, gateHigh, lst(5))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "not over an and is De Morgan'd (an element past the excluded band)":
    let strat = lists(integers(0, 100000).filter(
      proc(x: int): bool = not (x > 5 and x < 50)), 0, 6)
    let r = runSeed(strat, gateMid, lst(70))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "a binder window moves y with the element":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(
        proc(x: int): bool = x > y and x < y + 10), 0, 6))
    let r = runSeed(strat, gate60, one(90, 95))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    discard runPlain(strat, gate60, one(90, 95))
    check not gateHit

  test "an infeasible window claims nothing":
    let strat = lists(integers(0, 100000).filter(
      proc(x: int): bool = x > 1000 and x < 1002), 0, 6)
    let r = runSeed(strat, gate1005, lst(1001))
    check not gateHit
    check r.stats.concolicYield.unsat > 0

  test "a call inside the predicate still declines (no formula is stated)":
    let strat = lists(integers(0, 100000).filter(
      proc(x: int): bool = isBig(x) and x < 1010), 0, 6)
    # the gate stays reachable by other means: this slice must not regress it
    # (an exact target the free element is proposed and the filter admits)
    let r = runSeed(strat, gate1005, lst(1001))
    check gateHit
    # declined: the element is free, so nothing states the filter. A stated
    # window would make `== 1000` unsat (cf. the infeasible window above); the
    # free element is proposed 1000, replayed and rejected, no unsat claim.
    let t = runSeed(strat, gate1000, lst(1001))
    check not gateHit
    check t.stats.concolicYield.unsat == 0
