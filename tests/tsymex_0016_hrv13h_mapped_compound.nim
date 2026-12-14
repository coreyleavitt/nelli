## RFC-0016 HRV-13e item 2 (map over a compound, a user combinator): a strategy whose value is a user function of its
## draws (`map(sa, sb, f)`, `map(compound, f)`, a user combinator over them)
## and a dependent one (`flatMap`). The assist walks `f` itself: the property
## is wrapped as `proc(draws) = prop(f(draws))`, the draws are the wrapper's
## parameter (a layout the assist can state), and the walker reads `f` like any
## other Nim code, so the solver reaches a gate over `f`'s value that random
## search does not in the budget. `flatMap` is exact where the dependent
## strategy has a stated layout: the property does not see the first draw, so
## a flip never moves it. Each reach has an infeasible twin that claims nothing.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc intGate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc intGateNo(x: int) {.cover.} =
  if x == 250000: discard "gate"
  else: discard "miss"

proc negGate(x: int) {.cover.} =
  if x == -5: discard "gate"
  else: discard "miss"

proc seqGate(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 77777: discard "gate"
  else: discard "miss"

proc seqGateNo(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 250000: discard "gate"
  else: discard "miss"

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

proc pairGateNo(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 250000: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

template reached(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 2
  check r.stats.concolicYield.intendedCovered > 0
  check r.stats.concolicYield.paramsConcretized == 0

template claimsNothing(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 1
  check r.stats.concolicYield.intendedCovered == 0

proc minus(a, b: int): int = a - b

proc pairs(): Strategy[(int, int)] =
  map(integers(0, 100000), integers(0, 100000))

proc ofRange(hi: int): Strategy[(int, int)] =
  map(integers(0, hi), integers(0, hi))

proc branchy(flag: bool): Strategy[(int, int)] =
  if flag: map(integers(0, 100000), integers(0, 100000))
  else: map(integers(0, 10), integers(0, 10))

suite "HRV-13e item 2 mapped: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "HRV-13e item 2 mapped: map(compound, f)":
  test "a product mapped by a lambda":
    reached run(map(integers(0, 100000), integers(0, 100000)).map(
                  proc(p: (int, int)): int = p[0] - p[1]), intGate)

  test "twin: an infeasible product-mapped gate":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000)).map(
                        proc(p: (int, int)): int = p[0] - p[1]), intGateNo)

  test "a list mapped by a lambda":
    reached run(lists(integers(0, 100000), 2, 6).map(
                  proc(s: seq[int]): int = s[1] - s[0]), intGate)

  test "twin: an infeasible list-mapped gate":
    claimsNothing run(lists(integers(0, 100000), 2, 6).map(
                        proc(s: seq[int]): int = s[1] - s[0]), intGateNo)

suite "HRV-13e item 2 mapped: a user combinator":
  test "a user proc returning a product":
    reached run(pairs(), pairGate)

  test "twin: its infeasible gate":
    claimsNothing run(pairs(), pairGateNo)

  test "a user proc whose parameter is substituted":
    reached run(ofRange(100000), pairGate)

  test "a user combinator that branches binds free":
    let r = run(branchy(true), pairGate)
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.paramsConcretized > 0

