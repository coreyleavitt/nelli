## RFC-0016 HRV-13e item 2 (map with a combining function; split from its siblings for memory): a strategy whose value is a user function of its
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

proc minusLet(a, b: int): int =
  let d = a - b
  d

proc minusBranchy(a, b: int): int =
  if a >= b: a - b else: 0

{.emit: "static inline long long nelliSub(long long a, long long b) { return a - b; }".}
proc cMinus(a, b: int): int {.importc: "nelliSub", nodecl.}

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

suite "HRV-13e item 2 mapped: map(sa, sb, f)":
  test "a combining lambda: a - b == 77777 is reached":
    reached run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int = a - b), intGate)

  test "twin: a - b == 250000 is out of the domain, claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): int = a - b), intGateNo)

  test "a named combining proc is walked like the lambda":
    # The walker reads a call of a routine as an opaque result constant, so
    # the gate over it was undecided and no flip moved it. The wrapper now
    # carries the proc's straight-line body in place, as it does a lambda.
    reached run(map(integers(0, 100000), integers(0, 100000), minus), intGate)

  test "twin: a named combining proc over an infeasible gate claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000), minus),
                      intGateNo)

  test "a named combining proc with a let before its value":
    reached run(map(integers(0, 100000), integers(0, 100000), minusLet),
                intGate)

  test "twin: an importc named proc is opaque and stays declined":
    let r = run(map(integers(0, 100000), integers(0, 100000), cMinus), intGate)
    check r.coverageHits == 1

  test "twin: a named proc that branches is not walked (declined)":
    let r = run(map(integers(0, 100000), integers(0, 100000), minusBranchy),
                intGate)
    check r.coverageHits == 1

  test "a combining function with its own decision: the gate behind it is not reached (declined)":
    # Measured: the first flip a trace offers is f's own decision, whose seed
    # is kept, and the next stall round flips it back; the gate decision is
    # not offered a trace that passes f's in the budget. A precision gap, not
    # an unsound claim: nothing is reported reached.
    let r = run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int = (if a >= b: a - b else: 0)), intGate)
    check r.coverageHits == 1

  test "three components":
    reached run(map(integers(0, 100000), integers(0, 100000), integers(0, 3),
                    proc(a, b, c: int): int = a - b + c * 0), intGate)

  test "a combining function that builds a tuple":
    reached run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): (int, int) = (a, b + 1)), pairGate)

  test "twin: the same tuple over an infeasible gate":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): (int, int) = (a, b + 1)), pairGateNo)

