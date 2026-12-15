## RFC-0016 HRV-13e item 2 (precision): a combining function with its own
## decision. A pure value-level `if` in `f` (a lambda or a named proc) is one
## `ite` in the concolic follow walk, not a decision the flip keeps, so the gate
## behind `f`'s value is reached. Split from `tsymex_0016_hrv13h_mapped` for
## memory (about 8 campaigns per binary). Refuting twins: an infeasible gate
## claims nothing; a decision on a value the walker cannot model, and a `case`,
## stay declined.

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

proc rareGate(x: int) {.cover.} =
  if x == 2222: discard "gate"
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

template runN(strat, prop: untyped; iters: int): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: iters), assist = assist)

template run(strat, prop: untyped): FuzzReport = runN(strat, prop, 60)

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

{.emit: "static inline long long nelliSub(long long a, long long b) { return a - b; }".}
proc cMinus(a, b: int): int {.importc: "nelliSub", nodecl.}

proc pairs(): Strategy[(int, int)] =
  map(integers(0, 100000), integers(0, 100000))

proc ofRange(hi: int): Strategy[(int, int)] =
  map(integers(0, hi), integers(0, hi))

proc branchy(flag: bool): Strategy[(int, int)] =
  if flag: map(integers(0, 100000), integers(0, 100000))
  else: map(integers(0, 10), integers(0, 10))


proc minusRare(a, b: int): int =
  ## The then-arm holds a tenth of the domain's `a - b`: a seed lands in the
  ## else-arm, where the gate is the constant `0` on the followed path.
  if a > b + 90000: a - b - 90000 else: 0

proc minusGen[T: SomeInteger](a, b: T): T = a - b

suite "HRV-13e item 2 mapped: a combining function with its own decision":
  test "a combining lambda with an `if`: the gate behind its decision is reached":
    # Measured at a66bb85d: the flip kept f's decision (the followed arm), so
    # the gate query saw `v == 0` (or `a >= b`) fixed by the trace, and a flip
    # of f's own decision undid the gate's. The `if` is now one `ite`.
    # RFC-0016 HRV-13e item 2 (precision): the then-arm is rare (a > b + 90000,
    # about a half percent of the domain), so no seed starts in it and the
    # gate is reached only through the joined `ite`: with `ifValue` off the
    # campaign never covers it. (The first domain, `a >= b`, alternated the
    # arms and was reached by luck either way.)
    reached run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int =
                      (if a > b + 90000: a - b - 90000 else: 0)), rareGate)

  test "twin: the same decision over an infeasible gate claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): int =
                            (if a > b + 90000: a - b - 90000 else: 0)),
                      intGateNo)

  test "a named proc with an `if` expression is walked":
    # A named proc's `if` stays a flippable decision of the wrapper without the
    # join, so a flip to the then-arm and a second flip to the gate reach it
    # given enough iterations (measured, seed 42: 16 without `ifValue`). The
    # joined `ite` reaches it at 4, so the budget is 8: the pin fails with
    # `ifValue` off.
    reached runN(map(integers(0, 100000), integers(0, 100000), minusRare),
                 rareGate, 8)

  test "twin: a named proc with an `if` over an infeasible gate claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          minusRare), intGateNo)

  test "a generic proc passed by name reaches the gate through the walker's call model":
    # `inlineNamedCombiner` still declines an instance (its formals keep the
    # generic parameter's type, so the wrapper does not inline the body), but
    # since slice 114g the replay's branch is asked under the path condition,
    # and the walker's own call model has bound the call's result there
    # (`c1 = draw0 - draw1`). Measured at c9b0e391 (probes, removed): each of
    # the 58 intended covers per campaign was a native run whose value took
    # the arm opposite to its parent trace's: 23 parent-miss runs whose native
    # value was 77777 (the gate natively covered), 35 parent-gate runs whose
    # native value was not. No claim without the native arm. The infeasible
    # twin below claims nothing.
    reached run(map(integers(0, 100000), integers(0, 100000), minusGen[int]),
                intGate)
    reached run(map(integers(0, 100000), integers(0, 100000), minusGen),
                intGate)

  test "twin: a generic proc passed by name over an infeasible gate claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          minusGen[int]), intGateNo)
    claimsNothing run(map(integers(0, 100000), integers(0, 100000), minusGen),
                      intGateNo)

  test "twin: a decision on a value the walker cannot model stays declined":
    # `cMinus` is a foreign call the walker reads as an opaque result, so the
    # condition is not decided on the replay and nothing is joined.
    let r = run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int =
                      (if cMinus(a, b) >= 0: a - b else: 0)), intGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
