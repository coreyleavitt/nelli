## RFC-0016 HRV-13e item 2 (precision): a combining function's value is one
## `ite` over an `elif` chain and an ordinal `case` expression, as over an
## `if`/`else` (`tsymex_0016_hrv13h_mapped_decision`). Each pin has an
## infeasible-gate twin that claims nothing. The domain keeps the arm the gate
## needs rare (a tenth or a half percent of the draws), so no seed starts in
## it and the gate is reached only through the joined `ite`. Refuting twins:
## a `case` over an opaque (foreign) call claims nothing. A `case` over a
## string selector is not joined either; it keeps the decision path, which
## reaches the feasible gate in two hops (not at the one-hop budget of 8). Split from `_mapped_decision` for memory
## (about 7 campaigns per binary).

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc rareGate(x: int) {.cover.} =
  if x == 2222: discard "gate"
  else: discard "miss"

proc gateNo(x: int) {.cover.} =
  if x == 250000: discard "gate"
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

proc minusCased(a, b: int): int =
  ## Several values and a range in one label list; the gate's arm is `9`.
  case a div 10000
  of 0 .. 7, 8: 0
  of 9: a - b - 90000
  else: 0

{.emit: "static inline long long nelliSubV(long long a, long long b) { return a - b; }".}
proc cMinus(a, b: int): int {.importc: "nelliSubV", nodecl.}

suite "HRV-13e item 2 mapped: an elif chain and a case expression are one ite":
  test "a combining lambda with an `elif` chain: the gate behind its last arm is reached":
    # The second condition has an overflow check of its own (`b + 95000`),
    # so the chain lowers split; each level is joined.
    reached run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int =
                      (if a <= b + 90000: 0
                       elif a > b + 95000: a - b - 95000
                       else: 1)), rareGate)

  test "twin: an `elif` chain over an infeasible gate claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): int =
                            (if a <= b + 90000: 0
                             elif a > b + 95000: a - b - 95000
                             else: 1)), gateNo)

  test "a combining lambda with a `case` expression: the gate is reached":
    reached run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int =
                      (case a div 10000
                       of 0 .. 8: 0
                       of 9: a - b - 90000
                       else: 0)), rareGate)

  test "twin: a `case` expression over an infeasible gate claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): int =
                            (case a div 10000
                             of 0 .. 8: 0
                             of 9: a - b - 90000
                             else: 0)), gateNo)

  test "a named proc with a `case` (a value list and a range) is walked":
    # A named proc's decisions stay flippable in the wrapper without the join,
    # so a flip to the arm and a second flip to the gate reach it given
    # enough iterations (60 does, measured, with `ifValue` off). The joined
    # `ite` needs one hop, so the budget is 8.
    reached runN(map(integers(0, 100000), integers(0, 100000), minusCased),
                 rareGate, 8)

  test "twin: a named proc with a `case` over an infeasible gate claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000), minusCased),
                      gateNo)

  test "twin: a `case` over an opaque selector stays declined":
    # `cMinus` is a foreign call the walker reads as an opaque result: the
    # selector is not decided on the replay, nothing is joined or claimed.
    claimsNothing run(map(integers(0, 100000), integers(0, 100000),
                          proc(a, b: int): int =
                            (case cMinus(a, b) >= 0
                             of true: a - b - 90000
                             of false: 0)), rareGate)

  test "a `case` over a string selector is reached on the decision path, two hops":
    # A string selector is not ordinal: its `of` guards are not marked
    # `ifValue`, so the followed arm is a recorded decision, not a joined
    # `ite`. The gate is FEASIBLE (any a in 90000..99999 with
    # a - b - 90000 == 2222), and it is reached in two hops: a flip of the
    # case decision to the `"9"` arm, then a flip of the gate on that seed,
    # whose path keeps the case decision's truth (slice 114o conjoins every
    # earlier decision, closure-internal ones included). Before 114o the
    # gate flip omitted that truth, the solver took the `else` arm where the
    # mapped value is free, and the replay missed (ccoUnrelatedCoverage).
    # Measured (seed 42, probe tests/zz_probe_mv.nim, c): 15 iterations hits
    # 1 and the native gate never ran; 30 iterations hits 2 (native gate ran
    # 6 times); 60 hits 2, intendedCovered 94. With the prior-decisions
    # conjunct off, 60 iterations hit 1 (unrelated coverage 56 of 114 flips).
    reached run(map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int =
                      (case $(a div 10000)
                       of "9": a - b - 90000
                       else: 0)), rareGate)

  test "twin: a `case` over a string selector is not the one-hop joined ite":
    # The ordinal `case` reaches the gate at 8 iterations (one hop, joined
    # `ite`; the sibling pin above, measured hits 2). The string selector at
    # the same budget, and at 15, does not (measured hits 1, native gate
    # never ran): it needs the decision path's second hop.
    let r8 = runN(map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): int =
                        (case $(a div 10000)
                         of "9": a - b - 90000
                         else: 0)), rareGate, 8)
    check r8.coverageHits == 1
    let r15 = runN(map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): int =
                         (case $(a div 10000)
                          of "9": a - b - 90000
                          else: 0)), rareGate, 15)
    check r15.coverageHits == 1
