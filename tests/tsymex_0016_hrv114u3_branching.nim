## RFC-0016 slice 114u': statement-form bodies, and the forms that stay
## declined.
##
## `if c: return A else: return B`, `result = ...` in each arm and the
## early-return form `if c: return A` then `B` are normalised to the
## expression form at lowering time, for a `flatMap` function and for a
## branching user combinator alike. A body with any other statement, a
## guard over a variable that is not the parameter, and a non-affine `case`
## selector stay declined.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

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

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

proc pairGateNo(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 250000: discard "gate"
  else: discard "miss"

proc small(): Strategy[(int, int)] =
  map(integers(0, 10), integers(0, 10).map(proc(x: int): int = x * 2))

proc big(): Strategy[(int, int)] =
  map(integers(0, 100000), integers(0, 100000))


var sideCount = 0
var captured = 1

proc stmtIf(x: int): Strategy[(int, int)] =
  if x == 1:
    return big()
  else:
    return small()

proc stmtResult(x: int): Strategy[(int, int)] =
  if x == 1:
    result = big()
  else:
    result = small()

proc earlyReturn(x: int): Strategy[(int, int)] =
  if x != 1:
    return small()
  big()

proc pickStmt(isBig: bool): Strategy[(int, int)] =
  if isBig:
    return big()
  small()

proc otherStmt(x: int): Strategy[(int, int)] =
  inc sideCount
  if x == 1:
    return big()
  else:
    return small()

proc overVar(x: int): Strategy[(int, int)] =
  if captured == x: big() else: small()

proc modCase(x: int): Strategy[(int, int)] =
  case x mod 3
  of 1: big()
  else: small()

suite "114u': statement forms":
  test "if/else with return arms":
    reached run(integers(1, 1).flatMap(stmtIf), pairGate)

  test "result assigned in each arm":
    reached run(integers(1, 1).flatMap(stmtResult), pairGate)

  test "the early-return form":
    reached run(integers(1, 1).flatMap(earlyReturn), pairGate)

  test "a statement-form combinator folds":
    reached run(pickStmt(true), pairGate)

  test "twin: the selected arm is the other one, nothing reachable is claimed":
    # `x == 1` is false for 0: the `small()` arm, whose bounded layout never
    # reaches the gate (one relaxation attempt per optimistic solve; a wrong
    # `big()` binding measures twice that).
    let rr = run(integers(0, 0).flatMap(stmtIf), pairGate)
    claimsNothing rr
    let y = rr.stats.concolicYield
    check y.solvedOptimistic > 0
    check y.solvedExact == 0
    check y.relaxationAttemptsUsed == y.solvedOptimistic

suite "114u': still declined":
  test "a body with another statement":
    let r = run(integers(1, 1).flatMap(otherStmt), pairGate)
    check r.stats.concolicYield.intendedCovered == 0

  test "a guard over a variable that is not the parameter":
    let r = run(integers(1, 1).flatMap(overVar), pairGate)
    check r.stats.concolicYield.intendedCovered == 0

  test "a case on a non-affine selector":
    let r = run(integers(1, 1).flatMap(modCase), pairGate)
    check r.stats.concolicYield.intendedCovered == 0
