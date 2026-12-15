## RFC-0016 slice 114u'': the guard evaluator widened.
##
## The guard is evaluated CONCRETELY over the recorded first draw, so any pure,
## total expression of the parameter is exact: `mod`, `div`, `shl`, `shr`,
## bitwise `and`/`or`/`xor`, `abs`, unary minus, and a pure `let` before the
## branch. The first draws are fixed (`integers(k, k)`) so a mis-evaluation
## cannot reach through an iteration that happened to choose right.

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



proc modCase(x: int): Strategy[(int, int)] =
  case x mod 3
  of 1: big()
  else: small()

proc divGuard(x: int): Strategy[(int, int)] =
  if x div 4 == 2: big() else: small()

proc shlGuard(x: int): Strategy[(int, int)] =
  if (x shl 2) == 20: big() else: small()

proc shrGuard(x: int): Strategy[(int, int)] =
  if (x shr 1) == 3: big() else: small()

proc andGuard(x: int): Strategy[(int, int)] =
  if (x and 6) == 4: big() else: small()

proc orGuard(x: int): Strategy[(int, int)] =
  if (x or 1) == 7: big() else: small()

proc xorGuard(x: int): Strategy[(int, int)] =
  if (x xor 3) == 4: big() else: small()

proc absGuard(x: int): Strategy[(int, int)] =
  if abs(x) > 5: big() else: small()

proc negGuard(x: int): Strategy[(int, int)] =
  if -x < -5: big() else: small()

proc letGuard(x: int): Strategy[(int, int)] =
  let y = x mod 4
  if y == 3: big() else: small()

suite "114u'': integer operators":
  test "a case on `x mod 3` selects its arm":
    # 7 mod 3 == 1 (the `big` arm); 7 div 3 == 2 would select `small`.
    reached run(integers(7, 7).flatMap(modCase), pairGate)

  test "twin: `mod` selects the bounded arm, nothing reachable is claimed":
    # 3 mod 3 == 0: the `else` arm, `small()` (one relaxation attempt per
    # optimistic solve); 3 div 3 == 1 would bind `big()` (two per solve).
    let rr = run(integers(3, 3).flatMap(modCase), pairGateNo)
    claimsNothing rr
    let y = rr.stats.concolicYield
    check y.solvedOptimistic > 0
    check y.solvedExact == 0
    check y.relaxationAttemptsUsed == y.solvedOptimistic

  test "div selects its arm":
    reached run(integers(9, 9).flatMap(divGuard), pairGate)

  test "shl and shr select their arms":
    reached run(integers(5, 5).flatMap(shlGuard), pairGate)
    reached run(integers(7, 7).flatMap(shrGuard), pairGate)

  test "bitwise and, or and xor select their arms":
    reached run(integers(5, 5).flatMap(andGuard), pairGate)
    reached run(integers(6, 6).flatMap(orGuard), pairGate)
    reached run(integers(7, 7).flatMap(xorGuard), pairGate)

  test "abs and unary minus select their arms":
    reached run(integers(-9, -9).flatMap(absGuard), pairGate)
    reached run(integers(9, 9).flatMap(negGuard), pairGate)

  test "a pure let before the branch is substituted":
    reached run(integers(7, 7).flatMap(letGuard), pairGate)

  test "twin: the let selects the bounded arm, nothing reachable is claimed":
    # 4 mod 4 == 0: `small()`. A guard that lost the let would decline (no
    # binding, so no optimistic solves); a wrong arm is `big()`.
    let rr = run(integers(4, 4).flatMap(letGuard), pairGateNo)
    claimsNothing rr
    let y = rr.stats.concolicYield
    check y.solvedOptimistic > 0
    check y.solvedExact == 0
    check y.relaxationAttemptsUsed == y.solvedOptimistic
