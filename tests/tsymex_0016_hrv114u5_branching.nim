## RFC-0016 slice 114u'': an enum first leaf, and the declines.
##
## A consecutive enum's draw is its ordinal, which a guard compares. A float
## first leaf, a draw that makes a divisor zero, an overflow and a `let` with
## an effect stay declined: nothing is claimed, and nothing crashes.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex
from nelli/smt/runtime import GuardOp, evalGuardProgram, gkConst, gkX,
  gkDiv, gkLt, gkMul, gkShl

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



type
  Color = enum cRed, cGreen, cBlue
  Lone = enum onlyOne

var sideCount = 0

proc blueGuard(c: Color): Strategy[(int, int)] =
  if c == cBlue: big() else: small()

proc colorCase(c: Color): Strategy[(int, int)] =
  case c
  of cRed: small()
  of cGreen, cBlue: big()

proc greenGuard(c: Color): Strategy[(int, int)] =
  if c == cGreen: big() else: small()

proc greenCase(c: Color): Strategy[(int, int)] =
  case c
  of cGreen: big()
  of cRed, cBlue: small()

proc loneBig(c: Lone): Strategy[(int, int)] =
  if c == onlyOne: big() else: small()

proc loneSmall(c: Lone): Strategy[(int, int)] =
  if c != onlyOne: big() else: small()

proc floatGuard(f: float): Strategy[(int, int)] =
  if f > 5.0: big() else: small()

proc zeroDiv(x: int): Strategy[(int, int)] =
  if 10 div x > 30: big() else: small()

proc divFive(x: int): Strategy[(int, int)] =
  if 10 div x == 5: big() else: small()

proc overflowGuard(x: int): Strategy[(int, int)] =
  if (x * 4611686018427387904) mod 7 == 1: big() else: small()

proc bump(x: int): int =
  inc sideCount
  x

proc effectLet(x: int): Strategy[(int, int)] =
  let y = bump(x)
  if y == 1: big() else: small()

template runSeed(strat, prop: untyped; sd: uint64): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: sd, maxIterations: 60), assist = assist)

suite "114u'': enum first leaf":
  test "a guard on an enum compares its ordinal":
    # Only the first recorded trace is flipped and its enum draw is pinned,
    # so a seed whose first draw is blue is the one that reaches; a wrong
    # ordinal never selects `big` for any seed.
    var covered = 0
    for sd in 1'u64 .. 12'u64:
      let r = runSeed(enums[Color]().flatMap(blueGuard), pairGate, sd)
      covered += r.stats.concolicYield.intendedCovered
    check covered > 0

  test "a case on an enum selects its arm":
    var covered = 0
    for sd in 1'u64 .. 12'u64:
      let r = runSeed(enums[Color]().flatMap(colorCase), pairGate, sd)
      covered += r.stats.concolicYield.intendedCovered
    check covered > 0

  test "a middle ordinal is exact: the gate is reached only on cGreen":
    # `cGreen` is ordinal 1. The draw is the raw ordinal and the literal is
    # folded separately, so a literal off by one pins red or blue, which
    # never selects `big`; the gate being hit (coverageHits == 2) is the
    # observable, not the yield counter.
    var gHit = 0
    var cHit = 0
    for sd in 1'u64 .. 12'u64:
      if runSeed(enums[Color]().flatMap(greenGuard), pairGate, sd).coverageHits == 2:
        inc gHit
      if runSeed(enums[Color]().flatMap(greenCase), pairGate, sd).coverageHits == 2:
        inc cHit
    check gHit > 0
    check cHit > 0

  test "a one-value enum: the ordinal is exact":
    reached run(enums[Lone]().flatMap(loneBig), pairGate)

  test "twin: the one-value enum selects the bounded arm":
    # `!= onlyOne` is false: `small()`, one relaxation attempt per optimistic
    # solve; a wrong ordinal binds `big()`.
    let rr = run(enums[Lone]().flatMap(loneSmall), pairGateNo)
    claimsNothing rr
    let y = rr.stats.concolicYield
    check y.solvedOptimistic > 0
    check y.solvedExact == 0
    check y.relaxationAttemptsUsed == y.solvedOptimistic

suite "114u'': still declined":
  test "a float first leaf":
    let r = run(floats(0.0, 10.0).flatMap(floatGuard), pairGate)
    check r.stats.concolicYield.intendedCovered == 0

  test "a draw that makes the divisor zero binds nothing and does not crash":
    # The guard program itself: a zero divisor, `low(int) div -1`, an
    # overflow and a shift out of range are each undecided (-1).
    let zeroDivProg = @[GuardOp(kind: gkConst, ival: 10), GuardOp(kind: gkX),
                        GuardOp(kind: gkDiv), GuardOp(kind: gkConst, ival: 3),
                        GuardOp(kind: gkLt)]
    check evalGuardProgram(zeroDivProg, true, 0, false, false) == -1
    check evalGuardProgram(zeroDivProg, true, 2, false, false) == 0
    check evalGuardProgram(zeroDivProg, true, 5, false, false) == 1
    let ovf = @[GuardOp(kind: gkX), GuardOp(kind: gkConst, ival: 2),
                GuardOp(kind: gkMul), GuardOp(kind: gkConst, ival: 0),
                GuardOp(kind: gkLt)]
    check evalGuardProgram(ovf, true, high(int64), false, false) == -1
    check evalGuardProgram(ovf, true, 3, false, false) == 0
    let shlProg = @[GuardOp(kind: gkConst, ival: 1), GuardOp(kind: gkX),
                GuardOp(kind: gkShl), GuardOp(kind: gkConst, ival: 0),
                GuardOp(kind: gkLt)]
    check evalGuardProgram(shlProg, true, 64, false, false) == -1
    # End to end: draws 0..2 against a divisor of the draw; the draw 0 makes
    # the strategy itself raise, the others never select `big`.
    let r = run(integers(0, 2).flatMap(zeroDiv), pairGate)
    check r.stats.concolicYield.intendedCovered == 0
    # A draw with a nonzero divisor is evaluated exactly.
    reached run(integers(2, 2).flatMap(divFive), pairGate)

  test "an overflowing guard and a let with an effect decline":
    let r1 = run(integers(3, 3).flatMap(overflowGuard), pairGate)
    check r1.stats.concolicYield.intendedCovered == 0
    let r2 = run(integers(1, 1).flatMap(effectLet), pairGate)
    check r2.stats.concolicYield.intendedCovered == 0
