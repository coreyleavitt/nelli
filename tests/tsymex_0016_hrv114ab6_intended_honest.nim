## RFC-0016 slice 114ab6: `intendedCovered` counts a flip only when the
## concrete replay of the solved input ran the target arm. A layout that
## claims a draw-to-value relation the real strategy does not implement
## satisfies the walker's own re-collect (which reads the draws through the
## same layout), so a claim confirmed only by that re-collect can count a
## target the native run never reaches. Each property counts its own gate
## executions; the count is the ground truth the metric must agree with.

import std/unittest
import std/strutils
import nelli
import nelli/concolic

var plainHits, liedHits, honestHits: int

proc plainGate(x: int) {.cover.} =
  if x == 424242: inc plainHits
  else: discard "miss"

proc liedGate(x: int) {.cover.} =
  if x == 424242: inc liedHits
  else: discard "miss"

proc honestGate(x: int) {.cover.} =
  if x == 424242: inc honestHits
  else: discard "miss"

proc succ1(x: int): int = x + 1

template campaign(strat, ca, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = ca)

suite "114ab6 intendedCovered means the replay ran the target arm":
  test "floor":
    check parseInt(symexWalkerVersion) >= 954
  test "the native run must take the arm: an assist whose binding lies claims nothing":
    # The assist is built for `integers` (identity: the draw IS the value),
    # the campaign generates through `map(integers, succ1)`: every solved
    # draw reaches the property off by one. The walker's re-collect binds
    # the draw as the value and takes the gate; natively it never runs.
    let drawn = integers(0, 1_000_000)
    let mapped = map(drawn, succ1)
    liedHits = 0
    let r = campaign(mapped, concolicAssist(drawn, liedGate), liedGate)
    check liedHits == 0
    check r.stats.concolicYield.solvedExact + r.stats.concolicYield.solvedOptimistic > 0
    check r.stats.concolicYield.intendedCovered == 0
    check r.coverageHits == 1
  test "a binding that tells the truth keeps its claim, and the gate runs":
    let drawn = integers(0, 1_000_000)
    honestHits = 0
    plainHits = 0
    block:
      var frontier = newCoverageFrontier()
      let p = fuzz(drawn, inProcessTarget(plainGate), frontier,
                   FuzzSettings(seed: 42'u64, maxIterations: 60))
      check p.coverageHits == 1
    check plainHits == 0
    let r = campaign(drawn, concolicAssist(drawn, honestGate), honestGate)
    check honestHits > 0
    check r.stats.concolicYield.intendedCovered > 0
    check r.coverageHits == 2

suite "114ab6 the shared float cell":
  test "two NaNs with different payloads and signs flatten to one cell":
    let a = cast[float64](0x7ff8000000000000'u64)
    let b = cast[float64](0x7ff8000000000abc'u64)
    let c = cast[float64](0xfff0000000000001'u64)
    check a != a and b != b and c != c
    check floatCell(a) == floatCell(b)
    check floatCell(a) == floatCell(c)
    var fa, fb: seq[ConcolicScalar]
    check flattenConcolic(a, fa)
    check flattenConcolic(b, fb)
    check fa == fb
  test "a NaN cell is distinct from every number's, and zeros stay apart":
    let nan = cast[float64](0x7ff8000000000000'u64)
    check floatCell(nan) != floatCell(1.0)
    check floatCell(nan) != floatCell(0.0)
    check floatCell(0.0) != floatCell(-0.0)
