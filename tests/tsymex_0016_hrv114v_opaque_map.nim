## RFC-0016 slice 114v. A scalar mapped by a closure VALUE (`dkOpaque`: a body
## the walker cannot read) used to bind as the draw itself, so a flip solved the
## draw and the native value, which the closure moved, never reached the gate.
## The parameter now binds as a free value, and a solved value is turned back
## into a draw by evaluating the strategy concretely (an affine solve, else a
## bisection over a monotone map) and VERIFYING `f(d) == target` before it is a
## seed. Each reach has a twin the inversion cannot satisfy, which claims
## nothing.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import nelli/smt/runtime

proc intGate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc squareGate(x: int) {.cover.} =
  if x == 634 * 634: discard "gate"
  else: discard "miss"

proc fiveGate(x: int) {.cover.} =
  if x == 5: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

proc makeOffset(k: int): proc(x: int): int = (proc(x: int): int = x + k)
let opaqueFn = makeOffset(1000)
proc makeSquare(k: int): proc(x: int): int = (proc(x: int): int = x * x + k - k)
let squareFn = makeSquare(0)
proc makeMod(k: int): proc(x: int): int = (proc(x: int): int = x mod k)
let modFn = makeMod(7)
proc makeBoom(k: int): proc(x: int): int =
  (proc(x: int): int =
    if x == k: raise newException(ValueError, "boom")
    x)
let boomFn = makeBoom(77777)

var countedCalls = 0
proc makeCounted(k: int): proc(x: int): int =
  (proc(x: int): int =
    inc countedCalls
    x + k)
let countedFn = makeCounted(1000)

suite "HRV-114v: a scalar mapped by a closure value is inverted":
  test "an affine closure value reaches the gate":
    let r = run(integers(0, 100000).map(opaqueFn), intGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "a monotone non-affine closure value reaches the gate":
    let r = run(integers(0, 1000).map(squareFn), squareGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "twin: a gate outside the closure's image claims nothing":
    # 77777 is not a perfect square: no draw makes it.
    proc outGate(x: int) {.cover.} =
      if x == 77778: discard "gate"
      else: discard "miss"
    let r = run(integers(0, 1000).map(squareFn), outGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

  test "a non-monotone closure value declines and claims nothing":
    # `x mod 7` over [0, 1001]: the probes (0, 3, 0) are not monotone.
    let r = run(integers(0, 1001).map(modFn), fiveGate)
    check r.stats.concolicYield.intendedCovered == 0

  test "a closure that raises on the target declines without crashing":
    let r = run(integers(0, 100000).map(boomFn), intGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

  test "twin: a walkable lambda is still exact":
    let r = run(integers(0, 100000).map(proc(x: int): int = x + 1000), intGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "an affine inversion costs exactly the affine evaluation budget":
    # One solve, called directly: the evaluator is the strategy's own map, so
    # `countedCalls` is the number of times the user closure ran. The affine
    # path is 3 probes (lo, hi, mid) + 1 verify = 4. The bind-time evaluation
    # at the recorded draw happens before the solve and is not part of it. If
    # the affine guess were rejected the bisection would add about 17 more.
    let f = drawMapOf(integers(0, 100000).map(countedFn))
    let node = integerChoice(0, 0, 100000, 0)
    countedCalls = 0
    var d: int64
    check invertDrawMap(f, node, 77777'i64, d)
    check d == 76777
    check countedCalls == 4
