## RFC-0016 slice 114v'. An integer draw mapped by a closure VALUE (`dkOpaque`)
## whose RESULT is a float or a string used to bind unsteered (a literal), so a
## gate on the mapped value was never claimed. The parameter now binds as a
## fresh float / string variable pinned to the closure's value at the recorded
## draw, and a solved value is turned back into a draw by bisection over the
## result's total order (a strictly monotone map only; a NaN declines). A
## target between two images emits a bracketing draw and claims nothing from
## the solver: only the replay can say whether the gate was reached.
## Every positive has a plain-fuzzer control that does not reach its gate.

import std/[unittest, strutils, math]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import nelli/smt/runtime

proc eqGate(y: float) {.cover.} =
  if y == 12345.5: discard "gate"
  else: discard "miss"

proc betweenGate(y: float) {.cover.} =
  if y == 12345.25: discard "gate"
  else: discard "miss"

var windowHits = 0

proc highGate(y: float) {.cover.} =
  # a window strictly inside the image, so neither end of the draw range
  # (which a plain fuzzer tries) is in it
  if y > 2000000.0:
    if y < 2000001.0: inc windowHits
    else: discard "high"
  else: discard "miss"

proc strGate(s: string) {.cover.} =
  if s == "012345": discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

template plain(strat, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60))

proc makeHalf(k: float): proc(x: int): float = (proc(x: int): float = x.float * k)
let halfFn = makeHalf(0.5)
proc makeDown(k: int): proc(x: int): float =
  (proc(x: int): float = (k - x).float * 0.5)
let downFn = makeDown(100000)
proc makeSaw(k: int): proc(x: int): float =
  (proc(x: int): float = (x mod k).float * 0.5)
let sawFn = makeSaw(50001)
proc makeNan(k: int): proc(x: int): float =
  (proc(x: int): float = (if x == k: NaN else: x.float * 0.5))
let nanFn = makeNan(24691)
proc makePad(k: int): proc(x: int): string =
  (proc(x: int): string = align($x, k, '0'))
let padFn = makePad(6)

suite "HRV-114v': a float or string closure map is inverted":
  test "an increasing float closure value reaches an equality gate":
    let strat = integers(0, 100000).map(halfFn)
    check plain(strat, eqGate).coverageHits == 1
    let r = run(strat, eqGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "an increasing float closure value reaches a threshold gate off bounds":
    let strat = integers(0, 10000000).map(halfFn)
    windowHits = 0
    discard plain(strat, highGate)
    check windowHits == 0
    let r = run(strat, highGate)
    check windowHits > 0
    check r.stats.concolicYield.intendedCovered > 0

  test "a decreasing float closure value reaches the gate":
    let strat = integers(0, 100000).map(downFn)
    check plain(strat, eqGate).coverageHits == 1
    let r = run(strat, eqGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "a monotone string closure value reaches an equality gate":
    let strat = integers(0, 100000).map(padFn)
    check plain(strat, strGate).coverageHits == 1
    let r = run(strat, strGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "twin: a non-monotone float closure value declines and claims nothing":
    let r = run(integers(0, 100000).map(sawFn), eqGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

  test "twin: a NaN on the way to the target declines and claims nothing":
    let r = run(integers(0, 100000).map(nanFn), eqGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

  test "twin: a target between two images claims nothing from the solver":
    # 12345.25 is not `d * 0.5` for any draw: the neighbours 12345.0 and 12345.5
    # are emitted, and the replay finds the gate untaken.
    let r = run(integers(0, 100000).map(halfFn), betweenGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

  test "an exact answer is verified by one more evaluation":
    # The closure gives the target the first time the bisection asks for the
    # draw and something else afterwards: the verifying evaluation catches it.
    var calls = 0
    let flaky: ConcolicDrawMapF = proc (n: ChoiceNode): tuple[ok: bool, val: float64] =
      let d = toInt64(n.intVal)
      if d == 24691:
        inc calls
        (true, if calls == 1: 12345.5 else: 99.0)
      else: (true, d.float * 0.5)
    let node = integerChoice(0, 0, 100000, 0)
    var d, other: int64
    check invertOrdered[float64](flaky, node, 12345.5, 0.0, d, other) == ioFailed
    check calls == 2
    # the same closure without the flake is found exactly
    let steady: ConcolicDrawMapF = proc (n: ChoiceNode): tuple[ok: bool, val: float64] =
      (true, toInt64(n.intVal).float * 0.5)
    check invertOrdered[float64](steady, node, 12345.5, 0.0, d, other) == ioExact
    check d == 24691
