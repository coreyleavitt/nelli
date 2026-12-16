## RFC-0016 slice 114ad: a float32-valued table reaches its value gate.
##
## A chain `t.len >= 3 and t.getOrDefault(k, 0'f32) == 0.1'f32` on a
## multi-entry table whose VALUES are float32 (each bound as its float64 draw
## rounded to float32, 114z) reached only the length decision: every flip of
## the value comparison timed out. The same shape with float64 values reached
## its gate. Each property counts its own gate executions, the native ground
## truth every claim must agree with.

import std/[unittest, tables]
import nelli
import nelli/concolic

let f32Strat = tables(integers(0, 20), float32s(0.0'f32, 1000.0'f32, false), 0, 6)
let f32FKeyStrat = tables(floats(0.0, 20.0, false),
                          float32s(0.0'f32, 1000.0'f32, false), 0, 6)
let f64Strat = tables(integers(0, 20), floats(0.0, 1000.0, false), 0, 6)

var f32Hits, f32FKeyHits, f32BigHits, f64Hits, twinHits: int

proc f32Gate(t: Table[int, float32]) {.cover.} =
  ## 0.1'f32 is not the float64 0.1: the value must be the rounded draw.
  if t.len >= 3 and t.getOrDefault(7, 0'f32) == 0.1'f32: inc f32Hits
  else: discard "miss"

proc f32FKeyGate(t: Table[float, float32]) {.cover.} =
  if t.len >= 3 and t.getOrDefault(7.5, 0'f32) == 0.1'f32: inc f32FKeyHits
  else: discard "miss"

proc f32BigGate(t: Table[int, float32]) {.cover.} =
  if t.len >= 3 and t.getOrDefault(7, 0'f32) > 999.5'f32: inc f32BigHits
  else: discard "miss"

proc f64Gate(t: Table[int, float]) {.cover.} =
  if t.len >= 3 and t.getOrDefault(7, 0.0) == 0.1: inc f64Hits
  else: discard "miss"

proc twinGate(t: Table[int, float32]) {.cover.} =
  ## the values draw in [0, 1000]: a value past that is unreachable. Not a
  ## `getOrDefault` gate (whose key-presence decision is reachable): ONE
  ## decision on each steered value.
  for v in t.values:
    if v > 1000.5'f32: inc twinHits
    else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60),
         assist = concolicAssist(strat, prop))

template plain(strat, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60))

template reaches(strat, prop, hits: untyped) =
  hits = 0
  discard plain(strat, prop)
  check hits == 0
  let r = run(strat, prop)
  let y = r.stats.concolicYield
  checkpoint "timedOut " & $y.timedOut & " coverageHits " & $r.coverageHits
  check y.paramsConcretized == 0
  check y.intendedCovered > 0
  check hits > 0

suite "114ad float32 table values reach":
  test "a float32 value equality behind a length decision is reached":
    reaches(f32Strat, f32Gate, f32Hits)
  test "a float32 value equality under a float key is reached":
    reaches(f32FKeyStrat, f32FKeyGate, f32FKeyHits)
  test "a float32 value band behind a length decision is reached":
    reaches(f32Strat, f32BigGate, f32BigHits)
  test "control: the float64-valued twin of the shape is reached":
    reaches(f64Strat, f64Gate, f64Hits)
  test "INFEASIBLE: a float32 value outside the value range claims nothing":
    twinHits = 0
    let r = run(f32Strat, twinGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check twinHits == 0
