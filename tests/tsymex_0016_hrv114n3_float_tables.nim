## RFC-0016 slice 114n'': float table values. A drawn `Table` with a float32
## VALUE binds as a float32 draw does (the float64 draw rounded, 114z); a
## trailing table of float values or keys grows under a flip, each grown slot
## a fresh float64 draw (IEEE bits) bound as a recorded slot is, under the
## draw's own domain; and `derive`'s float32 strategy is `float32s`, so a
## derived type with a float32 field is steerable. About 6 campaigns per
## binary (memory).

import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc valTenth(t: Table[int, float32]) {.cover.} =
  ## 0.1'f32 is not the float64 0.1: the value must be the rounded draw.
  if t.getOrDefault(77777, 0.0'f32) == 0.1'f32: discard "gate"
  else: discard "miss"

proc valTooHigh(t: Table[int, float32]) {.cover.} =
  # the value domain ends at 1000.0
  if t.getOrDefault(77777, 0.0'f32) > 1000.5'f32: discard "gate"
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

template reached(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 2
  check r.stats.concolicYield.intendedCovered > 0
  check r.stats.concolicYield.paramsConcretized == 0

template claimsNothing(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 1
  check r.stats.concolicYield.intendedCovered == 0

suite "114n'' float32 table values":
  test "floor":
    check parseInt(symexWalkerVersion) >= 953
  test "a float32 table value that needs the rounding is reached":
    let strat = tables(integers(77777, 77777), float32s(0.0'f32, 1000.0'f32, false), 1, 1)
    check plain(strat, valTenth).coverageHits == 1
    reached run(strat, valTenth)
  test "twin: a float32 value gate past the domain claims nothing":
    claimsNothing run(tables(integers(77777, 77777),
                             float32s(0.0'f32, 1000.0'f32, false), 1, 1), valTooHigh)
