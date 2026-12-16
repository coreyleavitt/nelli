## RFC-0016 slice 114z: a `float32s` strategy (the float64 draw rounded to
## float32, as Hypothesis' `floats(width=32)`), and concolic reads it as that
## draw rounded (`fp.to_fp`, round-nearest-even) so a float32 gate that needs
## the rounding (`y == 0.1'f32`: not the float64 `0.1`) is steered, as a
## float32 key of a drawn Table is. About 6 campaigns per binary (memory).

import std/[unittest, tables, math, strutils]
import nelli
import nelli/[rng, datasource, choice]
import nelli/concolic
import nelli/symex

proc eqTenth(y: float32) {.cover.} =
  if y == 0.1'f32: discard "gate"
  else: discard "miss"

proc absorb(y: float32) {.cover.} =
  ## float32 addition absorbs 1.0 from 2^24; a float64 model of `y` cannot
  ## absorb it below 2^53.
  if y + 1.0'f32 == y and y < 20000000.0'f32: discard "gate"
  else: discard "miss"

proc band(y: float32) {.cover.} =
  if y > 700.25'f32 and y < 700.5'f32: discard "gate"
  else: discard "miss"

proc tooHigh(y: float32) {.cover.} =
  # the domain ends at 1000.0
  if y > 1000.5'f32: discard "gate"
  else: discard "miss"

proc tooLow(y: float32) {.cover.} =
  # the domain starts at 0.5: no float32 is 0.1
  if y == 0.1'f32: discard "gate"
  else: discard "miss"

proc keyTenth(t: Table[float32, int]) {.cover.} =
  if t.getOrDefault(0.1'f32, 0) == 77: discard "gate"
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

suite "114z float32s strategy":
  test "floor":
    check parseInt(symexWalkerVersion) >= 953
  test "a result is the float64 draw rounded to float32, within [min, max]":
    var ds = newDataSource(initSplitMix64(3))
    let s = float32s(-100.0'f32, 100.0'f32, allowNan = false)
    var sawInexact = false
    for _ in 0 ..< 300:
      let v = s.generate(ds)
      let d = ds.recorded[^1].floatVal
      check v == float32(d)
      check v >= -100.0'f32 and v <= 100.0'f32
      if float64(v) != d: sawInexact = true
    check sawInexact
  test "NaN appears only when allowed; the default spans the line":
    var ds = newDataSource(initSplitMix64(5))
    let tame = float32s(allowNan = false)
    for _ in 0 ..< 400: check not tame.generate(ds).isNaN
    let wild = float32s()
    var nan, inf = false
    for _ in 0 ..< 2000:
      let v = wild.generate(ds)
      if v.isNaN: nan = true
      if v.classify in {fcInf, fcNegInf}: inf = true
    check nan and inf
  test "a failing float32 shrinks toward zero":
    proc prop(x: float32) = ensure x < 50.0'f32
    let r = forAll(float32s(-1e9'f32, 1e9'f32, allowNan = false), prop)
    check r.outcome == otFalsified
    check r.counterexample.get >= 50.0'f32
    check r.counterexample.get <= 50.01'f32

suite "114z float32s under concolic":
  test "an exact float32 gate that needs the rounding is reached":
    let strat = float32s(0.0'f32, 1000.0'f32, false)
    check plain(strat, eqTenth).coverageHits == 1
    reached run(strat, eqTenth)
    let wide = float32s(0.0'f32, 1e9'f32, false)
    check plain(wide, absorb).coverageHits == 1
    reached run(wide, absorb)
  test "a float32 threshold band is reached":
    let strat = float32s(0.0'f32, 1000.0'f32, false)
    check plain(strat, band).coverageHits == 1
    reached run(strat, band)
  test "a float32-keyed drawn table reaches its gate":
    let strat = tables(float32s(0.0'f32, 1000.0'f32, false), integers(0, 100), 1, 3)
    check plain(strat, keyTenth).coverageHits == 1
    reached run(strat, keyTenth)
  test "infeasible float32 gates claim nothing":
    claimsNothing run(float32s(0.0'f32, 1000.0'f32, false), tooHigh)
    claimsNothing run(float32s(0.5'f32, 1000.0'f32, false), tooLow)
