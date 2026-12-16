## RFC-0016 slice 114ad: a float32-valued table reaches its value gate.
##
## A chain `t.len >= 3 and t.getOrDefault(k, 0'f32) == 0.1'f32` on a
## multi-entry table whose VALUES are float32 (each bound as its float64 draw
## rounded to float32, 114z) reached only the length decision: every flip of
## the value comparison timed out. The same shape with float64 values reached
## its gate. Each property counts its own gate executions, the native ground
## truth every claim must agree with.

import std/[unittest, tables, math]
import z3
import nelli/choice
import nelli/smt/runtime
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

# --- The image domain is exact (slice 114ad). A float32 value binds as its
# own variable under `concolicFloat32Domain`, and a solved value maps back to
# a draw by `float32Preimage`. Both are checked against an oracle that states
# the old encoding directly: some float64 `d` the draw's domain permits
# rounds (RNE, `fp.to_fp`) to `v` bit for bit.

func bits32(v: float32): uint32 = cast[uint32](v)
func of32(b: uint32): float32 = cast[float32](b)

func up32(v: float32): float32 =
  ## The next float32 above `v` in IEEE order (`-0` steps to the smallest
  ## positive subnormal, as `+0` does).
  if v == 0'f32: of32(1'u32)
  elif v > 0'f32: of32(bits32(v) + 1)
  else: of32(bits32(v) - 1)

func down32(v: float32): float32 = -up32(-v)

proc oracleSat(v: float32; c: FloatConstraints): bool =
  let d = mkFloat64Var("oracleD")
  var dom = @[not isNaN(d), d >= mkFloat64(c.min), d <= mkFloat64(c.max)]
  if c.smallestNonzeroMagnitude > 0.0:
    dom.add(isZero(d) or abs(d) >= mkFloat64(c.smallestNonzeroMagnitude))
  let inDom = if c.allowNan: isNaN(d) or mkAnd(dom) else: mkAnd(dom)
  let r = toFp(rmRNE(), d, Z3Float32)
  let hit = if v != v: isNaN(r)
            else: toIeeeBv(r) == mkBitVec[32](cast[int32](v))
  let s = newSolver()
  s.add(inDom and hit)
  let st = s.check()
  doAssert st != zsUnknown
  st == zsSat

proc imageSat(v: float32; c: FloatConstraints): bool =
  let s = newSolver()
  s.add(concolicFloat32Domain(mkFloat32(v), c))
  let st = s.check()
  doAssert st != zsUnknown
  st == zsSat

proc candidates(c: FloatConstraints): seq[float32] =
  let s = c.smallestNonzeroMagnitude
  var seeds = @[0'f32, copySign(0'f32, -1'f32), of32(1'u32), -of32(1'u32), Inf.float32,
                NegInf.float32, of32(0x7F7FFFFF'u32),
                -of32(0x7F7FFFFF'u32), NaN.float32,
                float32(c.min), float32(c.max), float32(s), float32(-s)]
  for e in seeds:
    result.add e
    if e == e:
      var a = e
      var b = e
      for _ in 0 ..< 3:
        if a != NegInf.float32: a = down32(a); result.add a
        if b != Inf.float32: b = up32(b); result.add b

proc domainFaults(c: FloatConstraints): tuple[inImage: int, faults: seq[string]] =
  ## Every candidate checked against the oracle: the image holds exactly the
  ## values some permitted draw rounds to, each such value's preimage is a
  ## permitted draw rounding to it bit for bit, and a value outside the
  ## image has no preimage. Returns how many candidates lie in the image and
  ## a line per disagreement.
  for v in candidates(c):
    let o = oracleSat(v, c)
    let at = "v=" & $v & " bits=" & $bits32(v) & " oracle=" & $o & ": "
    if imageSat(v, c) != o: result.faults.add at & "image disagrees"
    if o:
      inc result.inImage
      let p = float32Preimage(v, c)
      if not c.permits(p): result.faults.add at & "preimage " & $p & " not permitted"
      let same = if v != v: float32(p) != float32(p)
                 else: bits32(float32(p)) == bits32(v)
      if not same: result.faults.add at & "preimage " & $p & " rounds elsewhere"
    elif v == v:
      var raised = false
      try: discard float32Preimage(v, c)
      except ValueError: raised = true
      if not raised: result.faults.add at & "a value outside the image has a preimage"

template exact(c: FloatConstraints) =
  let r = domainFaults(c)
  for f in r.faults: checkpoint f
  check r.faults.len == 0
  check r.inImage > 0

suite "114ad the float32 image domain is exact":
  let ctx {.used.} = newContext()
  template dom(lo, hi: float64; nan: bool; s: float64): FloatConstraints =
    FloatConstraints(min: lo, max: hi, allowNan: nan, smallestNonzeroMagnitude: s)
  test "[0.1, 0.3]: endpoints that are not float32 values":
    exact(dom(0.1, 0.3, false, 0.0))
  test "[1e-50, 1.0] with s = 1e-50: the low end rounds to +0":
    exact(dom(1e-50, 1.0, false, 1e-50))
  test "[-1.0, -1e-50] with s = 1e-50: the high end rounds to -0":
    exact(dom(-1.0, -1e-50, false, 1e-50))
  test "[-1, 1] with s = 1e-50: both zeros, both subnormal edges":
    exact(dom(-1.0, 1.0, false, 1e-50))
  test "[-1, 1] with s = 1e-40: the split falls among float32 subnormals":
    exact(dom(-1.0, 1.0, false, 1e-40))
  test "[-2, 2] with NaN allowed":
    exact(dom(-2.0, 2.0, true, 0.0))
  test "[0.1, 0.7] with NaN not allowed: NaN has no preimage":
    let c = dom(0.1, 0.7, false, 0.0)
    exact(c)
    check not imageSat(NaN.float32, c)
  test "[1 + 2^-24, 2]: a tie at the low end rounds to even (down)":
    exact(dom(1.0 + pow(2.0, -24.0), 2.0, false, 0.0))
  test "[1 + 3 * 2^-24, 2]: a tie at the low end rounds to even (up)":
    exact(dom(1.0 + 3.0 * pow(2.0, -24.0), 2.0, false, 0.0))
  test "[-1e300, 1e300]: the ends overflow to the infinities":
    exact(dom(-1e300, 1e300, false, 0.0))
  test "[0, 0]: the zeros":
    exact(dom(0.0, 0.0, false, 0.0))
  test "[1e-46, 1e-45]: a range below the smallest float32 subnormal":
    exact(dom(1e-46, 1e-45, false, 0.0))
