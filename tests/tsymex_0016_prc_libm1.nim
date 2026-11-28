## RFC-0016 PRC-LIBM part 1 (PRC-41): the `math` composition routines. Each
## is pinned through `symexFind`:
##
##   * a SAT pin (the model says the routine's native result): the witness
##     hits natively;
##   * a mismatch detector over a table of native results (`same` compares
##     bit-for-bit: NaN is NaN, -0.0 is not 0.0): the arms are literals the
##     native build printed (including the edges 0, -0, NaN, +-inf, a
##     subnormal, the largest finite value), and the walker must say
##     `sxUnsat`, which `pinExact` then holds against every native domain
##     value. A wrong model gives `sxSat` with a witness the native build does
##     not hit; a wrong literal gives `sxSat` the native build does hit;
##   * what stays declined is pinned by its cell (`pinDecline`).
##
## The transcendental half of the family (part 2) is untouched.
import std/[unittest, math, fenv, strutils]
import nelli/symex
import nelli/smt/errorkind
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

template same(r, w: untyped): bool =
  ((w != w and r != r) or (w == w and r == w and signbit(r) == signbit(w)))

suite "PRC-LIBM1: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 536

const
  fl32 = sampled([5.5'f32, -7.0'f32, 7.0'f32, 2.0'f32, 1e30'f32, 0.0'f32,
                  -0.0'f32, Inf.float32, NaN.float32, -6.5'f32, 2.5'f32,
                  -2.5'f32, 6.0'f32, -6.0'f32, 3.0'f32, 9.0'f32, 4.5'f32,
                  1.0e-45'f32, 3.4028235e38'f32, -Inf.float32])
  fl = sampled([5.5, 2.0])

# ---- mod (C fmod), float32 --------------------------------------------------
# float64 is a declined facet: Z3's fp.rem circuit does not terminate for a
# large exponent difference (probed: `1e22 mod 7.0`, `5.5 mod 5e-324`).
proc modHit(a, b: float32) =
  if same(a, 5.5'f32) and same(b, 2.0'f32) and same(a mod b, 1.5'f32):
    symexTarget("hit")

proc modTable32(a, b: float32) =
  if same(a, 5.5'f32) and same(b, 2.0'f32):
    if not same(a mod b, 1.5'f32): symexTarget("hit")
  elif same(a, -6.5'f32) and same(b, 2.5'f32):
    if not same(a mod b, -1.5'f32): symexTarget("hit")
  elif same(a, 6.0'f32) and same(b, -2.5'f32):
    if not same(a mod b, 1.0'f32): symexTarget("hit")
  elif same(a, -6.0'f32) and same(b, -2.5'f32):
    if not same(a mod b, -1.0'f32): symexTarget("hit")
  elif same(a, -7.0'f32) and same(b, 2.0'f32):
    if not same(a mod b, -1.0'f32): symexTarget("hit")
  elif same(a, -6.0'f32) and same(b, 3.0'f32):
    if not same(a mod b, -0.0'f32): symexTarget("hit")
  elif same(a, -0.0'f32) and same(b, 3.0'f32):
    if not same(a mod b, -0.0'f32): symexTarget("hit")
  elif same(a, 9.0'f32) and same(b, 4.5'f32):
    if not same(a mod b, 0.0'f32): symexTarget("hit")
  elif same(a, 1e30'f32) and same(b, 7.0'f32):
    if not same(a mod b, 1.0'f32): symexTarget("hit")
  elif same(a, 3.4028235e38'f32) and same(b, 3.0'f32):
    if not same(a mod b, 0.0'f32): symexTarget("hit")
  elif same(a, 1.0e-45'f32) and same(b, 3.0'f32):
    if not same(a mod b, 1.0e-45'f32): symexTarget("hit")
  elif same(a, 5.5'f32) and same(b, 1.0e-45'f32):
    if not same(a mod b, 0.0'f32): symexTarget("hit")
  elif same(a, -1.5'f32) and same(b, -Inf.float32):
    if not same(a mod b, -1.5'f32): symexTarget("hit")
  elif same(a, Inf.float32) and same(b, 2.0'f32):
    if not same(a mod b, NaN.float32): symexTarget("hit")
  elif same(a, NaN.float32) and same(b, 1.0'f32):
    if not same(a mod b, NaN.float32): symexTarget("hit")
  elif same(a, 0.0'f32) and same(b, 0.0'f32):
    if not same(a mod b, NaN.float32): symexTarget("hit")

proc modCall(a, b: float32) =
  # the routine by name, not the operator
  if same(a, -6.5'f32) and same(b, 2.5'f32) and not same(math.mod(a, b), -1.5'f32):
    symexTarget("hit")

proc modF64(a, b: float) =
  if a > 0.0 and b > 0.0 and a mod b < b: symexTarget("hit")

suite "PRC-LIBM1: math.mod is C fmod":
  let key = cellKey(axStdlibBody, "math.mod")
  test "a SAT witness hits natively":
    check pinExact(modHit, key, domain = fl32).status == sxSat
  test "float32: every native result of the table is the model's":
    check pinExact(modTable32, key, domain = fl32).status == sxUnsat
  test "the call form":
    check pinExact(modCall, key, domain = fl32).status == sxUnsat
  test "float64 is its own declined facet (fp.rem does not terminate)":
    pinDecline(modF64, cellKey(axStdlibBody, "math.mod/float64"),
               feUnsupportedOpAborted, needle = "math.mod")

# ---- degToRad / radToDeg ----------------------------------------------------
proc degHit(a: float) =
  if same(a, 180.0) and same(degToRad(a), 3.1415926535897931): symexTarget("hit")

proc degTable(a: float) =
  if same(a, 0.0):
    if not same(degToRad(a), 0.0) or not same(radToDeg(a), 0.0): symexTarget("hit")
  elif same(a, -0.0):
    if not same(degToRad(a), -0.0) or not same(radToDeg(a), -0.0): symexTarget("hit")
  elif same(a, 1.0):
    if not same(degToRad(a), 0.017453292519943295) or
       not same(radToDeg(a), 57.295779513082323): symexTarget("hit")
  elif same(a, -1.0):
    if not same(degToRad(a), -0.017453292519943295) or
       not same(radToDeg(a), -57.295779513082323): symexTarget("hit")
  elif same(a, 2.5):
    if not same(degToRad(a), 0.043633231299858237) or
       not same(radToDeg(a), 143.23944878270581): symexTarget("hit")
  elif same(a, 5e-324):
    if not same(degToRad(a), 0.0) or
       not same(radToDeg(a), 2.8161741812951053e-322): symexTarget("hit")
  elif same(a, 1.7976931348623157e308):
    if not same(degToRad(a), 3.1375664143845866e306) or
       not same(radToDeg(a), Inf): symexTarget("hit")
  elif same(a, 1e22):
    if not same(degToRad(a), 1.7453292519943294e20) or
       not same(radToDeg(a), 5.7295779513082325e23): symexTarget("hit")
  elif same(a, 180.0):
    if not same(degToRad(a), 3.1415926535897931) or
       not same(radToDeg(a), 10313.240312354817): symexTarget("hit")
  elif same(a, Inf):
    if not same(degToRad(a), Inf) or not same(radToDeg(a), Inf): symexTarget("hit")
  elif same(a, NaN):
    if not same(degToRad(a), NaN) or not same(radToDeg(a), NaN): symexTarget("hit")
  elif same(a, 2.675):
    if not same(degToRad(a), 0.046687557490848311) or
       not same(radToDeg(a), 153.26621019749521): symexTarget("hit")

proc degTable32(a: float32) =
  if same(a, 180.0'f32):
    if not same(degToRad(a), 3.1415927'f32): symexTarget("hit")
  elif same(a, 1.0'f32):
    if not same(radToDeg(a), 57.29578'f32): symexTarget("hit")

suite "PRC-LIBM1: degToRad and radToDeg":
  let dk = cellKey(axStdlibBody, "math.degToRad")
  let rk = cellKey(axStdlibBody, "math.radToDeg")
  const dom = sampled([0.0, -0.0, 1.0, -1.0, 2.5, 5e-324,
                       1.7976931348623157e308, 1e22, 180.0, Inf, NaN, 2.675])
  const dom32 = sampled([180.0'f32, 1.0'f32, 0.0'f32])
  test "a SAT witness hits natively":
    check pinExact(degHit, dk, domain = dom).status == sxSat
  test "degToRad: every native result of the table is the model's":
    check pinExact(degTable, dk, domain = dom).status == sxUnsat
  test "radToDeg: every native result of the table is the model's":
    check pinExact(degTable, rk, domain = dom).status == sxUnsat
  test "float32 (the constant narrows round-to-nearest)":
    check pinExact(degTable32, dk, domain = dom32).status == sxUnsat

# ---- frexp ------------------------------------------------------------------
proc frHit(a: float) =
  let (f, e) = frexp(a)
  if same(a, 5e-324) and same(f, 0.5) and e == -1073: symexTarget("hit")

proc frTable(a: float) =
  if same(a, 0.0):
    let (f, e) = frexp(a)
    if not same(f, 0.0) or e != 0: symexTarget("hit")
  elif same(a, -0.0):
    let (f, e) = frexp(a)
    if not same(f, -0.0) or e != 0: symexTarget("hit")
  elif same(a, 1.0):
    let (f, e) = frexp(a)
    if not same(f, 0.5) or e != 1: symexTarget("hit")
  elif same(a, -8.0):
    let (f, e) = frexp(a)
    if not same(f, -0.5) or e != 4: symexTarget("hit")
  elif same(a, 0.1):
    let (f, e) = frexp(a)
    if not same(f, 0.8) or e != -3: symexTarget("hit")
  elif same(a, 5e-324):
    let (f, e) = frexp(a)
    if not same(f, 0.5) or e != -1073: symexTarget("hit")
  elif same(a, 2.2250738585072009e-308):
    let (f, e) = frexp(a)
    if not same(f, 0.99999999999999978) or e != -1022: symexTarget("hit")
  elif same(a, 2.2250738585072014e-308):
    let (f, e) = frexp(a)
    if not same(f, 0.5) or e != -1021: symexTarget("hit")
  elif same(a, 1.7976931348623157e308):
    let (f, e) = frexp(a)
    if not same(f, 0.99999999999999989) or e != 1024: symexTarget("hit")
  elif same(a, -3.0):
    let (f, e) = frexp(a)
    if not same(f, -0.75) or e != 2: symexTarget("hit")
  elif same(a, 0.5):
    let (f, e) = frexp(a)
    if not same(f, 0.5) or e != 0: symexTarget("hit")
  elif same(a, 0.75):
    let (f, e) = frexp(a)
    if not same(f, 0.75) or e != 0: symexTarget("hit")

proc frTable32(a: float32) =
  if same(a, 1e-40'f32):
    let (f, e) = frexp(a)
    if not same(f, 0.54444885'f32) or e != -132: symexTarget("hit")
  elif same(a, 3.0'f32):
    let (f, e) = frexp(a)
    if not same(f, 0.75'f32) or e != 2: symexTarget("hit")
  elif same(a, -0.1'f32):
    let (f, e) = frexp(a)
    if not same(f, -0.8'f32) or e != -3: symexTarget("hit")
  elif same(a, 3.4028235e38'f32):
    let (f, e) = frexp(a)
    if not same(f, 0.99999994'f32) or e != 128: symexTarget("hit")
  elif same(a, 0.0'f32):
    let (f, e) = frexp(a)
    if not same(f, 0.0'f32) or e != 0: symexTarget("hit")

proc frNonFinite(a: float) =
  let (f, e) = frexp(a)
  if e == 0 and f > 1.0: symexTarget("hit")

proc frVarExp(a: float) =
  var e = 0
  let f = frexp(a, e)
  if f == 0.5 and e == 1 and a == 1.0: symexTarget("hit")

suite "PRC-LIBM1: frexp":
  let key = cellKey(axStdlibBody, "math.frexp")
  const dom = sampled([0.0, -0.0, 1.0, -8.0, 0.1, 5e-324,
                       2.2250738585072009e-308, 2.2250738585072014e-308,
                       1.7976931348623157e308, -3.0, 0.5, 0.75])
  const dom32 = sampled([1e-40'f32, 3.0'f32, -0.1'f32, 3.4028235e38'f32,
                         0.0'f32])
  test "a SAT witness hits natively":
    check pinExact(frHit, key, domain = dom).status == sxSat
  test "every native result of the table is the model's":
    check pinExact(frTable, key, domain = dom).status == sxUnsat
  test "float32":
    check pinExact(frTable32, key, domain = dom32).status == sxUnsat
  test "a non-finite operand declines (C leaves its exponent unspecified)":
    pinDecline(frNonFinite, key, feUnsupportedOp,
               needle = "stdlib:math.frexp")
  test "the `var` exponent overload is its own declined facet":
    let c = cellKey(axStdlibBody, "math.frexp/exponent")
    pinDecline(frVarExp, c, feUnsupportedOpAborted, needle = render(c))

# ---- splitDecimal (walked) --------------------------------------------------
proc spHit(a: float) =
  let (i, f) = splitDecimal(a)
  if same(a, -2.5) and same(i, -2.0) and same(f, -0.5): symexTarget("hit")

proc spTable(a: float) =
  if same(a, 0.0) or same(a, -0.0):
    let (i, f) = splitDecimal(a)
    if not same(i, 0.0) or not same(f, 0.0): symexTarget("hit")
  elif same(a, 2.5):
    let (i, f) = splitDecimal(a)
    if not same(i, 2.0) or not same(f, 0.5): symexTarget("hit")
  elif same(a, -2.5):
    let (i, f) = splitDecimal(a)
    if not same(i, -2.0) or not same(f, -0.5): symexTarget("hit")
  elif same(a, 0.1):
    let (i, f) = splitDecimal(a)
    if not same(i, 0.0) or not same(f, 0.1): symexTarget("hit")
  elif same(a, -0.3):
    let (i, f) = splitDecimal(a)
    if not same(i, -0.0) or not same(f, -0.3): symexTarget("hit")
  elif same(a, 5e-324):
    let (i, f) = splitDecimal(a)
    if not same(i, 0.0) or not same(f, 5e-324): symexTarget("hit")
  elif same(a, 1e300):
    let (i, f) = splitDecimal(a)
    if not same(i, 1e300) or not same(f, 0.0): symexTarget("hit")
  elif same(a, 1.7976931348623157e308):
    let (i, f) = splitDecimal(a)
    if not same(i, 1.7976931348623157e308) or not same(f, 0.0): symexTarget("hit")
  elif same(a, Inf):
    let (i, f) = splitDecimal(a)
    if not same(i, Inf) or not same(f, NaN): symexTarget("hit")
  elif same(a, NaN):
    let (i, f) = splitDecimal(a)
    if not same(i, NaN) or not same(f, NaN): symexTarget("hit")

proc spTable32(a: float32) =
  if same(a, -2.5'f32):
    let (i, f) = splitDecimal(a)
    if not same(i, -2.0'f32) or not same(f, -0.5'f32): symexTarget("hit")
  elif same(a, 1e-40'f32):
    let (i, f) = splitDecimal(a)
    if not same(i, 0.0'f32) or not same(f, 1e-40'f32): symexTarget("hit")

suite "PRC-LIBM1: splitDecimal is walked by its body":
  let key = cellKey(axStdlibBody, "math.splitDecimal")
  const dom = sampled([0.0, -0.0, 2.5, -2.5, 0.1, -0.3, 5e-324, 1e300,
                       1.7976931348623157e308, Inf, NaN])
  const dom32 = sampled([-2.5'f32, 1e-40'f32])
  test "a SAT witness hits natively":
    check pinExact(spHit, key, domain = dom).status == sxSat
  test "every native result of the table is the model's":
    check pinExact(spTable, key, domain = dom).status == sxUnsat
  test "float32":
    check pinExact(spTable32, key, domain = dom32).status == sxUnsat

# ---- almostEqual (walked) ---------------------------------------------------
proc alHit(a, b: float) =
  if same(a, 1.0) and same(b, 1.000000000000001) and almostEqual(a, b):
    symexTarget("hit")

proc alTable(a, b: float) =
  if same(a, 1.0) and same(b, 1.0000000000000002):
    if not almostEqual(a, b, 4): symexTarget("hit")
    if not almostEqual(a, b): symexTarget("hit")
  elif same(a, 1.0) and same(b, 1.000000000000001):
    if not almostEqual(a, b, 4) or almostEqual(a, b, 0): symexTarget("hit")
  elif same(a, 1.0) and same(b, 1.0):
    if not almostEqual(a, b, 0): symexTarget("hit")
  elif same(a, 0.0) and same(b, 5e-324):
    if not almostEqual(a, b, 0): symexTarget("hit")
  elif same(a, 0.0) and same(b, 1e-307):
    if almostEqual(a, b, 0): symexTarget("hit")
  elif same(a, -1.0) and same(b, 1.0):
    if almostEqual(a, b, 4): symexTarget("hit")
  elif same(a, 1e308) and same(b, 1.7976931348623157e308):
    if not almostEqual(a, b, 4): symexTarget("hit")
  elif same(a, Inf) and same(b, Inf):
    if not almostEqual(a, b, 4): symexTarget("hit")
  elif same(a, Inf) and same(b, -Inf):
    if almostEqual(a, b, 4): symexTarget("hit")
  elif same(a, NaN) and same(b, NaN):
    if almostEqual(a, b, 4): symexTarget("hit")
  elif same(a, 1.0) and same(b, NaN):
    if almostEqual(a, b, 4): symexTarget("hit")
  elif same(a, 1.0) and same(b, 1.0000000000000009):
    if not almostEqual(a, b, 4) or not almostEqual(a, b, 8): symexTarget("hit")
  elif same(a, Inf) and same(b, 1.0):
    if not almostEqual(a, b, 4): symexTarget("hit")

proc alTable32(a, b: float32) =
  if same(a, 1.0'f32) and same(b, 1.0000002'f32):
    if not almostEqual(a, b): symexTarget("hit")
  elif same(a, 1.0'f32) and same(b, 1.00001'f32):
    if almostEqual(a, b): symexTarget("hit")
  elif same(a, 0.0'f32) and same(b, 1e-40'f32):
    if not almostEqual(a, b): symexTarget("hit")

suite "PRC-LIBM1: almostEqual is walked by its body":
  let key = cellKey(axStdlibBody, "math.almostEqual")
  const dom = sampled([1.0, 1.0000000000000002, 1.000000000000001, 0.0, 5e-324,
                       1e-307, -1.0, 1e308, 1.7976931348623157e308, Inf, -Inf,
                       NaN, 1.0000000000000009])
  const dom32 = sampled([1.0'f32, 1.0000002'f32, 1.00001'f32, 0.0'f32,
                         1e-40'f32])
  test "a SAT witness hits natively":
    check pinExact(alHit, key, domain = dom).status == sxSat
  test "every native result of the table is the model's":
    check pinExact(alTable, key, domain = dom).status == sxUnsat
  test "float32":
    check pinExact(alTable32, key, domain = dom32).status == sxUnsat

# ---- round(x, places) -------------------------------------------------------
proc rpHit(a: float) =
  if same(a, 2.675) and same(round(a, 2), 2.68): symexTarget("hit")

proc rpTable(a: float) =
  if same(a, 2.675):
    if not same(round(a, 2), 2.68): symexTarget("hit")
  elif same(a, 2.5):
    if not same(round(a, 0), 3.0): symexTarget("hit")
  elif same(a, -2.5):
    if not same(round(a, 1), -2.5): symexTarget("hit")
  elif same(a, 0.5):
    if not same(round(a, 22), 0.5): symexTarget("hit")
  elif same(a, 1e300):
    if not same(round(a, 5), 1.0000000000000002e300): symexTarget("hit")
  elif same(a, 3.14159):
    if not same(round(a, 4), 3.1416): symexTarget("hit")
  elif same(a, Inf):
    if not same(round(a, 3), Inf): symexTarget("hit")
  elif same(a, NaN):
    if not same(round(a, 2), NaN): symexTarget("hit")
  elif same(a, -0.0):
    if not same(round(a, 3), -0.0): symexTarget("hit")
  elif same(a, 123456.789):
    if not same(round(a, 10), 123456.789): symexTarget("hit")
  elif same(a, 5e-324):
    if not same(round(a, 22), 0.0): symexTarget("hit")
  elif same(a, 1.7976931348623157e308):
    if not same(round(a, 2), Inf): symexTarget("hit")
  elif same(a, 0.285):
    if not same(round(a, 2), 0.28): symexTarget("hit")
  elif same(a, 1.005):
    if not same(round(a, 2), 1.0): symexTarget("hit")

proc rpTable32(a: float32) =
  if same(a, 2.675'f32):
    if not same(round(a, 2), 2.67'f32): symexTarget("hit")
  elif same(a, 3.14159'f32):
    if not same(round(a, 4), 3.1416'f32): symexTarget("hit")
  elif same(a, 0.5'f32):
    if not same(round(a, 10), 0.5'f32): symexTarget("hit")
  elif same(a, 2.5'f32):
    if not same(round(a, 0), 3.0'f32): symexTarget("hit")
  elif same(a, 1e30'f32):
    if not same(round(a, 3), 1e30'f32): symexTarget("hit")

proc rpSymbolic(a: float, k: int) =
  # `places` symbolic: in range the arm is the exact power of ten
  if same(a, 3.14159) and k == 4 and same(round(a, k), 3.1416): symexTarget("hit")

proc rpOutside(a: float) =
  if same(a, 537.345) and round(a, -1) > 0.0: symexTarget("hit")

proc rpTooMany(a: float) =
  if same(a, 1.5) and round(a, 23) > 0.0: symexTarget("hit")

proc rpTooMany32(a: float32) =
  if same(a, 1.5'f32) and round(a, 23) > 0.0'f32: symexTarget("hit")

suite "PRC-LIBM1: round(x, places)":
  let key = cellKey(axStdlibBody, "math.round/places")
  const dom = sampled([2.675, 2.5, -2.5, 0.5, 1e300, 3.14159, Inf, NaN, -0.0,
                       123456.789, 5e-324, 1.7976931348623157e308, 0.285,
                       1.005])
  const dom32 = sampled([2.675'f32, 3.14159'f32, 0.5'f32, 2.5'f32, 1e30'f32])
  test "a SAT witness hits natively":
    check pinExact(rpHit, key, domain = dom).status == sxSat
  test "every native result of the table is the model's":
    check pinExact(rpTable, key, domain = dom).status == sxUnsat
  test "float32 (the product rounds in float32: 2.675 gives 2.67)":
    check pinExact(rpTable32, key, domain = dom32).status == sxUnsat
  test "a symbolic places in range":
    let r = symexFind(rpSymbolic, tLabel("hit"))
    check r.status == sxSat
    check r.trusted
    check nativeHits(rpSymbolic(r.witness[0], r.witness[1])).len == 1
  test "places below zero declines (pow(10, -k) is the C library's)":
    pinDecline(rpOutside, key, feUnsupportedOp, needle = render(key))
  test "places past 22 declines":
    pinDecline(rpTooMany, key, feUnsupportedOp, needle = render(key))
  test "places past 22 declines for float32":
    pinDecline(rpTooMany32, key, feUnsupportedOp, needle = render(key))

# ---- divmod ---------------------------------------------------------------
proc dmHit(a: int) =
  let (q, r) = divmod(a, 3)
  if a == -7 and q == -2 and r == -1: symexTarget("hit")

proc dmTable(a, b: int) =
  if a == 7 and b == 3:
    let (q, r) = divmod(a, b)
    if q != 2 or r != 1: symexTarget("hit")
  elif a == -7 and b == 3:
    let (q, r) = divmod(a, b)
    if q != -2 or r != -1: symexTarget("hit")
  elif a == 7 and b == -3:
    let (q, r) = divmod(a, b)
    if q != -2 or r != 1: symexTarget("hit")
  elif a == -7 and b == -3:
    let (q, r) = divmod(a, b)
    if q != 2 or r != -1: symexTarget("hit")
  elif a == low(int) and b == 1:
    let (q, r) = divmod(a, b)
    if q != low(int) or r != 0: symexTarget("hit")
  elif a == 0 and b == 5:
    let (q, r) = divmod(a, b)
    if q != 0 or r != 0: symexTarget("hit")
  elif a == low(int) and b == 2:
    let (q, r) = divmod(a, b)
    if q != -4611686018427387904 or r != 0: symexTarget("hit")
  elif a == high(int) and b == -1:
    let (q, r) = divmod(a, b)
    if q != -high(int) or r != 0: symexTarget("hit")
  elif a == low(int) and b == 3:
    let (q, r) = divmod(a, b)
    if q != -3074457345618258602 or r != -2: symexTarget("hit")

proc dmI8(a, b: int8) =
  if a == -128'i8 and b == 3'i8:
    let (q, r) = divmod(a, b)
    if q != -42'i8 or r != -2'i8: symexTarget("hit")
  elif a == 127'i8 and b == -1'i8:
    let (q, r) = divmod(a, b)
    if q != -127'i8 or r != 0'i8: symexTarget("hit")

proc dmI32(a, b: int32) =
  if a == low(int32) and b == 7'i32:
    let (q, r) = divmod(a, b)
    if q != -306783378'i32 or r != -2'i32: symexTarget("hit")

proc dmU8(a, b: uint8) =
  if a == 200'u8 and b == 7'u8:
    let (q, r) = divmod(a, b)
    if q != 28'u8 or r != 4'u8: symexTarget("hit")
  elif a == 255'u8 and b == 255'u8:
    let (q, r) = divmod(a, b)
    if q != 1'u8 or r != 0'u8: symexTarget("hit")

proc dmU64(a, b: uint64) =
  if a == high(uint64) and b == 10'u64:
    let (q, r) = divmod(a, b)
    if q != 1844674407370955161'u64 or r != 5'u64: symexTarget("hit")

proc dmZero(a, b: int) =
  let (q, r) = divmod(a, b)
  if b == 0 and q == 0 and r == 0: symexTarget("hit")

proc dmMinNeg(a, b: int) =
  let (q, r) = divmod(a, b)
  if a == low(int) and b == -1 and r == 0: symexTarget("hit")

suite "PRC-LIBM1: divmod is lowered by name":
  let key = cellKey(axStdlibBody, "math.divmod")
  const dom = sampled([7, -7, 3, -3, low(int), 1, 0, 5, 2, high(int), -1])
  const dom8 = sampled([-128'i8, 3'i8, 127'i8, -1'i8])
  const dom32 = sampled([low(int32), 7'i32, 0'i32])
  const domu8 = sampled([200'u8, 7'u8, 255'u8])
  const domu64 = sampled([high(uint64), 10'u64, 0'u64])
  test "a SAT witness hits natively":
    check pinExact(dmHit, key, domain = dom).status == sxSat
  test "int: the truncating pair at every sign, and at the extremes":
    check pinExact(dmTable, key, domain = dom).status == sxUnsat
  test "int8, int32":
    check pinExact(dmI8, key, domain = dom8).status == sxUnsat
    check pinExact(dmI32, key, domain = dom32).status == sxUnsat
  test "uint8, uint64":
    check pinExact(dmU8, key, domain = domu8).status == sxUnsat
    check pinExact(dmU64, key, domain = domu64).status == sxUnsat
  test "a zero divisor declines (raise or SIGFPE by the first instantiation)":
    pinDecline(dmZero, key, feCheckOption, needle = render(key))
  test "low(int) div -1 declines":
    pinDecline(dmMinNeg, key, feCheckOption, needle = render(key))
