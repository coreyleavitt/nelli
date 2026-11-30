## RFC-0016 PRC-41 part 2, the second half of the float64 `mod` tables (the
## first is `tsymex_0016_prc41_libm`; split so each file stays well inside the
## 900 s bound on a loaded host: every arm builds two 2047-step circuits).
## Arms are literals the native build printed (C `fmod`); `pinExact` holds the
## `sxUnsat` verdict against every pair of the domain natively.
import std/[unittest, math]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

template same(r, w: untyped): bool =
  ((w != w and r != r) or (w == w and r == w and signbit(r) == signbit(w)))

const
  fl = sampled([5.5, 2.0, -6.5, 2.5, 6.0, -2.5, -7.0, -6.0, 3.0, -0.0, 9.0,
                4.5, 1e22, 7.0, 5e-324, 1.7976931348623157e308, 1e-310,
                3e-320, 1.0, 1e-300, -1.5, Inf, -Inf, NaN, 0.0,
                2.2250738585072014e-308, 2.225073858507201e-308, 0.1, 0.03,
                1e300, -1e308, 0.7, 123456789.0, 0.001, -7.0, -1e22,
                1e308, 1e-308, -1e-310])

proc modTable3(a, b: float) =
  if same(a, 2.2250738585072014e-308) and same(b, 2.225073858507201e-308):
    if not same(a mod b, 5e-324): symexTarget("hit")
  elif same(a, 0.1) and same(b, 0.03):
    if not same(a mod b, 0.010000000000000009): symexTarget("hit")
  elif same(a, 1e300) and same(b, 1e-300):
    if not same(a mod b, 4.891554850853602e-301): symexTarget("hit")
  elif same(a, -1e308) and same(b, 0.7):
    if not same(a mod b, -0.049661879885306126): symexTarget("hit")
  elif same(a, 123456789.0) and same(b, 0.001):
    if not same(a mod b, 0.0009999974300393183): symexTarget("hit")
  elif same(a, 7.0) and same(b, 7.0):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, 1.0) and same(b, 3.0):
    if not same(a mod b, 1.0): symexTarget("hit")
  elif same(a, -1.0) and same(b, -Inf):
    if not same(a mod b, -1.0): symexTarget("hit")

proc modTable4(a, b: float) =
  if same(a, 0.0) and same(b, -Inf):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, -0.0) and same(b, 5e-324):
    if not same(a mod b, -0.0): symexTarget("hit")
  elif same(a, 1e22) and same(b, -7.0):
    if not same(a mod b, 4.0): symexTarget("hit")
  elif same(a, -1e22) and same(b, 7.0):
    if not same(a mod b, -4.0): symexTarget("hit")
  elif same(a, 2.5) and same(b, 2.2250738585072014e-308):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, 1e308) and same(b, 1e-308):
    if not same(a mod b, 3.498445546245627e-309): symexTarget("hit")
  elif same(a, 5e-324) and same(b, 5e-324):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, -1e-310) and same(b, 3e-320):
    if not same(a mod b, -4.125e-321): symexTarget("hit")

proc modTable5(a, b: float) =
  if same(a, 1.7976931348623157e308) and same(b, 1.7976931348623157e308):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, 6.0) and same(b, 1.7976931348623157e308):
    if not same(a mod b, 6.0): symexTarget("hit")

suite "PRC-41: float64 math.mod is C fmod (tables 3 to 5)":
  let key = cellKey(axStdlibBody, "math.mod")
  test "every native result of table 3 is the model's":
    check pinExact(modTable3, key, domain = fl).status == sxUnsat
  test "every native result of table 4 is the model's":
    check pinExact(modTable4, key, domain = fl).status == sxUnsat
  test "every native result of table 5 is the model's":
    check pinExact(modTable5, key, domain = fl).status == sxUnsat
