## RFC-0016 PRC-41 part 2 (closes PRC-41; PRC-41b holds the transcendentals):
## float64 `mod` (C `fmod`) by the bit-level restoring-division model
## (`fmodBits`, both widths) and the `var` exponent overload of `frexp`.
##
## Each exact verdict is pinned natively as in `tsymex_0016_prc_libm1`:
##
##   * a SAT pin (the model says the routine's native result): the witness
##     hits natively;
##   * a mismatch detector over a table of native results (`same` compares
##     bit-for-bit: NaN is NaN, -0.0 is not 0.0): the arms are literals the
##     native build printed (C `fmod` on glibc; Python's `math.fmod` is the
##     same call), covering NaN and infinite operands, a zero divisor, signed
##     zeros, `|x| < |y|`, equal magnitudes, subnormal operands and results,
##     the largest finite value, and exponent gaps of 74 (`1e22 mod 7.0`),
##     1074 (`5.5 mod 5e-324`) and 2046 (`max mod 5e-324`); the walker must
##     say `sxUnsat`, which `pinExact` holds against every pair of the
##     domain natively;
##   * a refuting twin, the SAT shape with a wrong literal: exactly `sxUnsat`;
##   * symbolic shapes (no literal operands) through `pinFind`;
##   * what stays declined is pinned by its cell (`pinDecline`).
import std/[unittest, math, strutils]
import nelli/symex
import nelli/smt/errorkind
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

template same(r, w: untyped): bool =
  ((w != w and r != r) or (w == w and r == w and signbit(r) == signbit(w)))

suite "PRC-41: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 644

const
  fl = sampled([5.5, 2.0, -6.5, 2.5, 6.0, -2.5, -7.0, -6.0, 3.0, -0.0, 9.0,
                4.5, 1e22, 7.0, 5e-324, 1.7976931348623157e308, 1e-310,
                3e-320, 1.0, 1e-300, -1.5, Inf, -Inf, NaN, 0.0,
                2.2250738585072014e-308, 2.225073858507201e-308, 0.1, 0.03,
                1e300, -1e308, 0.7, 123456789.0, 0.001, -7.0, -1e22,
                1e308, 1e-308, -1e-310])

# ---- float64 mod (C fmod) ---------------------------------------------------
proc modHit(a, b: float) =
  if same(a, 1e22) and same(b, 7.0) and same(a mod b, 4.0): symexTarget("hit")

proc modTwin(a, b: float) =
  # the SAT shape with the wrong literal: `1e22 mod 7.0` is 4.0, not 3.0
  if same(a, 1e22) and same(b, 7.0) and same(a mod b, 3.0): symexTarget("hit")

proc modTable(a, b: float) =
  if same(a, 5.5) and same(b, 2.0):
    if not same(a mod b, 1.5): symexTarget("hit")
  elif same(a, -6.5) and same(b, 2.5):
    if not same(a mod b, -1.5): symexTarget("hit")
  elif same(a, 6.0) and same(b, -2.5):
    if not same(a mod b, 1.0): symexTarget("hit")
  elif same(a, -6.0) and same(b, -2.5):
    if not same(a mod b, -1.0): symexTarget("hit")
  elif same(a, -7.0) and same(b, 2.0):
    if not same(a mod b, -1.0): symexTarget("hit")
  elif same(a, -6.0) and same(b, 3.0):
    if not same(a mod b, -0.0): symexTarget("hit")
  elif same(a, -0.0) and same(b, 3.0):
    if not same(a mod b, -0.0): symexTarget("hit")
  elif same(a, 9.0) and same(b, 4.5):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, 1e22) and same(b, 7.0):
    if not same(a mod b, 4.0): symexTarget("hit")
  elif same(a, 5.5) and same(b, 5e-324):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, 1.7976931348623157e308) and same(b, 3.0):
    if not same(a mod b, 2.0): symexTarget("hit")
  elif same(a, 1.7976931348623157e308) and same(b, 5e-324):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, 5e-324) and same(b, 3.0):
    if not same(a mod b, 5e-324): symexTarget("hit")
  elif same(a, 1e-310) and same(b, 3e-320):
    if not same(a mod b, 4.125e-321): symexTarget("hit")
  elif same(a, 3e-320) and same(b, 1e-310):
    if not same(a mod b, 3e-320): symexTarget("hit")
  elif same(a, 1.0) and same(b, 1e-300):
    if not same(a mod b, 8.963186528039712e-301): symexTarget("hit")
  elif same(a, -1.5) and same(b, Inf):
    if not same(a mod b, -1.5): symexTarget("hit")
  elif same(a, Inf) and same(b, 2.0):
    if not same(a mod b, NaN): symexTarget("hit")
  elif same(a, -Inf) and same(b, 2.0):
    if not same(a mod b, NaN): symexTarget("hit")
  elif same(a, NaN) and same(b, 1.0):
    if not same(a mod b, NaN): symexTarget("hit")
  elif same(a, 1.0) and same(b, NaN):
    if not same(a mod b, NaN): symexTarget("hit")
  elif same(a, 0.0) and same(b, 0.0):
    if not same(a mod b, NaN): symexTarget("hit")
  elif same(a, 3.0) and same(b, 0.0):
    if not same(a mod b, NaN): symexTarget("hit")
  elif same(a, 3.0) and same(b, -0.0):
    if not same(a mod b, NaN): symexTarget("hit")
  elif same(a, 2.2250738585072014e-308) and same(b, 2.225073858507201e-308):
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
  elif same(a, 0.0) and same(b, -Inf):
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
  elif same(a, 1.7976931348623157e308) and same(b, 1.7976931348623157e308):
    if not same(a mod b, 0.0): symexTarget("hit")
  elif same(a, 6.0) and same(b, 1.7976931348623157e308):
    if not same(a mod b, 6.0): symexTarget("hit")

proc modCall(a, b: float) =
  # the routine by name, not the operator
  if same(a, -1e22) and same(b, 7.0) and not same(math.mod(a, b), -4.0):
    symexTarget("hit")

proc modBelow(a, b: float) =
  # PRC-LIBM1's declined shape, now decided
  if a > 0.0 and b > 0.0 and a mod b < b: symexTarget("hit")

proc modSign(a, b: float) =
  # a non-zero result has `a`'s sign
  let r = a mod b
  if r == r and r != 0.0 and signbit(r) != signbit(a): symexTarget("hit")

proc modSmall(a: float) =
  # `|x| < |y|` returns `x`: a symbolic `a` against a literal divisor
  if a > 0.0 and a < 7.0 and a mod 7.0 != a: symexTarget("hit")

suite "PRC-41: float64 math.mod is C fmod":
  let key = cellKey(axStdlibBody, "math.mod")
  test "a SAT witness hits natively":
    check pinExact(modHit, key, domain = fl).status == sxSat
  test "the refuting twin is unsat":
    check pinExact(modTwin, key, domain = fl).status == sxUnsat
  test "every native result of the table is the model's":
    check pinExact(modTable, key, domain = fl).status == sxUnsat
  test "the call form":
    check pinExact(modCall, key, domain = fl).status == sxUnsat

# ---- frexp(x, exponent) -----------------------------------------------------
proc frvHit(a: float) =
  var e = 0
  let f = frexp(a, e)
  if same(a, 1e22) and same(f, 0.5293955920339377) and e == 74: symexTarget("hit")

proc frvTwin(a: float) =
  var e = 0
  let f = frexp(a, e)
  if same(a, 1e22) and same(f, 0.5293955920339377) and e == 73: symexTarget("hit")

proc frvTable(a: float) =
  var e = -99
  if same(a, 0.0):
    let f = frexp(a, e)
    if not same(f, 0.0) or e != 0: symexTarget("hit")
  elif same(a, -0.0):
    let f = frexp(a, e)
    if not same(f, -0.0) or e != 0: symexTarget("hit")
  elif same(a, 1.0):
    let f = frexp(a, e)
    if not same(f, 0.5) or e != 1: symexTarget("hit")
  elif same(a, -8.0):
    let f = frexp(a, e)
    if not same(f, -0.5) or e != 4: symexTarget("hit")
  elif same(a, 0.1):
    let f = frexp(a, e)
    if not same(f, 0.8) or e != -3: symexTarget("hit")
  elif same(a, 5e-324):
    let f = frexp(a, e)
    if not same(f, 0.5) or e != -1073: symexTarget("hit")
  elif same(a, 2.225073858507201e-308):
    let f = frexp(a, e)
    if not same(f, 0.9999999999999998) or e != -1022: symexTarget("hit")
  elif same(a, 1.7976931348623157e308):
    let f = frexp(a, e)
    if not same(f, 0.9999999999999999) or e != 1024: symexTarget("hit")
  elif same(a, -3.0):
    let f = frexp(a, e)
    if not same(f, -0.75) or e != 2: symexTarget("hit")
  elif same(a, 0.75):
    let f = frexp(a, e)
    if not same(f, 0.75) or e != 0: symexTarget("hit")
  elif same(a, 1e22):
    let f = frexp(a, e)
    if not same(f, 0.5293955920339377) or e != 74: symexTarget("hit")

type Holder = object
  e: int

proc frvField(a: float) =
  # the exponent written through a field and a seq element
  var h = Holder(e: 5)
  var s = @[1, 2]
  let f = frexp(a, h.e)
  let g = frexp(a * 2.0, s[1])
  if same(a, 0.75) and (f != 0.75 or h.e != 0 or g != 0.75 or s[1] != 1 or s[0] != 1):
    symexTarget("hit")

proc frvAgree(a: float) =
  # both overloads agree, whatever `a` is (a non-finite `a` declines before
  # the compare, so the verdict is exact on the finite domain)
  var e = 0
  let f = frexp(a, e)
  let (f2, e2) = frexp(a)
  if not same(f, f2) or e != e2: symexTarget("hit")

proc frvNonFinite(a: float) =
  var e = 0
  let f = frexp(a, e)
  if e == 0 and f > 1.0: symexTarget("hit")

suite "PRC-41: frexp(x, exponent)":
  let key = cellKey(axStdlibBody, "math.frexp/exponent")
  const dom = sampled([0.0, -0.0, 1.0, -8.0, 0.1, 5e-324,
                       2.225073858507201e-308, 1.7976931348623157e308, -3.0,
                       0.75, 1e22])
  test "a SAT witness hits natively":
    check pinExact(frvHit, key, domain = dom).status == sxSat
  test "the refuting twin is unsat":
    check pinExact(frvTwin, key, domain = dom).status == sxUnsat
  test "every native result of the table is the model's":
    check pinExact(frvTable, key, domain = dom).status == sxUnsat
  test "the exponent through a field and a seq element":
    check pinExact(frvField, key, domain = dom).status == sxUnsat
  test "the two overloads agree":
    check pinExact(frvAgree, key, domain = dom).status == sxUnsat
  test "a non-finite operand declines (as the tuple form does)":
    pinDecline(frvNonFinite, cellKey(axStdlibBody, "math.frexp"),
               feUnsupportedOp, needle = "stdlib:math.frexp")

# ---- PRC-41b: the transcendentals stay declined by name -----------------------
# An exact IEEE model needs the C library's implementation, which differs by
# platform and is not correctly rounded; an uninterpreted function with the
# sound axioms (range, parity, monotonicity) answers only queries that do not
# read the value and would hand every other one a witness the native build
# does not hit. The clear-best call: declined by name, naming the cell.
proc tSin(a: float) =
  if sin(a) > 2.0: symexTarget("hit")
proc tExp(a: float) =
  if exp(a) < 0.0: symexTarget("hit")
proc tLn(a: float) =
  if a > 1.0 and ln(a) < 0.0: symexTarget("hit")
proc tPow(a, b: float) =
  if pow(a, b) == 8.0: symexTarget("hit")
proc tHypot(a, b: float) =
  if hypot(a, b) < 0.0: symexTarget("hit")
proc tLog(a: float) =
  if log(a, 2.0) == 3.0: symexTarget("hit")

suite "PRC-41b: the transcendentals decline by name":
  template declined(fn: untyped; name: string) =
    pinDecline(fn, cellKey(axStdlibBody, "math." & name), feUnsupportedOpAborted,
               needle = "stdlib:math." & name)
  test "sin": declined(tSin, "sin")
  test "exp": declined(tExp, "exp")
  test "ln": declined(tLn, "ln")
  test "pow": declined(tPow, "pow")
  test "hypot": declined(tHypot, "hypot")
  test "log (a composition)": declined(tLog, "log")

# Not pinned: a free operand on the loop path (`a > 1e20 and a mod 7.0 == 1.0`
# as a SAT search; `a > 0 and b > 0 and a mod b >= b` as an unsat proof) makes
# every one of the 2047 steps live, and the solver did not decide either in
# 300 s (probed, Z3 5.1); the walker would answer `sxUnknown` at its query
# clock (20 minutes a query). Recorded on PRC-41b.

# ---- symbolic shapes, last: the first c run was killed at 900 s after "the
# call form" passed, so one of these (most likely `modBelow`, a SAT search over
# the circuit) runs to the query clock. Unverified; see the PRC-41 part 2
# handoff entry's remaining steps.
suite "PRC-41: symbolic fmod shapes (unverified)":
  test "symbolic: a remainder below the divisor exists (PRC-LIBM1's declined shape)":
    let r = pinFind(modBelow, tLabel("hit"))
    check r.status == sxSat
    check r.trusted
  test "symbolic: a non-zero remainder carries the dividend's sign":
    check pinFind(modSign, tLabel("hit")).status == sxUnsat
  test "symbolic: a dividend below the divisor is returned unchanged":
    check pinFind(modSmall, tLabel("hit")).status == sxUnsat
