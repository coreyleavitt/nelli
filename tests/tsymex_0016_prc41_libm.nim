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
    check parseInt(symexWalkerVersion) >= 627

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

proc modTable0(a, b: float) =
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

proc modTable1(a, b: float) =
  if same(a, 1e22) and same(b, 7.0):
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

proc modTable2(a, b: float) =
  if same(a, -1.5) and same(b, Inf):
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

proc modCall(a, b: float) =
  # the routine by name, not the operator
  if same(a, -1e22) and same(b, 7.0) and not same(math.mod(a, b), -4.0):
    symexTarget("hit")

suite "PRC-41: float64 math.mod is C fmod":
  let key = cellKey(axStdlibBody, "math.mod")
  test "a SAT witness hits natively":
    check pinExact(modHit, key, domain = fl).status == sxSat
  test "the refuting twin is unsat":
    check pinExact(modTwin, key, domain = fl).status == sxUnsat
  # split in tables of 8 arms: the walk budget is per walk, and 44 arms of
  # 2 float64 circuits each exhausted it (beSolverUndef)
  test "every native result of table 0 is the model's":
    check pinExact(modTable0, key, domain = fl).status == sxUnsat
  test "every native result of table 1 is the model's":
    check pinExact(modTable1, key, domain = fl).status == sxUnsat
  test "every native result of table 2 is the model's":
    check pinExact(modTable2, key, domain = fl).status == sxUnsat
  test "the call form":
    check pinExact(modCall, key, domain = fl).status == sxUnsat

# ---- frexp(x, exponent) -----------------------------------------------------
proc frvHit(a: float) =
  var e = 0
  let f = frexp(a, e)
  if same(a, 1e22) and same(f, 0.5293955920339377) and e == 74: symexTarget("hit")

proc frvTwin(a: float) =
  # a literal guard first: a free `a` reaches `frexp` on its non-finite
  # paths, which decline by name (the exponent there is unspecified by C)
  if same(a, 1e22):
    var e = 0
    let f = frexp(a, e)
    if same(f, 0.5293955920339377) and e == 73: symexTarget("hit")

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
  if same(a, 0.75):
    var h = Holder(e: 5)
    var s = @[1, 2]
    let f = frexp(a, h.e)
    let g = frexp(a * 2.0, s[1])
    if f != 0.75 or h.e != 0 or g != 0.75 or s[1] != 1 or s[0] != 1:
      symexTarget("hit")

proc frvAgree(a: float) =
  # both overloads agree on every finite `a` (a non-finite `a` declines by
  # name, so the finite test guards the call)
  if a - a == 0.0:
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

# ---- PRC-41b: the transcendentals --------------------------------------------
# An exact IEEE model needs the C library's implementation, which differs by
# platform and is not correctly rounded; an uninterpreted function with the
# sound axioms (range, parity, monotonicity) answers only queries that do not
# read the value and would hand every other one a witness the native build
# does not hit. They were declined by name; since PRC-41b part 2 each is exact
# at its C Annex F points and a free value elsewhere, confirmed natively, so a
# shape only a range, sign or monotonicity would refute is `sxUnknown`.
proc tSin(a: float) =
  if sin(a) > 2.0: symexTarget("hit")
proc tExp(a: float) =
  if exp(a) < 0.0: symexTarget("hit")
proc tLn(a: float) =
  if a > 1.0 and ln(a) < 0.0: symexTarget("hit")
proc tPow(a, b: float) =
  if a > 1.0 and b > 1.0 and pow(a, b) < 1.0: symexTarget("hit")
proc tHypot(a, b: float) =
  if hypot(a, b) < 0.0: symexTarget("hit")
proc tLog(a: float) =
  if a > 1.0 and log(a, 2.0) < 0.0: symexTarget("hit")

suite "PRC-41b: the transcendentals, unconfirmed shapes":
  # PRC-41b part 2: `exp` and `ln` are modelled (`libmCall`). These two shapes
  # are unsat natively, but only monotonicity or a sign would refute them, and
  # no lemma states either (no libm promises them), so they are `sxUnknown` by
  # the reason `libmUnconfirmed`.
  template unconfirmed(fn: untyped) =
    let r = symexFind(fn, tLabel("hit"), pinSettingsConst)
    check r.status == sxUnknown
    check not r.trusted
    var named = false
    for e in r.errors:
      if "libmUnconfirmed" in e.msg: named = true
    check named
    # the unconfirmed SAT is a solver `zsUnknown`: `beSolverUndef` (K9c)
    check r.errors.named(beSolverUndef)
  test "exp (a sign shape: unconfirmed)": unconfirmed(tExp)
  test "ln (a monotone shape: unconfirmed)": unconfirmed(tLn)
  # `sin` likewise since the one-operand slice: only a range lemma, which
  # no libm promises, would refute `sin(a) > 2`.
  test "sin (a range shape: unconfirmed)": unconfirmed(tSin)
  # The two-operand slice: `pow`, `hypot` and the composition `log`.
  test "pow (a monotone shape: unconfirmed)": unconfirmed(tPow)
  test "hypot (a sign shape: unconfirmed)": unconfirmed(tHypot)
  test "log, a composition (a sign shape: unconfirmed)": unconfirmed(tLog)

# Not pinned: a free operand on the loop path (`a > 1e20 and a mod 7.0 == 1.0`
# as a SAT search; `a > 0 and b > 0 and a mod b >= b` as an unsat proof) makes
# every one of the 2047 steps live, and the solver did not decide either in
# 300 s (probed, Z3 5.1); the walker would answer `sxUnknown` at its query
# clock (20 minutes a query). Recorded on PRC-41b.
