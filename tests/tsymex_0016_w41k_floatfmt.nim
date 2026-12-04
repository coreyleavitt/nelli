## RFC-0016 W-41k: `fmt` of a float with type `e` / `g` at every finite magnitude and a
## precision 0 to 32. `{x:.<p>e}` is C's `snprintf("%#.<p>e")` and `{x:.<P>g}` its
## `%#.<P>g`: the exact binary value correctly rounded to `p + 1` (`P`) significant
## digits, ties to even. W-41i computed `N = round_half_even(|x| * 10^(p - E))` as one
## unsigned 64-bit value inside `[2^-100, 2^63)` and declined by name outside it and
## above precision 16. W-41k: above precision 16 `N` is 128 bits (`fmtSciRoundWide`,
## the scale `m * 5^j` at 224) and the rest of the digits two registered 16-digit
## halves, as W-41j did for `f`; from 2^63 the integer `m << e` is divided by `10^k`
## by restoring division over the quotient's columns (`fmtSciRoundHuge`); below
## 2^-100 the normalised significand is scaled by `5^j` at 896 bits by shift-and-add
## (`fmtSciRoundTiny`). Every literal text below is probed against the compiled run on
## c and cpp (exact digits), each pin natively (`pinFind`, an `sxSat` is replayed on the
## compiled run) with a refuting twin that differs in a digit.
import std/[unittest, strutils, strformat, math]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41k float fmt: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 693

let specCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")

# ---- e at a precision 17 to 32 ------------------------------------------------
proc e17(x: float) =
  if x == 0.5 and fmt"{x:.17e}" == "5.00000000000000000e-01": symexTarget("hit")
proc e17Dead(x: float) =
  if x == 0.5 and fmt"{x:.17e}" == "5.00000000000000001e-01": symexTarget("hit")
proc e20(x: float) =
  if x == 0.1 and fmt"{x:.20e}" == "1.00000000000000005551e-01": symexTarget("hit")
proc e20Dead(x: float) =
  if x == 0.1 and fmt"{x:.20e}" == "1.00000000000000005552e-01": symexTarget("hit")
proc e32(x: float) =
  if x == 0.1 and fmt"{x:.32e}" == "1.00000000000000005551115123125783e-01": symexTarget("hit")
proc e32Dead(x: float) =
  if x == 0.1 and fmt"{x:.32e}" == "1.00000000000000005551115123125784e-01": symexTarget("hit")
proc e32Mid(x: float) =
  if x == 123456.789 and fmt"{x:.32e}" == "1.23456789000000004307366907596588e+05": symexTarget("hit")
proc e32MidDead(x: float) =
  if x == 123456.789 and fmt"{x:.32e}" == "1.23456789000000004307366907596589e+05": symexTarget("hit")
# 2^62 at `.17e`: `E0 = 18 > p`, the integer part divided by 10 (the `j < 0` arm)
proc e17Big(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.17e}" == "4.61168601842738790e+18": symexTarget("hit")
proc e17BigDead(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.17e}" == "4.61168601842738791e+18": symexTarget("hit")
proc e20Small(x: float) =
  if x == 2.5e-30 and fmt"{x:.20e}" == "2.49999999999999985802e-30": symexTarget("hit")
proc e20SmallDead(x: float) =
  if x == 2.5e-30 and fmt"{x:.20e}" == "2.49999999999999985803e-30": symexTarget("hit")
proc e20Upper(x: float) =
  if x == -0.1 and fmt"{x:.20E}" == "-1.00000000000000005551E-01": symexTarget("hit")
proc e20UpperDead(x: float) =
  if x == -0.1 and fmt"{x:.20E}" == "-1.00000000000000005551e-01": symexTarget("hit")

suite "W-41k float fmt: e at a precision 17 to 32":
  test "the digits of a 128-bit N":
    check pinFind(e17, tLabel("hit")).status == sxSat
    check pinFind(e17Dead, tLabel("hit")).status == sxUnsat
    check pinFind(e20, tLabel("hit")).status == sxSat
    check pinFind(e20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(e32, tLabel("hit")).status == sxSat
    check pinFind(e32Dead, tLabel("hit")).status == sxUnsat
    check pinFind(e32Mid, tLabel("hit")).status == sxSat
    check pinFind(e32MidDead, tLabel("hit")).status == sxUnsat
  test "both scale arms, the sign and the letter":
    check pinFind(e17Big, tLabel("hit")).status == sxSat
    check pinFind(e17BigDead, tLabel("hit")).status == sxUnsat
    check pinFind(e20Small, tLabel("hit")).status == sxSat
    check pinFind(e20SmallDead, tLabel("hit")).status == sxUnsat
    check pinFind(e20Upper, tLabel("hit")).status == sxSat
    check pinFind(e20UpperDead, tLabel("hit")).status == sxUnsat

# ---- g at a precision 17 to 32 ------------------------------------------------
proc g20(x: float) =
  if x == 0.5 and fmt"{x:.20g}" == "0.50000000000000000000": symexTarget("hit")
proc g20Dead(x: float) =
  if x == 0.5 and fmt"{x:.20g}" == "0.50000000000000000001": symexTarget("hit")
proc g32(x: float) =
  if x == 0.1 and fmt"{x:.32g}" == "0.10000000000000000555111512312578": symexTarget("hit")
proc g32Dead(x: float) =
  if x == 0.1 and fmt"{x:.32g}" == "0.10000000000000000555111512312579": symexTarget("hit")
proc g17(x: float) =
  if x == 123456789.123 and fmt"{x:.17g}" == "123456789.12300000": symexTarget("hit")
proc g17Dead(x: float) =
  if x == 123456789.123 and fmt"{x:.17g}" == "123456789.12300001": symexTarget("hit")
# `Q` of 19 digits (above 10^16, two halves) and one fraction digit
proc g20Big(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.20g}" == "4611686018427387904.0": symexTarget("hit")
proc g20BigDead(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.20g}" == "4611686018427387905.0": symexTarget("hit")
# `e` style
proc g20Sci(x: float) =
  if x == 1e-5 and fmt"{x:.20g}" == "1.0000000000000000818e-05": symexTarget("hit")
proc g20SciDead(x: float) =
  if x == 1e-5 and fmt"{x:.20g}" == "1.0000000000000000819e-05": symexTarget("hit")
proc g32Sci(x: float) =
  if x == 2.5e-30 and fmt"{x:.32G}" == "2.4999999999999998580164354377607E-30": symexTarget("hit")
proc g32SciDead(x: float) =
  if x == 2.5e-30 and fmt"{x:.32G}" == "2.4999999999999998580164354377608E-30": symexTarget("hit")
# `f` style at `X = -4`: `P + 3` fraction digits (`10^23`, past 2^64)
proc g20Lead(x: float) =
  if x == 0.0001 and fmt"{x:.20g}" == "0.00010000000000000000479": symexTarget("hit")
proc g20LeadDead(x: float) =
  if x == 0.0001 and fmt"{x:.20g}" == "0.00010000000000000000478": symexTarget("hit")

suite "W-41k float fmt: g at a precision 17 to 32":
  test "f style":
    check pinFind(g20, tLabel("hit")).status == sxSat
    check pinFind(g20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(g32, tLabel("hit")).status == sxSat
    check pinFind(g32Dead, tLabel("hit")).status == sxUnsat
    check pinFind(g17, tLabel("hit")).status == sxSat
    check pinFind(g17Dead, tLabel("hit")).status == sxUnsat
    check pinFind(g20Big, tLabel("hit")).status == sxSat
    check pinFind(g20BigDead, tLabel("hit")).status == sxUnsat
    check pinFind(g20Lead, tLabel("hit")).status == sxSat
    check pinFind(g20LeadDead, tLabel("hit")).status == sxUnsat
  test "e style":
    check pinFind(g20Sci, tLabel("hit")).status == sxSat
    check pinFind(g20SciDead, tLabel("hit")).status == sxUnsat
    check pinFind(g32Sci, tLabel("hit")).status == sxSat
    check pinFind(g32SciDead, tLabel("hit")).status == sxUnsat

# ---- formatFloat at ffScientific / ffDefault above 16 -------------------------
proc ff20(x: float) =
  if x == 0.1 and formatFloat(x, ffScientific, 20) == "1.00000000000000005551e-01":
    symexTarget("hit")
proc ff20Dead(x: float) =
  if x == 0.1 and formatFloat(x, ffScientific, 20) == "1.00000000000000005552e-01":
    symexTarget("hit")
proc ffG20(x: float) =
  if x == 0.1 and formatFloat(x, ffDefault, 20) == "0.10000000000000000555":
    symexTarget("hit")
proc ffG20Dead(x: float) =
  if x == 0.1 and formatFloat(x, ffDefault, 20) == "0.10000000000000000556":
    symexTarget("hit")

suite "W-41k formatFloat above precision 16":
  test "ffScientific and ffDefault":
    check pinFind(ff20, tLabel("hit")).status == sxSat
    check pinFind(ff20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(ffG20, tLabel("hit")).status == sxSat
    check pinFind(ffG20Dead, tLabel("hit")).status == sxUnsat

# ---- float32 widens exactly ---------------------------------------------------
proc f32e(x: float32) =
  if x == 0.1'f32 and fmt"{x:.20e}" == "1.00000001490116119385e-01": symexTarget("hit")
proc f32eDead(x: float32) =
  if x == 0.1'f32 and fmt"{x:.20e}" == "1.00000001490116119384e-01": symexTarget("hit")

suite "W-41k float fmt: float32":
  test "a float32 at .20e":
    check pinFind(f32e, tLabel("hit")).status == sxSat
    check pinFind(f32eDead, tLabel("hit")).status == sxUnsat

# ---- over a symbolic value in the window --------------------------------------
proc sym20(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.20e}" == "1.50000000000000000000e+00": symexTarget("hit")
proc sym20Dead(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.20e}" == "1.5e+00": symexTarget("hit")
proc sym20Exp(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.20e}" == "1.00000000000000000000e+01": symexTarget("hit")
# the same refutation by a suffix of the text (W-41l: `endsWith` over the
# text's parts, `catSuffixLit`), and a witness by a suffix
proc sym20Suffix(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.20e}".endsWith("e+01"): symexTarget("hit")
proc sym20SuffixHit(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.20e}".endsWith("e+00"): symexTarget("hit")

suite "W-41k float fmt: a symbolic value":
  test "a witness is found and replayed, a text no value prints is refuted":
    check pinFind(sym20, tLabel("hit")).status == sxSat
    check pinFind(sym20Dead, tLabel("hit")).status == sxUnsat
    # [1, 10) rounds to `1.000...e+01` only from 9.99...95 up, which no
    # double below 10 reaches at 21 significant digits
    check pinFind(sym20Exp, tLabel("hit")).status == sxUnsat
  test "a refutation by a suffix decides (W-41l)":
    check pinFind(sym20Suffix, tLabel("hit")).status == sxUnsat
    check pinFind(sym20SuffixHit, tLabel("hit")).status == sxSat

# ---- e and g below 2^-100 (item 1, the lower half), subnormals included -------
# `m` normalised, then `m * 5^j` at 896 bits shifted down
proc tE(x: float) =
  if x == 5e-324 and fmt"{x:e}" == "4.940656e-324": symexTarget("hit")
proc tEDead(x: float) =
  if x == 5e-324 and fmt"{x:e}" == "4.940657e-324": symexTarget("hit")
proc tE3(x: float) =
  if x == 1e-200 and fmt"{x:.3e}" == "1.000e-200": symexTarget("hit")
proc tE3Dead(x: float) =
  if x == 1e-200 and fmt"{x:.3e}" == "1.001e-200": symexTarget("hit")
proc tE16(x: float) =
  if x == 1e-200 and fmt"{x:.16e}" == "9.9999999999999998e-201": symexTarget("hit")
proc tE16Dead(x: float) =
  if x == 1e-200 and fmt"{x:.16e}" == "9.9999999999999997e-201": symexTarget("hit")
proc tE20(x: float) =
  if x == 5e-324 and fmt"{x:.20e}" == "4.94065645841246544177e-324": symexTarget("hit")
proc tE20Dead(x: float) =
  if x == 5e-324 and fmt"{x:.20e}" == "4.94065645841246544176e-324": symexTarget("hit")
proc tEMinN(x: float) =
  if x == 2.2250738585072014e-308 and fmt"{x:.17e}" == "2.22507385850720138e-308": symexTarget("hit")
proc tEMinNDead(x: float) =
  if x == 2.2250738585072014e-308 and fmt"{x:.17e}" == "2.22507385850720139e-308": symexTarget("hit")
proc tE31(x: float) =
  if x == 1e-31 and fmt"{x:e}" == "1.000000e-31": symexTarget("hit")
proc tE31Dead(x: float) =
  if x == 1e-31 and fmt"{x:e}" == "1.000000e-32": symexTarget("hit")
proc tSub(x: float) =
  if x == 1e-310 and fmt"{x:.16e}" == "9.9999999999999694e-311": symexTarget("hit")
proc tSubDead(x: float) =
  if x == 1e-310 and fmt"{x:.16e}" == "9.9999999999999695e-311": symexTarget("hit")
proc tG(x: float) =
  if x == -5e-324 and fmt"{x:g}" == "-4.94066e-324": symexTarget("hit")
proc tGDead(x: float) =
  if x == -5e-324 and fmt"{x:g}" == "-4.94065e-324": symexTarget("hit")
proc tG16(x: float) =
  if x == 1e-310 and fmt"{x:.16g}" == "9.999999999999969e-311": symexTarget("hit")
proc tG16Dead(x: float) =
  if x == 1e-310 and fmt"{x:.16g}" == "9.999999999999970e-311": symexTarget("hit")
proc tBare(x: float) =
  if x == 1e-200 and fmt"{x:8}" == "  1e-200": symexTarget("hit")
proc tBareDead(x: float) =
  if x == 1e-200 and fmt"{x:8}" == "   1e-200": symexTarget("hit")
proc tF32(x: float32) =
  if x == 1e-40'f32 and fmt"{x:e}" == "9.999946e-41": symexTarget("hit")
proc tF32Dead(x: float32) =
  if x == 1e-40'f32 and fmt"{x:e}" == "1.000000e-40": symexTarget("hit")

suite "W-41k float fmt: e and g below 2^-100":
  test "e":
    check pinFind(tE, tLabel("hit")).status == sxSat
    check pinFind(tEDead, tLabel("hit")).status == sxUnsat
    check pinFind(tE3, tLabel("hit")).status == sxSat
    check pinFind(tE3Dead, tLabel("hit")).status == sxUnsat
    check pinFind(tE16, tLabel("hit")).status == sxSat
    check pinFind(tE16Dead, tLabel("hit")).status == sxUnsat
    check pinFind(tE20, tLabel("hit")).status == sxSat
    check pinFind(tE20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(tEMinN, tLabel("hit")).status == sxSat
    check pinFind(tEMinNDead, tLabel("hit")).status == sxUnsat
    check pinFind(tE31, tLabel("hit")).status == sxSat
    check pinFind(tE31Dead, tLabel("hit")).status == sxUnsat
    check pinFind(tSub, tLabel("hit")).status == sxSat
    check pinFind(tSubDead, tLabel("hit")).status == sxUnsat
    check pinFind(tF32, tLabel("hit")).status == sxSat
    check pinFind(tF32Dead, tLabel("hit")).status == sxUnsat
  test "g and a bare width":
    check pinFind(tG, tLabel("hit")).status == sxSat
    check pinFind(tGDead, tLabel("hit")).status == sxUnsat
    check pinFind(tG16, tLabel("hit")).status == sxSat
    check pinFind(tG16Dead, tLabel("hit")).status == sxUnsat
    check pinFind(tBare, tLabel("hit")).status == sxSat
    check pinFind(tBareDead, tLabel("hit")).status == sxUnsat

# a normal value in a window of a few binades: the path confines the exponent
# field (`provenFloatTextFacts`: fields 292 to 295, one or two `5^j`, `lz` 0,
# 640 bits), yet a witness and a refutation both still invert the symbolic
# shift-and-add of `m` by `5^j` and end on the query cap (sxUnknown at the
# default budget, 157 s and 176 s local c): declined by name, W-41l item 3
proc tSym(x: float) =
  if x >= 1e-220 and x < 1e-219 and fmt"{x:e}" == "5.000000e-220": symexTarget("hit")
proc tSymDead(x: float) =
  if x >= 1e-220 and x < 1e-219 and fmt"{x:e}" == "1.000000e-221": symexTarget("hit")
proc tSubSymDead(x: float) =
  if x > 0.0 and x < 1e-300 and fmt"{x:e}" == "1.000000e-200": symexTarget("hit")
# a witness among the subnormals: the path allows every one of them, so the
# search inverts the normalisation (53 cases of `lz`, each its own `5^j` and
# shift) and runs out of its budget (sxUnknown at the default budget too, 160 s
# local c; bands of binades as `if` arms did not decide it either): declined by
# name, W-41l item 3, never a wrong verdict
proc mkTenthBudget(): SymexSettings =
  result = pinSettingsConst
  result.budget.walkRLimit = 100_000_000'u
const tenthBudget = mkTenthBudget()
proc tSubSym(x: float) =
  if x > 0.0 and x < 1e-300 and fmt"{x:e}" == "5.000000e-310": symexTarget("hit")
# over an unconstrained float no finite value declines any more
proc uSymDead(x: float) =
  if fmt"{x:e}" == "1.5e+00": symexTarget("hit")
proc uGSymDead(x: float) =
  if fmt"{x:g}" == "1.50": symexTarget("hit")

suite "W-41k float fmt: a symbolic value below 2^-100 and an unconstrained one":
  test "a text no subnormal prints is refuted":
    check pinFind(tSubSymDead, tLabel("hit")).status == sxUnsat
  test "a symbolic witness or refutation below 2^-100 is withheld, never wrong (W-41l)":
    # Each query over the text circuit comes back unknown from the solver
    # within the tenth budget (`beSolverUndef`).
    let rs = [pinFind(tSym, tLabel("hit"), tenthBudget),
              pinFind(tSymDead, tLabel("hit"), tenthBudget),
              pinFind(tSubSym, tLabel("hit"), tenthBudget)]
    for r in rs:
      check r.status == sxUnknown
      check r.errors.named(beSolverUndef)
  test "an unconstrained refutation is no longer withheld":
    check pinFind(uSymDead, tLabel("hit")).status == sxUnsat
    check pinFind(uGSymDead, tLabel("hit")).status == sxUnsat
