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
    check parseInt(symexWalkerVersion) >= 714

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
# the same refutation by a suffix of the text: sxUnknown (W-41l), never a wrong verdict
proc sym20Suffix(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.20e}".endsWith("e+01"): symexTarget("hit")

suite "W-41k float fmt: a symbolic value":
  test "a witness is found and replayed, a text no value prints is refuted":
    check pinFind(sym20, tLabel("hit")).status == sxSat
    check pinFind(sym20Dead, tLabel("hit")).status == sxUnsat
    # [1, 10) rounds to `1.000...e+01` only from 9.99...95 up, which no
    # double below 10 reaches at 21 significant digits
    check pinFind(sym20Exp, tLabel("hit")).status == sxUnsat
  test "a refutation by a suffix is never a wrong verdict":
    check pinFind(sym20Suffix, tLabel("hit")).status in {sxUnsat, sxUnknown}

# ---- e and g from 2^63 up (item 1, the upper half) ----------------------------
# `I = m << e` divided by `10^k` by restoring division over the quotient's columns
proc hE(x: float) =
  if x == 1e300 and fmt"{x:e}" == "1.000000e+300": symexTarget("hit")
proc hEDead(x: float) =
  if x == 1e300 and fmt"{x:e}" == "1.000001e+300": symexTarget("hit")
proc hE3(x: float) =
  if x == 1e20 and fmt"{x:.3e}" == "1.000e+20": symexTarget("hit")
proc hE3Dead(x: float) =
  if x == 1e20 and fmt"{x:.3e}" == "1.001e+20": symexTarget("hit")
proc hE16(x: float) =
  if x == 1e23 and fmt"{x:.16e}" == "9.9999999999999992e+22": symexTarget("hit")
proc hE16Dead(x: float) =
  if x == 1e23 and fmt"{x:.16e}" == "9.9999999999999993e+22": symexTarget("hit")
proc hEMax(x: float) =
  if x == 1.7976931348623157e308 and fmt"{x:.3e}" == "1.798e+308": symexTarget("hit")
proc hEMaxDead(x: float) =
  if x == 1.7976931348623157e308 and fmt"{x:.3e}" == "1.797e+308": symexTarget("hit")
proc hE20(x: float) =
  if x == 1e300 and fmt"{x:.20e}" == "1.00000000000000005250e+300": symexTarget("hit")
proc hE20Dead(x: float) =
  if x == 1e300 and fmt"{x:.20e}" == "1.00000000000000005251e+300": symexTarget("hit")
proc hE63(x: float) =
  if x == 9223372036854775808.0 and fmt"{x:e}" == "9.223372e+18": symexTarget("hit")
proc hE63Dead(x: float) =
  if x == 9223372036854775808.0 and fmt"{x:e}" == "9.223373e+18": symexTarget("hit")
proc hENeg(x: float) =
  if x == -1e300 and fmt"{x:.4E}" == "-1.0000E+300": symexTarget("hit")
proc hENegDead(x: float) =
  if x == -1e300 and fmt"{x:.4E}" == "-1.0000e+300": symexTarget("hit")
# `E0 = 20 <= p`: the scale `m * 5^12`, no division
proc hE32(x: float) =
  if x == 1e20 and fmt"{x:.32e}" == "1.00000000000000000000000000000000e+20": symexTarget("hit")
proc hE32Dead(x: float) =
  if x == 1e20 and fmt"{x:.32e}" == "1.00000000000000000000000000000001e+20": symexTarget("hit")
proc hG(x: float) =
  if x == 1e300 and fmt"{x:g}" == "1e+300": symexTarget("hit")
proc hGDead(x: float) =
  if x == 1e300 and fmt"{x:g}" == "1e+301": symexTarget("hit")
proc hG16(x: float) =
  if x == 1e20 and fmt"{x:.16g}" == "1.000000000000000e+20": symexTarget("hit")
proc hG16Dead(x: float) =
  if x == 1e20 and fmt"{x:.16g}" == "1.000000000000001e+20": symexTarget("hit")
# `f` style with a 20-digit `Q` (past 2^64)
proc hG20(x: float) =
  if x == 1e19 and fmt"{x:.20g}" == "10000000000000000000.": symexTarget("hit")
proc hG20Dead(x: float) =
  if x == 1e19 and fmt"{x:.20g}" == "10000000000000000001.": symexTarget("hit")
proc hBare(x: float) =
  if x == 1e300 and fmt"{x:8}" == "  1e+300": symexTarget("hit")
proc hBareDead(x: float) =
  if x == 1e300 and fmt"{x:8}" == " 1e+300": symexTarget("hit")
proc hF32(x: float32) =
  if x == 1e30'f32 and fmt"{x:.20e}" == "1.00000001504746621988e+30": symexTarget("hit")
proc hF32Dead(x: float32) =
  if x == 1e30'f32 and fmt"{x:.20e}" == "1.00000001504746621989e+30": symexTarget("hit")

suite "W-41k float fmt: e and g from 2^63 up":
  test "e":
    check pinFind(hE, tLabel("hit")).status == sxSat
    check pinFind(hEDead, tLabel("hit")).status == sxUnsat
    check pinFind(hE3, tLabel("hit")).status == sxSat
    check pinFind(hE3Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hE16, tLabel("hit")).status == sxSat
    check pinFind(hE16Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hEMax, tLabel("hit")).status == sxSat
    check pinFind(hEMaxDead, tLabel("hit")).status == sxUnsat
    check pinFind(hE20, tLabel("hit")).status == sxSat
    check pinFind(hE20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hE63, tLabel("hit")).status == sxSat
    check pinFind(hE63Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hENeg, tLabel("hit")).status == sxSat
    check pinFind(hENegDead, tLabel("hit")).status == sxUnsat
    check pinFind(hE32, tLabel("hit")).status == sxSat
    check pinFind(hE32Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hF32, tLabel("hit")).status == sxSat
    check pinFind(hF32Dead, tLabel("hit")).status == sxUnsat
  test "g and a bare width":
    check pinFind(hG, tLabel("hit")).status == sxSat
    check pinFind(hGDead, tLabel("hit")).status == sxUnsat
    check pinFind(hG16, tLabel("hit")).status == sxSat
    check pinFind(hG16Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hG20, tLabel("hit")).status == sxSat
    check pinFind(hG20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hBare, tLabel("hit")).status == sxSat
    check pinFind(hBareDead, tLabel("hit")).status == sxUnsat

# a symbolic value from 2^63 up: [1e20, 1e21) prints `e+20`, and `e+21` from
# 999999999999999868928 (the double below 1e21 rounds up at 7 digits), never `e+22`
proc hSym(x: float) =
  if x >= 1e20 and x < 1e21 and fmt"{x:e}" == "5.000000e+20": symexTarget("hit")
proc hSymDead(x: float) =
  if x >= 1e20 and x < 1e21 and fmt"{x:e}" == "1.000000e+22": symexTarget("hit")

suite "W-41k float fmt: a symbolic value from 2^63 up":
  test "a witness is replayed and a text no value prints is refuted":
    check pinFind(hSym, tLabel("hit")).status == sxSat
    check pinFind(hSymDead, tLabel("hit")).status == sxUnsat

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

proc tSym(x: float) =
  if x > 0.0 and x < 1e-300 and fmt"{x:e}" == "5.000000e-310": symexTarget("hit")
proc tSymDead(x: float) =
  if x > 0.0 and x < 1e-300 and fmt"{x:e}" == "1.000000e-200": symexTarget("hit")
# over an unconstrained float no finite value declines any more
proc uSymDead(x: float) =
  if fmt"{x:e}" == "1.5e+00": symexTarget("hit")
proc uGSymDead(x: float) =
  if fmt"{x:g}" == "1.50": symexTarget("hit")

suite "W-41k float fmt: a symbolic value below 2^-100 and an unconstrained one":
  test "a witness is replayed and a text no value prints is refuted":
    check pinFind(tSym, tLabel("hit")).status == sxSat
    check pinFind(tSymDead, tLabel("hit")).status == sxUnsat
  test "an unconstrained refutation is no longer withheld":
    check pinFind(uSymDead, tLabel("hit")).status == sxUnsat
    check pinFind(uGSymDead, tLabel("hit")).status == sxUnsat
