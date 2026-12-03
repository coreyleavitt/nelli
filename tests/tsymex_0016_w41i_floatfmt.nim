## RFC-0016 W-41i: `fmt` of a float with the `e` / `E` and `g` / `G` types, a bare width, and the
## magnitude bound of `f`.
## `formatFloat` with `e` is `formatBiggestFloat(x, ffScientific, p)`, C's
## `snprintf("%#.<p>e")` (`%e`, six places, with no precision): one digit,
## the point, `p` digits, `e`, the exponent's sign and at least two exponent
## digits; the digits are the exact binary value rounded to `p + 1`
## significant digits, ties to even, a carry moving the exponent
## (`999999.5` at `.2e` is `1.00e+06`). The walker computes `E = floor(log10
## |x|)` from the binade and `N = round_half_even(|x| * 10^(p - E))` in
## bit-vector arithmetic (`fmtSciRound`), exact for `x == 0` and `2^-100 <=
## |x| < 2^63`; outside that a nonzero value declines by name. Every value in
## the comments is probed natively on c and cpp. Each verdict is pinned
## natively (`pinFind`) with a refuting twin.
import std/[unittest, strutils, strformat, math]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41i float fmt: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 656

let specCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")

# ---- `f` next to its magnitude bound: |x| < 2^55 at `.2f` ----------------------
# 2^55 - 4 is the largest double below 2^55; natively `36028797018963964.00`.
# The literal 36028797018963966.0 is 2^55 itself (a tie, to even): `...968.00`.
proc nlBelow(x: float) =
  if x == 36028797018963964.0 and fmt"{x:.2f}" == "36028797018963964.00":
    symexTarget("hit")
proc nlBelowDead(x: float) =
  if x == 36028797018963964.0 and fmt"{x:.2f}" == "36028797018963968.00":
    symexTarget("hit")
# 2^62 is past the 64-bit `N` bound: natively `4611686018427387904.00`. Its `N = 2^62 *
# 100` is `25 * 2^64`, so a bound widened past the 64-bit `N` without a wider value
# would print `0.00`. RFC-0016 W-41j: exact (the integer text), `0.00` refuted.
proc nlAbove(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.2f}" == "4611686018427387904.00":
    symexTarget("hit")
proc nlAboveWrapped(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.2f}" == "0.00":
    symexTarget("hit")

suite "W-41i float fmt: the f magnitude bound":
  test "just below 2^k is exact":
    check pinFind(nlBelow, tLabel("hit")).status == sxSat
    check pinFind(nlBelowDead, tLabel("hit")).status == sxUnsat
  test "above 2^k is exact too (W-41j: was a decline)":
    check pinFind(nlAbove, tLabel("hit")).status == sxSat
    check pinFind(nlAboveWrapped, tLabel("hit")).status == sxUnsat

# ---- `e`: the digits and the exponent -----------------------------------------
proc eSix(x: float) =
  if x == 1.5 and fmt"{x:e}" == "1.500000e+00": symexTarget("hit")
proc eSixDead(x: float) =
  if x == 1.5 and fmt"{x:e}" == "1.5e+00": symexTarget("hit")
proc eBig(x: float) =
  if x == 123456789.0 and fmt"{x:e}" == "1.234568e+08": symexTarget("hit")
proc eBigDead(x: float) =
  if x == 123456789.0 and fmt"{x:e}" == "1.234567e+08": symexTarget("hit")
proc eSmall(x: float) =
  if x == 0.000123 and fmt"{x:e}" == "1.230000e-04": symexTarget("hit")
proc eSmallDead(x: float) =
  if x == 0.000123 and fmt"{x:e}" == "1.230000e-4": symexTarget("hit")
# 1e10 is above 10^(p+1): the integer part divided down
proc eTen(x: float) =
  if x == 1e10 and fmt"{x:.2e}" == "1.00e+10": symexTarget("hit")
proc eTenDead(x: float) =
  if x == 1e10 and fmt"{x:.2e}" == "10.0e+09": symexTarget("hit")
# 9.2e18, near 2^63
proc eTop(x: float) =
  if x == 9.2e18 and fmt"{x:.3e}" == "9.200e+18": symexTarget("hit")
proc eTopDead(x: float) =
  if x == 9.2e18 and fmt"{x:.3e}" == "9.199e+18": symexTarget("hit")
# 7.9e-31, just above 2^-100 (7.88e-31)
proc eLow(x: float) =
  if x == 7.9e-31 and fmt"{x:e}" == "7.900000e-31": symexTarget("hit")
proc eLowDead(x: float) =
  if x == 7.9e-31 and fmt"{x:e}" == "7.900000e-30": symexTarget("hit")

suite "W-41i float fmt: e":
  test "six places, an exponent of at least two digits":
    check pinFind(eSix, tLabel("hit")).status == sxSat
    check pinFind(eSixDead, tLabel("hit")).status == sxUnsat
    check pinFind(eBig, tLabel("hit")).status == sxSat
    check pinFind(eBigDead, tLabel("hit")).status == sxUnsat
    check pinFind(eSmall, tLabel("hit")).status == sxSat
    check pinFind(eSmallDead, tLabel("hit")).status == sxUnsat
  test "the ends of the window":
    check pinFind(eTen, tLabel("hit")).status == sxSat
    check pinFind(eTenDead, tLabel("hit")).status == sxUnsat
    check pinFind(eTop, tLabel("hit")).status == sxSat
    check pinFind(eTopDead, tLabel("hit")).status == sxUnsat
    check pinFind(eLow, tLabel("hit")).status == sxSat
    check pinFind(eLowDead, tLabel("hit")).status == sxUnsat

# ---- `e`: ties and the carry --------------------------------------------------
# 125 at `.1e` is a tie: `1.2e+02` (even); 135 is `1.4e+02`
proc eTie(x: float) =
  if x == 125.0 and fmt"{x:.1e}" == "1.2e+02": symexTarget("hit")
proc eTieDead(x: float) =
  if x == 125.0 and fmt"{x:.1e}" == "1.3e+02": symexTarget("hit")
proc eTieUp(x: float) =
  if x == 135.0 and fmt"{x:.1e}" == "1.4e+02": symexTarget("hit")
proc eTieUpDead(x: float) =
  if x == 135.0 and fmt"{x:.1e}" == "1.3e+02": symexTarget("hit")
# 9.995 is below its decimal tie in binary: `9.99e+00`
proc eBelowTie(x: float) =
  if x == 9.995 and fmt"{x:.2e}" == "9.99e+00": symexTarget("hit")
proc eBelowTieDead(x: float) =
  if x == 9.995 and fmt"{x:.2e}" == "1.00e+01": symexTarget("hit")
# the rounding carries into the exponent: 999999.5 at `.2e` is `1.00e+06`,
# 999.5 is `1.00e+03`, 9.5 at `.0e` is `1.e+01`
proc eCarry(x: float) =
  if x == 999999.5 and fmt"{x:.2e}" == "1.00e+06": symexTarget("hit")
proc eCarryDead(x: float) =
  if x == 999999.5 and fmt"{x:.2e}" == "10.00e+05": symexTarget("hit")
proc eCarrySmall(x: float) =
  if x == 999.5 and fmt"{x:.2e}" == "1.00e+03": symexTarget("hit")
proc eCarryZero(x: float) =
  if x == 9.5 and fmt"{x:.0e}" == "1.e+01": symexTarget("hit")
proc eCarryZeroDead(x: float) =
  if x == 9.5 and fmt"{x:.0e}" == "9.e+00": symexTarget("hit")
# `.0e` keeps the point and a half goes to even: 2.5 is `2.e+00`
proc eP0(x: float) =
  if x == 2.5 and fmt"{x:.0e}" == "2.e+00": symexTarget("hit")
proc eP0Dead(x: float) =
  if x == 2.5 and fmt"{x:.0e}" == "3.e+00": symexTarget("hit")

suite "W-41i float fmt: e ties and carries":
  test "a tie goes to even on the exact value":
    check pinFind(eTie, tLabel("hit")).status == sxSat
    check pinFind(eTieDead, tLabel("hit")).status == sxUnsat
    check pinFind(eTieUp, tLabel("hit")).status == sxSat
    check pinFind(eTieUpDead, tLabel("hit")).status == sxUnsat
    check pinFind(eBelowTie, tLabel("hit")).status == sxSat
    check pinFind(eBelowTieDead, tLabel("hit")).status == sxUnsat
  test "a carry moves the exponent":
    check pinFind(eCarry, tLabel("hit")).status == sxSat
    check pinFind(eCarryDead, tLabel("hit")).status == sxUnsat
    check pinFind(eCarrySmall, tLabel("hit")).status == sxSat
    check pinFind(eCarryZero, tLabel("hit")).status == sxSat
    check pinFind(eCarryZeroDead, tLabel("hit")).status == sxUnsat
  test "precision 0 keeps the point":
    check pinFind(eP0, tLabel("hit")).status == sxSat
    check pinFind(eP0Dead, tLabel("hit")).status == sxUnsat

# ---- `e`: zero, sign, pad, upper case, specials, float32 ----------------------
proc eZero(x: float) =
  if x == 0.0 and not signbit(x) and fmt"{x:e}" == "0.000000e+00": symexTarget("hit")
proc eNegZero(x: float) =
  if x == 0.0 and signbit(x) and fmt"{x:.2e}" == "-0.00e+00": symexTarget("hit")
proc eZeroDead(x: float) =
  if x == 0.0 and fmt"{x:.2e}" == "0.00e-01": symexTarget("hit")
# `{x:015.2e}` of -2.5e-7 is `-0000002.50e-07`; `{x:+e}` of 1.5 `+1.500000e+00`
proc ePad(x: float) =
  if x == -2.5e-7 and fmt"{x:015.2e}" == "-0000002.50e-07": symexTarget("hit")
proc ePadDead(x: float) =
  if x == -2.5e-7 and fmt"{x:015.2e}" == "0000-2.50e-07": symexTarget("hit")
proc ePlus(x: float) =
  if x == 1.5 and fmt"{x:+e}" == "+1.500000e+00": symexTarget("hit")
proc eAlign(x: float) =
  if x == 1.5 and fmt"{x:12.1e}" == "     1.5e+00": symexTarget("hit")
proc eUpper(x: float) =
  if x == 1.5 and fmt"{x:E}" == "1.500000E+00": symexTarget("hit")
proc eUpperDead(x: float) =
  if x == 1.5 and fmt"{x:E}" == "1.500000e+00": symexTarget("hit")
proc eNan(x: float) =
  if x != x and fmt"{x:E}" == "NAN": symexTarget("hit")
proc eInf(x: float) =
  if x > 1.7976931348623157e308 and fmt"{x:e}" == "inf": symexTarget("hit")
proc eInfDead(x: float) =
  if x > 1.7976931348623157e308 and fmt"{x:e}" == "1.000000e+309": symexTarget("hit")
# 0.1'f32 widens exactly: `1.000000014901e-01` at `.12e`
proc eF32(x: float32) =
  if x == 0.1'f32 and fmt"{x:.12e}" == "1.000000014901e-01": symexTarget("hit")
proc eF32Dead(x: float32) =
  if x == 0.1'f32 and fmt"{x:.12e}" == "1.000000000000e-01": symexTarget("hit")

suite "W-41i float fmt: e layout":
  test "zero and its sign":
    check pinFind(eZero, tLabel("hit")).status == sxSat
    check pinFind(eNegZero, tLabel("hit")).status == sxSat
    check pinFind(eZeroDead, tLabel("hit")).status == sxUnsat
  test "sign, zero pad, alignment, upper case":
    check pinFind(ePad, tLabel("hit")).status == sxSat
    check pinFind(ePadDead, tLabel("hit")).status == sxUnsat
    check pinFind(ePlus, tLabel("hit")).status == sxSat
    check pinFind(eAlign, tLabel("hit")).status == sxSat
    check pinFind(eUpper, tLabel("hit")).status == sxSat
    check pinFind(eUpperDead, tLabel("hit")).status == sxUnsat
  test "specials and a float32":
    check pinFind(eNan, tLabel("hit")).status == sxSat
    check pinFind(eInf, tLabel("hit")).status == sxSat
    check pinFind(eInfDead, tLabel("hit")).status == sxUnsat
    check pinFind(eF32, tLabel("hit")).status == sxSat
    check pinFind(eF32Dead, tLabel("hit")).status == sxUnsat

# ---- `e` over a symbolic value ------------------------------------------------
proc eSym(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:.2e}" == "3.14e+02": symexTarget("hit")
# over `(-1e6, 1e6)` a nonzero value below 2^-100 is in the domain and reaches
# the decline: the refutation is not trusted (the decline is what is pinned).
# From 1.0 up the decline is unreachable and the refutation is exact.
proc eSymDead(x: float) =
  if x > -1e6 and x < 1e6 and x < 313.4 and fmt"{x:.2e}" == "3.14e+02":
    symexTarget("hit")
proc eSymShort(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:.2e}" == "3.14e+2": symexTarget("hit")
proc eSymInDead(x: float) =
  if x >= 1.0 and x < 1e6 and x < 313.4 and fmt"{x:.2e}" == "3.14e+02":
    symexTarget("hit")
proc eSymInShort(x: float) =
  if x >= 1.0 and x < 1e6 and fmt"{x:.2e}" == "3.14e+2": symexTarget("hit")
proc eSymInSat(x: float) =
  if x >= 1.0 and x < 1e6 and fmt"{x:.2e}" == "3.14e+02": symexTarget("hit")

suite "W-41i float fmt: e over a symbolic float":
  test "a witness and its refutations, inside the window":
    check pinFind(eSym, tLabel("hit")).status == sxSat
    check pinFind(eSymInSat, tLabel("hit")).status == sxSat
    check pinFind(eSymInDead, tLabel("hit")).status == sxUnsat
    check pinFind(eSymInShort, tLabel("hit")).status == sxUnsat
  test "a domain that reaches below 2^-100 (W-41k: exact, was a decline)":
    check pinFind(eSymDead, tLabel("hit")).status == sxUnsat
    check pinFind(eSymShort, tLabel("hit")).status == sxUnsat

# ---- `e` outside the window declines by name ----------------------------------
# natively 1e100 is `1.000000e+100`, 5e-324 `4.940656e-324`
proc eHuge(x: float) =
  if x == 1e100 and fmt"{x:e}" == "1.000000e+100": symexTarget("hit")
proc eTiny(x: float) =
  if x == 5e-324 and fmt"{x:e}" == "4.940656e-324": symexTarget("hit")
proc eHugeDead(x: float) =
  if x == 1e100 and fmt"{x:e}" == "1.000000e+101": symexTarget("hit")
proc eTinyDead(x: float) =
  if x == 5e-324 and fmt"{x:e}" == "4.940656e-323": symexTarget("hit")

suite "W-41i float fmt: e outside its window":
  test "exact (W-41k, was declined by name)":
    check pinFind(eHuge, tLabel("hit")).status == sxSat
    check pinFind(eHugeDead, tLabel("hit")).status == sxUnsat
    check pinFind(eTiny, tLabel("hit")).status == sxSat
    check pinFind(eTinyDead, tLabel("hit")).status == sxUnsat

# ---- `g`: C's `%g` (no precision: six digits, trailing zeros stripped) and
# `%#.<P>g` (a precision: zeros and the point kept) ------------------------------
# natively `{x:g}`: 1.5 `1.5`, 100000.0 `100000`, 1e6 `1e+06`, 0.0001
# `0.0001`, 1e-5 `1e-05`, 123456789.0 `1.23457e+08`, 0.00012345 `0.00012345`
proc gStrip(x: float) =
  if x == 1.5 and fmt"{x:g}" == "1.5": symexTarget("hit")
proc gStripDead(x: float) =
  if x == 1.5 and fmt"{x:g}" == "1.50000": symexTarget("hit")
proc gInt(x: float) =
  if x == 100000.0 and fmt"{x:g}" == "100000": symexTarget("hit")
proc gIntDead(x: float) =
  if x == 100000.0 and fmt"{x:g}" == "100000.": symexTarget("hit")
proc gExpUp(x: float) =
  if x == 1e6 and fmt"{x:g}" == "1e+06": symexTarget("hit")
proc gExpUpDead(x: float) =
  if x == 1e6 and fmt"{x:g}" == "1000000": symexTarget("hit")
proc gSmallF(x: float) =
  if x == 0.0001 and fmt"{x:g}" == "0.0001": symexTarget("hit")
proc gSmallFDead(x: float) =
  if x == 0.0001 and fmt"{x:g}" == "1e-04": symexTarget("hit")
proc gSmallE(x: float) =
  if x == 0.00001 and fmt"{x:g}" == "1e-05": symexTarget("hit")
proc gSmallEDead(x: float) =
  if x == 0.00001 and fmt"{x:g}" == "0.00001": symexTarget("hit")
proc gRound(x: float) =
  if x == 123456789.0 and fmt"{x:g}" == "1.23457e+08": symexTarget("hit")
proc gRoundDead(x: float) =
  if x == 123456789.0 and fmt"{x:g}" == "1.23456e+08": symexTarget("hit")
proc gLong(x: float) =
  if x == 0.00012345 and fmt"{x:g}" == "0.00012345": symexTarget("hit")
proc gLongDead(x: float) =
  if x == 0.00012345 and fmt"{x:g}" == "0.000123450": symexTarget("hit")

suite "W-41i float fmt: g without a precision":
  test "six significant digits, zeros stripped, e below 1e-4 and from 1e6":
    check pinFind(gStrip, tLabel("hit")).status == sxSat
    check pinFind(gStripDead, tLabel("hit")).status == sxUnsat
    check pinFind(gInt, tLabel("hit")).status == sxSat
    check pinFind(gIntDead, tLabel("hit")).status == sxUnsat
    check pinFind(gExpUp, tLabel("hit")).status == sxSat
    check pinFind(gExpUpDead, tLabel("hit")).status == sxUnsat
    check pinFind(gSmallF, tLabel("hit")).status == sxSat
    check pinFind(gSmallFDead, tLabel("hit")).status == sxUnsat
    check pinFind(gSmallE, tLabel("hit")).status == sxSat
    check pinFind(gSmallEDead, tLabel("hit")).status == sxUnsat
    check pinFind(gRound, tLabel("hit")).status == sxSat
    check pinFind(gRoundDead, tLabel("hit")).status == sxUnsat
    check pinFind(gLong, tLabel("hit")).status == sxSat
    check pinFind(gLongDead, tLabel("hit")).status == sxUnsat

# natively `.3g`: 1.5 `1.50`, 125.0 `125.`, 99.95 `100.`, 999.5 `1.e+03`,
# 0.0001 `0.000100`; `.0g` is one digit: 0.5 `0.5`, 1.5 `2.`
proc gP3(x: float) =
  if x == 1.5 and fmt"{x:.3g}" == "1.50": symexTarget("hit")
proc gP3Dead(x: float) =
  if x == 1.5 and fmt"{x:.3g}" == "1.5": symexTarget("hit")
proc gP3Point(x: float) =
  if x == 125.0 and fmt"{x:.3g}" == "125.": symexTarget("hit")
proc gP3PointDead(x: float) =
  if x == 125.0 and fmt"{x:.3g}" == "125": symexTarget("hit")
proc gP3Carry(x: float) =
  if x == 99.95 and fmt"{x:.3g}" == "100.": symexTarget("hit")
proc gP3CarryE(x: float) =
  if x == 999.5 and fmt"{x:.3g}" == "1.e+03": symexTarget("hit")
proc gP3CarryEDead(x: float) =
  if x == 999.5 and fmt"{x:.3g}" == "1000.": symexTarget("hit")
proc gP3Small(x: float) =
  if x == 0.0001 and fmt"{x:.3g}" == "0.000100": symexTarget("hit")
# glibc: a value with `P` integer digits whose rounding carries to `10^P`
# turns to `e` style with no fraction digit (`1.e+03`, where C's text is
# `1.00e+03`); a carry from any other exponent follows C: `.6g` of 999999.5
# `1.e+06`, `.2g` of 99.95 `1.e+02`; `.3g` of 9.996 `10.0`, of 99999.95
# `1.00e+05`, of 9.9996e-5 `0.000100`
proc gQuirk6(x: float) =
  if x == 999999.5 and fmt"{x:.6g}" == "1.e+06": symexTarget("hit")
proc gQuirk6Dead(x: float) =
  if x == 999999.5 and fmt"{x:.6g}" == "1.00000e+06": symexTarget("hit")
proc gQuirk2(x: float) =
  if x == 99.95 and fmt"{x:.2g}" == "1.e+02": symexTarget("hit")
proc gCarryF(x: float) =
  if x == 9.996 and fmt"{x:.3g}" == "10.0": symexTarget("hit")
proc gCarryFDead(x: float) =
  if x == 9.996 and fmt"{x:.3g}" == "10.": symexTarget("hit")
proc gCarryE(x: float) =
  if x == 99999.95 and fmt"{x:.3g}" == "1.00e+05": symexTarget("hit")
proc gCarryEDead(x: float) =
  if x == 99999.95 and fmt"{x:.3g}" == "1.e+05": symexTarget("hit")
proc gCarryEF(x: float) =
  if x == 9.9996e-5 and fmt"{x:.3g}" == "0.000100": symexTarget("hit")
proc gCarryEFDead(x: float) =
  if x == 9.9996e-5 and fmt"{x:.3g}" == "1.00e-04": symexTarget("hit")
proc gP0(x: float) =
  if x == 0.5 and fmt"{x:.0g}" == "0.5": symexTarget("hit")
proc gP0Up(x: float) =
  if x == 1.5 and fmt"{x:.0g}" == "2.": symexTarget("hit")
proc gP0UpDead(x: float) =
  if x == 1.5 and fmt"{x:.0g}" == "2": symexTarget("hit")
# `.12g` of 1e10 is `10000000000.0`
proc gP12(x: float) =
  if x == 1e10 and fmt"{x:.12g}" == "10000000000.0": symexTarget("hit")
proc gP12Dead(x: float) =
  if x == 1e10 and fmt"{x:.12g}" == "1.00000000000e+10": symexTarget("hit")

suite "W-41i float fmt: g with a precision":
  test "the zeros and the point are kept":
    check pinFind(gP3, tLabel("hit")).status == sxSat
    check pinFind(gP3Dead, tLabel("hit")).status == sxUnsat
    check pinFind(gP3Point, tLabel("hit")).status == sxSat
    check pinFind(gP3PointDead, tLabel("hit")).status == sxUnsat
    check pinFind(gP3Small, tLabel("hit")).status == sxSat
    check pinFind(gP12, tLabel("hit")).status == sxSat
    check pinFind(gP12Dead, tLabel("hit")).status == sxUnsat
  test "the style is chosen after the rounding":
    check pinFind(gP3Carry, tLabel("hit")).status == sxSat
    check pinFind(gP3CarryE, tLabel("hit")).status == sxSat
    check pinFind(gP3CarryEDead, tLabel("hit")).status == sxUnsat
    check pinFind(gQuirk6, tLabel("hit")).status == sxSat
    check pinFind(gQuirk6Dead, tLabel("hit")).status == sxUnsat
    check pinFind(gQuirk2, tLabel("hit")).status == sxSat
    check pinFind(gCarryF, tLabel("hit")).status == sxSat
    check pinFind(gCarryFDead, tLabel("hit")).status == sxUnsat
    check pinFind(gCarryE, tLabel("hit")).status == sxSat
    check pinFind(gCarryEDead, tLabel("hit")).status == sxUnsat
    check pinFind(gCarryEF, tLabel("hit")).status == sxSat
    check pinFind(gCarryEFDead, tLabel("hit")).status == sxUnsat
  test "precision 0 is one digit":
    check pinFind(gP0, tLabel("hit")).status == sxSat
    check pinFind(gP0Up, tLabel("hit")).status == sxSat
    check pinFind(gP0UpDead, tLabel("hit")).status == sxUnsat

# zero: `{x:g}` `0`, -0.0 `-0`, `.3g` `0.00`; `G` upper-cases (1e10 `1E+10`);
# a bare width is `%g`: `{x:8}` of 1.5 `     1.5`, `{x:12}` of 1234567.0
# ` 1.23457e+06`; `{x:010g}` of -0.0 `00000000-0`
proc gZero(x: float) =
  if x == 0.0 and not signbit(x) and fmt"{x:g}" == "0": symexTarget("hit")
proc gNegZero(x: float) =
  if x == 0.0 and signbit(x) and fmt"{x:g}" == "-0": symexTarget("hit")
proc gZeroP3(x: float) =
  if x == 0.0 and not signbit(x) and fmt"{x:.3g}" == "0.00": symexTarget("hit")
proc gZeroDead(x: float) =
  if x == 0.0 and fmt"{x:g}" == "0.0": symexTarget("hit")
proc gUpper(x: float) =
  if x == 1e10 and fmt"{x:G}" == "1E+10": symexTarget("hit")
proc gUpperDead(x: float) =
  if x == 1e10 and fmt"{x:G}" == "1e+10": symexTarget("hit")
proc gBare(x: float) =
  if x == 1.5 and fmt"{x:8}" == "     1.5": symexTarget("hit")
proc gBareE(x: float) =
  if x == 1234567.0 and fmt"{x:12}" == " 1.23457e+06": symexTarget("hit")
proc gBareDead(x: float) =
  if x == 1.5 and fmt"{x:8}" == "1.500000": symexTarget("hit")
proc gPadNegZero(x: float) =
  if x == 0.0 and signbit(x) and fmt"{x:010g}" == "00000000-0": symexTarget("hit")
proc gNan(x: float) =
  if x != x and fmt"{x:G}" == "NAN": symexTarget("hit")

suite "W-41i float fmt: g layout":
  test "zero":
    check pinFind(gZero, tLabel("hit")).status == sxSat
    check pinFind(gNegZero, tLabel("hit")).status == sxSat
    check pinFind(gZeroP3, tLabel("hit")).status == sxSat
    check pinFind(gZeroDead, tLabel("hit")).status == sxUnsat
  test "G, a bare width, the zero pad":
    check pinFind(gUpper, tLabel("hit")).status == sxSat
    check pinFind(gUpperDead, tLabel("hit")).status == sxUnsat
    check pinFind(gBare, tLabel("hit")).status == sxSat
    check pinFind(gBareE, tLabel("hit")).status == sxSat
    check pinFind(gBareDead, tLabel("hit")).status == sxUnsat
    check pinFind(gPadNegZero, tLabel("hit")).status == sxSat
    check pinFind(gNan, tLabel("hit")).status == sxSat

# the refutations keep to `[1, 1e6)`, where the decline is unreachable
proc gSym(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:g}" == "3.14": symexTarget("hit")
proc gSymDead(x: float) =
  if x >= 1.0 and x < 1e6 and x > 3.15 and fmt"{x:g}" == "3.14": symexTarget("hit")
proc gSymZeros(x: float) =
  if x >= 1.0 and x < 1e6 and fmt"{x:g}" == "3.140": symexTarget("hit")

suite "W-41i float fmt: g over a symbolic float":
  test "a witness and its refutations":
    check pinFind(gSym, tLabel("hit")).status == sxSat
    check pinFind(gSymDead, tLabel("hit")).status == sxUnsat
    check pinFind(gSymZeros, tLabel("hit")).status == sxUnsat

proc gHuge(x: float) =
  if x == 1e100 and fmt"{x:g}" == "1e+100": symexTarget("hit")
proc gHugeDead(x: float) =
  if x == 1e100 and fmt"{x:g}" == "1e+101": symexTarget("hit")

suite "W-41i float fmt: g outside its window":
  test "exact (W-41k, was declined by name)":
    check pinFind(gHuge, tLabel("hit")).status == sxSat
    check pinFind(gHugeDead, tLabel("hit")).status == sxUnsat

# ---- a precision above 32 raises, whatever the value -------------------------
# natively `{x:.33f}`, `{x:.40e}`, `{x:.33g}` raise `RangeDefect`
# (`formatBiggestFloat` takes a `range[-1..32]` precision), NaN included
proc pRaiseF(x: float) =
  if fmt"{x:.33f}".len > 0: symexTarget("hit")
proc pRaiseE(x: float) =
  if fmt"{x:.40e}".len > 0: symexTarget("hit")
proc pRaiseG(x: float) =
  if x != x and fmt"{x:.33g}".len > 0: symexTarget("hit")
# `.12g` (the cap) of 0.5 raises nothing
proc pNoRaise(x: float) =
  if x == 0.5 and fmt"{x:.12g}".len > 0: symexTarget("hit")

suite "W-41i float fmt: a precision above 32":
  test "raises RangeDefect":
    check pinFind(pRaiseF, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(pRaiseE, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(pRaiseG, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(pNoRaise, tRaisedExn("RangeDefect")).status == sxUnsat
