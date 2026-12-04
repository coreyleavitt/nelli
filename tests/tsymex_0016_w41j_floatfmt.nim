## RFC-0016 W-41j: `fmt` of a float with type `f` at every magnitude and at a precision up to 32.
## `{x:.<p>f}` is C's `snprintf("%#.<p>f")`: the exact binary value correctly rounded to `p`
## places, ties to even. W-41h computed `N = round_half_even(|x| * 10^p)` as one unsigned 64-bit
## value, exact below `2^k` (`k = 62 - bits(10^p)`: 2^55 at `.2f`, 2^42 at `.6f`) and a decline
## above, so a refutation over an unconstrained float was withheld. W-41j renders the whole
## range exactly: a value below 2^53 by a wide `N` (192 bits up to precision 32; `Q = N div
## 10^p` and `R = N mod 10^p` rendered from their bit-vector value, any width), and a value of
## 2^53 and above, an integer `m << e` with no fraction, as the decimal of that 1024-bit
## integer, then the point and `p` zeros. Every literal text below is probed against
## C's `printf` (exact digits), each pin natively (`pinFind`, an `sxSat` is replayed on the
## compiled run) with a refuting twin that differs in the last digit.
import std/[unittest, strutils, strformat, math]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41j float fmt: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 675

let specCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")

proc c2p55(x: float) =
  if x == 36028797018963968.0 and fmt"{x:.2f}" == "36028797018963968.00": symexTarget("hit")
proc c2p55Dead(x: float) =
  if x == 36028797018963968.0 and fmt"{x:.2f}" == "36028797018963968.01": symexTarget("hit")
proc c2p62(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.2f}" == "4611686018427387904.00": symexTarget("hit")
proc c2p62Dead(x: float) =
  if x == 4611686018427387904.0 and fmt"{x:.2f}" == "4611686018427387904.01": symexTarget("hit")
proc c1e20(x: float) =
  if x == 1e20 and fmt"{x:.2f}" == "100000000000000000000.00": symexTarget("hit")
proc c1e20Dead(x: float) =
  if x == 1e20 and fmt"{x:.2f}" == "100000000000000000000.01": symexTarget("hit")
proc cNeg(x: float) =
  if x == -1e22 and fmt"{x:.3f}" == "-10000000000000000000000.000": symexTarget("hit")
proc cNegDead(x: float) =
  if x == -1e22 and fmt"{x:.3f}" == "-10000000000000000000000.001": symexTarget("hit")
proc cP0(x: float) =
  if x == 1e22 and fmt"{x:.0f}" == "10000000000000000000000.": symexTarget("hit")
proc cP0Dead(x: float) =
  if x == 1e22 and fmt"{x:.0f}" == "10000000000000000000001.": symexTarget("hit")
proc c1e300(x: float) =
  if x == 1e300 and fmt"{x:.2f}" == "1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160.00": symexTarget("hit")
proc c1e300Dead(x: float) =
  if x == 1e300 and fmt"{x:.2f}" == "1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160.01": symexTarget("hit")
proc cMax(x: float) =
  if x == 1.7976931348623157e308 and fmt"{x:.0f}" == "179769313486231570814527423731704356798070567525844996598917476803157260780028538760589558632766878171540458953514382464234321326889464182768467546703537516986049910576551282076245490090389328944075868508455133942304583236903222948165808559332123348274797826204144723168738177180919299881250404026184124858368.": symexTarget("hit")
proc cMaxDead(x: float) =
  if x == 1.7976931348623157e308 and fmt"{x:.0f}" == "179769313486231570814527423731704356798070567525844996598917476803157260780028538760589558632766878171540458953514382464234321326889464182768467546703537516986049910576551282076245490090389328944075868508455133942304583236903222948165808559332123348274797826204144723168738177180919299881250404026184124858369.": symexTarget("hit")
proc bP6(x: float) =
  if x == 5000000000000.5 and fmt"{x:.6f}" == "5000000000000.500000": symexTarget("hit")
proc bP6Dead(x: float) =
  if x == 5000000000000.5 and fmt"{x:.6f}" == "5000000000000.500001": symexTarget("hit")
proc bP6Lo(x: float) =
  if x == 4398046511104.5 and fmt"{x:.6f}" == "4398046511104.500000": symexTarget("hit")
proc bP6LoDead(x: float) =
  if x == 4398046511104.5 and fmt"{x:.6f}" == "4398046511104.500001": symexTarget("hit")
proc bP12(x: float) =
  if x == 123456789012345.678 and fmt"{x:.12f}" == "123456789012345.671875000000": symexTarget("hit")
proc bP12Dead(x: float) =
  if x == 123456789012345.678 and fmt"{x:.12f}" == "123456789012345.671875000001": symexTarget("hit")
proc wP17(x: float) =
  if x == 2.5 and fmt"{x:.17f}" == "2.50000000000000000": symexTarget("hit")
proc wP17Dead(x: float) =
  if x == 2.5 and fmt"{x:.17f}" == "2.50000000000000001": symexTarget("hit")
proc wP20(x: float) =
  if x == 0.1 and fmt"{x:.20f}" == "0.10000000000000000555": symexTarget("hit")
proc wP20Dead(x: float) =
  if x == 0.1 and fmt"{x:.20f}" == "0.10000000000000000556": symexTarget("hit")
proc wP32(x: float) =
  if x == 0.1 and fmt"{x:.32f}" == "0.10000000000000000555111512312578": symexTarget("hit")
proc wP32Dead(x: float) =
  if x == 0.1 and fmt"{x:.32f}" == "0.10000000000000000555111512312579": symexTarget("hit")
proc wBigP20(x: float) =
  if x == 1e20 and fmt"{x:.20f}" == "100000000000000000000.00000000000000000000": symexTarget("hit")
proc wBigP20Dead(x: float) =
  if x == 1e20 and fmt"{x:.20f}" == "100000000000000000000.00000000000000000001": symexTarget("hit")
proc wMid(x: float) =
  if x == 1000000000000000.5 and fmt"{x:.17f}" == "1000000000000000.50000000000000000": symexTarget("hit")
proc wMidDead(x: float) =
  if x == 1000000000000000.5 and fmt"{x:.17f}" == "1000000000000000.50000000000000001": symexTarget("hit")

suite "W-41j float fmt: |x| >= 2^53, an integer with no fraction":
  test "the decimal of m << e, then the point and p zeros":
    check pinFind(c2p55, tLabel("hit")).status == sxSat
    check pinFind(c2p55Dead, tLabel("hit")).status == sxUnsat
    check pinFind(c2p62, tLabel("hit")).status == sxSat
    check pinFind(c2p62Dead, tLabel("hit")).status == sxUnsat
    check pinFind(c1e20, tLabel("hit")).status == sxSat
    check pinFind(c1e20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(cNeg, tLabel("hit")).status == sxSat
    check pinFind(cNegDead, tLabel("hit")).status == sxUnsat
    check pinFind(cP0, tLabel("hit")).status == sxSat
    check pinFind(cP0Dead, tLabel("hit")).status == sxUnsat
    check pinFind(c1e300, tLabel("hit")).status == sxSat
    check pinFind(c1e300Dead, tLabel("hit")).status == sxUnsat
    check pinFind(cMax, tLabel("hit")).status == sxSat
    check pinFind(cMaxDead, tLabel("hit")).status == sxUnsat

suite "W-41j float fmt: |x| < 2^53 at a wide N":
  test "above the 64-bit bound (2^42 at .6f)":
    check pinFind(bP6, tLabel("hit")).status == sxSat
    check pinFind(bP6Dead, tLabel("hit")).status == sxUnsat
    check pinFind(bP6Lo, tLabel("hit")).status == sxSat
    check pinFind(bP6LoDead, tLabel("hit")).status == sxUnsat
    check pinFind(bP12, tLabel("hit")).status == sxSat
    check pinFind(bP12Dead, tLabel("hit")).status == sxUnsat
  test "a precision 17 to 32":
    check pinFind(wP17, tLabel("hit")).status == sxSat
    check pinFind(wP17Dead, tLabel("hit")).status == sxUnsat
    check pinFind(wP20, tLabel("hit")).status == sxSat
    check pinFind(wP20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(wP32, tLabel("hit")).status == sxSat
    check pinFind(wP32Dead, tLabel("hit")).status == sxUnsat
    check pinFind(wBigP20, tLabel("hit")).status == sxSat
    check pinFind(wBigP20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(wMid, tLabel("hit")).status == sxSat
    check pinFind(wMidDead, tLabel("hit")).status == sxUnsat

# ---- float32 widens exactly ---------------------------------------------------
# float32(1e30) is 1000000015047466219876688855040 exactly
proc f32Big(x: float32) =
  if x == 1e30'f32 and fmt"{x:.2f}" == "1000000015047466219876688855040.00":
    symexTarget("hit")
proc f32BigDead(x: float32) =
  if x == 1e30'f32 and fmt"{x:.2f}" == "1000000000000000000000000000000.00":
    symexTarget("hit")

suite "W-41j float fmt: float32":
  test "a float32 above 2^53 is its exact integer":
    check pinFind(f32Big, tLabel("hit")).status == sxSat
    check pinFind(f32BigDead, tLabel("hit")).status == sxUnsat

# ---- over an unconstrained float: the refutation is no longer withheld -------
proc uc1(x: float) =
  if fmt"{x:.2f}" == "0.1": symexTarget("hit")
proc uc2(x: float) =
  if fmt"{x:.6f}" == "1.5": symexTarget("hit")
proc uc3(x: float) =
  if fmt"{x:.2f}" == "123.45": symexTarget("hit")
# [1e20, 1e21) prints 21 digits: a 24-byte text (`.2f`), never 25
proc uc4(x: float) =
  if x >= 1e20 and x < 1e21 and fmt"{x:.2f}".len == 24: symexTarget("hit")
proc uc4Dead(x: float) =
  if x >= 1e20 and x < 1e21 and fmt"{x:.2f}".len == 25: symexTarget("hit")
proc uc5(x: float) =
  if x >= 0.0 and fmt"{x:.20f}" == "0.1": symexTarget("hit")
# the integer part of a value of 2^53 and above ends in an even digit
proc uc6(x: float) =
  if x >= 1e17 and x < 1e18 and fmt"{x:.1f}".endsWith("1.0"): symexTarget("hit")

suite "W-41j float fmt: over an unconstrained float":
  test "a text no float prints is refuted":
    check pinFind(uc1, tLabel("hit")).status == sxUnsat
    check pinFind(uc2, tLabel("hit")).status == sxUnsat
    check pinFind(uc5, tLabel("hit")).status == sxUnsat
  test "a witness is found and replayed":
    check pinFind(uc3, tLabel("hit")).status == sxSat
  test "a witness over the integer text is found (W-41l)":
    # the integer text is a registered wide rendering (W-41l): its length
    # is a chain over the digit counts the path allows
    check pinFind(uc4, tLabel("hit")).status == sxSat
  test "a suffix of the integer text is refuted (W-41l)":
    check pinFind(uc6, tLabel("hit")).status == sxUnsat
  test "the digit count of a binade":
    check pinFind(uc4Dead, tLabel("hit")).status == sxUnsat

# ---- precision 17 to 32 for `e` and `g` -------------------------------------
# declined here until W-41k (10^(p+1) passed the 64-bit N); exact now, the
# twins and the rest are in tsymex_0016_w41k_floatfmt
proc dE17(x: float) =
  if x == 0.5 and fmt"{x:.17e}" == "5.00000000000000000e-01": symexTarget("hit")
proc dG20(x: float) =
  if x == 0.5 and fmt"{x:.20g}" == "0.50000000000000000000": symexTarget("hit")

suite "W-41j float fmt: e and g above precision 16 (W-41k)":
  test "a precision above 16 for e and g is exact":
    check pinFind(dE17, tLabel("hit")).status == sxSat
    check pinFind(dG20, tLabel("hit")).status == sxSat
