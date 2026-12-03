## RFC-0016 W-41h (item 2): `fmt` of a float with the `f` / `F` type.
## `formatFloat` is `formatBiggestFloat(x, ffDecimal, p)`, C's
## `snprintf("%#.<p>f")`: the exact binary value rounded to `p` places, ties
## to even on the EXACT value (0.125 at `.2f` is `0.12`; 2.675 is below its
## decimal tie, so `2.67`). The walker computes `N = round_half_even(|x| *
## 10^p)` in bit-vector arithmetic from the IEEE fields and splits it into
## the integer part and the zero-padded fraction (`fmtScaledRound`). Each
## verdict is pinned natively (`pinFind`) with a refuting twin; the ties,
## the sign of zero, the specials, the zero pad's odd sign column and the
## layout are probed natively on c and cpp (the values in the comments).
## `e`, `g`, a precision above the cap and a magnitude above `2^k` stay
## declined by name.
import std/[unittest, strutils, strformat, monotimes]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41h float fmt: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 650

let specCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")

const maxFloat = 1.7976931348623157e308   # above it only +Inf

proc secondsSince(t0: MonoTime): float =
  float(getMonoTime().ticks - t0.ticks) / 1e9

# ---- the digits: a tie goes to even on the exact value --------------------------
# 0.125 is exactly representable: a tie, so `.2f` is 0.12 (even), not 0.13
proc tieEven(x: float) =
  if x == 0.125 and fmt"{x:.2f}" == "0.12": symexTarget("hit")
proc tieEvenDead(x: float) =
  if x == 0.125 and fmt"{x:.2f}" == "0.13": symexTarget("hit")
# 0.375 is a tie too, and its even neighbour is 0.38
proc tieUp(x: float) =
  if x == 0.375 and fmt"{x:.2f}" == "0.38": symexTarget("hit")
proc tieUpDead(x: float) =
  if x == 0.375 and fmt"{x:.2f}" == "0.37": symexTarget("hit")
# 2.675 is below the decimal tie in binary: 2.67
proc belowTie(x: float) =
  if x == 2.675 and fmt"{x:.2f}" == "2.67": symexTarget("hit")
proc belowTieDead(x: float) =
  if x == 2.675 and fmt"{x:.2f}" == "2.68": symexTarget("hit")
# 0.025 is above its decimal tie in binary: 0.03
proc aboveTie(x: float) =
  if x == 0.025 and fmt"{x:.2f}" == "0.03": symexTarget("hit")
proc aboveTieDead(x: float) =
  if x == 0.025 and fmt"{x:.2f}" == "0.02": symexTarget("hit")

suite "W-41h float fmt: ties and the exact binary value":
  test "a tie goes to even":
    check pinFind(tieEven, tLabel("hit")).status == sxSat
    check pinFind(tieEvenDead, tLabel("hit")).status == sxUnsat
    check pinFind(tieUp, tLabel("hit")).status == sxSat
    check pinFind(tieUpDead, tLabel("hit")).status == sxUnsat
  test "a value off its decimal tie rounds by the binary value":
    check pinFind(belowTie, tLabel("hit")).status == sxSat
    check pinFind(belowTieDead, tLabel("hit")).status == sxUnsat
    check pinFind(aboveTie, tLabel("hit")).status == sxSat
    check pinFind(aboveTieDead, tLabel("hit")).status == sxUnsat

# ---- a symbolic value: a range of values print the same text --------------------
proc anyRound(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:.2f}" == "3.14": symexTarget("hit")
proc anyRoundDead(x: float) =
  if x > -1e6 and x < 1e6 and (x < 3.135 or x > 3.145) and fmt"{x:.2f}" == "3.14": symexTarget("hit")
# `.2f` always has two fraction digits
proc noShortFraction(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:.2f}" == "0.1": symexTarget("hit")

suite "W-41h float fmt: a symbolic float":
  test "a witness and its refutation":
    check pinFind(anyRound, tLabel("hit")).status == sxSat
    check pinFind(anyRoundDead, tLabel("hit")).status == sxUnsat
  test "a text no float prints":
    check pinFind(noShortFraction, tLabel("hit")).status == sxUnsat

# ---- precision 0: the point stays ('#') ------------------------------------------
# natively `{x:.0f}` of 0.5, 1.5, 2.5 is `0.`, `2.`, `2.`
proc p0Even(x: float) =
  if x == 2.5 and fmt"{x:.0f}" == "2.": symexTarget("hit")
proc p0EvenDead(x: float) =
  if x == 2.5 and fmt"{x:.0f}" == "3.": symexTarget("hit")
proc p0Up(x: float) =
  if x == 1.5 and fmt"{x:.0f}" == "2.": symexTarget("hit")
proc p0Half(x: float) =
  if x == 0.5 and fmt"{x:.0f}" == "0.": symexTarget("hit")
proc p0HalfDead(x: float) =
  if x == 0.5 and fmt"{x:.0f}" == "1.": symexTarget("hit")
proc p0NoPoint(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:.0f}" == "2": symexTarget("hit")

suite "W-41h float fmt: precision 0":
  test "the point is kept and a half goes to even":
    check pinFind(p0Even, tLabel("hit")).status == sxSat
    check pinFind(p0EvenDead, tLabel("hit")).status == sxUnsat
    check pinFind(p0Up, tLabel("hit")).status == sxSat
    check pinFind(p0Half, tLabel("hit")).status == sxSat
    check pinFind(p0HalfDead, tLabel("hit")).status == sxUnsat
    check pinFind(p0NoPoint, tLabel("hit")).status == sxUnsat

# ---- the sign of zero -----------------------------------------------------------
# natively -0.001 and -0.0 print `-0.00`; a positive 0.00049 prints `0.00`
proc negToZero(x: float) =
  if x == -0.001 and fmt"{x:.2f}" == "-0.00": symexTarget("hit")
proc negToZeroAny(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:.2f}" == "-0.00": symexTarget("hit")
proc negToZeroPositive(x: float) =
  if x >= 0.0 and fmt"{x:.2f}" == "-0.00": symexTarget("hit")
proc negZero(x: float) =
  if x == 0.0 and fmt"{x:.2f}" == "-0.00": symexTarget("hit")
proc posZero(x: float) =
  if x == 0.00049 and fmt"{x:.2f}" == "0.00": symexTarget("hit")
proc posZeroNegative(x: float) =
  if x > -1e6 and x < 0.0 and fmt"{x:.2f}" == "0.00": symexTarget("hit")

suite "W-41h float fmt: a negative value that rounds to zero":
  test "keeps its minus":
    check pinFind(negToZero, tLabel("hit")).status == sxSat
    check pinFind(negToZeroAny, tLabel("hit")).status == sxSat
    check pinFind(negToZeroPositive, tLabel("hit")).status == sxSat  # -0.0
    check pinFind(negZero, tLabel("hit")).status == sxSat            # -0.0
    check pinFind(posZero, tLabel("hit")).status == sxSat
    check pinFind(posZeroNegative, tLabel("hit")).status == sxUnsat

# ---- layout: width, alignment, fill, sign ---------------------------------------
# natively `{x:8.2f}` of 123.456 is `  123.46`, `<8` `123.46  `, `^8` ` 123.46 `
proc lyRight(x: float) =
  if x == 123.456 and fmt"{x:8.2f}" == "  123.46": symexTarget("hit")
proc lyRightDead(x: float) =
  if x == 123.456 and fmt"{x:8.2f}" == "123.46  ": symexTarget("hit")
proc lyLeft(x: float) =
  if x == 123.456 and fmt"{x:<8.2f}" == "123.46  ": symexTarget("hit")
proc lyLeftDead(x: float) =
  if x == 123.456 and fmt"{x:<8.2f}" == "  123.46": symexTarget("hit")
proc lyCentre(x: float) =
  if x == 123.456 and fmt"{x:^8.2f}" == " 123.46 ": symexTarget("hit")
proc lyCentreDead(x: float) =
  if x == 123.456 and fmt"{x:^8.2f}" == "  123.46": symexTarget("hit")
# a fill, and a width the text already fills
proc lyFill(x: float) =
  if x == 1.5 and fmt"{x:*^9.1f}" == "***1.5***": symexTarget("hit")
proc lyFillDead(x: float) =
  if x == 1.5 and fmt"{x:*^9.1f}" == "**1.5****": symexTarget("hit")
proc lyNarrow(x: float) =
  if x == 123.456 and fmt"{x:3.2f}" == "123.46": symexTarget("hit")
# a symbolic value laid into a width: the text is the width long
proc lyWidth(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:12.3f}".len == 12: symexTarget("hit")
proc lyWidthDead(x: float) =
  if x > -1e6 and x < 1e6 and fmt"{x:12.3f}".len == 11: symexTarget("hit")
# the sign: `+` and ` ` before a value that is not negative, not before -0.0
proc sgPlus(x: float) =
  if x == 1.5 and fmt"{x:+.2f}" == "+1.50": symexTarget("hit")
proc sgPlusDead(x: float) =
  if x == 1.5 and fmt"{x:+.2f}" == "1.50": symexTarget("hit")
proc sgPlusZero(x: float) =
  if x == 0.0 and fmt"{x:+.2f}" == "+0.00": symexTarget("hit")
proc sgPlusNegZero(x: float) =
  if x == 0.0 and fmt"{x:+.2f}" == "-0.00": symexTarget("hit")
proc sgPlusNeg(x: float) =
  if x == -1.5 and fmt"{x:+.2f}" == "-1.50": symexTarget("hit")
proc sgSpace(x: float) =
  if x == 1.5 and fmt"{x: .2f}" == " 1.50": symexTarget("hit")
proc sgSpaceDead(x: float) =
  if x == 1.5 and fmt"{x: .2f}" == "1.50": symexTarget("hit")
proc sgDefaultPos(x: float) =
  if x > 0.0 and x < 1e6 and fmt"{x:.2f}" == "-1.50": symexTarget("hit")

suite "W-41h float fmt: width, alignment, fill and sign":
  test "alignment":
    check pinFind(lyRight, tLabel("hit")).status == sxSat
    check pinFind(lyRightDead, tLabel("hit")).status == sxUnsat
    check pinFind(lyLeft, tLabel("hit")).status == sxSat
    check pinFind(lyLeftDead, tLabel("hit")).status == sxUnsat
    check pinFind(lyCentre, tLabel("hit")).status == sxSat
    check pinFind(lyCentreDead, tLabel("hit")).status == sxUnsat
  test "a fill, and a text wider than the width":
    check pinFind(lyFill, tLabel("hit")).status == sxSat
    check pinFind(lyFillDead, tLabel("hit")).status == sxUnsat
    check pinFind(lyNarrow, tLabel("hit")).status == sxSat
  test "a symbolic value fills its width":
    check pinFind(lyWidth, tLabel("hit")).status == sxSat
    check pinFind(lyWidthDead, tLabel("hit")).status == sxUnsat
  test "the sign":
    check pinFind(sgPlus, tLabel("hit")).status == sxSat
    check pinFind(sgPlusDead, tLabel("hit")).status == sxUnsat
    check pinFind(sgPlusZero, tLabel("hit")).status == sxSat
    check pinFind(sgPlusNegZero, tLabel("hit")).status == sxSat  # -0.0
    check pinFind(sgPlusNeg, tLabel("hit")).status == sxSat
    check pinFind(sgSpace, tLabel("hit")).status == sxSat
    check pinFind(sgSpaceDead, tLabel("hit")).status == sxUnsat
    check pinFind(sgDefaultPos, tLabel("hit")).status == sxUnsat

# ---- the zero pad: its sign column is strformat's own ---------------------------
# natively `{x:08.2f}`: -123.456 is `-0123.46`, 0.0 `00000.00`, -0.0 `000-0.00`
# (the pad goes before a `-` that `sign` does not count), +-inf `-0000inf`,
# NaN `n00000an`; `+08.2f` of -0.0 is `-0000.00`
proc zpNeg(x: float) =
  if x == -123.456 and fmt"{x:08.2f}" == "-0123.46": symexTarget("hit")
proc zpNegDead(x: float) =
  if x == -123.456 and fmt"{x:08.2f}" == "000-123.46": symexTarget("hit")
proc zpPos(x: float) =
  if x == 0.0 and fmt"{x:08.2f}" == "00000.00": symexTarget("hit")
proc zpNegZero(x: float) =
  if x == 0.0 and fmt"{x:08.2f}" == "000-0.00": symexTarget("hit")
proc zpNegZeroDead(x: float) =
  if x == 0.0 and fmt"{x:08.2f}" == "-0000.00" and 1.0 / x > 0.0:
    symexTarget("hit")
proc zpPlusNegZero(x: float) =
  if x == 0.0 and fmt"{x:+08.2f}" == "-0000.00": symexTarget("hit")
proc zpPlusPos(x: float) =
  if x == 1.5 and fmt"{x:+08.2f}" == "+0001.50": symexTarget("hit")
proc zpNegSmall(x: float) =
  if x == -0.001 and fmt"{x:08.2f}" == "-0000.00": symexTarget("hit")
proc zpNan(x: float) =
  if x != x and fmt"{x:08.2f}" == "n00000an": symexTarget("hit")
proc zpNanDead(x: float) =
  if x != x and fmt"{x:08.2f}" == "000000nan": symexTarget("hit")
proc zpNegInf(x: float) =
  if x < -maxFloat and fmt"{x:08.2f}" == "-0000inf": symexTarget("hit")
proc zpPosInf(x: float) =
  if x > maxFloat and fmt"{x:08.2f}" == "00000inf": symexTarget("hit")
proc zpPosInfDead(x: float) =
  if x > maxFloat and fmt"{x:08.2f}" == "-0000inf": symexTarget("hit")

suite "W-41h float fmt: the zero pad":
  test "a finite value":
    check pinFind(zpNeg, tLabel("hit")).status == sxSat
    check pinFind(zpNegDead, tLabel("hit")).status == sxUnsat
    check pinFind(zpPos, tLabel("hit")).status == sxSat
    check pinFind(zpNegZero, tLabel("hit")).status == sxSat
    check pinFind(zpNegZeroDead, tLabel("hit")).status == sxUnsat
    check pinFind(zpPlusNegZero, tLabel("hit")).status == sxSat
    check pinFind(zpPlusPos, tLabel("hit")).status == sxSat
    check pinFind(zpNegSmall, tLabel("hit")).status == sxSat
  test "NaN and the infinities":
    check pinFind(zpNan, tLabel("hit")).status == sxSat
    check pinFind(zpNanDead, tLabel("hit")).status == sxUnsat
    check pinFind(zpNegInf, tLabel("hit")).status == sxSat
    check pinFind(zpPosInf, tLabel("hit")).status == sxSat
    check pinFind(zpPosInfDead, tLabel("hit")).status == sxUnsat

# ---- the specials, the default precision and the upper-case type ----------------
proc spNan(x: float) =
  if x != x and fmt"{x:.2f}" == "nan": symexTarget("hit")
proc spNanDead(x: float) =
  if x != x and fmt"{x:.2f}" == "0.00": symexTarget("hit")
proc spInf(x: float) =
  if x > maxFloat and fmt"{x:.2f}" == "inf": symexTarget("hit")
proc spInfDead(x: float) =
  if x > maxFloat and fmt"{x:.2f}" == "-inf": symexTarget("hit")
proc spNegInf(x: float) =
  if x < -maxFloat and fmt"{x:.2f}" == "-inf": symexTarget("hit")
proc spInfPlus(x: float) =
  if x > maxFloat and fmt"{x:+.2f}" == "+inf": symexTarget("hit")
proc spInfAligned(x: float) =
  if x > maxFloat and fmt"{x:8.2f}" == "     inf": symexTarget("hit")
# `f` with no precision is `%f`: six places
proc dpSix(x: float) =
  if x == 0.125 and fmt"{x:f}" == "0.125000": symexTarget("hit")
proc dpSixDead(x: float) =
  if x == 0.125 and fmt"{x:f}" == "0.12": symexTarget("hit")
# `F` upper-cases the text and the fill
proc upNan(x: float) =
  if x != x and fmt"{x:F}" == "NAN": symexTarget("hit")
proc upNanDead(x: float) =
  if x != x and fmt"{x:F}" == "nan": symexTarget("hit")
proc upInf(x: float) =
  if x > maxFloat and fmt"{x:.2F}" == "INF": symexTarget("hit")
proc upFill(x: float) =
  if x == 1.5 and fmt"{x:x>6.1F}" == "XXX1.5": symexTarget("hit")
proc upFillDead(x: float) =
  if x == 1.5 and fmt"{x:x>6.1F}" == "xxx1.5": symexTarget("hit")

suite "W-41h float fmt: specials, default precision, upper case":
  test "NaN and the infinities":
    check pinFind(spNan, tLabel("hit")).status == sxSat
    check pinFind(spNanDead, tLabel("hit")).status == sxUnsat
    check pinFind(spInf, tLabel("hit")).status == sxSat
    check pinFind(spInfDead, tLabel("hit")).status == sxUnsat
    check pinFind(spNegInf, tLabel("hit")).status == sxSat
    check pinFind(spInfPlus, tLabel("hit")).status == sxSat
    check pinFind(spInfAligned, tLabel("hit")).status == sxSat
  test "no precision is six places":
    check pinFind(dpSix, tLabel("hit")).status == sxSat
    check pinFind(dpSixDead, tLabel("hit")).status == sxUnsat
  test "F":
    check pinFind(upNan, tLabel("hit")).status == sxSat
    check pinFind(upNanDead, tLabel("hit")).status == sxUnsat
    check pinFind(upInf, tLabel("hit")).status == sxSat
    check pinFind(upFill, tLabel("hit")).status == sxSat
    check pinFind(upFillDead, tLabel("hit")).status == sxUnsat

# ---- precision up to the cap, a float32, and a wide magnitude -------------------
# natively 0.1 at `.12f` is `0.100000000000`, 1.0/3.0 at `.12f` `0.333333333333`
proc pcTwelve(x: float) =
  if x == 0.1 and fmt"{x:.12f}" == "0.100000000000": symexTarget("hit")
proc pcTwelveDead(x: float) =
  if x == 0.1 and fmt"{x:.12f}" == "0.100000000001": symexTarget("hit")
proc pcThird(x: float) =
  if x > 0.33 and x < 0.34 and fmt"{x:.12f}" == "0.333333333333":
    symexTarget("hit")
proc pcThirdDead(x: float) =
  if x > 0.33 and x < 0.34 and fmt"{x:.12f}" == "0.333333333333" and
     x > 0.3334:
    symexTarget("hit")
# float32 widens exactly: 0.1'f32 is 0.100000001490116..., 2.675'f32 below its tie
proc f32Digits(x: float32) =
  if x == 0.1'f32 and fmt"{x:.10f}" == "0.1000000015": symexTarget("hit")
proc f32DigitsDead(x: float32) =
  if x == 0.1'f32 and fmt"{x:.10f}" == "0.1000000000": symexTarget("hit")
proc f32Tie(x: float32) =
  if x == 2.675'f32 and fmt"{x:.2f}" == "2.67": symexTarget("hit")
proc f32TieDead(x: float32) =
  if x == 2.675'f32 and fmt"{x:.2f}" == "2.68": symexTarget("hit")
proc f32Exact(x: float32) =
  if x == 0.125'f32 and fmt"{x:.2f}" == "0.12": symexTarget("hit")
proc f32Sym(x: float32) =
  if x > 0.0'f32 and x < 100.0'f32 and fmt"{x:.1f}" == "12.3":
    symexTarget("hit")
proc f32SymDead(x: float32) =
  if x > 0.0'f32 and x < 100.0'f32 and fmt"{x:.1f}" == "12.3" and
     x > 12.4'f32: symexTarget("hit")
# a wide magnitude inside the domain: 123456789012.345 is 123456789012.3450012...
proc wmWide(x: float) =
  if x == 123456789012.345 and fmt"{x:.2f}" == "123456789012.35":
    symexTarget("hit")
proc wmWideDead(x: float) =
  if x == 123456789012.345 and fmt"{x:.2f}" == "123456789012.34":
    symexTarget("hit")
# a subnormal and the smallest normal round to zero
proc wmTiny(x: float) =
  if x == 5e-324 and fmt"{x:.6f}" == "0.000000": symexTarget("hit")
proc wmTinyNeg(x: float) =
  if x == -5e-324 and fmt"{x:.6f}" == "-0.000000": symexTarget("hit")
proc wmTinyDead(x: float) =
  if x == 5e-324 and fmt"{x:.6f}" == "-0.000000": symexTarget("hit")

suite "W-41h float fmt: precision, float32 and magnitude":
  test "precision 12":
    check pinFind(pcTwelve, tLabel("hit")).status == sxSat
    check pinFind(pcTwelveDead, tLabel("hit")).status == sxUnsat
    check pinFind(pcThird, tLabel("hit")).status == sxSat
    check pinFind(pcThirdDead, tLabel("hit")).status == sxUnsat
  test "a float32 is widened exactly":
    check pinFind(f32Digits, tLabel("hit")).status == sxSat
    check pinFind(f32DigitsDead, tLabel("hit")).status == sxUnsat
    check pinFind(f32Tie, tLabel("hit")).status == sxSat
    check pinFind(f32TieDead, tLabel("hit")).status == sxUnsat
    check pinFind(f32Exact, tLabel("hit")).status == sxSat
    check pinFind(f32Sym, tLabel("hit")).status == sxSat
    check pinFind(f32SymDead, tLabel("hit")).status == sxUnsat
  test "a wide and a subnormal magnitude":
    check pinFind(wmWide, tLabel("hit")).status == sxSat
    check pinFind(wmWideDead, tLabel("hit")).status == sxUnsat
    check pinFind(wmTiny, tLabel("hit")).status == sxSat
    check pinFind(wmTinyNeg, tLabel("hit")).status == sxSat
    check pinFind(wmTinyDead, tLabel("hit")).status == sxUnsat

# ---- still declined by name -----------------------------------------------------
proc dfE(x: float) =
  if fmt"{x:e}" == "1.500000e+00": symexTarget("hit")
proc dfG(x: float) =
  if fmt"{x:g}" == "1.5": symexTarget("hit")
proc dfBare(x: float) =
  if fmt"{x:8}" == "     1.5": symexTarget("hit")
# W-41i: a witness is found and replayed (1.5), but a refutation over an
# unconstrained value is withheld: the decline outside [2^-100, 2^63) is
# reachable
proc dfEDead(x: float) =
  if fmt"{x:e}" == "1.5e+00": symexTarget("hit")
proc dfGDead(x: float) =
  if fmt"{x:g}" == "1.50": symexTarget("hit")
proc dfBareDead(x: float) =
  if fmt"{x:8}" == "    1.50": symexTarget("hit")
proc dfPrec(x: float) =
  # W-36f: the cap is 16 (was 12)
  if x == 0.5 and fmt"{x:.17e}" == "5.00000000000000000e-01": symexTarget("hit")
proc dfHuge(x: float) =
  if fmt"{x:.2f}" == "0.1": symexTarget("hit")
proc dfWide(x: int) =
  if fmt"{x:65}".len == 65: symexTarget("hit")
# above its magnitude limit the value is read by the cell's decline, never
# a verdict: natively 1e300 at `.2f` is a 301-digit text
proc dfBig(x: float) =
  if x == 1e300 and fmt"{x:.2f}".len == 304: symexTarget("hit")

suite "W-41h float fmt: what stays declined":
  test "e, g and a bare width over an unconstrained value (W-41i: exact in their window)":
    check pinFind(dfE, tLabel("hit")).status == sxSat
    check pinFind(dfG, tLabel("hit")).status == sxSat
    check pinFind(dfBare, tLabel("hit")).status == sxSat
    # W-41k: every finite magnitude is exact, the refutation is no longer withheld
    check pinFind(dfEDead, tLabel("hit")).status == sxUnsat
    check pinFind(dfGDead, tLabel("hit")).status == sxUnsat
    check pinFind(dfBareDead, tLabel("hit")).status == sxUnsat
  test "a precision above 16 (W-36f: was 12; W-41k: exact)":
    check pinFind(dfPrec, tLabel("hit")).status == sxSat
  test "a magnitude above 2^k and an unconstrained value (W-41j: exact)":
    # a length-only witness over the integer text is sxUnknown (W-41k (4));
    # the full text of 1e300 is pinned exact in w41j (c1e300)
    check pinFind(dfBig, tLabel("hit")).status in {sxSat, sxUnknown}
    check pinFind(dfHuge, tLabel("hit")).status == sxUnsat
  test "a width above 64 stays a ceiling (W-41h item 3)":
    pinDecline(dfWide, specCell, feUnsupportedOp,
               needle = "a width above 64")
