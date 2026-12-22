## RFC-0016 W-36f: the stdlib rows W-36e left.
## `formatFloat(x, format, precision, decimalSep)` and `formatBiggestFloat`
## are C's `snprintf` (strutils.nim:2506): `%#.*g`, `%#.*f`, `%#.*e` for
## `ffDefault`, `ffDecimal`, `ffScientific` at a precision of 0 or more,
## `%g`, `%f`, `%e` at -1, then every `.` replaced by `decimalSep`. That is
## `fmt`'s float text (W-41h/W-41i), so the digits are computed the same way,
## exact for the specials, zero and inside a magnitude window, a precision up
## to 16 (the default; the cap was 12). Outside the window, a precision of 17
## or more, and a non-literal format, precision or separator decline by
## `strutils.formatFloat/window`. A NaN prints `nan` or `-nan` by its sign
## bit (glibc: `0.0 / 0.0` is `-nan`), which the IEEE theory does not hold:
## the text is a fresh choice, so a refutation holds for both signs; this
## also closes a wrong `sxUnsat` of `fmt"{x:.2f}" == "-nan"`.
## `algorithm.isSorted` has a row: walked, exact at a concrete length.
## Every text in the comments is probed natively (Nim 2.2.10, c and cpp);
## every verdict is pinned natively (`pinFind`) with a refuting twin.
import std/[unittest, strutils, strformat, algorithm, math]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36f: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 665

const maxFloat = 1.7976931348623157e308   # above it only +Inf

let winCell = cellKey(axStdlibBody, "strutils.formatFloat/window")

# ---- formatFloat, the default: `%#.16g` ----------------------------------------
# 1.5 -> `1.500000000000000`, -2.5 -> `-2.500000000000000`, 0.1 ->
# `0.1000000000000000`, 0.000123 -> `0.0001230000000000000`, 1e-5 ->
# `1.000000000000000e-05`, 2/3 -> `0.6666666666666666`, -0.0 ->
# `-0.000000000000000`
proc d1(x: float) =
  if x == 1.5 and formatFloat(x) == "1.500000000000000": symexTarget("hit")
proc d1d(x: float) =
  if x == 1.5 and formatFloat(x) == "1.5": symexTarget("hit")
proc d2(x: float) =
  if x == -2.5 and formatFloat(x) == "-2.500000000000000": symexTarget("hit")
proc d2d(x: float) =
  if x == -2.5 and formatFloat(x) == "2.500000000000000": symexTarget("hit")
proc d3(x: float) =
  if x == 0.000123 and formatFloat(x) == "0.0001230000000000000":
    symexTarget("hit")
proc d3d(x: float) =
  if x == 0.000123 and formatFloat(x) == "1.230000000000000e-04":
    symexTarget("hit")
proc d4(x: float) =
  if x == 1e-5 and formatFloat(x) == "1.000000000000000e-05": symexTarget("hit")
proc d4d(x: float) =
  if x == 1e-5 and formatFloat(x) == "0.00001000000000000000": symexTarget("hit")
proc d5(x: float) =
  if x == 2.0 / 3.0 and formatFloat(x) == "0.6666666666666666":
    symexTarget("hit")
proc d5d(x: float) =
  if x == 2.0 / 3.0 and formatFloat(x) == "0.6666666666666667":
    symexTarget("hit")
proc d6(x: float) =
  if x == 0.0 and formatFloat(x) == "-0.000000000000000": symexTarget("hit")
proc d6d(x: float) =
  if x == 0.0 and formatFloat(x) == "0": symexTarget("hit")

suite "W-36f formatFloat: ffDefault at the default precision 16":
  test "fixed and exponent style, the sign, zero":
    check pinFind(d1, tLabel("hit")).status == sxSat
    check pinFind(d1, tLabel("hit"),
                  cell = cellKey(axStdlibBody, "strutils.formatBiggestFloat")).status == sxSat
    check pinFind(d1d, tLabel("hit")).status == sxUnsat
    check pinFind(d2, tLabel("hit")).status == sxSat
    check pinFind(d2d, tLabel("hit")).status == sxUnsat
    check pinFind(d3, tLabel("hit")).status == sxSat
    check pinFind(d3d, tLabel("hit")).status == sxUnsat
    check pinFind(d4, tLabel("hit")).status == sxSat
    check pinFind(d4d, tLabel("hit")).status == sxUnsat
    check pinFind(d5, tLabel("hit")).status == sxSat
    check pinFind(d5d, tLabel("hit")).status == sxUnsat
    check pinFind(d6, tLabel("hit")).status == sxSat
    check pinFind(d6d, tLabel("hit")).status == sxUnsat

# ---- the other formats and precisions ------------------------------------------
# ffDecimal: 255.996 at 2 -> `256.00`, at 0 -> `256.`, at -1 (`%f`) ->
# `255.996000`, at 16 -> `255.9960000000000093`; ffScientific: 0.1 at 16 ->
# `1.0000000000000001e-01`, 123.456 at -1 (`%e`) -> `1.234560e+02`, 1.5 at 0
# -> `2.e+00`; ffDefault: 1234567.0 at -1 (`%g`) -> `1.23457e+06`, 1e-5 at -1
# -> `1e-05`, 999.5 at 0 -> `1.e+03` (glibc's carry), 0.000123 at 3 ->
# `0.000123`
proc f1(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 2) == "256.00": symexTarget("hit")
proc f1d(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 2) == "255.99": symexTarget("hit")
proc f2(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 0) == "256.": symexTarget("hit")
proc f2d(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 0) == "256": symexTarget("hit")
proc f3(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, -1) == "255.996000":
    symexTarget("hit")
proc f3d(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, -1) == "255.996":
    symexTarget("hit")
proc f4(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 16) == "255.9960000000000093":
    symexTarget("hit")
proc f4d(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 16) == "255.9960000000000000":
    symexTarget("hit")
proc e1(x: float) =
  if x == 0.1 and formatFloat(x, ffScientific) == "1.0000000000000001e-01":
    symexTarget("hit")
proc e1d(x: float) =
  if x == 0.1 and formatFloat(x, ffScientific) == "1.0000000000000000e-01":
    symexTarget("hit")
proc e2(x: float) =
  if x == 123.456 and formatFloat(x, ffScientific, -1) == "1.234560e+02":
    symexTarget("hit")
proc e2d(x: float) =
  if x == 123.456 and formatFloat(x, ffScientific, -1) == "1.23456e+02":
    symexTarget("hit")
proc e3(x: float) =
  if x == 1.5 and formatFloat(x, ffScientific, 0) == "2.e+00": symexTarget("hit")
proc e3d(x: float) =
  if x == 1.5 and formatFloat(x, ffScientific, 0) == "1.e+00": symexTarget("hit")
proc g1(x: float) =
  if x == 1234567.0 and formatFloat(x, ffDefault, -1) == "1.23457e+06":
    symexTarget("hit")
proc g1d(x: float) =
  if x == 1234567.0 and formatFloat(x, ffDefault, -1) == "1234567":
    symexTarget("hit")
proc g2(x: float) =
  if x == 1e-5 and formatFloat(x, ffDefault, -1) == "1e-05": symexTarget("hit")
proc g2d(x: float) =
  if x == 1e-5 and formatFloat(x, ffDefault, -1) == "1.e-05": symexTarget("hit")
proc g3(x: float) =
  if x == 999.5 and formatFloat(x, ffDefault, 0) == "1.e+03": symexTarget("hit")
proc g3d(x: float) =
  if x == 999.5 and formatFloat(x, ffDefault, 0) == "1.00e+03": symexTarget("hit")
proc g4(x: float) =
  if x == 0.000123 and formatFloat(x, ffDefault, 3) == "0.000123":
    symexTarget("hit")
proc g4d(x: float) =
  if x == 0.000123 and formatFloat(x, ffDefault, 3) == "0.0001":
    symexTarget("hit")
# formatBiggestFloat is the same routine
proc b1(x: float) =
  if x == 1.5 and formatBiggestFloat(x, ffDecimal, 2) == "1.50": symexTarget("hit")
proc b1d(x: float) =
  if x == 1.5 and formatBiggestFloat(x, ffDecimal, 2) == "1.5": symexTarget("hit")
# a float32 is widened first: 0.1'f32 -> `0.1000000014901161`
proc w1(x: float32) =
  if x == 0.1'f32 and formatFloat(x) == "0.1000000014901161": symexTarget("hit")
proc w1d(x: float32) =
  if x == 0.1'f32 and formatFloat(x) == "0.1000000000000000": symexTarget("hit")

suite "W-36f formatFloat: ffDecimal, ffScientific, ffDefault, precisions":
  test "ffDecimal at 2, 0, -1 and 16":
    check pinFind(f1, tLabel("hit")).status == sxSat
    check pinFind(f1d, tLabel("hit")).status == sxUnsat
    check pinFind(f2, tLabel("hit")).status == sxSat
    check pinFind(f2d, tLabel("hit")).status == sxUnsat
    check pinFind(f3, tLabel("hit")).status == sxSat
    check pinFind(f3d, tLabel("hit")).status == sxUnsat
    check pinFind(f4, tLabel("hit")).status == sxSat
    check pinFind(f4d, tLabel("hit")).status == sxUnsat
  test "ffScientific at 16, -1 and 0":
    check pinFind(e1, tLabel("hit")).status == sxSat
    check pinFind(e1d, tLabel("hit")).status == sxUnsat
    check pinFind(e2, tLabel("hit")).status == sxSat
    check pinFind(e2d, tLabel("hit")).status == sxUnsat
    check pinFind(e3, tLabel("hit")).status == sxSat
    check pinFind(e3d, tLabel("hit")).status == sxUnsat
  test "ffDefault at -1, 0 and 3":
    check pinFind(g1, tLabel("hit")).status == sxSat
    check pinFind(g1d, tLabel("hit")).status == sxUnsat
    check pinFind(g2, tLabel("hit")).status == sxSat
    check pinFind(g2d, tLabel("hit")).status == sxUnsat
    check pinFind(g3, tLabel("hit")).status == sxSat
    check pinFind(g3d, tLabel("hit")).status == sxUnsat
    check pinFind(g4, tLabel("hit")).status == sxSat
    check pinFind(g4d, tLabel("hit")).status == sxUnsat
  test "formatBiggestFloat, and a float32 widened":
    check pinFind(b1, tLabel("hit")).status == sxSat
    check pinFind(b1d, tLabel("hit")).status == sxUnsat
    check pinFind(w1, tLabel("hit")).status == sxSat
    check pinFind(w1d, tLabel("hit")).status == sxUnsat

# ---- decimalSep, the specials, a symbolic value --------------------------------
# 255.996 at ffDecimal 2 with ',' -> `256,00`; 0.5 at ffDefault -1 with ',' ->
# `0,5`; 1e10 at ffScientific 2 with ',' -> `1,00e+10`; inf -> `inf`, -inf ->
# `-inf`; NaN -> `nan`, and `-nan` for a NaN with its sign bit set
proc s1(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 2, ',') == "256,00":
    symexTarget("hit")
proc s1d(x: float) =
  if x == 255.996 and formatFloat(x, ffDecimal, 2, ',') == "256.00":
    symexTarget("hit")
proc s2(x: float) =
  if x == 0.5 and formatFloat(x, ffDefault, -1, ',') == "0,5": symexTarget("hit")
proc s2d(x: float) =
  if x == 0.5 and formatFloat(x, ffDefault, -1, ',') == "0.5": symexTarget("hit")
proc s3(x: float) =
  if x == 1e10 and formatFloat(x, ffScientific, 2, ',') == "1,00e+10":
    symexTarget("hit")
proc s3d(x: float) =
  if x == 1e10 and formatFloat(x, ffScientific, 2, ',') == "1.00e+10":
    symexTarget("hit")
proc i1(x: float) =
  if x > maxFloat and formatFloat(x) == "inf": symexTarget("hit")
proc i1d(x: float) =
  if x > maxFloat and formatFloat(x) == "-inf": symexTarget("hit")
proc i2(x: float) =
  if x < -maxFloat and formatFloat(x, ffDecimal, 2) == "-inf": symexTarget("hit")
proc n1(x: float) =
  if x != x and formatFloat(x) == "nan": symexTarget("hit")
proc n1d(x: float) =
  if x != x and formatFloat(x) == "0": symexTarget("hit")
proc n2(x: float) =
  if x != x and formatFloat(x) == "-nan": symexTarget("hit")
# a symbolic value inside the window: two places always leave a `.` and at
# least four bytes; natively 1.0 is `1.00`
proc y1(x: float) =
  if x >= 1.0 and x < 1e6 and formatFloat(x, ffDecimal, 2).len == 4:
    symexTarget("hit")
proc y1d(x: float) =
  if x >= 1.0 and x < 1e6 and formatFloat(x, ffDecimal, 2).len < 4:
    symexTarget("hit")

suite "W-36f formatFloat: decimalSep, specials, a symbolic value":
  test "decimalSep replaces the point":
    check pinFind(s1, tLabel("hit")).status == sxSat
    check pinFind(s1d, tLabel("hit")).status == sxUnsat
    check pinFind(s2, tLabel("hit")).status == sxSat
    check pinFind(s2d, tLabel("hit")).status == sxUnsat
    check pinFind(s3, tLabel("hit")).status == sxSat
    check pinFind(s3d, tLabel("hit")).status == sxUnsat
  test "the infinities":
    check pinFind(i1, tLabel("hit")).status == sxSat
    check pinFind(i1d, tLabel("hit")).status == sxUnsat
    check pinFind(i2, tLabel("hit")).status == sxSat
  test "a NaN is nan or -nan: a refutation holds for both":
    check pinFind(n1, tLabel("hit")).status == sxSat
    check pinFind(n1d, tLabel("hit")).status == sxUnsat
    # a `-nan` hit is real (a NaN with its sign bit set), but the witness a
    # NaN replays as is positive: never an UNSAT
    check symexFind(n2, tLabel("hit")).status != sxUnsat
  test "a symbolic value in the window":
    check pinFind(y1, tLabel("hit")).status == sxSat
    check pinFind(y1d, tLabel("hit")).status == sxUnsat

# ---- fmt of a NaN: `-nan` was a wrong sxUnsat ----------------------------------
# natively a NaN with its sign bit set: `{x:.2f}` -> `-nan`, `{x:08.2f}` ->
# `-0000nan`, `{x:E}` -> `-NAN`
proc fn1(x: float) =
  if x != x and fmt"{x:.2f}" == "-nan": symexTarget("hit")
proc fn2(x: float) =
  if x != x and fmt"{x:08.2f}" == "-0000nan": symexTarget("hit")
proc fn2d(x: float) =
  if x != x and fmt"{x:08.2f}" == "-000nan": symexTarget("hit")
proc fn3(x: float) =
  if x != x and fmt"{x:E}" == "-NAN": symexTarget("hit")
proc fn3d(x: float) =
  if x != x and fmt"{x:E}" == "-nan": symexTarget("hit")

suite "W-36f fmt: a NaN's sign":
  test "a -nan text is never refuted":
    check symexFind(fn1, tLabel("hit")).status != sxUnsat
    check symexFind(fn2, tLabel("hit")).status != sxUnsat
    check symexFind(fn3, tLabel("hit")).status != sxUnsat
  test "a text no NaN prints is still refuted":
    check pinFind(fn2d, tLabel("hit")).status == sxUnsat
    check pinFind(fn3d, tLabel("hit")).status == sxUnsat

# ---- what declines by name -------------------------------------------------------
# natively 1e300 at ffScientific 2 is `1.00e+300`; 1e-200 at ffDefault is
# `1.000000000000000e-200`; 300.0 at ffDecimal 16 is past 2^8
proc o1(x: float) =
  if x == 1e300 and formatFloat(x, ffScientific, 2) == "1.00e+300":
    symexTarget("hit")
proc o2(x: float) =
  if x == 1e-200 and formatFloat(x) == "1.000000000000000e-200":
    symexTarget("hit")
proc o1Dead(x: float) =
  if x == 1e300 and formatFloat(x, ffScientific, 2) == "1.00e+301":
    symexTarget("hit")
proc o2Dead(x: float) =
  if x == 1e-200 and formatFloat(x) == "1.000000000000001e-200":
    symexTarget("hit")
proc o3(x: float) =
  if x == 300.0 and formatFloat(x, ffDecimal, 16) == "300.0000000000000000":
    symexTarget("hit")
proc o4(x: float) =
  if x == 0.5 and formatFloat(x, ffScientific, 17) == "5.00000000000000000e-01":
    symexTarget("hit")
proc o4Dead(x: float) =
  if x == 0.5 and formatFloat(x, ffScientific, 17) == "5.00000000000000001e-01":
    symexTarget("hit")
proc o5(x: float; p: range[-1..32]) =
  if x == 0.5 and p == 2 and formatFloat(x, ffDecimal, p) == "0.50":
    symexTarget("hit")
proc o6(x: float; m: FloatFormatMode) =
  if x == 0.5 and m == ffDecimal and formatFloat(x, m, 2) == "0.50":
    symexTarget("hit")

suite "W-36f formatFloat: declines by name":
  test "outside the window":
    # W-41k: exact (both declined by name until then)
    check pinFind(o1, tLabel("hit")).status == sxSat
    check pinFind(o1Dead, tLabel("hit")).status == sxUnsat
    check pinFind(o2, tLabel("hit")).status == sxSat
    check pinFind(o2Dead, tLabel("hit")).status == sxUnsat
    # W-41j: ffDecimal is exact at every magnitude (o3, 300.0 at 16, was a decline)
    check pinFind(o3, tLabel("hit")).status == sxSat
  test "a precision above 16 (W-41k: exact, was a decline)":
    check pinFind(o4, tLabel("hit")).status == sxSat
    check pinFind(o4Dead, tLabel("hit")).status == sxUnsat
  test "a precision or a format that is not a literal":
    # W-36h: the case split over the variable's literal values is exact
    # (both declined `not a literal` until then)
    check pinFind(o5, tLabel("hit")).status == sxSat
    check pinFind(o6, tLabel("hit")).status == sxSat

# ---- algorithm.isSorted ------------------------------------------------------------
# natively: `isSorted(@[1, 2, 2])` true, `isSorted(@[2, 1])` false,
# `isSorted(@[3, 2, 1], Descending)` true
proc is1(a, b, c: int) =
  if isSorted(@[a, b, c]) and a == 1 and c == 3: symexTarget("hit")
proc is1d(a, b, c: int) =
  if isSorted(@[a, b, c]) and a > c: symexTarget("hit")
proc is2(a, b: int) =
  if isSorted(@[a, b], Descending) and a == 3 and b == 2: symexTarget("hit")
proc is2d(a, b: int) =
  if isSorted(@[a, b], Descending) and a < b: symexTarget("hit")
proc is3(a, b: int) =
  if not isSorted(@[a, b], proc (x, y: int): int = cmp(y, x)) and a == 1:
    symexTarget("hit")
proc is3d(a, b: int) =
  if not isSorted(@[a, b], proc (x, y: int): int = cmp(y, x)) and a >= b:
    symexTarget("hit")
proc is4(s: seq[int]) =
  if s.len <= 3 and isSorted(s) and s.len == 3 and s[0] == 5: symexTarget("hit")
proc is4d(s: seq[int]) =
  if s.len <= 3 and isSorted(s) and s.len >= 2 and s[0] > s[1]:
    symexTarget("hit")

suite "W-36f algorithm.isSorted":
  test "a concrete length, the default comparator and Descending":
    check pinFind(is1, tLabel("hit")).status == sxSat
    check pinFind(is1, tLabel("hit"),
                  cell = cellKey(axStdlibBody, "algorithm.isSorted")).status == sxSat
    check pinFind(is1d, tLabel("hit")).status == sxUnsat
    check pinFind(is2, tLabel("hit")).status == sxSat
    check pinFind(is2d, tLabel("hit")).status == sxUnsat
  test "a closure comparator":
    check pinFind(is3, tLabel("hit")).status == sxSat
    check pinFind(is3d, tLabel("hit")).status == sxUnsat
  test "a symbolic length bounded by a guard":
    check pinFind(is4, tLabel("hit")).status == sxSat
    check pinFind(is4d, tLabel("hit")).status == sxUnsat
