## RFC-0016 W-41k (the half from 2^63 up, split out: about 50 s a pin on eos): `fmt` of a float with type `e` / `g` at every finite magnitude and a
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

suite "W-41k float fmt from 2^63: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 714

# ---- e and g from 2^63 up (item 1, the upper half) ----------------------------
# `I = m << e` divided by `10^k` by restoring division over the quotient's columns
proc hE(x: float) =
  if x == 1e300 and fmt"{x:e}" == "1.000000e+300": symexTarget("hit")
proc hEDead(x: float) =
  if x == 1e300 and fmt"{x:e}" == "1.000001e+300": symexTarget("hit")
proc hEMax(x: float) =
  if x == 1.7976931348623157e308 and fmt"{x:.3e}" == "1.798e+308": symexTarget("hit")
proc hEMaxDead(x: float) =
  if x == 1.7976931348623157e308 and fmt"{x:.3e}" == "1.797e+308": symexTarget("hit")
proc hE20(x: float) =
  if x == 1e300 and fmt"{x:.20e}" == "1.00000000000000005250e+300": symexTarget("hit")
proc hE20Dead(x: float) =
  if x == 1e300 and fmt"{x:.20e}" == "1.00000000000000005251e+300": symexTarget("hit")
# `E0 = 20 <= p`: the scale `m * 5^12`, no division
proc hE32(x: float) =
  if x == 1e20 and fmt"{x:.32e}" == "1.00000000000000000000000000000000e+20": symexTarget("hit")
proc hE32Dead(x: float) =
  if x == 1e20 and fmt"{x:.32e}" == "1.00000000000000000000000000000001e+20": symexTarget("hit")
proc hG(x: float) =
  if x == 1e300 and fmt"{x:g}" == "1e+300": symexTarget("hit")
proc hGDead(x: float) =
  if x == 1e300 and fmt"{x:g}" == "1e+301": symexTarget("hit")
# `f` style with a 20-digit `Q` (past 2^64)
proc hG20(x: float) =
  if x == 1e19 and fmt"{x:.20g}" == "10000000000000000000.": symexTarget("hit")
proc hG20Dead(x: float) =
  if x == 1e19 and fmt"{x:.20g}" == "10000000000000000001.": symexTarget("hit")

suite "W-41k float fmt: e and g from 2^63 up":
  test "e":
    check pinFind(hE, tLabel("hit")).status == sxSat
    check pinFind(hEDead, tLabel("hit")).status == sxUnsat
    check pinFind(hEMax, tLabel("hit")).status == sxSat
    check pinFind(hEMaxDead, tLabel("hit")).status == sxUnsat
    check pinFind(hE20, tLabel("hit")).status == sxSat
    check pinFind(hE20Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hE32, tLabel("hit")).status == sxSat
    check pinFind(hE32Dead, tLabel("hit")).status == sxUnsat
  test "g and a bare width":
    check pinFind(hG, tLabel("hit")).status == sxSat
    check pinFind(hGDead, tLabel("hit")).status == sxUnsat
    check pinFind(hG20, tLabel("hit")).status == sxSat
    check pinFind(hG20Dead, tLabel("hit")).status == sxUnsat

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

# `g` from 2^63 up has no `f` style up to `P = 18` (`X >= 18`), which the text
# builder folds (`eOnly`); from `P = 19` a value below 10^19 prints in `f`
# style and the fold is off: the boundary both ways (C's `%#.19g` and `%#.18g`)
proc hG19(x: float) =
  if x == 9.3e18 and fmt"{x:.19g}" == "9300000000000000000.": symexTarget("hit")
proc hG19Dead(x: float) =
  if x == 9.3e18 and fmt"{x:.19g}" == "9.300000000000000000e+18": symexTarget("hit")
proc hG18(x: float) =
  if x == 9.3e18 and fmt"{x:.18g}" == "9.30000000000000000e+18": symexTarget("hit")
proc hG18Dead(x: float) =
  if x == 9.3e18 and fmt"{x:.18g}" == "930000000000000000.0": symexTarget("hit")

suite "W-41k float fmt: the f style of g from 2^63 up":
  test "precision 19 prints f style below 10^19, precision 18 never":
    check pinFind(hG19, tLabel("hit")).status == sxSat
    check pinFind(hG19Dead, tLabel("hit")).status == sxUnsat
    check pinFind(hG18, tLabel("hit")).status == sxSat
    check pinFind(hG18Dead, tLabel("hit")).status == sxUnsat
