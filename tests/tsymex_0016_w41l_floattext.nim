## RFC-0016 W-41l: a query over a PART of a float's `fmt` text. `endsWith` of a
## literal over a concatenation of registered renderings, literals, zero fills
## and `ite`s is read right to left as a formula over the parts' values
## (`catSuffixLit`), as `catLitCmp` reads an equality left to right; the
## integer text of `f` from 2^53 (`$fint`, the digits of `m << e`) is a
## registered wide rendering, so its length is a chain over the digit counts
## the path allows and a suffix of it a residue mod `10^k`. Every literal text
## below is probed against the compiled run on c and cpp; each pin is native
## (`pinFind`, an `sxSat` is replayed on the compiled run) with a refuting twin.
import std/[unittest, strutils, strformat]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41l float text: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 737

# ---- a suffix of an `e` text ---------------------------------------------------
# [1, 10) at 21 significant digits never rounds up to `1.000...e+01` (no double
# below 10 reaches 9.99...95); at 4 digits 9.999999999999998 prints `1.000e+01`
proc sE20(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.20e}".endsWith("e+01"): symexTarget("hit")
proc sE3(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.3e}".endsWith("e+01"): symexTarget("hit")
proc sE3Dead(x: float) =
  if x >= 1.0 and x < 10.0 and fmt"{x:.3e}".endsWith("e+02"): symexTarget("hit")
# a suffix across the digits and the exponent (1.125 prints `1.125e+00`)
proc sDig(x: float) =
  if x >= 1.0 and x < 2.0 and fmt"{x:.3e}".endsWith("125e+00"): symexTarget("hit")
proc sDigDead(x: float) =
  if x >= 1.0 and x < 2.0 and fmt"{x:.3e}".endsWith("e-01"): symexTarget("hit")
# a suffix longer than the text is never matched
proc sLongDead(x: float) =
  if x >= 1.0 and x < 2.0 and fmt"{x:.1e}".endsWith("01.0e+00"): symexTarget("hit")

suite "W-41l float text: a suffix of an e text":
  test "a refutation by a suffix decides":
    check pinFind(sE20, tLabel("hit")).status == sxUnsat
    check pinFind(sE3Dead, tLabel("hit")).status == sxUnsat
    check pinFind(sDigDead, tLabel("hit")).status == sxUnsat
    check pinFind(sLongDead, tLabel("hit")).status == sxUnsat
  test "a witness by a suffix is found and replayed":
    check pinFind(sE3, tLabel("hit")).status == sxSat
    check pinFind(sDig, tLabel("hit")).status == sxSat

# ---- the integer text of `f` from 2^53 -------------------------------------------
# [1e20, 1e21) prints 21 integer digits, so `.2f` is 24 bytes
proc iLen(x: float) =
  if x >= 1e20 and x < 1e21 and fmt"{x:.2f}".len == 24: symexTarget("hit")
proc iLenDead(x: float) =
  if x >= 1e20 and x < 1e21 and fmt"{x:.2f}".len == 23: symexTarget("hit")
# in [1e17, 1e18) every double is a multiple of 16: its last digit is even
proc iEnd(x: float) =
  if x >= 1e17 and x < 1e18 and fmt"{x:.1f}".endsWith("6.0"): symexTarget("hit")
proc iEndDead(x: float) =
  if x >= 1e17 and x < 1e18 and fmt"{x:.1f}".endsWith("1.0"): symexTarget("hit")

suite "W-41l float text: the integer text of f from 2^53":
  test "its length is decided":
    check pinFind(iLen, tLabel("hit")).status == sxSat
    check pinFind(iLenDead, tLabel("hit")).status == sxUnsat
  test "a suffix of it is decided":
    check pinFind(iEnd, tLabel("hit")).status == sxSat
    check pinFind(iEndDead, tLabel("hit")).status == sxUnsat
