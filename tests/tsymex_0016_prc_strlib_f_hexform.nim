## RFC-0016 PRC-STRLIB-f (W-41f): `fmt` of an integer in hex: alternate form, pad, sign, alignment
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`). The before/after of each routine is in the W-41f row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-f hexform: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 577

proc rxAlt(x: int) =
  if fmt"{x:#x}" == "0x2a": symexTarget("hit")
proc rxAltUpper(x: int) =
  if fmt"{x:#X}" == "0x2A": symexTarget("hit")
proc rxAltDead(x: int) =
  if fmt"{x:#X}" == "0X2A": symexTarget("hit")
proc rxZeroPad(x: int) =
  if fmt"{x:#06x}" == "0x002a": symexTarget("hit")
proc rxZeroPadDead(x: int) =
  if fmt"{x:#06x}" == "0x002a" and x != 42: symexTarget("hit")
proc rxZeroPadNeg(x: int) =
  if fmt"{x:#07x}" == "-0x002a": symexTarget("hit")
proc rxSign(x: int) =
  if fmt"{x:+x}" == "+2a": symexTarget("hit")
proc rxSignDead(x: int) =
  if fmt"{x:+x}" == "+2a" and x < 0: symexTarget("hit")
proc rxWidth(x: int) =
  if fmt"{x:>6x}|" == "    2a|": symexTarget("hit")
proc rxLeft(x: int) =
  if fmt"{x:<6x}|" == "-2a   |": symexTarget("hit")
proc rxCenter(x: int8) =
  if fmt"{x:^6x}|" == "  2a  |": symexTarget("hit")
# a centre over a 64-bit value can raise `RangeDefect` (its text is wider than
# the field); the find is never a refutation, and is `sxSat` on c, `sxUnknown`
# on cpp at the bound (the raise path's cost differs by backend)
proc rxCenterWide(x: int) =
  if fmt"{x:^6x}|" == "  2a  |": symexTarget("hit")
proc rxFill(x: int) =
  if fmt"{x:*>5X}" == "***2A": symexTarget("hit")

suite "PRC-STRLIB-f: fmt of an integer in a radix other than 10":
  test "the alternate form, the zero pad, the sign and the alignment":
    check pinFind(rxAlt, tLabel("hit")).status == sxSat
    check pinFind(rxAltUpper, tLabel("hit")).status == sxSat
    check pinFind(rxAltDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxZeroPad, tLabel("hit")).status == sxSat
    check pinFind(rxZeroPadDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxZeroPadNeg, tLabel("hit")).status == sxSat
    check pinFind(rxSign, tLabel("hit")).status == sxSat
    check pinFind(rxSignDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxWidth, tLabel("hit")).status == sxSat
    check pinFind(rxLeft, tLabel("hit")).status == sxSat
    check pinFind(rxCenter, tLabel("hit")).status == sxSat
    check symexFind(rxCenterWide, tLabel("hit")).status != sxUnsat
    check pinFind(rxFill, tLabel("hit")).status == sxSat
