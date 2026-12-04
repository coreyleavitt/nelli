## RFC-0016 PRC-STRLIB-f (W-41f): `fmt` of an integer in binary and octal
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`). The before/after of each routine is in the W-41f row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-f binoct: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 758

proc rxBin(x: int8) =
  if fmt"{x:#b}" == "0b101": symexTarget("hit")
proc rxBinDead(x: int8) =
  if fmt"{x:#b}" == "0b101" and x != 5: symexTarget("hit")
const bin63 = "1" & repeat('0', 63)
proc rxBinWide(x: int) =
  if fmt"{x:b}" == "-" & bin63: symexTarget("hit")
proc rxBinNoPositive(x: int) =
  if fmt"{x:b}" == bin63: symexTarget("hit")
proc rxBinWideU(x: uint64) =
  if fmt"{x:b}" == bin63: symexTarget("hit")
proc rxOct(x: int) =
  if fmt"{x:o}" == "52": symexTarget("hit")
proc rxOctDead(x: int) =
  if fmt"{x:o}" == "52" and x != 42: symexTarget("hit")
proc rxOct8(x: int) =
  if fmt"{x:o}" == "8": symexTarget("hit")
proc rxLen(x: int) =
  if fmt"{x:x}".len == 17: symexTarget("hit")
proc rxLenDead(x: int) =
  if fmt"{x:x}".len == 18: symexTarget("hit")

suite "PRC-STRLIB-f: fmt of an integer in a radix other than 10":
  test "binary and octal":
    check pinFind(rxBin, tLabel("hit")).status == sxSat
    check pinFind(rxBinDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxBinWide, tLabel("hit")).status == sxSat
    check pinFind(rxBinNoPositive, tLabel("hit")).status == sxUnsat
    check pinFind(rxBinWideU, tLabel("hit")).status == sxSat
    check pinFind(rxOct, tLabel("hit")).status == sxSat
    check pinFind(rxOctDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxOct8, tLabel("hit")).status == sxUnsat
  test "the length of a radix render":
    check pinFind(rxLen, tLabel("hit")).status == sxSat
    check pinFind(rxLenDead, tLabel("hit")).status == sxUnsat
