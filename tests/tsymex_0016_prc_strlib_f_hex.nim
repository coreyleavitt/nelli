## RFC-0016 PRC-STRLIB-f (W-41f): `fmt` of an integer in hex
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`). The before/after of each routine is in the W-41f row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-f hex: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 577

proc rxHex(x: int) =
  if fmt"{x:x}" == "2a": symexTarget("hit")
proc rxHexDead(x: int) =
  if fmt"{x:x}" == "2a" and x != 42: symexTarget("hit")
proc rxHexNeg(x: int) =
  if fmt"{x:x}" == "-7fffffffffffffff": symexTarget("hit")
proc rxHexNegDead(x: int) =
  if fmt"{x:x}" == "-7fffffffffffffff" and x != -9223372036854775807: symexTarget("hit")
proc rxHexLow(x: int) =
  if fmt"{x:x}" == "-8000000000000000": symexTarget("hit")
proc rxHexUpper(x: int) =
  if fmt"{x:X}" == "2A": symexTarget("hit")
proc rxHexUpperDead(x: int) =
  if fmt"{x:X}" == "2a": symexTarget("hit")
proc rxHexLeadZero(x: int) =
  if fmt"{x:x}" == "02a": symexTarget("hit")
proc rxZero(x: uint8) =
  if fmt"{x:x}" == "0": symexTarget("hit")
proc rxUnsigned(x: uint32) =
  if fmt"{x:x}" == "ffffffff": symexTarget("hit")
proc rxInt32(x: int32) =
  if fmt"{x:x}" == "-80000000": symexTarget("hit")
proc rxInt32Dead(x: int32) =
  if fmt"{x:x}" == "80000000": symexTarget("hit")
proc rxTwo(x, y: int) =
  if fmt"{x:x}:{y:X}" == "ff:FF" and x != y: symexTarget("hit")

suite "PRC-STRLIB-f: fmt of an integer in a radix other than 10":
  test "hex":
    check pinFind(rxHex, tLabel("hit")).status == sxSat
    check pinFind(rxHexDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxHexNeg, tLabel("hit")).status == sxSat
    check pinFind(rxHexNegDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxHexLow, tLabel("hit")).status == sxSat
    check pinFind(rxHexUpper, tLabel("hit")).status == sxSat
    check pinFind(rxHexUpperDead, tLabel("hit")).status == sxUnsat
    check pinFind(rxHexLeadZero, tLabel("hit")).status == sxUnsat
    check pinFind(rxUnsigned, tLabel("hit")).status == sxSat
    check pinFind(rxInt32, tLabel("hit")).status == sxSat
    check pinFind(rxInt32Dead, tLabel("hit")).status == sxUnsat
    check pinFind(rxZero, tLabel("hit")).status == sxSat
    check pinFind(rxTwo, tLabel("hit")).status == sxUnsat
