## RFC-0016 PRC-STRLIB-f (W-41f): `fmt` fields of integers in one query. Each
## shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`). The before/after of each routine is in the W-41f row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-f fmt: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 577

proc wdFmt32(x, y: int32) =
  if fmt"{x:12}:{y:<12}|" == "  1234567890:-5          |": symexTarget("hit")
proc wdFmt32Dead(x, y: int32) =
  if fmt"{x:12}:{y:<12}|" == "  1234567890:-5          |" and y != -5:
    symexTarget("hit")
proc wdFmt64(x, y: int) =
  if fmt"{x:4}:{y:<4}|" == "  12:-5  |": symexTarget("hit")
proc wdFmt64Dead(x, y: int) =
  if fmt"{x:4}:{y:<4}|" == "  12:-5  |" and x != 12: symexTarget("hit")
proc wdThree(x, y, z: int) =
  if fmt"{x},{y},{z}" == "1,-2,300": symexTarget("hit")
proc wdThreeDead(x, y, z: int) =
  if fmt"{x},{y},{z}" == "1,-2,300" and y != -2: symexTarget("hit")
proc wdZeroPad(x, y: int) =
  if fmt"{x:05}/{y:+}" == "00042/+7": symexTarget("hit")
proc wdCenter(x, y: int8) =
  if fmt"{x:^7}|{y:*^5}" == "  -42  |*17**": symexTarget("hit")
proc wdLen(x, y: int) =
  if fmt"{x:3}:{y:3}".len == 7 and x < -99 and y < -99: symexTarget("hit")
proc wdLenDead(x, y: int) =
  if fmt"{x:3}:{y:3}".len == 7 and x > 0 and x < 100 and y > 0 and y < 100:
    symexTarget("hit")

suite "PRC-STRLIB-f fmt: two or three integer fields in one query":
  test "width and alignment over two fields":
    check pinFind(wdFmt32, tLabel("hit")).status == sxSat
    check pinFind(wdFmt32Dead, tLabel("hit")).status == sxUnsat
    check pinFind(wdFmt64, tLabel("hit")).status == sxSat
    check pinFind(wdFmt64Dead, tLabel("hit")).status == sxUnsat
  test "three fields, a zero pad, a sign, a centre":
    check pinFind(wdThree, tLabel("hit")).status == sxSat
    check pinFind(wdThreeDead, tLabel("hit")).status == sxUnsat
    check pinFind(wdZeroPad, tLabel("hit")).status == sxSat
    check pinFind(wdCenter, tLabel("hit")).status == sxSat
  test "lengths":
    check pinFind(wdLen, tLabel("hit")).status == sxUnsat
    check pinFind(wdLenDead, tLabel("hit")).status == sxSat
