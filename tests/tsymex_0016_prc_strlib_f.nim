## RFC-0016 PRC-STRLIB-f (W-41f): the string-library remainder W-41e left.
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`) and a decline is pinned by its named cell (`pinDecline`). The
## before/after of each routine is in the W-41f row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-f: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 577

let specCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")

# ---- two 32- or 64-bit integer renders in one query ---------------------------
proc wdPlain32(x, y: int32) =
  if $x & ":" & $y == "1234567890:-5": symexTarget("hit")
proc wdPlain32Dead(x, y: int32) =
  if $x & ":" & $y == "1234567890:-5" and x != 1234567890: symexTarget("hit")
proc wdPlain64(x, y: int) =
  if $x & ":" & $y == "9223372036854775807:-42": symexTarget("hit")
proc wdPlain64Dead(x, y: int) =
  if $x & ":" & $y == "9223372036854775807:-42" and y != -42: symexTarget("hit")
proc wdLow64(x: int) =
  if $x == "-9223372036854775808": symexTarget("hit")
proc wdUnsigned64(x, y: uint64) =
  if $x & "/" & $y == "18446744073709551615/0": symexTarget("hit")

suite "PRC-STRLIB-f: two 32- or 64-bit integer renders in one query":
  test "two int32 renders decide":
    check pinFind(wdPlain32, tLabel("hit")).status == sxSat
    check pinFind(wdPlain32Dead, tLabel("hit")).status == sxUnsat
  test "two int renders decide":
    check pinFind(wdPlain64, tLabel("hit")).status == sxSat
    check pinFind(wdPlain64Dead, tLabel("hit")).status == sxUnsat
    check pinFind(wdLow64, tLabel("hit")).status == sxSat
    check pinFind(wdUnsigned64, tLabel("hit")).status == sxSat
