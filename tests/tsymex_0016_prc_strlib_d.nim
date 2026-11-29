## RFC-0016 PRC-STRLIB-d (W-41d): the string-library remainder W-41c left.
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`) and a decline is pinned by its named cell (`pinDecline`). The
## before/after of each routine is in the W-41d row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-d: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 569

# ---- fmt of an integer with a format specifier ------------------------------
proc fiWidth(x: int) =
  if fmt"{x:5}" == "   42": symexTarget("hit")
proc fiWidthDead(x: int) =
  if fmt"{x:5}" == "   42" and x != 42: symexTarget("hit")
proc fiNeg(x: int) =
  if fmt"{x:5}" == "  -42": symexTarget("hit")
proc fiNegDead(x: int) =
  if fmt"{x:5}" == "  -42" and x > 0: symexTarget("hit")
proc fiWide(x: int) =
  if fmt"{x:3}".len == 5 and x > 9999: symexTarget("hit")
proc fiWideDead(x: int) =
  if fmt"{x:3}".len == 5 and x < 1000 and x > -1000: symexTarget("hit")
proc fiLeft(x: int) =
  if fmt"{x:<5}|" == "42   |": symexTarget("hit")
proc fiCenter(x: int) =
  if fmt"{x:^7}|" == "  42   |": symexTarget("hit")
proc fiFill(x: int) =
  if fmt"{x:*>6}" == "****42": symexTarget("hit")
proc fiFillCenter(x: int) =
  if fmt"{x:*^7}|" == "**-42**|": symexTarget("hit")
proc fiZero(x: int) =
  if fmt"{x:05}" == "-0042": symexTarget("hit")
proc fiZeroDead(x: int) =
  if fmt"{x:05}" == "-0042" and x >= 0: symexTarget("hit")
proc fiZeroPos(x: int) =
  if fmt"{x:05}" == "00042": symexTarget("hit")
proc fiSign(x: int) =
  if fmt"{x:+5}" == "  +42": symexTarget("hit")
proc fiSignDead(x: int) =
  if fmt"{x:+5}" == "  +42" and x < 0: symexTarget("hit")
proc fiSignZero(x: int) =
  if fmt"{x:+05}" == "+0042": symexTarget("hit")
proc fiSpace(x: int) =
  if fmt"{x: 05}" == " 0042": symexTarget("hit")
proc fiType(x: int) =
  if fmt"{x:5d}" == "   42": symexTarget("hit")
proc fiZeroVal(x: int) =
  if fmt"{x:03}" == "000": symexTarget("hit")
proc fiZeroLeft(x: int) =
  if fmt"{x:<05}|" == "-0042|": symexTarget("hit")
proc fiSmall(x: int8) =
  if fmt"{x:4}" == " -12": symexTarget("hit")
proc fiUnsigned(x: uint8) =
  if fmt"{x:4}" == " 200": symexTarget("hit")
proc fiUnsignedDead(x: uint8) =
  if fmt"{x:4}" == " 200" and x != 200: symexTarget("hit")
proc fiRaise(x: int) =
  if fmt"{x:^3}" == "": symexTarget("hit")

suite "PRC-STRLIB-d: fmt of an integer with a specifier":
  test "a width, an alignment, a fill and a sign are exact":
    check pinFind(fiWidth, tLabel("hit")).status == sxSat
    check pinFind(fiWidthDead, tLabel("hit")).status == sxUnsat
    check pinFind(fiNeg, tLabel("hit")).status == sxSat
    check pinFind(fiNegDead, tLabel("hit")).status == sxUnsat
    check pinFind(fiWide, tLabel("hit")).status == sxSat
    check pinFind(fiWideDead, tLabel("hit")).status == sxUnsat
    check pinFind(fiLeft, tLabel("hit")).status == sxSat
    check pinFind(fiCenter, tLabel("hit")).status == sxSat
    check pinFind(fiFill, tLabel("hit")).status == sxSat
    check pinFind(fiFillCenter, tLabel("hit")).status == sxSat
    check pinFind(fiSign, tLabel("hit")).status == sxSat
    check pinFind(fiSignDead, tLabel("hit")).status == sxUnsat
    check pinFind(fiType, tLabel("hit")).status == sxSat
  test "zero padding puts the sign before the zeros":
    check pinFind(fiZero, tLabel("hit")).status == sxSat
    check pinFind(fiZeroDead, tLabel("hit")).status == sxUnsat
    check pinFind(fiZeroPos, tLabel("hit")).status == sxSat
    check pinFind(fiSignZero, tLabel("hit")).status == sxSat
    check pinFind(fiSpace, tLabel("hit")).status == sxSat
    check pinFind(fiZeroVal, tLabel("hit")).status == sxSat
    check pinFind(fiZeroLeft, tLabel("hit")).status == sxSat
  test "narrow and unsigned types":
    check pinFind(fiSmall, tLabel("hit")).status == sxSat
    check pinFind(fiUnsigned, tLabel("hit")).status == sxSat
    check pinFind(fiUnsignedDead, tLabel("hit")).status == sxUnsat

# ---- fmt of a string with an alignment ----------------------------------------
let alignCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")
proc fsRight(s: string) =
  if fmt"{s:>4}" == "  ab": symexTarget("hit")
proc fsRightDead(s: string) =
  if fmt"{s:>4}" == "  ab" and s.len == 2 and s != "ab": symexTarget("hit")
proc fsLeft(s: string) =
  if fmt"{s:<4}|" == "ab  |": symexTarget("hit")
proc fsDefault(s: string) =
  if fmt"{s:4}|" == "ab  |": symexTarget("hit")
proc fsCenter(s: string) =
  if fmt"{s:^5}|" == " ab  |": symexTarget("hit")
proc fsFill(s: string) =
  if fmt"{s:*^5}|" == "*ab**|": symexTarget("hit")
proc fsWide(s: string) =
  if fmt"{s:>2}" == "abcd": symexTarget("hit")
proc fsLen(s: string) =
  if fmt"{s:>8}".len == 8 and s.len == 3: symexTarget("hit")
proc fsLenDead(s: string) =
  if fmt"{s:>8}".len == 9 and s == "abc": symexTarget("hit")
# a byte above 0x7f: the rune count is not the byte count; natively
# `fmt"{u:>4}"` of "h\xc3\xa9" is "  h\xc3\xa9". The path is tainted.
proc fsHigh(s: string) =
  if fmt"{s:>4}" == "  h\xc3\xa9": symexTarget("hit")
proc fsAsciiOnly(s: string) =
  if fmt"{s:>4}" == "  ab" and s.len == 2: symexTarget("hit")
proc fsPrec(s: string) =
  if fmt"{s:.1}" == "a": symexTarget("hit")
proc fiHex(x: int) =
  if fmt"{x:x}" == "2a": symexTarget("hit")

suite "PRC-STRLIB-d: fmt of a string with an alignment":
  test "ASCII padding is exact":
    check pinFind(fsRight, tLabel("hit")).status == sxSat
    check pinFind(fsRightDead, tLabel("hit")).status == sxUnsat
    check pinFind(fsLeft, tLabel("hit")).status == sxSat
    check pinFind(fsDefault, tLabel("hit")).status == sxSat
    check pinFind(fsCenter, tLabel("hit")).status == sxSat
    check pinFind(fsFill, tLabel("hit")).status == sxSat
    check pinFind(fsWide, tLabel("hit")).status == sxSat
    check pinFind(fsLen, tLabel("hit")).status == sxSat
    check pinFind(fsLenDead, tLabel("hit")).status == sxUnsat
  test "a byte above 0x7f taints the path: never an UNSAT":
    # the answer natively is `s = "h\xc3\xa9"`; the fresh count's candidate is
    # replayed, and a refuted one is `sxUnknown`, never `sxUnsat`
    check symexFind(fsHigh, tLabel("hit")).status != sxUnsat
    check pinFind(fsAsciiOnly, tLabel("hit")).status == sxSat
  test "a specifier it does not lower declines by the facet":
    pinDecline(fsPrec, alignCell, feUnsupportedOp, needle = render(alignCell))
    pinDecline(fiHex, alignCell, feUnsupportedOp, needle = render(alignCell))

# ---- splitWhitespace of a symbolic receiver -----------------------------------
proc wsCount(s: string) =
  if s.splitWhitespace().len == 2 and s.len == 5: symexTarget("hit")
proc wsCountDead(s: string) =
  if s.splitWhitespace().len == 2 and s == "  ": symexTarget("hit")
proc wsPart(s: string) =
  let p = s.splitWhitespace()
  if p.len == 3 and p[1] == "b": symexTarget("hit")
proc wsExact(s: string) =
  if s.splitWhitespace() == @["a", "b"] and s.len == 6: symexTarget("hit")
proc wsNone(s: string) =
  if s.splitWhitespace().len == 0 and s.len == 3: symexTarget("hit")
proc wsLead(s: string) =
  if s.splitWhitespace() == @["x"] and s == " \tx\n": symexTarget("hit")
# past 4 parts the path is tainted: the model unrolls 4
proc wsMany(s: string) =
  if s.splitWhitespace().len == 6: symexTarget("hit")
proc wsManyImpossible(s: string) =
  if s.splitWhitespace().len > 5 and s.len == 4: symexTarget("hit")

suite "PRC-STRLIB-d: splitWhitespace of a symbolic receiver":
  test "up to 4 parts is exact":
    check pinFind(wsCount, tLabel("hit")).status == sxSat
    check pinFind(wsCountDead, tLabel("hit")).status == sxUnsat
    check pinFind(wsPart, tLabel("hit")).status == sxSat
    check pinFind(wsExact, tLabel("hit")).status == sxSat
    check pinFind(wsNone, tLabel("hit")).status == sxSat
    check pinFind(wsLead, tLabel("hit")).status == sxSat
  test "past 4 parts the path is tainted: never an UNSAT":
    check symexFind(wsMany, tLabel("hit")).status != sxUnsat
    check pinFind(wsManyImpossible, tLabel("hit")).status == sxUnsat
