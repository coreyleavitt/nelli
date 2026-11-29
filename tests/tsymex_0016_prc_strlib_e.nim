## RFC-0016 PRC-STRLIB-e (W-41e): the string-library remainder W-41d left.
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`) and a decline is pinned by its named cell (`pinDecline`). The
## before/after of each routine is in the W-41e row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-e: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 569

# ---- split by a set ---------------------------------------------------------
proc ssCount(s: string) =
  if s.split({' ', ','}).len == 3 and s.len == 4: symexTarget("hit")
proc ssCountDead(s: string) =
  if s.split({' ', ','}).len == 3 and s == "ab": symexTarget("hit")
proc ssPart(s: string) =
  let p = s.split({' ', ','})
  if p.len == 3 and p[2] == "z" and p[0] == "x": symexTarget("hit")
proc ssExact(s: string) =
  if s.split({';', ','}) == @["a", "", "b"]: symexTarget("hit")
proc ssExactDead(s: string) =
  if s.split({';', ','}) == @["a", "", "b"] and s == "a;b": symexTarget("hit")
proc ssEdges(s: string) =
  if s.split({','}) == @["", "a", ""] and s.len == 3: symexTarget("hit")
proc ssEmpty(s: string) =
  if s.split({' ', ','}) == @[""] and s.len == 0: symexTarget("hit")
proc ssNone(s: string) =
  if s.split({' ', ','}).len == 1 and s.len == 3 and s[1] == 'x': symexTarget("hit")
proc ssRange(s: string) =
  let p = s.split({'0' .. '9'})
  if p.len == 2 and p[0] == "a" and p[1] == "b": symexTarget("hit")
proc ssMax(s: string) =
  if s.split({' ', ','}, 1) == @["a", "b,c"]: symexTarget("hit")
proc ssMaxDead(s: string) =
  if s.split({' ', ','}, 1).len == 3: symexTarget("hit")
proc ssSetEq(s: string) =
  if s.split({';', ','}) == @["a", "b"] and s == "a;b": symexTarget("hit")
proc ssSetEq2(s: string) =
  if s.split({';', ','}) == @["a", "b"] and s == "a,b": symexTarget("hit")
proc ssHigh(s: string) =
  if s.split({'\xff', 'a'}) == @["", "b"] and s.len == 2: symexTarget("hit")
# past 6 parts the path is tainted: the model unrolls 6
proc ssMany(s: string) =
  if s.split({' ', ','}).len == 8: symexTarget("hit")
proc ssManyImpossible(s: string) =
  if s.split({' ', ','}).len > 8 and s.len == 4: symexTarget("hit")

suite "PRC-STRLIB-e: split by a set":
  test "up to 6 parts is exact":
    check pinFind(ssCount, tLabel("hit")).status == sxSat
    check pinFind(ssCountDead, tLabel("hit")).status == sxUnsat
    check pinFind(ssPart, tLabel("hit")).status == sxSat
    check pinFind(ssExact, tLabel("hit")).status == sxSat
    check pinFind(ssExactDead, tLabel("hit")).status == sxUnsat
    check pinFind(ssEdges, tLabel("hit")).status == sxSat
    check pinFind(ssEmpty, tLabel("hit")).status == sxSat
    check pinFind(ssNone, tLabel("hit")).status == sxSat
    check pinFind(ssRange, tLabel("hit")).status == sxSat
    check pinFind(ssSetEq, tLabel("hit")).status == sxSat
    check pinFind(ssSetEq2, tLabel("hit")).status == sxSat
    check pinFind(ssHigh, tLabel("hit")).status == sxSat
  test "maxsplit":
    check pinFind(ssMax, tLabel("hit")).status == sxSat
    check pinFind(ssMaxDead, tLabel("hit")).status == sxUnsat
  test "past 6 parts the path is tainted: never an UNSAT":
    check symexFind(ssMany, tLabel("hit")).status != sxUnsat
    check pinFind(ssManyImpossible, tLabel("hit")).status == sxUnsat

# ---- fmt of a bool or an enum with a specifier -------------------------------
type Hue = enum hRed, hGreen, hBlue
proc fbRight(b: bool) =
  if fmt"{b:>6}" == "  true": symexTarget("hit")
proc fbRightDead(b: bool) =
  if fmt"{b:>6}" == "  true" and not b: symexTarget("hit")
proc fbLeft(b: bool) =
  if fmt"{b:<6}|" == "false |": symexTarget("hit")
proc fbLeftDead(b: bool) =
  if fmt"{b:<6}|" == "false |" and b: symexTarget("hit")
proc fbCenter(b: bool) =
  if fmt"{b:*^7}" == "*true**": symexTarget("hit")
proc fbDefault(b: bool) =
  if fmt"{b:6}|" == "true  |": symexTarget("hit")
proc fbWidthLen(b: bool) =
  if fmt"{b:>8}".len == 8 and not b: symexTarget("hit")
proc feRight(e: Hue) =
  if fmt"{e:>8}" == "  hGreen": symexTarget("hit")
proc feLeft(e: Hue) =
  if fmt"{e:<7}|" == "hBlue  |": symexTarget("hit")
proc feLeftDead(e: Hue) =
  if fmt"{e:<7}|" == "hBlue  |" and e != hBlue: symexTarget("hit")
proc feWide(e: Hue) =
  if fmt"{e:>2}" == "hRed": symexTarget("hit")
proc fbPrec(b: bool) =
  if fmt"{b:.1}" == "t": symexTarget("hit")

suite "PRC-STRLIB-e: fmt of a bool or an enum with a specifier":
  test "width, alignment and fill are exact":
    check pinFind(fbRight, tLabel("hit")).status == sxSat
    check pinFind(fbRightDead, tLabel("hit")).status == sxUnsat
    check pinFind(fbLeft, tLabel("hit")).status == sxSat
    check pinFind(fbLeftDead, tLabel("hit")).status == sxUnsat
    check pinFind(fbCenter, tLabel("hit")).status == sxSat
    check pinFind(fbDefault, tLabel("hit")).status == sxSat
    check pinFind(fbWidthLen, tLabel("hit")).status == sxSat
    check pinFind(feRight, tLabel("hit")).status == sxSat
    check pinFind(feLeft, tLabel("hit")).status == sxSat
    check pinFind(feLeftDead, tLabel("hit")).status == sxUnsat
    check pinFind(feWide, tLabel("hit")).status == sxSat
  test "a precision of one still declines by the facet":
    pinDecline(fbPrec, cellKey(axStdlibBody, "strformat.formatValue/specifier"),
               feUnsupportedOp,
               needle = render(cellKey(axStdlibBody, "strformat.formatValue/specifier")))

# ---- splitWhitespace(s, maxsplit) ---------------------------------------------
proc wmCount(s: string) =
  if s.splitWhitespace(1).len == 2 and s.len == 3: symexTarget("hit")
proc wmRest(s: string) =
  if s.splitWhitespace(1) == @["a", "b  c "]: symexTarget("hit")
proc wmRestDead(s: string) =
  if s.splitWhitespace(1) == @["a", "b  c "] and s == "a b  c": symexTarget("hit")
proc wmZero(s: string) =
  if s.splitWhitespace(0) == @["x y "]: symexTarget("hit")
proc wmZeroDead(s: string) =
  if s.splitWhitespace(0) == @["x y "] and s == "x y": symexTarget("hit")
proc wmLead(s: string) =
  if s.splitWhitespace(2) == @["a", "b", "c d"] and s.len == 8: symexTarget("hit")
proc wmBlank(s: string) =
  if s.splitWhitespace(3).len == 0 and s.len == 4: symexTarget("hit")
proc wmBeyond(s: string) =
  if s.splitWhitespace(9).len == 7: symexTarget("hit")
proc wmBeyondImpossible(s: string) =
  if s.splitWhitespace(9).len > 6 and s.len == 4: symexTarget("hit")
proc wmNone(s: string) =
  if s.splitWhitespace(1).len == 3: symexTarget("hit")

suite "PRC-STRLIB-e: splitWhitespace with a maxsplit":
  test "the part numbered maxsplit keeps its trailing whitespace":
    check pinFind(wmCount, tLabel("hit")).status == sxSat
    check pinFind(wmRest, tLabel("hit")).status == sxSat
    check pinFind(wmRestDead, tLabel("hit")).status == sxUnsat
    check pinFind(wmZero, tLabel("hit")).status == sxSat
    check pinFind(wmZeroDead, tLabel("hit")).status == sxUnsat
    check pinFind(wmLead, tLabel("hit")).status == sxSat
    check pinFind(wmBlank, tLabel("hit")).status == sxSat
    check pinFind(wmNone, tLabel("hit")).status == sxUnsat
  test "past 4 parts the path is tainted: never an UNSAT":
    check symexFind(wmBeyond, tLabel("hit")).status != sxUnsat
    check pinFind(wmBeyondImpossible, tLabel("hit")).status == sxUnsat

# ---- fmt of an integer in radix 2, 8 and 16 declines --------------------------
let alignCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")
proc rxHex(x: int) =
  if fmt"{x:x}" == "2a": symexTarget("hit")
proc rxBin(x: int8) =
  if fmt"{x:#b}" == "0b101": symexTarget("hit")

suite "PRC-STRLIB-e: fmt of an integer in a radix other than 10":
  test "declines by the facet (W-41f)":
    pinDecline(rxHex, alignCell, feUnsupportedOp, needle = render(alignCell))
    pinDecline(rxBin, alignCell, feUnsupportedOp, needle = render(alignCell))

# ---- two integer fields in one query -------------------------------------------
proc tfTwo(x, y: int8) =
  if fmt"{x:3}:{y:<3}|" == " 12:-5 |": symexTarget("hit")
proc tfTwoDead(x, y: int8) =
  if fmt"{x:3}:{y:<3}|" == " 12:-5 |" and x != 12: symexTarget("hit")
proc tfPlain(x, y: int8) =
  if $x & ":" & $y == "12:-5": symexTarget("hit")
proc tf16(x, y: int16) =
  if fmt"{x:6}:{y:<6}|" == "-12345:7     |": symexTarget("hit")
proc tfSum(x, y: int8) =
  if fmt"{x:3}:{y:3}".len == 7 and x < -9 and y < -9: symexTarget("hit")
proc tfUnsigned(x, y: uint8) =
  if fmt"{x:4}{y:<4}|" == " 2007   |": symexTarget("hit")

suite "PRC-STRLIB-e: two integer renders in one query":
  test "two int8 and int16 fields decide":
    check pinFind(tfTwo, tLabel("hit")).status == sxSat
    check pinFind(tfTwoDead, tLabel("hit")).status == sxUnsat
    check pinFind(tfPlain, tLabel("hit")).status == sxSat
    check pinFind(tf16, tLabel("hit")).status == sxSat
    check pinFind(tfSum, tLabel("hit")).status == sxSat
    check pinFind(tfUnsigned, tLabel("hit")).status == sxSat
