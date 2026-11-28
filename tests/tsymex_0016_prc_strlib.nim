## RFC-0016 PRC-STRLIB (W-41): the string-library calls beside the string
## theory. Each shape goes through `symexFind`; a definite verdict is pinned
## natively (`pinFind`/`pinExact`) and a decline is pinned by its named cell
## or message (`pinDecline`). The before/after of each routine is in the
## W-41 row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

# ---- contains(s, set[char]) -------------------------------------------------
proc csHit(s: string) =
  if s.contains({'a', 'b'}) and s.len == 1: symexTarget("hit")
proc csDead(s: string) =
  if s.contains({'a', 'b'}) and s == "xyz": symexTarget("hit")
proc csRange(s: string) =
  if s.contains({'0' .. '9'}) and not s.contains('5') and s.len == 2:
    symexTarget("hit")
proc csHigh(s: string) =
  if s.contains({'\xe9'}) and s.len == 1: symexTarget("hit")
proc csEmptyStr(s: string) =
  if not s.contains({'a'}) and s == "": symexTarget("hit")

suite "PRC-STRLIB: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 534

suite "PRC-STRLIB: contains(s, set[char])":
  test "a literal set is exact":
    check pinFind(csHit, tLabel("hit")).status == sxSat
    check pinFind(csDead, tLabel("hit")).status == sxUnsat
    check pinFind(csRange, tLabel("hit")).status == sxSat
    check pinFind(csHigh, tLabel("hit")).status == sxSat
    check pinFind(csEmptyStr, tLabel("hit")).status == sxSat

# ---- split: a literal receiver is folded (Nim's own split), a symbolic one
# ---- declines by its facet ---------------------------------------------------
proc spChar(x: int) =
  if "a,b,,c".split(',') == @["a", "b", "", "c"] and x == 1: symexTarget("hit")
proc spCharDead(x: int) =
  if "a,b,,c".split(',') != @["a", "b", "", "c"] and x == 1: symexTarget("hit")
proc spStr(x: int) =
  if "a, b, c".split(", ") == @["a", "b", "c"] and x == 1: symexTarget("hit")
proc spStrDead(x: int) =
  if "a, b, c".split(", ") != @["a", "b", "c"] and x == 1: symexTarget("hit")
proc spSet(x: int) =
  if "a,b;c".split({',', ';'}) == @["a", "b", "c"] and x == 1:
    symexTarget("hit")
proc spSetDead(x: int) =
  if "a,b;c".split({',', ';'}) != @["a", "b", "c"] and x == 1:
    symexTarget("hit")
proc spMax1(x: int) =
  if "a,b,c".split(',', 1) == @["a", "b,c"] and x == 1: symexTarget("hit")
proc spMax1Dead(x: int) =
  if "a,b,c".split(',', 1) != @["a", "b,c"] and x == 1: symexTarget("hit")
proc spMaxStr(x: int) =
  if "a,b,c".split(",", 1).len == 2 and x == 1: symexTarget("hit")
proc spMaxStrDead(x: int) =
  if "a,b,c".split(",", 1).len != 2 and x == 1: symexTarget("hit")
proc spMax0(x: int) =
  if "a,b".split(',', 0) == @["a,b"] and x == 1: symexTarget("hit")
proc spMax0Dead(x: int) =
  if "a,b".split(',', 0) != @["a,b"] and x == 1: symexTarget("hit")
proc spMaxNeg(x: int) =
  if "a,b,c".split(',', -3).len == 3 and x == 1: symexTarget("hit")
proc spMaxNegDead(x: int) =
  if "a,b,c".split(',', -3).len != 3 and x == 1: symexTarget("hit")
proc spEdges(x: int) =
  if ",a,,".split(',') == @["", "a", "", ""] and x == 1: symexTarget("hit")
proc spEdgesDead(x: int) =
  if ",a,,".split(',') != @["", "a", "", ""] and x == 1: symexTarget("hit")
proc spEmpty(x: int) =
  if "".split(',') == @[""] and x == 1: symexTarget("hit")
proc spEmptyDead(x: int) =
  if "".split(',') != @[""] and x == 1: symexTarget("hit")
proc spEmptySep(x: int) =
  if "abc".split("", 1) == @["abc"] and x == 1: symexTarget("hit")
proc spEmptySepDead(x: int) =
  if "abc".split("", 1) != @["abc"] and x == 1: symexTarget("hit")
proc spLetBound(x: int) =
  let s = "k=v=w"
  if s.split('=', 1) == @["k", "v=w"] and x == 1: symexTarget("hit")
proc spLetBoundDead(x: int) =
  let s = "k=v=w"
  if s.split('=', 1) != @["k", "v=w"] and x == 1: symexTarget("hit")

let splitCell = cellKey(axStdlibBody, "strutils.split/symbolicReceiver")
proc spSymChar(s: string) =
  let p = s.split(',')
  if p.len == 3 and p[1] == "b": symexTarget("hit")
proc spSymStr(s: string) =
  let p = s.split(", ")
  if p.len == 2 and p[0] == "a": symexTarget("hit")
proc spSymSet(s: string) =
  let p = s.split({',', ';'})
  if p.len == 3 and p[2] == "z": symexTarget("hit")
proc spSymMax(s: string) =
  let p = s.split(',', 1)
  if p.len == 2 and p[1] == "b,c": symexTarget("hit")

proc spSymSep(s: string; sep: string) =
  let p = s.split(sep)
  if p.len == 2: symexTarget("hit")
proc spVarSep(x: int) =
  let sep = ", "
  if "a, b".split(sep) == @["a", "b"] and x == 1: symexTarget("hit")
proc spVarSepDead(x: int) =
  let sep = ", "
  if "a, b".split(sep) != @["a", "b"] and x == 1: symexTarget("hit")
proc spVarSepMax(x: int) =
  let sep = ","
  if "a,b,c".split(sep, 1) == @["a", "b,c"] and x == 1: symexTarget("hit")

suite "PRC-STRLIB: split":
  test "a literal receiver, by char, string and set":
    check pinFind(spChar, tLabel("hit")).status == sxSat
    check pinFind(spCharDead, tLabel("hit")).status == sxUnsat
    check pinFind(spStr, tLabel("hit")).status == sxSat
    check pinFind(spStrDead, tLabel("hit")).status == sxUnsat
    check pinFind(spSet, tLabel("hit")).status == sxSat
    check pinFind(spSetDead, tLabel("hit")).status == sxUnsat
  test "maxsplit: positive, zero, negative, with a string separator":
    check pinFind(spMax1, tLabel("hit")).status == sxSat
    check pinFind(spMax1Dead, tLabel("hit")).status == sxUnsat
    check pinFind(spMaxStr, tLabel("hit")).status == sxSat
    check pinFind(spMaxStrDead, tLabel("hit")).status == sxUnsat
    check pinFind(spMax0, tLabel("hit")).status == sxSat
    check pinFind(spMax0Dead, tLabel("hit")).status == sxUnsat
    check pinFind(spMaxNeg, tLabel("hit")).status == sxSat
    check pinFind(spMaxNegDead, tLabel("hit")).status == sxUnsat
  test "separators at the ends, adjacent, empty receiver, empty separator":
    check pinFind(spEdges, tLabel("hit")).status == sxSat
    check pinFind(spEdgesDead, tLabel("hit")).status == sxUnsat
    check pinFind(spEmpty, tLabel("hit")).status == sxSat
    check pinFind(spEmptyDead, tLabel("hit")).status == sxUnsat
    check pinFind(spEmptySep, tLabel("hit")).status == sxSat
    check pinFind(spEmptySepDead, tLabel("hit")).status == sxUnsat
  test "a let-bound literal receiver":
    check pinFind(spLetBound, tLabel("hit")).status == sxSat
    check pinFind(spLetBoundDead, tLabel("hit")).status == sxUnsat
  test "a string separator held in a variable folds with a literal receiver":
    check pinFind(spVarSep, tLabel("hit")).status == sxSat
    check pinFind(spVarSepDead, tLabel("hit")).status == sxUnsat
    check pinFind(spVarSepMax, tLabel("hit")).status == sxSat
  test "a symbolic separator declines by the facet":
    pinDecline(spSymSep, splitCell, seZ3StringIncomplete,
               needle = render(splitCell))
  test "a symbolic receiver declines by the facet":
    pinDecline(spSymChar, splitCell, seZ3StringIncomplete,
               needle = render(splitCell))
    pinDecline(spSymStr, splitCell, seZ3StringIncomplete,
               needle = render(splitCell))
    pinDecline(spSymSet, splitCell, seZ3StringIncomplete,
               needle = render(splitCell))
    pinDecline(spSymMax, splitCell, seZ3StringIncomplete,
               needle = render(splitCell))

# ---- cmp(string, string) ----------------------------------------------------
proc cmpLt(a, b: string) =
  if cmp(a, b) < 0 and a == "b" and b == "c": symexTarget("hit")
proc cmpLtDead(a, b: string) =
  if cmp(a, b) < 0 and a == "c" and b == "b": symexTarget("hit")
proc cmpLe(a, b: string) =
  if cmp(a, b) <= 0 and a == "b" and b == "b": symexTarget("hit")
proc cmpLeDead(a, b: string) =
  if cmp(a, b) <= 0 and a == "c" and b == "b": symexTarget("hit")
proc cmpGt(a, b: string) =
  if cmp(a, b) > 0 and a == "c" and b == "b": symexTarget("hit")
proc cmpGtDead(a, b: string) =
  if cmp(a, b) > 0 and a == "b" and b == "b": symexTarget("hit")
proc cmpGe(a, b: string) =
  if cmp(a, b) >= 0 and a == "b" and b == "b": symexTarget("hit")
proc cmpGeDead(a, b: string) =
  if cmp(a, b) >= 0 and a == "a" and b == "b": symexTarget("hit")
proc cmpEq(a, b: string) =
  if cmp(a, b) == 0 and a == "q": symexTarget("hit")
proc cmpEqDead(a, b: string) =
  if cmp(a, b) == 0 and a == "q" and b != "q": symexTarget("hit")
proc cmpNe(a, b: string) =
  if cmp(a, b) != 0 and a == "q": symexTarget("hit")
proc cmpNeDead(a, b: string) =
  if cmp(a, b) != 0 and a == "q" and b == "q": symexTarget("hit")
proc cmpPrefix(a: string) =
  if cmp(a, "abc") < 0 and a.len == 2 and a[0] == 'a': symexTarget("hit")
proc cmpHigh(a: string) =
  if cmp(a, "\x7f") > 0 and a == "\xe9": symexTarget("hit")
proc cmpHighDead(a: string) =
  if cmp(a, "\x7f") < 0 and a == "\xe9": symexTarget("hit")
proc cmpValue(a, b: string) =
  if cmp(a, b) == 5: symexTarget("hit")
proc cmpLet(a, b: string) =
  let c = cmp(a, b)
  if c < 0: symexTarget("hit")

let cmpCell = cellKey(axStdlibBody, "system.cmp/stringMagnitude")

suite "PRC-STRLIB: cmp on strings":
  test "the sign comparisons are the strings' own":
    check pinFind(cmpLt, tLabel("hit")).status == sxSat
    check pinFind(cmpLtDead, tLabel("hit")).status == sxUnsat
    check pinFind(cmpLe, tLabel("hit")).status == sxSat
    check pinFind(cmpLeDead, tLabel("hit")).status == sxUnsat
    check pinFind(cmpGt, tLabel("hit")).status == sxSat
    check pinFind(cmpGtDead, tLabel("hit")).status == sxUnsat
    check pinFind(cmpGe, tLabel("hit")).status == sxSat
    check pinFind(cmpGeDead, tLabel("hit")).status == sxUnsat
    check pinFind(cmpEq, tLabel("hit")).status == sxSat
    check pinFind(cmpEqDead, tLabel("hit")).status == sxUnsat
    check pinFind(cmpNe, tLabel("hit")).status == sxSat
    check pinFind(cmpNeDead, tLabel("hit")).status == sxUnsat
  test "a prefix sorts first; bytes above 0x7f compare unsigned":
    check pinFind(cmpPrefix, tLabel("hit")).status == sxSat
    check pinFind(cmpHigh, tLabel("hit")).status == sxSat
    check pinFind(cmpHighDead, tLabel("hit")).status == sxUnsat
  test "the magnitude, or a result kept in a variable, declines by the facet":
    pinDecline(cmpValue, cmpCell, feUnsupportedOp, needle = render(cmpCell))
    pinDecline(cmpLet, cmpCell, feUnsupportedOp, needle = render(cmpCell))

# ---- binarySearch -----------------------------------------------------------
proc bsHit(x: int) =
  if binarySearch(@[1, 3, 5, 7], x) == 2: symexTarget("hit")
proc bsHitDead(x: int) =
  if binarySearch(@[1, 3, 5, 7], x) == 2 and x != 5: symexTarget("hit")
proc bsMiss(x: int) =
  if binarySearch(@[1, 3, 5, 7], x) == -1 and x > 3 and x < 5:
    symexTarget("hit")
proc bsMissDead(x: int) =
  if binarySearch(@[1, 3, 5, 7], x) == -1 and x == 3: symexTarget("hit")
proc bsOdd(x: int) =
  if binarySearch(@[2, 4, 6], x) == 1: symexTarget("hit")
proc bsOddDead(x: int) =
  if binarySearch(@[2, 4, 6], x) == 1 and x != 4: symexTarget("hit")
proc bsEmpty(x: int) =
  var e: seq[int]
  if binarySearch(e, x) == -1 and x == 1: symexTarget("hit")
proc bsStr(s: string) =
  if binarySearch(@["a", "c", "e"], s) == 1: symexTarget("hit")
suite "PRC-STRLIB: algorithm.binarySearch":
  test "a literal sorted seq, int key":
    check pinFind(bsHit, tLabel("hit")).status == sxSat
    check pinFind(bsHitDead, tLabel("hit")).status == sxUnsat
    check pinFind(bsMiss, tLabel("hit")).status == sxSat
    check pinFind(bsMissDead, tLabel("hit")).status == sxUnsat
    check pinFind(bsOdd, tLabel("hit")).status == sxSat
    check pinFind(bsOddDead, tLabel("hit")).status == sxUnsat
    check pinFind(bsEmpty, tLabel("hit")).status == sxSat
  test "a string key declines at the closure call (RFC-0005 S8bh), by name":
    pinDecline(bsStr, cellKey(axStdlibBody, "algorithm.binarySearch"),
               feUnsupportedOp, needle = "closure call through `cmp`")

# ---- fmt, & -----------------------------------------------------------------
proc fmtInt(x: int) =
  if fmt"{x}" == "42": symexTarget("hit")
proc fmtIntDead(x: int) =
  if fmt"{x}" == "42" and x != 42: symexTarget("hit")
proc fmtStr(s: string) =
  if fmt"<{s}>" == "<ab>": symexTarget("hit")
proc fmtStrDead(s: string) =
  if fmt"<{s}>" == "<ab>" and s != "ab": symexTarget("hit")
proc ampStr(s: string) =
  if &"<{s}>" == "<ab>": symexTarget("hit")
proc fmtTwo(x: int; s: string) =
  if fmt"{s}={x}" == "n=-3": symexTarget("hit")
proc fmtLen(x: int) =
  if fmt"v{x}".len == 4 and x > 9: symexTarget("hit")

suite "PRC-STRLIB: strformat fmt and &":
  test "an unformatted int or string":
    check pinFind(fmtInt, tLabel("hit")).status == sxSat
    check pinFind(fmtIntDead, tLabel("hit")).status == sxUnsat
    check pinFind(fmtStr, tLabel("hit")).status == sxSat
    check pinFind(fmtStrDead, tLabel("hit")).status == sxUnsat
    check pinFind(ampStr, tLabel("hit")).status == sxSat
    check pinFind(fmtTwo, tLabel("hit")).status == sxSat
    check pinFind(fmtLen, tLabel("hit")).status == sxSat

# ---- parseFloat -------------------------------------------------------------
let pfCell = cellKey(axStdlibBody, "strutils.parseFloat/decimalConversion")
proc pfHit(s: string) =
  if parseFloat(s) == 1.5: symexTarget("hit")

suite "PRC-STRLIB: parseFloat":
  test "declines by the decimal-conversion facet":
    pinDecline(pfHit, pfCell, seUnsupportedStringOp, needle = render(pfCell))

# ---- count, mapIt: already exact, pinned here --------------------------------
proc cntCh(s: string) =
  if s.count('a') == 2 and s.len == 3: symexTarget("hit")
proc cntChDead(s: string) =
  if s.count('a') == 2 and s.len == 1: symexTarget("hit")
proc cntStr(s: string) =
  if s.count("ab") == 2 and s.len == 5: symexTarget("hit")
proc cntStrDead(s: string) =
  if s.count("ab") == 2 and s.len == 3: symexTarget("hit")
proc cntSet(s: string) =
  if s.count({'a', 'b'}) == 2 and s.len == 3: symexTarget("hit")
proc cntSetDead(s: string) =
  if s.count({'a', 'b'}) == 2 and s.len == 1: symexTarget("hit")
proc mapItHit(x: int) =
  if @[x, 2].mapIt(it + 1) == @[5, 3]: symexTarget("hit")
proc mapItDead(x: int) =
  if x > -100 and x < 100 and @[x, 2].mapIt(it + 1) == @[5, 3] and x != 4:
    symexTarget("hit")

suite "PRC-STRLIB: count and mapIt (exact before, pinned)":
  test "count of a char, a string and a set":
    check pinFind(cntCh, tLabel("hit")).status == sxSat
    check pinFind(cntChDead, tLabel("hit")).status == sxUnsat
    check pinFind(cntStr, tLabel("hit")).status == sxSat
    check pinFind(cntStrDead, tLabel("hit")).status == sxUnsat
    check pinFind(cntSet, tLabel("hit")).status == sxSat
    check pinFind(cntSetDead, tLabel("hit")).status == sxUnsat
  test "mapIt":
    check pinFind(mapItHit, tLabel("hit")).status == sxSat
    check pinFind(mapItDead, tLabel("hit")).status == sxUnsat

# ---- strutils.% -------------------------------------------------------------
let pctCell = cellKey(axStdlibBody, "strutils.%/formatString")
proc pctArr(s: string) =
  if "$# $#" % [s, "b"] == "a b": symexTarget("hit")
proc pctOne(s: string) =
  if "x$1" % s == "xa": symexTarget("hit")

suite "PRC-STRLIB: strutils.%":
  test "declines by the format-string facet":
    pinDecline(pctArr, pctCell, feUnsupportedOp, needle = render(pctCell))
    pinDecline(pctOne, pctCell, feUnsupportedOp, needle = render(pctCell))
