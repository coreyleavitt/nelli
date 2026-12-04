## RFC-0016 W-36n: the remainder of W-36m.
## (1) `sort`/`sorted`/`isSorted` of a seq of tuples by `cmp`. `system.cmp[T]`
## is `==` then `<`, and a tuple's `<` is lexicographic over the fields'
## `cmp` (measured natively below: a NaN field's `cmp` is 1 both ways, so it
## decides `false` for `<` either way round and the later fields are never
## read: `cmp((NaN, 1), (NaN, 2)) == cmp((NaN, 2), (NaN, 1)) == 1`). The rank
## model composes the field comparisons that way; with no NaN in a float
## field it is a total
## preorder (`-0.0` ties `0.0`), so the model is exact at any length. A
## float field follows W-36m's split: the NaN arm walks the library body
## where the length is one value on the path and declines by name
## (`algorithm.sort/symbolicLength`, feUnsupportedOp) elsewhere. The
## comparator's instance bodies (`cmp[T]` -> the tuple `==`/`<`) are read
## first: a routine outside `system` there (a user overload) is walked.
## Every verdict is pinned natively (`pinFind`) with a twin of the other
## polarity; the native behaviour each model rests on is checked first.
import std/[unittest, strutils, algorithm, math]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36n: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 755

# ---- (1) a seq of int tuples by cmp, any length ------------------------------
proc tu1(s: seq[(int, int)]) =
  let t = sorted(s)
  if t.len >= 2 and t[0][0] > t[1][0]: symexTarget("hit")
proc tu1s(s: seq[(int, int)]) =
  let t = sorted(s)
  if t.len >= 2 and t[0][0] < t[1][0]: symexTarget("hit")
# the second field decides on a tie of the first
proc tu2(s: seq[(int, int)]) =
  let t = sorted(s)
  if t.len >= 2 and t[0][0] == t[1][0] and t[0][1] > t[1][1]:
    symexTarget("hit")
proc tu2s(s: seq[(int, int)]) =
  let t = sorted(s)
  if t.len >= 2 and t[0][0] == t[1][0] and t[0][1] < t[1][1]:
    symexTarget("hit")
# in place, descending
proc tu3(s: seq[(int, int)]) =
  var t = s
  t.sort(Descending)
  if t.len >= 2 and t[0][0] < t[t.len - 1][0]: symexTarget("hit")
proc tu3s(s: seq[(int, int)]) =
  var t = s
  t.sort(Descending)
  if t.len >= 2 and t[0][0] > t[t.len - 1][0]: symexTarget("hit")
proc tu4(s: seq[(int, int)]) =
  if s.len >= 2 and isSorted(s) and s[0][0] > s[1][0]: symexTarget("hit")
proc tu4s(s: seq[(int, int)]) =
  if s.len >= 2 and isSorted(s) and s[0][0] < s[1][0]: symexTarget("hit")
# a concrete pair: the sorted text is the native one
proc tu5(a: int) =
  let t = sorted(@[(a, 2), (1, 5), (a, 1)])
  if a == 1 and t[0] == (1, 1) and t[2] == (1, 5): symexTarget("hit")
proc tu5s(a: int) =
  let t = sorted(@[(a, 2), (1, 5), (a, 1)])
  if a == 1 and t[0] == (1, 1) and t[2] == (1, 2): symexTarget("hit")
# a string field: the order step is `str.<=` both ways (`orderChain`), so
# the refutation is exact at a free length
proc tus1(s: seq[(string, int)]) =
  let t = sorted(s)
  if t.len >= 2 and t[0][0] > t[1][0]: symexTarget("hit")
# its witness runs out of `seqQueryRLimit` (a budget, named; W-36o)
proc tus1s(s: seq[(string, int)]) =
  let t = sorted(s)
  if t.len >= 2 and t[0][0] < t[1][0]: symexTarget("hit")
# ---- (1b) a float field: W-36m's split ---------------------------------------
# off the NaN path at a free length: a witness is the model's
proc tf1(s: seq[(float, int)]) =
  let t = sorted(s)
  if t.len >= 2 and t[0][0] < t[1][0]: symexTarget("hit")
# no NaN at length 3: the order refutes
proc tf1u(s: seq[(float, int)]) =
  if s.len == 3 and s[0][0] == s[0][0] and s[1][0] == s[1][0] and
     s[2][0] == s[2][0]:
    let t = sorted(s)
    if t[0][0] > t[1][0] or t[1][0] > t[2][0]: symexTarget("hit")
# on the NaN path at a fixed length the library body is walked, its
# `cmp[T]` reaching the tuple `<` (W-36n: `parseOrderTupleCmp`; it degraded
# through `cmpBV`, sxUnknown). Measured natively: a NaN-led pair's `cmp` is
# 1 both ways, so the merge takes the right run first and two elements
# swap whatever their second fields hold
proc tn1(s: seq[(float, int)]) =
  if s.len == 2 and s[0][0].isNaN and s[1][0].isNaN and s[0][1] > s[1][1]:
    let t = sorted(s)
    if t[0][1] > t[1][1]: symexTarget("hit")
proc tn1s(s: seq[(float, int)]) =
  if s.len == 2 and s[0][0].isNaN and s[1][0].isNaN and s[0][1] > s[1][1]:
    let t = sorted(s)
    if t[0][1] < t[1][1]: symexTarget("hit")
# a NaN before a number: they swap too
proc tn2(s: seq[(float, int)]) =
  if s.len == 2 and s[0][0].isNaN and s[1][0] == 1.0 and s[0][1] == s[1][1]:
    var t = s
    t.sort()
    if t[0][0].isNaN: symexTarget("hit")
proc tn2s(s: seq[(float, int)]) =
  if s.len == 2 and s[0][0].isNaN and s[1][0] == 1.0 and s[0][1] == s[1][1]:
    var t = s
    t.sort()
    if t[1][0].isNaN: symexTarget("hit")
# length 3: `[(NaN, 2), (1.0, 1), (NaN, 1)]` sorts to `[(NaN, 1), (1.0, 1),
# (NaN, 2)]` (measured): the NaNs trade places around the number
proc tn3(s: seq[(float, int)]) =
  if s.len == 3 and s[0][0].isNaN and s[1][0] == 1.0 and s[2][0].isNaN and
     s[0][1] == 2 and s[1][1] == 1 and s[2][1] == 1:
    let t = sorted(s)
    if t[0][1] == 1 and t[1][0] == 1.0 and t[2][1] == 2: symexTarget("hit")
proc tn3s(s: seq[(float, int)]) =
  if s.len == 3 and s[0][0].isNaN and s[1][0] == 1.0 and s[2][0].isNaN and
     s[0][1] == 2 and s[1][1] == 1 and s[2][1] == 1:
    let t = sorted(s)
    if t[0][1] == 2: symexTarget("hit")
# a free length where a NaN may stand: declined by name, not walked
proc td1(s: seq[(float, int)]) =
  let t = sorted(s)
  if t.len > 1 and t[0][0] > t[1][0]: symexTarget("hit")

suite "W-36n (1): a tuple element by cmp":
  test "native: a tuple's cmp is lexicographic over its fields' cmp":
    check cmp((1, 2), (1, 3)) == -1 and cmp((2, 0), (1, 9)) == 1
    check cmp((1, 2), (1, 2)) == 0
    check cmp((NaN, 1), (NaN, 1)) == 1
    check cmp((NaN, 1), (NaN, 2)) == 1 and cmp((NaN, 2), (NaN, 1)) == 1
    check cmp((1.0, NaN), (1.0, 2.0)) == 1 and cmp((1.0, 2.0), (1.0, NaN)) == 1
    check cmp((-0.0, 1), (0.0, 0)) == 1 and cmp((-0.0, 0), (0.0, 0)) == 0
    var ts = @[(2, 1), (1, 5), (1, 2), (0, 9)]
    ts.sort()
    check ts == @[(0, 9), (1, 2), (1, 5), (2, 1)]
    # off the NaN path a stable sort: `-0.0` ties `0.0`
    let tz = sorted(@[(0.0, 1), (-0.0, 0), (-0.0, 1)])
    check signbit(tz[0][0]) and not signbit(tz[1][0]) and signbit(tz[2][0])
    # on the NaN path the merge's places (`cmp` is 1 both ways)
    let tn = sorted(@[(NaN, 2), (NaN, 1)])
    check tn[0][1] == 1 and tn[1][1] == 2
    let tm = sorted(@[(NaN, 0), (1.0, 0)])
    check tm[0][0] == 1.0 and tm[1][0].isNaN
    let t3 = sorted(@[(NaN, 2), (1.0, 1), (NaN, 1)])
    check t3[0][0].isNaN and t3[0][1] == 1 and t3[1] == (1.0, 1) and
      t3[2][0].isNaN and t3[2][1] == 2
  test "int tuples at any length: exact":
    check pinFind(tu1, tLabel("hit")).status == sxUnsat
    check pinFind(tu1s, tLabel("hit")).status == sxSat
    check pinFind(tu2, tLabel("hit")).status == sxUnsat
    check pinFind(tu2s, tLabel("hit")).status == sxSat
    check pinFind(tu3, tLabel("hit")).status == sxUnsat
    check pinFind(tu3s, tLabel("hit")).status == sxSat
    check pinFind(tu4, tLabel("hit")).status == sxUnsat
    check pinFind(tu4s, tLabel("hit")).status == sxSat
    check pinFind(tu5, tLabel("hit")).status == sxSat
    check pinFind(tu5s, tLabel("hit")).status == sxUnsat
  test "a string field at a free length: the refutation exact, the witness a named budget":
    check pinFind(tus1, tLabel("hit")).status == sxUnsat
    pinDecline(tus1s, cellKey(axBuild, "algorithm.sorted/stringTuple/witness"),
               beSolverUndef, needle = "seqQueryRLimit")
  test "a float field off the NaN path: the model":
    check pinFind(tf1, tLabel("hit")).status == sxSat
    check pinFind(tf1u, tLabel("hit")).status == sxUnsat
  test "a float field on the NaN path at a fixed length: walked, exact":
    check pinFind(tn1, tLabel("hit")).status == sxUnsat
    check pinFind(tn1s, tLabel("hit")).status == sxSat
    check pinFind(tn2, tLabel("hit")).status == sxUnsat
    check pinFind(tn2s, tLabel("hit")).status == sxSat
    check pinFind(tn3, tLabel("hit")).status == sxSat
    check pinFind(tn3s, tLabel("hit")).status == sxUnsat
  test "a float field at a free length: declined by name":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(td1, c, feUnsupportedOp, needle = "a NaN's place")

# ---- (1c) a tuple's own `<`/`<=` (system's, `parseOrderTupleCmp`) -----------
proc tl1(a, b: (int, int)) =
  if a < b and a[0] > b[0]: symexTarget("hit")
proc tl1s(a, b: (int, int)) =
  if a < b and a[0] == b[0] and a[1] < b[1]: symexTarget("hit")
# a NaN first field: `cmp` is 1, so `<` and `<=` are false
proc tl2(a, b: (float, int)) =
  if a[0].isNaN and a <= b: symexTarget("hit")
proc tl2s(a, b: (float, int)) =
  if a[0] == b[0] and a[1] == b[1] and a <= b: symexTarget("hit")
# `>=` is `<=` swapped; a string field is the byte order
proc tl3(a, b: (string, bool)) =
  if a >= b and a[0] < b[0]: symexTarget("hit")
proc tl3s(a, b: (string, bool)) =
  if a > b and a[0] == b[0]: symexTarget("hit")

suite "W-36n (1c): a tuple's `<` and `<=`":
  test "native":
    check (1, 2) < (1, 3) and not ((1, 3) < (1, 2)) and (1, 2) <= (1, 2)
    check not ((NaN, 0) < (1.0, 0)) and not ((1.0, 0) < (NaN, 0))
    check not ((NaN, 0) <= (NaN, 0))
    check ("a", true) > ("a", false) and ("b", false) >= ("ab", true)
  test "exact":
    check pinFind(tl1, tLabel("hit")).status == sxUnsat
    check pinFind(tl1s, tLabel("hit")).status == sxSat
    check pinFind(tl2, tLabel("hit")).status == sxUnsat
    check pinFind(tl2s, tLabel("hit")).status == sxSat
    check pinFind(tl3, tLabel("hit")).status == sxUnsat
    check pinFind(tl3s, tLabel("hit")).status == sxSat

# ---- (2) formatFloat with a `decimalSep` that is a variable -----------------
# the text is `prefix & sep & suffix`, the point its own piece
# (`fmtPointPiece`, `$fgen`'s `:v`); natively C prints at most one `.`
proc ds1(x: float; c: char) =
  if x == 0.5 and c == ',' and formatFloat(x, ffDecimal, 2, c) == "0,50":
    symexTarget("hit")
proc ds1s(x: float; c: char) =
  if x == 0.5 and c == ',' and formatFloat(x, ffDecimal, 2, c) == "0.50":
    symexTarget("hit")
# `%g` (the point term of `$fgen`)
proc ds2(x: float; c: char) =
  if x == 0.5 and formatFloat(x, ffDefault, 0, c) == "0;5": symexTarget("hit")
proc ds2s(x: float; c: char) =
  if x == 0.5 and c == ';' and formatFloat(x, ffDefault, 0, c) == "0.5":
    symexTarget("hit")
# `%e`, and its zero (a literal text split at its point)
proc ds3(x: float; c: char) =
  if x == 1.5 and formatFloat(x, ffScientific, 2, c) == "1_50e+00":
    symexTarget("hit")
proc ds3s(x: float; c: char) =
  if x == 0.0 and formatFloat(x, ffScientific, 1, c) == "0.0e+00" and
     c != '.':
    symexTarget("hit")
# precision 0 keeps the point (`#`); from 2^53 the integer digits
proc ds4(x: float; c: char) =
  if x == 3.0 and c == ',' and formatFloat(x, ffDecimal, 0, c) == "3,":
    symexTarget("hit")
proc ds4s(x: float; c: char) =
  if x == 1e17 and formatFloat(x, ffDecimal, 1, c) == "100000000000000000.0" and
     c != '.':
    symexTarget("hit")
# the separator is free: the solver names it
proc ds5(x: float; c: char) =
  if x == 2.5 and formatFloat(x, ffDecimal, 1, c) == "2x5": symexTarget("hit")
proc ds5s(x: float; c: char) =
  if x == 2.5 and formatFloat(x, ffDecimal, 1, c).len != 3: symexTarget("hit")
# another expression still declines by name
proc dd1(x: float; c: char) =
  if formatFloat(x, ffDecimal, 2, succ(c)) == "0x50": symexTarget("hit")

suite "W-36n (2): formatFloat with a variable decimalSep":
  test "native":
    check formatFloat(0.5, ffDecimal, 2, ',') == "0,50"
    check formatFloat(0.5, ffDefault, 0, ';') == "0;5"
    check formatFloat(1.5, ffScientific, 2, '_') == "1_50e+00"
    check formatFloat(0.0, ffScientific, 1, ',') == "0,0e+00"
    check formatFloat(3.0, ffDecimal, 0, ',') == "3,"
    check formatFloat(1e17, ffDecimal, 1, ',') == "100000000000000000,0"
    check formatFloat(2.5, ffDecimal, 1, 'x') == "2x5"
  test "exact":
    check pinFind(ds1, tLabel("hit")).status == sxSat
    check pinFind(ds1s, tLabel("hit")).status == sxUnsat
    check pinFind(ds2, tLabel("hit")).status == sxSat
    check pinFind(ds2s, tLabel("hit")).status == sxUnsat
    check pinFind(ds3, tLabel("hit")).status == sxSat
    check pinFind(ds3s, tLabel("hit")).status == sxUnsat
    check pinFind(ds4, tLabel("hit")).status == sxSat
    check pinFind(ds4s, tLabel("hit")).status == sxUnsat
    check pinFind(ds5, tLabel("hit")).status == sxSat
    check pinFind(ds5s, tLabel("hit")).status == sxUnsat
  test "another separator expression: declined by name":
    let c = cellKey(axStdlibBody, "strutils.formatFloat/window")
    pinDecline(dd1, c, feUnsupportedOp, needle = "decimalSep")
