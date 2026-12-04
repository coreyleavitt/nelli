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
  test "a float field off the NaN path: the model":
    check pinFind(tf1, tLabel("hit")).status == sxSat
    check pinFind(tf1u, tLabel("hit")).status == sxUnsat
  test "a float field at a free length: declined by name":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(td1, c, feUnsupportedOp, needle = "a NaN's place")
