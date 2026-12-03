## RFC-0016 W-36j: the remainder of W-36i.
## (1) A seq of `string` by `cmp` stays walked: the rank model was built
## and measured, and left the length-2 witness the walked body finds
## `sxUnknown` (W-36k); declined by name at a symbolic length.
## (2) `isSorted` over a seq of a float by `cmp`: the adjacent loop is exact
## for any comparator; transitivity is asserted only where no NaN can sit
## (Ascending: a sorted seq of length 2 or more holds none; Descending:
## `[1, NaN, 2]` is sorted). `sort`/`sorted` of a float stays walked (a
## NaN's place is the merge's): declined by name at a symbolic length.
## (3) A key comparator `cmp(f(x), f(y))` over `int`, `f` the parameter under
## `mod`/`div` by literals other than 0 and -1: a total preorder, sorted
## stably by the rank model.
## (4) `formatFloat` with a `decimalSep` that is not a literal stays
## declined by name: the text at `.` under `replace` left both polarities
## `sxUnknown` (W-36k).
## Every verdict is pinned natively (`pinFind`) with a twin of the other
## polarity; what stays declined is pinned by name (W-36k).
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36j: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 722

# ---- (1) strings: still walked (W-36k) ------------------------------------
proc ss1(s: seq[string]) =
  if s.len >= 2 and isSorted(s) and s[0] > s[1]: symexTarget("hit")
proc ss1s(s: seq[string]) =
  if s.len >= 2 and isSorted(s) and s[0] < s[1]: symexTarget("hit")

suite "W-36j (1): a seq of strings by cmp (declined by name, W-36k)":
  test "the walked body finds a witness, a proof meets the unwind bound":
    check pinFind(ss1s, tLabel("hit")).status == sxSat
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(ss1, c, beBudgetExhausted, needle = "maxLoopUnwind")

# ---- (2) floats ------------------------------------------------------------
proc fs1(s: seq[float]) =
  if s.len >= 3 and isSorted(s) and s[0] > s[s.len - 1]: symexTarget("hit")
proc fs1s(s: seq[float]) =
  if s.len >= 3 and isSorted(s) and s[0] < s[s.len - 1]: symexTarget("hit")
# Descending: a NaN passes every pair, so the ends need not be ordered
proc fs2(s: seq[float]) =
  if s.len == 3 and isSorted(s, Descending) and s[0] < s[2]:
    symexTarget("hit")
proc fs2d(s: seq[float]) =
  if s.len == 2 and isSorted(s, Descending) and s[0] < s[1]:
    symexTarget("hit")
# a single NaN is sorted
proc fs3(s: seq[float]) =
  if s.len == 1 and not isSorted(s): symexTarget("hit")
proc fs3s(s: seq[float]) =
  if s.len == 2 and not isSorted(s) and s[0] < 5.0 and s[1] < 5.0:
    symexTarget("hit")
proc fs4(s: seq[float]) =
  # walked: declined at the loop unwind (W-36k)
  let t = sorted(s)
  if t.len > 1 and t[0] > t[1]: symexTarget("hit")

suite "W-36j (2): a seq of floats":
  test "isSorted":
    check pinFind(fs1, tLabel("hit")).status == sxUnsat
    check pinFind(fs1s, tLabel("hit")).status == sxSat
    check pinFind(fs2, tLabel("hit")).status == sxSat
    check pinFind(fs2d, tLabel("hit")).status == sxUnsat
    check pinFind(fs3, tLabel("hit")).status == sxUnsat
    check pinFind(fs3s, tLabel("hit")).status == sxSat
  test "sorted of a float at a symbolic length declines by name (W-36k)":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(fs4, c, beBudgetExhausted, needle = "maxLoopUnwind")

# ---- (3) a key comparator --------------------------------------------------
proc k1(s: seq[int]) =
  var t = s
  t.sort(proc (x, y: int): int = cmp(x mod 10, y mod 10))
  if t.len > 1 and t[0] mod 10 > t[1] mod 10: symexTarget("hit")
proc k1s(s: seq[int]) =
  var t = s
  t.sort(proc (x, y: int): int = cmp(x mod 10, y mod 10))
  if t.len > 1 and t[0] == 3: symexTarget("hit")
# stable: equal keys keep their input order
proc k2(a: int) =
  let t = sorted(@[13, a, 3], proc (x, y: int): int = cmp(x mod 10, y mod 10))
  if a == 23 and t[1] != 23: symexTarget("hit")
proc k2s(a: int) =
  let t = sorted(@[13, a, 3], proc (x, y: int): int = cmp(x mod 10, y mod 10))
  if a == 22 and t[0] == 22: symexTarget("hit")
proc k3(s: seq[int]) =
  let t = sorted(s, proc (x, y: int): int = cmp(y div 10, x div 10))
  if s.len >= 2 and t[0] div 10 < t[t.len - 1] div 10: symexTarget("hit")
proc k3s(s: seq[int]) =
  let t = sorted(s, proc (x, y: int): int = cmp(y div 10, x div 10))
  if s.len == 2 and t[0] == 30 and t[1] == 5: symexTarget("hit")
proc k4(s: seq[int]) =
  if s.len >= 3 and isSorted(s, proc (x, y: int): int = cmp(x mod 10, y mod 10)) and
     s[0] mod 10 > s[2] mod 10: symexTarget("hit")
proc k4s(s: seq[int]) =
  if s.len >= 3 and isSorted(s, proc (x, y: int): int = cmp(x mod 10, y mod 10)) and
     s[0] > s[2]: symexTarget("hit")
# a negative dividend: `mod` truncates (-7 mod 10 == -7 sorts first)
proc k5(a: int) =
  let t = sorted(@[5, a], proc (x, y: int): int = cmp(x mod 10, y mod 10))
  if a == -7 and t[0] != -7: symexTarget("hit")
proc k5s(a: int) =
  let t = sorted(@[5, a], proc (x, y: int): int = cmp(x mod 10, y mod 10))
  if a < 0 and t[0] == a: symexTarget("hit")

suite "W-36j (3): a key comparator over int":
  test "sort and sorted":
    check pinFind(k1, tLabel("hit")).status == sxUnsat
    check pinFind(k1s, tLabel("hit")).status == sxSat
    check pinFind(k2, tLabel("hit")).status == sxUnsat
    check pinFind(k2s, tLabel("hit")).status == sxSat
    check pinFind(k3, tLabel("hit")).status == sxUnsat
    check pinFind(k3s, tLabel("hit")).status == sxSat
    check pinFind(k5, tLabel("hit")).status == sxUnsat
    check pinFind(k5s, tLabel("hit")).status == sxSat
  test "isSorted":
    check pinFind(k4, tLabel("hit")).status == sxUnsat
    check pinFind(k4s, tLabel("hit")).status == sxSat

# ---- (4) formatFloat's decimalSep: still declined by name (W-36k) ---------
proc d2(x: float; c: char) =
  if x == 0.5 and formatFloat(x, ffDecimal, 2, c) == "0x50":
    symexTarget("hit")

suite "W-36j (4): formatFloat with a decimalSep that is not a literal":
  test "declines by name (W-36k)":
    let c = cellKey(axStdlibBody, "strutils.formatFloat/window")
    pinDecline(d2, c, feUnsupportedOp, needle = "decimalSep")
