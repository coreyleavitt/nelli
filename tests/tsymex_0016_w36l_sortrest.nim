## RFC-0016 W-36l: the remainder of W-36k.
## A comparator lambda over strings whose whole result is `cmp(x, y)` or
## `cmp(y, x)`: the `cmp` it calls is the `memcmp` overload
## (`system.cmp/string`), which `orderModelOp` did not admit (it took the
## generic `system.cmp` alone), so the sort was walked (`beBudgetExhausted`
## at a symbolic length). `sort`, `sorted` and `isSorted` read a comparator
## only for its sign, and the overload's sign is the byte order: modelled by
## `lowerHofOrder` (`str.<=`) as the default comparator is.
## A float `sort`/`sorted`, a tuple element, a variable `decimalSep` and
## other comparators stay declined by name (W-36m; pins in w36k).
## Every verdict is pinned natively (`pinFind`) with a twin of the other
## polarity; the native behaviour the model rests on is checked first.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36l: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 747

# ---- (1) a string comparator lambda ----------------------------------------
proc sl1(s: seq[string]) =
  var t = s
  t.sort(proc (x, y: string): int = cmp(y, x))
  if t.len >= 2 and t[0] < t[t.len - 1]: symexTarget("hit")
proc sl1s(s: seq[string]) =
  var t = s
  t.sort(proc (x, y: string): int = cmp(y, x))
  if t.len >= 2 and t[0] > t[t.len - 1]: symexTarget("hit")
proc sl2(s: seq[string]) =
  let t = sorted(s, proc (x, y: string): int = cmp(x, y))
  if t.len >= 2 and t[0] > t[1]: symexTarget("hit")
proc sl2s(s: seq[string]) =
  let t = sorted(s, proc (x, y: string): int = cmp(x, y))
  if t.len >= 2 and t[0] < t[1]: symexTarget("hit")
proc sl3(s: seq[string]) =
  if s.len >= 2 and isSorted(s, proc (x, y: string): int = cmp(y, x)) and
     s[0] < s[1]: symexTarget("hit")
proc sl3s(s: seq[string]) =
  if s.len >= 2 and isSorted(s, proc (x, y: string): int = cmp(y, x)) and
     s[0] > s[1]: symexTarget("hit")

suite "W-36l (1): a string comparator lambda":
  test "native: the overload's sign is the byte order":
    var t = @["b", "ab", "a", "b"]
    t.sort(proc (x, y: string): int = cmp(y, x))
    check t == @["b", "b", "ab", "a"]
    check sorted(@["b", "ab"], proc (x, y: string): int = cmp(x, y)) ==
      @["ab", "b"]
  test "sort, sorted and isSorted":
    check pinFind(sl1, tLabel("hit")).status == sxUnsat
    check pinFind(sl1s, tLabel("hit")).status == sxSat
    check pinFind(sl2, tLabel("hit")).status == sxUnsat
    check pinFind(sl2s, tLabel("hit")).status == sxSat
    check pinFind(sl3, tLabel("hit")).status == sxUnsat
    check pinFind(sl3s, tLabel("hit")).status == sxSat
