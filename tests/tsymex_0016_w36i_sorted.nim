## RFC-0016 W-36i: `algorithm.isSorted` and `sort`/`sorted` over a seq of
## scalars by `cmp`, at ANY length (a symbolic one included), with no
## quantifier and no unroll (`lowerHofOrder`).
## (1) `isSorted(s)` is the library's adjacent loop as a recursive function
## (`ok(len)`), its negation a skolem index; a refutation over a free length
## takes sortedness lemmas over the pairs of indices the query names (the
## array property fragment's instantiation). It met the loop unwind bound
## (`beBudgetExhausted`).
## (2) `sorted(s)` (and `s.sort()`, `s := sorted(s)`) is `r[i] =
## s[find(i, 0)]`, `find` the inverse of the stable rank; a refutation
## takes the sortedness lemmas and the rank bijection at the named
## indices. A witness and a proof both met the unwind bound.
## Every verdict is pinned natively (`pinFind`) with a twin of the other
## polarity.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36i: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 682

# ---- (1) isSorted ----------------------------------------------------------
proc is1(s: seq[int]) =
  if s.len >= 2 and isSorted(s) and s[0] > s[1]: symexTarget("hit")
proc is1s(s: seq[int]) =
  if s.len >= 2 and isSorted(s) and s[0] < s[1]: symexTarget("hit")
# transitivity: the ends of a sorted seq, no adjacent pair named
proc is2(s: seq[int]) =
  if s.len >= 3 and isSorted(s) and s[0] > s[s.len - 1]: symexTarget("hit")
proc is2s(s: seq[int]) =
  if s.len >= 3 and isSorted(s) and s[0] < s[s.len - 1]: symexTarget("hit")
# a seq of length 0 or 1 is sorted
proc is3(s: seq[int]) =
  if not isSorted(s) and s.len <= 1: symexTarget("hit")
proc is3s(s: seq[int]) =
  if not isSorted(s) and s.len == 3 and s[0] < s[1]: symexTarget("hit")
# a symbolic position
proc is4(s: seq[int]; m: int) =
  if m > 0 and m < s.len - 1 and isSorted(s) and s[m] > s[m + 1]:
    symexTarget("hit")
proc is4s(s: seq[int]; m: int) =
  if m > 0 and m < s.len - 1 and isSorted(s) and s[m] < s[m + 1]:
    symexTarget("hit")
# `Descending`, and a comparator lambda that flips `cmp`
proc is5(s: seq[int]) =
  if s.len >= 2 and isSorted(s, Descending) and s[0] < s[1]:
    symexTarget("hit")
proc is5s(s: seq[int]) =
  if s.len >= 2 and isSorted(s, Descending) and s[0] > s[1]:
    symexTarget("hit")
proc is6(s: seq[int]) =
  if s.len >= 2 and isSorted(s, proc (x, y: int): int = cmp(y, x)) and
     s[0] < s[1]: symexTarget("hit")
proc is6s(s: seq[int]) =
  if s.len >= 2 and isSorted(s, proc (x, y: int): int = cmp(y, x)) and
     s[0] > s[1]: symexTarget("hit")
# bound to a `let`
proc is7(s: seq[int]) =
  let b = isSorted(s)
  if b and s.len >= 2 and s[0] > s[1]: symexTarget("hit")
proc is7s(s: seq[int]) =
  let b = isSorted(s)
  if not b and s.len == 2 and s[0] == 3: symexTarget("hit")
# an unsigned element compares unsigned: 1 < 200 as `uint8`
proc is8(s: seq[uint8]) =
  if s.len == 2 and s[0] == 1 and s[1] == 200 and isSorted(s):
    symexTarget("hit")
proc is8d(s: seq[uint8]) =
  if s.len == 2 and s[0] == 1 and s[1] == 200 and not isSorted(s):
    symexTarget("hit")

suite "W-36i (1): isSorted over any length":
  test "a sorted seq has no descent at a named pair":
    check pinFind(is1, tLabel("hit")).status == sxUnsat
    check pinFind(is1s, tLabel("hit")).status == sxSat
  test "the ends of a sorted seq (transitivity)":
    check pinFind(is2, tLabel("hit")).status == sxUnsat
    check pinFind(is2s, tLabel("hit")).status == sxSat
  test "short seqs are sorted; an unsorted one has a witness":
    check pinFind(is3, tLabel("hit")).status == sxUnsat
    check pinFind(is3s, tLabel("hit")).status == sxSat
  test "a symbolic position":
    check pinFind(is4, tLabel("hit")).status == sxUnsat
    check pinFind(is4s, tLabel("hit")).status == sxSat
  test "Descending and a flipped comparator":
    check pinFind(is5, tLabel("hit")).status == sxUnsat
    check pinFind(is5s, tLabel("hit")).status == sxSat
    check pinFind(is6, tLabel("hit")).status == sxUnsat
    check pinFind(is6s, tLabel("hit")).status == sxSat
  test "bound to a let":
    check pinFind(is7, tLabel("hit")).status == sxUnsat
    check pinFind(is7s, tLabel("hit")).status == sxSat
  test "an unsigned element":
    check pinFind(is8, tLabel("hit")).status == sxSat
    check pinFind(is8d, tLabel("hit")).status == sxUnsat

# ---- (2) sort / sorted -----------------------------------------------------
proc so1(s: seq[int]) =
  var t = s
  t.sort()
  if t.len >= 2 and t[0] > t[1]: symexTarget("hit")
proc so1s(s: seq[int]) =
  var t = s
  t.sort()
  if t.len > 1 and t[0] == 5 and t[1] == 7: symexTarget("hit")
# the multiset: an element of the input bounds the result's last
proc so2(s: seq[int]) =
  let t = sorted(s)
  if s.len > 1 and s[0] == 9 and t[t.len - 1] < 9: symexTarget("hit")
proc so2s(s: seq[int]) =
  let t = sorted(s)
  if s.len > 1 and s[0] == 9 and t[0] < 9: symexTarget("hit")
# the first is the least
proc so3(s: seq[int]) =
  let t = sorted(s)
  if s.len >= 1 and t[0] > s[0]: symexTarget("hit")
proc so3s(s: seq[int]) =
  let t = sorted(s)
  if s.len == 3 and t[0] < s[0] and t[2] == s[0]: symexTarget("hit")
# Descending
proc so4(s: seq[int]) =
  let t = sorted(s, Descending)
  if t.len >= 2 and t[0] < t[1]: symexTarget("hit")
proc so4s(s: seq[int]) =
  let t = sorted(s, Descending)
  if t.len == 2 and t[0] == 7 and t[1] == 5: symexTarget("hit")
# the length is kept
proc so5(s: seq[int]) =
  if sorted(s).len != s.len: symexTarget("hit")
proc so5s(s: seq[int]) =
  if sorted(s).len == s.len and s.len == 4: symexTarget("hit")
# a concrete seq with one symbolic element
proc so6(a: int) =
  let t = sorted(@[3, 1, a])
  if t[0] == a and a > 1: symexTarget("hit")
proc so6s(a: int) =
  let t = sorted(@[3, 1, a])
  if t[0] == a and a < 1: symexTarget("hit")

suite "W-36i (2): sort and sorted over any length":
  test "the result is sorted":
    check pinFind(so1, tLabel("hit")).status == sxUnsat
    check pinFind(so1s, tLabel("hit")).status == sxSat
  test "the result is a permutation":
    check pinFind(so2, tLabel("hit")).status == sxUnsat
    check pinFind(so2s, tLabel("hit")).status == sxSat
    check pinFind(so3, tLabel("hit")).status == sxUnsat
    check pinFind(so3s, tLabel("hit")).status == sxSat
  test "Descending":
    check pinFind(so4, tLabel("hit")).status == sxUnsat
    check pinFind(so4s, tLabel("hit")).status == sxSat
  test "the length is kept":
    check pinFind(so5, tLabel("hit")).status == sxUnsat
    check pinFind(so5s, tLabel("hit")).status == sxSat
  test "a concrete seq with a symbolic element":
    check pinFind(so6, tLabel("hit")).status == sxUnsat
    check pinFind(so6s, tLabel("hit")).status == sxSat
