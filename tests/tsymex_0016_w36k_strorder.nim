## RFC-0016 W-36k: the remainder of W-36j.
## (1) `isSorted`, `sort` and `sorted` over a seq of `string` by `cmp` are
## modelled at any length (`lowerHofOrder`): a string's `cmp` is the byte
## order (`memcmp` of the common prefix, then the length), a total order,
## Z3's `str.<=` under the byte-faithful model. W-36j built the same rank
## model and withdrew it: the witness `s[0] < s[1]` at length 2 went
## `sxUnknown` past the string rlimit. Measured here: the order as `x == y
## or x < y` costs ten times `str.<=`, and the pair lemmas at the adjacent
## model's skolem `k` (vacuous: `k` is read only where `isSorted` is false)
## ran the capped step out; both removed, the witness decides.
## (2) What stays declined, by name (W-36l): `formatFloat` with a
## `decimalSep` that is not a literal and `sorted` of a float at a symbolic
## length (a NaN's place is the merge's). A `cmp(y, x)` lambda over strings,
## walked here, is exact since W-36l.
## Every verdict is pinned natively (`pinFind`) with a twin of the other
## polarity.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36k: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 706

# ---- (1) a seq of strings by cmp -------------------------------------------
proc ss1(s: seq[string]) =
  if s.len >= 2 and isSorted(s) and s[0] > s[1]: symexTarget("hit")
proc ss1s(s: seq[string]) =
  if s.len >= 2 and isSorted(s) and s[0] < s[1]: symexTarget("hit")
# the ends of a sorted seq at a free length
proc ss2(s: seq[string]) =
  if s.len >= 3 and isSorted(s) and s[0] > s[s.len - 1]: symexTarget("hit")
proc ss2s(s: seq[string]) =
  if s.len >= 3 and isSorted(s) and s[0] < s[s.len - 1]: symexTarget("hit")
proc ss3(s: seq[string]) =
  let t = sorted(s)
  if t.len >= 2 and t[0] > t[1]: symexTarget("hit")
proc ss3s(s: seq[string]) =
  let t = sorted(s)
  if t.len >= 2 and t[0] < t[1]: symexTarget("hit")
# a permutation, and a prefix sorts first ("ab" < "b")
proc ss4(s: seq[string]) =
  let t = sorted(s)
  if s.len == 2 and s[0] == "b" and s[1] == "a" and t[0] != "a":
    symexTarget("hit")
proc ss4s(s: seq[string]) =
  let t = sorted(s)
  if s.len == 2 and s[0] == "b" and s[1] == "ab" and t[0] == "ab":
    symexTarget("hit")
proc ss5(s: seq[string]) =
  if s.len >= 2 and isSorted(s, Descending) and s[0] < s[1]: symexTarget("hit")
proc ss5s(s: seq[string]) =
  if s.len >= 2 and isSorted(s, Descending) and s[0] > s[1]: symexTarget("hit")
# in place, and Descending
proc ss6(s: seq[string]) =
  var t = s
  t.sort()
  if t.len >= 2 and t[0] > t[t.len - 1]: symexTarget("hit")
proc ss6s(s: seq[string]) =
  var t = s
  t.sort()
  if t.len >= 2 and t[0] < t[t.len - 1]: symexTarget("hit")
proc ss8(s: seq[string]) =
  let t = sorted(s, Descending)
  if t.len >= 2 and t[0] < t[t.len - 1]: symexTarget("hit")
proc ss8s(s: seq[string]) =
  let t = sorted(s, Descending)
  if t.len >= 2 and t[0] > t[t.len - 1]: symexTarget("hit")
# a string and its prefix are not equal: the shorter sorts first
proc ss7(s: seq[string]) =
  if s.len == 2 and isSorted(s) and s[1].len < s[0].len and
     s[0].startsWith(s[1]): symexTarget("hit")
proc ss7s(s: seq[string]) =
  if s.len == 2 and isSorted(s) and s[0].len < s[1].len and
     s[1].startsWith(s[0]): symexTarget("hit")

suite "W-36k (1): a seq of strings by cmp":
  test "isSorted":
    check pinFind(ss1, tLabel("hit")).status == sxUnsat
    check pinFind(ss1s, tLabel("hit")).status == sxSat
    check pinFind(ss2, tLabel("hit")).status == sxUnsat
    check pinFind(ss2s, tLabel("hit")).status == sxSat
    check pinFind(ss5, tLabel("hit")).status == sxUnsat
    check pinFind(ss5s, tLabel("hit")).status == sxSat
    check pinFind(ss7, tLabel("hit")).status == sxUnsat
    check pinFind(ss7s, tLabel("hit")).status == sxSat
  test "sort and sorted":
    check pinFind(ss3, tLabel("hit")).status == sxUnsat
    check pinFind(ss3s, tLabel("hit")).status == sxSat
    check pinFind(ss4, tLabel("hit")).status == sxUnsat
    check pinFind(ss4s, tLabel("hit")).status == sxSat
    check pinFind(ss6, tLabel("hit")).status == sxUnsat
    check pinFind(ss6s, tLabel("hit")).status == sxSat
    check pinFind(ss8, tLabel("hit")).status == sxUnsat
    check pinFind(ss8s, tLabel("hit")).status == sxSat

# ---- (2) still declined by name (W-36l) ------------------------------------
proc d2(x: float; c: char) =
  if x == 0.5 and formatFloat(x, ffDecimal, 2, c) == "0x50":
    symexTarget("hit")
proc d2s(x: float; c: char) =
  if x == 0.5 and formatFloat(x, ffDecimal, 2, c) == "0x5":
    symexTarget("hit")
# a string comparator lambda: W-36l admits it (its `cmp` is the `memcmp`
# overload, read for its sign alone), exact (`tsymex_0016_w36l_sortrest`)
proc sl1(s: seq[string]) =
  var t = s
  t.sort(proc (x, y: string): int = cmp(y, x))
  if t.len >= 2 and t[0] < t[t.len - 1]: symexTarget("hit")
proc sl1s(s: seq[string]) =
  var t = s
  t.sort(proc (x, y: string): int = cmp(y, x))
  if t.len >= 2 and t[0] > t[t.len - 1]: symexTarget("hit")
proc fs4(s: seq[float]) =
  let t = sorted(s)
  if t.len > 1 and t[0] > t[1]: symexTarget("hit")
proc fs4s(s: seq[float]) =
  let t = sorted(s)
  if t.len > 1 and t[0] < t[1]: symexTarget("hit")

suite "W-36k (2): declined by name (W-36l)":
  test "a decimalSep that is not a literal (W-36n: a variable is exact)":
    # W-36n: the point is its own piece of the text, the separator's byte
    # (`tsymex_0016_w36n_sortsep`); it declined by name here before
    check pinFind(d2, tLabel("hit")).status == sxSat
    check pinFind(d2s, tLabel("hit")).status == sxUnsat
  test "a string comparator lambda at a symbolic length (W-36l: exact)":
    check pinFind(sl1, tLabel("hit")).status == sxUnsat
    check pinFind(sl1s, tLabel("hit")).status == sxSat
  test "sorted of a float at a symbolic length (W-36m: the NaN arm, unwalked)":
    # W-36m: off the NaN path the rank model refutes it; the NaN arm at a
    # free length declines by name without walking the merge (it was
    # `beBudgetExhausted`, the walk's unwind bound); a witness is the model's
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(fs4, c, feUnsupportedOp, needle = "a NaN's place")
    check pinFind(fs4s, tLabel("hit")).status == sxSat
