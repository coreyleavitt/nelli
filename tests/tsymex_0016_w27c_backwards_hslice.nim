## RFC-0016 W-27c: an `HSlice` VALUE with a `BackwardsIndex` bound.
## `^k` is system's `BackwardsIndex(k)`, a `distinct int`; `a .. ^k` is the
## two-field object `HSlice[int, BackwardsIndex](a: a, b: BackwardsIndex(k))`.
## The bound is carried in the value as itself and resolved only where the
## value indexes a receiver: system's `[]` / `[]=` read `s ^^ x.b`, which is
## `s.len - int(x.b)` for a `BackwardsIndex`. Held in a `let` (prefix and
## infix, either bound backwards), indexed (seq and string), read by field,
## passed to a routine, assigned through (`s[r] = t`, splicing), and the
## `..<` form (`succ(^k)`).
## Every slice bound is resolved by its TYPE: a `let b = ^k` read back as a
## bound, and the folded `succ(^1)` literal the `..<` template writes for a
## constant `k`, were read as the index `k` (a wrong window: `s[1 ..< ^1]`
## of a five-element seq was its `1 .. 2`, a false `sxSat` and a false
## `sxUnsat`).
## Native Nim 2.2.10, c and cpp identical (seq `@[1, 2, 3, 4]`, string
## "abcd"): `s[.. ^2]` @[1, 2, 3]; `s[1 .. ^2]` @[2, 3] / "bc"; `^3 .. ^1`
## @[2, 3, 4]; `1 .. ^4` empty; `1 .. ^5` RangeDefect (a negative length);
## `1 .. ^0` IndexDefect (index 4); `^5 .. ^1` IndexDefect (index -1);
## `0 .. ^low(int)` OverflowDefect (`len - k`); `s[1 .. ^2] = @[8]` gives
## @[1, 8, 4], `= @[7, 8, 9]` @[1, 7, 8, 9, 4]; `succ(BackwardsIndex(
## high(int)))` OverflowDefect.
## Every verdict is pinned against the compiled run (`pinFind`), each with a
## refuting twin, on c and cpp.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-27c: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 692

{.push warning[Deprecated]: off.}   # system's prefix `..` is deprecated

proc sl(s: seq[int]; r: HSlice[int, BackwardsIndex]): seq[int] = s[r]

# ---- a value held in a `let`, indexed ----------------------------------------
proc hv1(k: int) =
  let s = @[1, 2, 3, 4]
  let r = .. ^k
  if s[r] == @[1, 2, 3]: symexTarget("hit")
proc hv1d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = @[1, 2, 3, 4]
  let r = .. ^k
  if s[r] == @[1, 2, 3] and k != 2: symexTarget("hit")
proc hv2(k: int) =
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if s[r] == @[2, 3]: symexTarget("hit")
proc hv2d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if s[r] == @[2, 3] and k != 2: symexTarget("hit")
proc hv3(k: int) =
  let s = "abcd"
  let r = 1 .. ^k
  if s[r] == "bc": symexTarget("hit")
proc hv3d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = "abcd"
  let r = 1 .. ^k
  if s[r] == "bc" and k != 2: symexTarget("hit")
proc hv4(k: int) =
  let s = @[1, 2, 3, 4]
  let r = ^k .. ^1
  if s[r] == @[2, 3, 4]: symexTarget("hit")
proc hv4d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = @[1, 2, 3, 4]
  let r = ^k .. ^1
  if s[r] == @[2, 3, 4] and k != 3: symexTarget("hit")
proc hv5(k: int) =     # the same value, two receivers: resolved at each index
  let r = 1 .. ^k
  let s = @[1, 2, 3, 4]
  let t = @[1, 2, 3, 4, 5, 6]
  if s[r] == @[2, 3] and t[r] == @[2, 3, 4, 5]: symexTarget("hit")
proc hv5d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let r = 1 .. ^k
  let s = @[1, 2, 3, 4]
  let t = @[1, 2, 3, 4, 5, 6]
  if s[r] == @[2, 3] and t[r] == @[2, 3]: symexTarget("hit")
proc hv6(k: int) =     # an empty window
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if s[r].len == 0: symexTarget("hit")
proc hv6d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if s[r].len == 0 and k != 4: symexTarget("hit")

# ---- read by field, passed to a routine --------------------------------------
proc fv1(k: int) =
  let r = k .. ^2
  if r.a == 3 and int(r.b) == 2: symexTarget("hit")
proc fv1d(k: int) =     # never resolved early: `r.b` is 2, not `len - 2`
  let r = k .. ^2
  if r.a == 3 and int(r.b) != 2: symexTarget("hit")
proc rv1(k: int) =
  let s = @[1, 2, 3, 4]
  if sl(s, 1 .. ^k) == @[2, 3]: symexTarget("hit")
proc rv1d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = @[1, 2, 3, 4]
  if sl(s, 1 .. ^k) == @[2, 3] and k != 2: symexTarget("hit")

# ---- assigned through ----------------------------------------------------------
proc av1(k: int) =
  var s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  s[r] = @[9]
  if s == @[1, 9, 4]: symexTarget("hit")
proc av1d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  var s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  s[r] = @[9]
  if s == @[1, 9, 4] and k != 2: symexTarget("hit")
proc av2(k: int) =
  var s = "abcd"
  let r = 1 .. ^k
  s[r] = "XYZ"
  if s == "aXYZd": symexTarget("hit")
proc av2d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  var s = "abcd"
  let r = 1 .. ^k
  s[r] = "XYZ"
  if s == "aXYZd" and k != 2: symexTarget("hit")

# ---- the `..<` form ------------------------------------------------------------
proc lv1(k: int) =
  let s = @[1, 2, 3, 4]
  let r = 1 ..< ^k
  if s[r] == @[2, 3]: symexTarget("hit")
proc lv1d(k: int) =
  if k < 0 or k > 3: return   # a window inside the receiver: no raise
  let s = @[1, 2, 3, 4]
  let r = 1 ..< ^k
  if s[r] == @[2, 3] and k != 1: symexTarget("hit")

# ---- a bound resolved by its type, not its spelling ----------------------------
proc tb1(k: int) =
  let s = @[1, 2, 3, 4, 5]
  let b = ^k
  if s[1 .. b] == @[2, 3, 4]: symexTarget("hit")
proc tb1d(k: int) =    # read as the index `k` this was sat at k == 2
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = @[1, 2, 3, 4, 5]
  let b = ^k
  if s[1 .. b] == @[2, 3] and k == 2: symexTarget("hit")
proc tb2(k: int) =
  let s = @[1, 2, 3, 4, 5]
  if s[1 ..< ^1] == @[2, 3, 4] and k == 1: symexTarget("hit")
proc tb2d(k: int) =    # the folded `succ(^1)` literal read as 2
  let s = @[1, 2, 3, 4, 5]
  if s[1 ..< ^1] == @[2, 3] and k == 1: symexTarget("hit")
proc tb3(k: int) =
  let s = "abcde"
  let b = ^k
  if s[1 .. b] == "bcd": symexTarget("hit")
proc tb3d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  let s = "abcde"
  let b = ^k
  if s[1 .. b] == "bc" and k == 2: symexTarget("hit")
proc tb4(k: int) =
  var s = @[1, 2, 3, 4, 5]
  let b = ^k
  s[1 .. b] = @[9]
  if s == @[1, 9, 5]: symexTarget("hit")
proc tb4d(k: int) =
  if k < 1 or k > 4: return   # a window inside the receiver: no raise
  var s = @[1, 2, 3, 4, 5]
  let b = ^k
  s[1 .. b] = @[9]
  if s == @[1, 9, 5] and k != 2: symexTarget("hit")

# ---- the raises ----------------------------------------------------------------
proc xr1(k: int) =     # `1 .. ^0`: index 4 (bounded: a huge window allocates)
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if k >= -2: discard s[r]
proc xr1d(k: int) =
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if k >= 1 and k <= 4: discard s[r]
proc xr2(k: int) =     # `1 .. ^5`: a negative length
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if k >= -2: discard s[r]
proc xr2d(k: int) =
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^k
  if k >= 1 and k <= 4: discard s[r]
proc xr3(k: int) =     # a string, `1 .. ^0`
  let s = "abcd"
  let r = 1 .. ^k
  if k >= -2: discard s[r]
proc xr3d(k: int) =
  let s = "abcd"
  let r = 1 .. ^k
  if k >= 1 and k <= 4: discard s[r]
proc xr4(k: int) =     # `len - k` overflows
  let s = @[1]
  let r = 0 .. ^k
  discard s[r]
proc xr4d(k: int) =
  let s = @[1]
  let r = 0 .. ^k
  if k >= 1 and k <= 2: discard s[r]
proc xr5(k: int) =     # `succ(^k)` steps the int
  let s = @[1]
  let r = 0 ..< ^k
  discard s[r]
proc xr5d(k: int) =   # (the `succ` at the `let` raises for `k == high(int)`)
  if k < 0 or k > 1: return
  let s = @[1]
  let r = 0 ..< ^k
  discard s[r]
{.pop.}

suite "W-27c: an HSlice value with a BackwardsIndex bound":
  test "held in a let, indexed (prefix, infix, both bounds backwards)":
    check pinFind(hv1, tLabel("hit")).status == sxSat
    check pinFind(hv1d, tLabel("hit")).status == sxUnsat
    check pinFind(hv2, tLabel("hit")).status == sxSat
    check pinFind(hv2d, tLabel("hit")).status == sxUnsat
    check pinFind(hv3, tLabel("hit")).status == sxSat
    check pinFind(hv3d, tLabel("hit")).status == sxUnsat
    check pinFind(hv4, tLabel("hit")).status == sxSat
    check pinFind(hv4d, tLabel("hit")).status == sxUnsat
  test "resolved at each index against its own receiver":
    check pinFind(hv5, tLabel("hit")).status == sxSat
    check pinFind(hv5d, tLabel("hit")).status == sxUnsat
  test "an empty window":
    check pinFind(hv6, tLabel("hit")).status == sxSat
    check pinFind(hv6d, tLabel("hit")).status == sxUnsat
  test "read by field: the bound is the BackwardsIndex itself":
    check pinFind(fv1, tLabel("hit")).status == sxSat
    check pinFind(fv1d, tLabel("hit")).status == sxUnsat
  test "passed to a routine":
    check pinFind(rv1, tLabel("hit")).status == sxSat
    check pinFind(rv1d, tLabel("hit")).status == sxUnsat
  test "assigned through (seq and string, a splice)":
    check pinFind(av1, tLabel("hit")).status == sxSat
    check pinFind(av1d, tLabel("hit")).status == sxUnsat
    check pinFind(av2, tLabel("hit")).status == sxSat
    check pinFind(av2d, tLabel("hit")).status == sxUnsat
  test "the `..<` form: `succ(^k)`":
    check pinFind(lv1, tLabel("hit")).status == sxSat
    check pinFind(lv1d, tLabel("hit")).status == sxUnsat

suite "W-27c: a slice bound is resolved by its type":
  test "a held `^k` bound (seq, string, assignment)":
    check pinFind(tb1, tLabel("hit")).status == sxSat
    check pinFind(tb1d, tLabel("hit")).status == sxUnsat
    check pinFind(tb3, tLabel("hit")).status == sxSat
    check pinFind(tb3d, tLabel("hit")).status == sxUnsat
    check pinFind(tb4, tLabel("hit")).status == sxSat
    check pinFind(tb4d, tLabel("hit")).status == sxUnsat
  test "the folded `succ(^1)` of a constant `..< ^1`":
    check pinFind(tb2, tLabel("hit")).status == sxSat
    check pinFind(tb2d, tLabel("hit")).status == sxUnsat

suite "W-27c: the raises match the native run":
  test "IndexDefect past the end (seq, string)":
    check pinFind(xr1, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(xr1d, tRaisedExn("IndexDefect")).status == sxUnsat
    check pinFind(xr3, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(xr3d, tRaisedExn("IndexDefect")).status == sxUnsat
  test "RangeDefect on a negative length":
    check pinFind(xr2, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(xr2d, tRaisedExn("RangeDefect")).status == sxUnsat
  test "OverflowDefect in `len - k` and in `succ`":
    check pinFind(xr4, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinFind(xr4d, tRaisedExn("OverflowDefect")).status == sxUnsat
    check pinFind(xr5, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinFind(xr5d, tRaisedExn("OverflowDefect")).status == sxUnsat
