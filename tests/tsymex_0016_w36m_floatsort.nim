## RFC-0016 W-36m: `sort`/`sorted` of a float by `cmp`.
## Off the NaN path `cmp` is a total preorder (`-0.0 == 0.0`: they tie, and
## the stable merge keeps their input order), which the rank model sorts
## exactly at any length. Where some element is a NaN, `cmp(NaN, x)` and
## `cmp(x, NaN)` are both 1 (measured natively below), and the merge's
## output depends on the values, not only on where the NaNs stand
## (measured over lengths 1..6, every NaN position and every order of the
## rest, `scratchpad/w36m-native-probe.nim`: 54 of 120 placements vary with
## the values, 26 leave the other elements unsorted). No closed form: that
## arm walks the library body where the length is one value on the path
## (exact), and declines by name where it is not
## (`algorithm.sort/symbolicLength`, feUnsupportedOp), without walking.
## Every verdict is pinned (`pinFind`) with a twin of the other polarity;
## the native behaviour each model rests on is checked first.
import std/[unittest, strutils, algorithm, math]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36m: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 727

# ---- (1) a float sort off the NaN path ----------------------------------------
# a free length: a witness is the model's (the NaN arm declines unwalked)
proc fa1(s: seq[float]) =
  let t = sorted(s)
  if t.len >= 3 and t[0] < t[1] and t[1] < t[2]: symexTarget("hit")
proc fa2(s: seq[float]) =
  let t = sorted(s, Descending)
  if t.len >= 2 and t[0] > t[t.len - 1]: symexTarget("hit")
proc fa3(s: seq[float]) =
  var t = s
  t.sort()
  if t.len >= 2 and t[0] < t[t.len - 1]: symexTarget("hit")
# their twins: no element a NaN, the order refutes
proc fa1u(s: seq[float]) =
  if s.len == 3 and s[0] == s[0] and s[1] == s[1] and s[2] == s[2]:
    let t = sorted(s)
    if t[0] > t[1] or t[1] > t[2]: symexTarget("hit")
proc fa2u(s: seq[float]) =
  if s.len == 3 and s[0] == s[0] and s[1] == s[1] and s[2] == s[2]:
    let t = sorted(s, Descending)
    if t[0] < t[2]: symexTarget("hit")
proc fa3u(s: seq[float]) =
  if s.len == 3 and s[0] == s[0] and s[1] == s[1] and s[2] == s[2]:
    var t = s
    t.sort()
    if t[0] > t[2]: symexTarget("hit")
# `-0.0` and `0.0` tie under `cmp`: the stable merge keeps their input order
proc fz1(s: seq[float]) =
  if s.len == 2 and s[0] == 0.0 and not signbit(s[0]) and s[1] == 0.0 and
     signbit(s[1]):
    let t = sorted(s)
    if signbit(t[0]): symexTarget("hit")
proc fz1s(s: seq[float]) =
  if s.len == 2 and s[0] == 0.0 and not signbit(s[0]) and s[1] == 0.0 and
     signbit(s[1]):
    let t = sorted(s)
    if not signbit(t[0]): symexTarget("hit")
proc fz2(s: seq[float]) =
  if s.len == 2 and s[0] == 0.0 and signbit(s[0]) and s[1] == 0.0 and
     not signbit(s[1]):
    var t = s
    t.sort(Descending)
    if not signbit(t[0]): symexTarget("hit")
proc fz2s(s: seq[float]) =
  if s.len == 2 and s[0] == 0.0 and signbit(s[0]) and s[1] == 0.0 and
     not signbit(s[1]):
    var t = s
    t.sort(Descending)
    if signbit(t[0]): symexTarget("hit")

suite "W-36m (1): a float sort off the NaN path":
  test "native: -0.0 ties 0.0, a NaN's place is the merge's":
    let a = sorted(@[0.0, -0.0])
    check not signbit(a[0]) and signbit(a[1])
    let b = sorted(@[-0.0, 0.0])
    check signbit(b[0]) and not signbit(b[1])
    var c = @[-0.0, 0.0]
    c.sort(Descending)
    check signbit(c[0])
    let d = sorted(@[NaN, 1.0])
    check d[0] == 1.0 and d[1].isNaN
  test "a free length: witnesses":
    check pinFind(fa1, tLabel("hit")).status == sxSat
    check pinFind(fa2, tLabel("hit")).status == sxSat
    check pinFind(fa3, tLabel("hit")).status == sxSat
  test "no NaN: refutations":
    check pinFind(fa1u, tLabel("hit")).status == sxUnsat
    check pinFind(fa2u, tLabel("hit")).status == sxUnsat
    check pinFind(fa3u, tLabel("hit")).status == sxUnsat
  test "-0.0 and 0.0 tie, stably":
    check pinFind(fz1, tLabel("hit")).status == sxUnsat
    check pinFind(fz1s, tLabel("hit")).status == sxSat
    check pinFind(fz2, tLabel("hit")).status == sxUnsat
    check pinFind(fz2s, tLabel("hit")).status == sxSat

# ---- (2) the NaN arm ---------------------------------------------------------
# the length one value on the path (`len == 2`): the walked merge, exact
proc fn1(s: seq[float]) =
  if s.len == 2 and s[0].isNaN and s[1] == 1.0:
    let t = sorted(s)
    if t[0] == 1.0: symexTarget("hit")
proc fn1s(s: seq[float]) =
  if s.len == 2 and s[0].isNaN and s[1] == 1.0:
    let t = sorted(s)
    if t[0].isNaN: symexTarget("hit")
# a literal length: the NaN's place depends on the values (3, NaN, 1 sorts
# to 1, NaN, 3; 1, NaN, 3 to 1, 3, NaN)
proc fn2(x: float) =
  let u = @[x, NaN, 1.0]
  let t = sorted(u)
  if x == 3.0 and t[1].isNaN: symexTarget("hit")
proc fn2s(x: float) =
  let u = @[x, NaN, 1.0]
  let t = sorted(u)
  if x == 3.0 and t[2].isNaN: symexTarget("hit")
proc fn3(x: float) =
  var u = @[1.0, NaN, x]
  u.sort()
  if x == 3.0 and u[2].isNaN: symexTarget("hit")
proc fn3s(x: float) =
  var u = @[1.0, NaN, x]
  u.sort()
  if x == 3.0 and u[1].isNaN: symexTarget("hit")
# a free length with a NaN: declined by name, not walked
proc fd1(s: seq[float]) =
  let t = sorted(s)
  if t.len >= 1 and t[0].isNaN: symexTarget("hit")
proc fd2(s: seq[float]) =
  var t = s
  t.sort()
  if t.len > 1 and t[0] > t[1]: symexTarget("hit")

suite "W-36m (2): the NaN arm":
  test "native: cmp is 1 both ways at a NaN; its place is the merge's":
    check cmp(NaN, 1.0) == 1 and cmp(1.0, NaN) == 1 and cmp(NaN, NaN) == 1
    check cmp(float32(NaN), 1'f32) == 1 and cmp(1'f32, float32(NaN)) == 1
    let a = sorted(@[3.0, NaN, 1.0])
    check a[0] == 1.0 and a[1].isNaN and a[2] == 3.0
    let b = sorted(@[1.0, NaN, 3.0])
    check b[0] == 1.0 and b[1] == 3.0 and b[2].isNaN
    let d = sorted(@[NaN, 1.0])
    check d[0] == 1.0 and d[1].isNaN
    # the other elements need not come out sorted
    # (a NaN second of four, the rest some order of 1, 2, 3)
    var unsorted = 0
    for p in [[1.0, 2.0, 3.0], [1.0, 3.0, 2.0], [2.0, 1.0, 3.0],
              [2.0, 3.0, 1.0], [3.0, 1.0, 2.0], [3.0, 2.0, 1.0]]:
      var rest: seq[float]
      for v in sorted(@[p[0], NaN, p[1], p[2]]):
        if not v.isNaN: rest.add v
      if not (rest[0] <= rest[1] and rest[1] <= rest[2]): inc unsorted
    check unsorted > 0
    var f = @[1.0, NaN, 3.0]
    f.sort()
    check f[2].isNaN
  test "the length one value on the path: walked, exact":
    check pinFind(fn1, tLabel("hit")).status == sxSat
    check pinFind(fn1s, tLabel("hit")).status == sxUnsat
  test "a literal length: walked, exact":
    check pinFind(fn2, tLabel("hit")).status == sxSat
    check pinFind(fn2s, tLabel("hit")).status == sxUnsat
    check pinFind(fn3, tLabel("hit")).status == sxSat
    check pinFind(fn3s, tLabel("hit")).status == sxUnsat
  test "a free length with a NaN: declined by name":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(fd1, c, feUnsupportedOp, needle = "a NaN's place")
    pinDecline(fd2, c, feUnsupportedOp, needle = "a NaN's place")
