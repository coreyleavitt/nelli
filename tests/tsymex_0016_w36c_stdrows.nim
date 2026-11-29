## RFC-0016 W-36c: the stdlib rows PRC-STDROWS left that a model reaches.
## `s[a .. b] = t` on a seq (system's `[]=`, indices.nim:150, as the string's:
## an equal-length write, a splice that grows, shrinks or inserts, an
## IndexDefect for a write outside the seq, a named decline for a splice
## outside it); `cmp(a, b)` on strings read only for its sign (`< 1`,
## `<= -1`, `> -1`, `>= 1`, beside the `0` forms), and a named decline for
## every read of its magnitude; `sorted` with the default comparator over a
## concrete-length seq (one wrapper level past the depth budget before).
## `formatFloat` stays declined by name here, and `sort` over a symbolic
## length by `tsymex_0016_prc_stdrows_b` (both W-36d). Every definite verdict is pinned against the compiled run.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
from nelli/smt/errorkind import UbKind
import ./s8cu_helpers

proc ss1(n: int) =
  var s = @[1, 2, 3, 4]
  s[1 .. 2] = @[9, 8]
  if s == @[1, 9, 8, 4] and n == 1: symexTarget("hit")
proc ss1d(x: int) =
  var s = @[1, 2, 3, 4]
  s[1 .. 2] = @[x, 8]
  if s[1] == 9 and x != 9: symexTarget("hit")
proc ss2(n: int) =
  var s = @[1, 2, 3, 4]
  s[1 .. 2] = @[9]
  if s == @[1, 9, 4] and n == 1: symexTarget("hit")
proc ss3(n: int) =
  var s = @[1, 2, 3, 4]
  s[1 .. 1] = @[7, 7, 7]
  if s == @[1, 7, 7, 7, 3, 4] and n == 1: symexTarget("hit")
proc ss4(n: int) =
  var s = @[1, 2, 3, 4]
  s[2 ..< 2] = @[5]
  if s == @[1, 2, 5, 3, 4] and n == 1: symexTarget("hit")
proc ss5(n: int) =
  var s = @[1, 2, 3, 4]
  s[1 .. ^2] = @[7]
  if s == @[1, 7, 4] and n == 1: symexTarget("hit")
proc ss6(x: int) =
  var s = @[1, 2, 3, 4]
  s[1 .. ^2] = @[x, x, x]
  if s == @[1, 5, 5, 5, 4]: symexTarget("hit")
proc ss6d(x: int) =
  var s = @[1, 2, 3, 4]
  s[1 .. ^2] = @[x, x, x]
  if s == @[1, 5, 5, 5, 4] and x != 5: symexTarget("hit")
proc ss7(n: int) =
  var s = @[1, 2, 3, 4]
  s[0 .. 3] = @[]
  if s.len == 0 and n == 1: symexTarget("hit")
proc ss7d(n: int) =
  var s = @[1, 2, 3, 4]
  s[0 .. 3] = @[]
  if s.len == 1 and n == 1: symexTarget("hit")
proc ss8(a: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and a <= 3:
    s[a .. a] = @[0, 0]
    if s.len == 5 and s[a] == 0 and a == 2: symexTarget("hit")
proc ss8d(a: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and a <= 3:
    s[a .. a] = @[0, 0]
    if s.len == 5 and s[a] != 0: symexTarget("hit")
proc ss8o(a: int) =
  var s = @[1, 2, 3, 4]
  s[a .. a] = @[0, 0]
  if s.len == 5 and a < 0: symexTarget("hit")
proc ss9(n: int) =
  var s = @[1, 2, 3]
  s[4 .. 5] = @[8, 9]
  if n == 1: symexTarget("hit")
proc ss10(n: int) =
  var s = @[1, 2, 3]
  s[1 .. 2] = s
  if n == 1: symexTarget("hit")
proc ss11(n: int) =
  var s = @["a", "b", "c"]
  s[0 .. 1] = @["x"]
  if s == @["x", "c"] and n == 1: symexTarget("hit")
proc ss12(n: int) =
  var s = @[1, 2, 3]
  s[5 .. 6] = @[1, 2, 3]
  if n == 1: symexTarget("hit")

proc cs1(a, b: string) =
  if cmp(a, b) < 1 and a == "b" and b == "b": symexTarget("hit")
proc cs1d(a, b: string) =
  if cmp(a, b) < 1 and a == "c" and b == "b": symexTarget("hit")
proc cs2(a, b: string) =
  if cmp(a, b) <= -1 and a == "a" and b == "b": symexTarget("hit")
proc cs2d(a, b: string) =
  if cmp(a, b) <= -1 and a == "b" and b == "b": symexTarget("hit")
proc cs3(a, b: string) =
  if cmp(a, b) > -1 and a == "b" and b == "b": symexTarget("hit")
proc cs3d(a, b: string) =
  if cmp(a, b) > -1 and a == "a" and b == "b": symexTarget("hit")
proc cs4(a, b: string) =
  if cmp(a, b) >= 1 and a == "c" and b == "b": symexTarget("hit")
proc cs4d(a, b: string) =
  if cmp(a, b) >= 1 and a == "b" and b == "b": symexTarget("hit")
proc cs5(a, b: string) =
  if cmp(a, b) > 0 and a.len < b.len: symexTarget("hit")
proc cs5d(a, b: string) =
  if cmp(a, b) > 0 and a == "ab" and b == "abc": symexTarget("hit")
proc cs6(a, b: string) =
  if cmp(a, b) < 0 and a == "\xff" and b == "a": symexTarget("hit")
proc cs7(a, b: string) =
  if 0 > cmp(a, b) and a == "a" and b == "\xff": symexTarget("hit")
proc cs8(a, b: string) =
  if cmp(a, b) != 0 and a == "a" and b == "a": symexTarget("hit")
proc cs9(a, b: string) =
  if -1 < cmp(a, b) and a == "b" and b == "a": symexTarget("hit")
proc cs9d(a, b: string) =
  if -1 < cmp(a, b) and a == "a" and b == "b": symexTarget("hit")
proc cm1(a, b: string) =
  if cmp(a, b) == -1: symexTarget("hit")
proc cm2(a, b: string) =
  if cmp(a, b) == 1 and a == "c" and b == "b": symexTarget("hit")
proc cm3(a, b: string) =
  if cmp(a, b) < -1: symexTarget("hit")
proc cm4(a, b: string) =
  if cmp(a, b) + 1 > 0 and a == "b" and b == "b": symexTarget("hit")
proc cm5(a, b: string) =
  if cmp(a, b) > 1: symexTarget("hit")

proc sd1(n: int) =
  let t = sorted(@[3, 1, 2])
  if t == @[1, 2, 3] and n == 1: symexTarget("hit")
proc sd1d(n: int) =
  let t = sorted(@[3, 1, 2])
  if t == @[3, 1, 2] and n == 1: symexTarget("hit")
proc sd2(a, b, c: int) =
  let t = sorted(@[a, b, c])
  if t[0] == 1 and t[2] == 9: symexTarget("hit")
proc sd2d(a, b, c: int) =
  let t = sorted(@[a, b, c])
  if t[0] > t[1]: symexTarget("hit")
proc sd3(a, b, c: int) =
  let t = sorted(@[a, b, c], SortOrder.Descending)
  if t[0] < t[1]: symexTarget("hit")
proc sd4(n: int) =
  let t = sorted(@["b", "a"])
  if t == @["a", "b"] and n == 1: symexTarget("hit")
proc sd5(a, b: string) =
  let t = sorted(@[a, b])
  if t[0] > t[1]: symexTarget("hit")

proc sd6(n: int) =
  let t = sorted(@[3, 1, 2], proc (a, b: int): int = cmp(b, a))
  if t == @[3, 2, 1] and n == 1: symexTarget("hit")

proc ff1(n: int) =
  if formatFloat(1.5, ffDecimal, 2) == "1.50" and n == 1: symexTarget("hit")

suite "W-36c: seq slice assignment, string cmp sign, sorted":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 591

  test "an equal-length seq slice write":
    check pinFind(ss1, tLabel("hit")).status == sxSat
    check pinFind(ss1d, tLabel("hit")).status == sxUnsat

  test "a seq splice that shrinks, grows and inserts":
    check pinFind(ss2, tLabel("hit")).status == sxSat
    check pinFind(ss3, tLabel("hit")).status == sxSat
    check pinFind(ss4, tLabel("hit")).status == sxSat
    check pinFind(ss7, tLabel("hit")).status == sxSat
    check pinFind(ss7d, tLabel("hit")).status == sxUnsat
    check pinFind(ss11, tLabel("hit")).status == sxSat

  test "a `^k` bound and a symbolic value":
    check pinFind(ss5, tLabel("hit")).status == sxSat
    check pinFind(ss6, tLabel("hit")).status == sxSat
    check pinFind(ss6d, tLabel("hit")).status == sxUnsat

  test "a symbolic position is a bit-vector bound the slice declines (ADR-0027)":
    # in range or not, never a definite verdict: the position is a
    # bit-vector, which `iekSeqSlice` does not take as a bound
    for r in [symexFind(ss8, tLabel("hit")), symexFind(ss8d, tLabel("hit"))]:
      check not r.trusted
      check r.status == sxUnknown
      check not r.errors.named(weInternalWalkerFault)
    # outside the seq the native splice raises or never gets there: no `sxSat`
    check symexFind(ss8o, tLabel("hit")).status != sxSat

  test "a seq assigned to a slice of itself declines by name":
    let r = symexFind(ss10, tLabel("hit"))
    check not r.trusted
    check r.errors.named(feUnsupportedOp)
    check "a slice of itself" in show(r.errors)

  test "an equal-length seq write outside the seq raises IndexDefect":
    check pinFind(ss9, tRaisedExn("IndexDefect")).status == sxRaised

  test "a seq splice outside the seq declines by name":
    let r = symexFind(ss12, tLabel("hit"))
    check not r.trusted
    check r.errors.named(feUnsupportedOp)
    check "a splice slice assignment" in show(r.errors)

  test "system.cmp on strings, read for its sign":
    check pinFind(cs1, tLabel("hit")).status == sxSat
    check pinFind(cs1d, tLabel("hit")).status == sxUnsat
    check pinFind(cs2, tLabel("hit")).status == sxSat
    check pinFind(cs2d, tLabel("hit")).status == sxUnsat
    check pinFind(cs3, tLabel("hit")).status == sxSat
    check pinFind(cs3d, tLabel("hit")).status == sxUnsat
    check pinFind(cs4, tLabel("hit")).status == sxSat
    check pinFind(cs4d, tLabel("hit")).status == sxUnsat
    check pinFind(cs5, tLabel("hit")).status == sxSat
    check pinFind(cs5d, tLabel("hit")).status == sxUnsat
    check pinFind(cs6, tLabel("hit")).status == sxUnsat
    check pinFind(cs7, tLabel("hit")).status == sxSat
    check pinFind(cs8, tLabel("hit")).status == sxUnsat
    check pinFind(cs9, tLabel("hit")).status == sxSat
    check pinFind(cs9d, tLabel("hit")).status == sxUnsat

  test "system.cmp on strings, its magnitude read, declines":
    let c = cellKey(axStdlibBody, "system.cmp/string")
    pinDecline(cm1, c, feUnsupportedOp, needle = render(c))
    pinDecline(cm2, c, feUnsupportedOp, needle = render(c))
    pinDecline(cm3, c, feUnsupportedOp, needle = render(c))
    pinDecline(cm4, c, feUnsupportedOp, needle = render(c))
    pinDecline(cm5, c, feUnsupportedOp, needle = render(c))

  test "algorithm.sorted, the default comparator, concrete length":
    check pinFind(sd1, tLabel("hit")).status == sxSat
    check pinFind(sd1d, tLabel("hit")).status == sxUnsat
    check pinFind(sd2, tLabel("hit")).status == sxSat
    check pinFind(sd2d, tLabel("hit")).status == sxUnsat
    check pinFind(sd3, tLabel("hit")).status == sxUnsat

  test "algorithm.sorted with a closure comparator declines at the call depth":
    let r = symexFind(sd6, tLabel("hit"))
    check not r.trusted
    check r.errors.named(beBudgetExhaustedUnmodelled)

  test "strutils.formatFloat declines at the C library's snprintf":
    let c = cellKey(axStdlibBody, "strutils.formatFloat")
    pinDecline(ff1, c, feOpaqueCallUnmodelled, needle = render(c))
