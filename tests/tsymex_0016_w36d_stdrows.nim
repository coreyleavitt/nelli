## RFC-0016 W-36d: the stdlib rows W-36c left.
## `let c = cmp(a, b)` over strings, every later use of `c` a sign read (`c <
## 0`, `0 <= c`, `c == 0`, `c < 1`, ...): `c` is bound to -1, 0 or 1 and each
## read answers as the library's magnitude does; a `let` read for more than
## its sign still declines by `system.cmp/string`. `sorted` and `sort` with a
## closure comparator over a concrete length (the library's `mergeAlt` frame
## is not a level of the user's call chain). `formatFloat` / `formatBiggestFloat`
## are exact since W-36f; `sort` over a symbolic length stays
## declined by name, as does a slice assignment with a symbolic bound
## (ADR-0027). Every definite verdict is pinned against the compiled run.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
from nelli/smt/errorkind import UbKind
import ./s8cu_helpers

proc l1(a, b: string) =
  let c = cmp(a, b)
  if c < 0 and a == "a" and b == "b": symexTarget("hit")
proc l1d(a, b: string) =
  let c = cmp(a, b)
  if c < 0 and a == "b" and b == "a": symexTarget("hit")
proc l2(a, b: string) =
  let c = cmp(a, b)
  if c == 0 and a == "x" and b == "x": symexTarget("hit")
proc l2d(a, b: string) =
  let c = cmp(a, b)
  if c == 0 and a != b: symexTarget("hit")
proc l3(a, b: string) =
  let c = cmp(a, b)
  if c > 0 and a == "ab" and b == "a": symexTarget("hit")
proc l3d(a, b: string) =
  let c = cmp(a, b)
  if c > 0 and a == "a" and b == "ab": symexTarget("hit")
proc l4(a, b: string) =
  let c = cmp(a, b)
  if c <= -1 and a == "a" and b == "b": symexTarget("hit")
proc l4d(a, b: string) =
  let c = cmp(a, b)
  if c >= 1 and c <= -1: symexTarget("hit")
proc l5(a, b: string) =
  let c = cmp(a, b)
  if c < 1 and a == "b" and b == "b": symexTarget("hit")
proc l5d(a, b: string) =
  let c = cmp(a, b)
  if c < 1 and a == "c" and b == "b": symexTarget("hit")
proc l6(a, b: string) =
  let c = cmp(a, b)
  if c != 0:
    if c < 0 and a == "a" and b == "b": symexTarget("hit")
proc l6d(a, b: string) =
  let c = cmp(a, b)
  if c != 0:
    if c < 0 and a == "b" and b == "a": symexTarget("hit")
proc l7(a, b: string) =
  let c = cmp(a, b)
  if 0 > c and a == "\x01" and b == "\xff": symexTarget("hit")
proc l7d(a, b: string) =
  let c = cmp(a, b)
  if 0 > c and a == "\xff" and b == "\x01": symexTarget("hit")
proc m1(a, b: string) =
  let c = cmp(a, b)
  if c == -1: symexTarget("hit")
proc m2(a, b: string) =
  let c = cmp(a, b)
  if c < 0 and c + 1 > 0: symexTarget("hit")
proc m3(a, b: string): int =
  let c = cmp(a, b)
  c
proc m3c(a, b: string) =
  if m3(a, b) < 0 and a == "a" and b == "b": symexTarget("hit")
proc m4(a, b: string) =
  let c = cmp(a, b)
  if c < 0 and c < -1: symexTarget("hit")

proc sc1(n: int) =
  let t = sorted(@[3, 1, 2], proc (a, b: int): int = cmp(b, a))
  if t == @[3, 2, 1] and n == 1: symexTarget("hit")
proc sc1d(n: int) =
  let t = sorted(@[3, 1, 2], proc (a, b: int): int = cmp(b, a))
  if t == @[1, 2, 3] and n == 1: symexTarget("hit")
proc sc2(a, b, c: int) =
  let t = sorted(@[a, b, c], proc (x, y: int): int = cmp(y, x))
  if t[0] == 9 and t[2] == 1: symexTarget("hit")
proc sc2d(a, b, c: int) =
  let t = sorted(@[a, b, c], proc (x, y: int): int = cmp(y, x))
  if t[0] < t[1]: symexTarget("hit")
proc sc3(n: int) =
  var t = @[3, 1, 2]
  t.sort(proc (a, b: int): int = cmp(b, a))
  if t == @[3, 2, 1] and n == 1: symexTarget("hit")
proc sc3d(n: int) =
  var t = @[3, 1, 2]
  t.sort(proc (a, b: int): int = cmp(b, a))
  if t == @[1, 2, 3] and n == 1: symexTarget("hit")
proc sc4(n: int) =
  let t = sorted(@["b", "c", "a"], proc (x, y: string): int = cmp(y, x))
  if t == @["c", "b", "a"] and n == 1: symexTarget("hit")
proc sc4d(n: int) =
  let t = sorted(@["b", "c", "a"], proc (x, y: string): int = cmp(y, x))
  if t == @["a", "b", "c"] and n == 1: symexTarget("hit")
proc sc5(a, b: int) =
  let t = sorted(@[a, b], proc (x, y: int): int = cmp(x, y), Descending)
  if t[0] == 4 and t[1] == 2: symexTarget("hit")
proc sc5d(a, b: int) =
  let t = sorted(@[a, b], proc (x, y: int): int = cmp(x, y), Descending)
  if t[0] < t[1]: symexTarget("hit")

proc ys1(s: seq[int]) =
  var t = s
  t.sort()
  if t.len > 1 and t[0] > t[1]: symexTarget("hit")
proc ys2(s: seq[int]) =
  var t = s
  t.sort()
  if t.len > 1 and t[0] == 5 and t[1] == 7: symexTarget("hit")

proc ff1(n: int) =
  if formatFloat(1.5, ffDecimal, 2) == "1.50" and n == 1: symexTarget("hit")
proc ff2(x: float) =
  if formatFloat(x, ffDecimal, 1) == "2.5": symexTarget("hit")
proc ff1d(n: int) =
  if formatFloat(1.5, ffDecimal, 2) == "1.5" and n == 1: symexTarget("hit")
proc ff3(n: int) =
  if formatBiggestFloat(1.5, ffDecimal, 2) == "1.50" and n == 1:
    symexTarget("hit")

proc sl1(a: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and a <= 3:
    s[a .. a] = @[0, 0]
    if s.len == 5 and s[a] != 0: symexTarget("hit")

suite "W-36d: cmp let, sorted with a closure, sort, formatFloat":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 595

  test "a let of cmp on strings, read only for its sign, is exact":
    check pinFind(l1, tLabel("hit")).status == sxSat
    check pinFind(l1d, tLabel("hit")).status == sxUnsat
    check pinFind(l2, tLabel("hit")).status == sxSat
    check pinFind(l2d, tLabel("hit")).status == sxUnsat
    check pinFind(l3, tLabel("hit")).status == sxSat
    check pinFind(l3d, tLabel("hit")).status == sxUnsat
    check pinFind(l4, tLabel("hit")).status == sxSat
    check pinFind(l4d, tLabel("hit")).status == sxUnsat
    check pinFind(l5, tLabel("hit")).status == sxSat
    check pinFind(l5d, tLabel("hit")).status == sxUnsat
    check pinFind(l6, tLabel("hit")).status == sxSat
    check pinFind(l6d, tLabel("hit")).status == sxUnsat
    check pinFind(l7, tLabel("hit")).status == sxSat
    check pinFind(l7d, tLabel("hit")).status == sxUnsat

  test "a let of cmp on strings read past its sign declines by name":
    # W-36e: the prefix path is exact (`a.len - b.len`); a hit only a
    # differing byte reaches, or a proof that needs that path, declines
    let c = cellKey(axStdlibBody, "system.cmp/string")
    pinDecline(m2, c, feUnsupportedOp, needle = render(c))
    pinDecline(m3c, c, feUnsupportedOp, needle = render(c))

  test "W-36e: a let of cmp read past its sign, met on the prefix path, is exact":
    check pinFind(m1, tLabel("hit")).status == sxSat
    check pinFind(m4, tLabel("hit")).status == sxSat

  test "algorithm.sorted and sort with a closure comparator, concrete length":
    check pinFind(sc1, tLabel("hit")).status == sxSat
    check pinFind(sc1d, tLabel("hit")).status == sxUnsat
    check pinFind(sc2, tLabel("hit")).status == sxSat
    check pinFind(sc2d, tLabel("hit")).status == sxUnsat
    check pinFind(sc3, tLabel("hit")).status == sxSat
    check pinFind(sc3d, tLabel("hit")).status == sxUnsat
    check pinFind(sc5, tLabel("hit")).status == sxSat
    check pinFind(sc5d, tLabel("hit")).status == sxUnsat

  test "W-36e: a string comparator read by sort's product is its sign":
    # `x * order` keeps or flips the sign alone (algorithm.nim:55)
    check pinFind(sc4, tLabel("hit")).status == sxSat
    check pinFind(sc4d, tLabel("hit")).status == sxUnsat

  test "algorithm.sort over a symbolic length declines at the loop unwind":
    # a witness (`ys2`) is no more reachable than a proof (`ys1`): the
    # unwind bound ends the walk before the merge passes close
    for f in [symexFind(ys1, tLabel("hit")), symexFind(ys2, tLabel("hit"))]:
      check not f.trusted
      check f.status == sxUnknown
      check f.errors.named(beBudgetExhausted)

  test "W-36f: strutils.formatFloat and formatBiggestFloat are exact":
    # they declined at `snprintf` (feOpaqueCallUnmodelled) until W-36f
    check pinFind(ff1, tLabel("hit")).status == sxSat
    check pinFind(ff1d, tLabel("hit")).status == sxUnsat
    check pinFind(ff2, tLabel("hit")).status == sxSat
    check pinFind(ff3, tLabel("hit")).status == sxSat

  test "W-36e: a slice assignment with a symbolic param position is exact":
    check pinFind(sl1, tLabel("hit")).status == sxUnsat
