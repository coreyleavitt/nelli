## RFC-0016 W-36e: the stdlib rows W-36d left.
## `cmp(a, b)` over strings read past its sign is `a.len - b.len` on the path
## where the shorter string is a prefix of the longer (`memcmp` over the
## shorter length is 0 exactly there), and declines by `system.cmp/string`
## on the other path alone (the C library's magnitude). A string `cmp` that
## is the whole result of a comparator lambda handed to `sorted`/`sort`/
## `isSorted` is its sign (those read only the sign). An `int` param named in
## a slice assignment's bound is an Int (ADR-0027's lift for that shape).
## `formatFloat` and `sort` over a symbolic length stay declined (pinned in
## `tsymex_0016_w36d_stdrows`). Every definite verdict is pinned against the
## compiled run.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
from nelli/smt/errorkind import UbKind
import ./s8cu_helpers

proc p1(a, b: string) =
  if cmp(a, b) == -1 and a.len == 1 and b.len == 2: symexTarget("hit")
proc p1d(a, b: string) =
  if a == "ab" and b == "a" and cmp(a, b) != 1: symexTarget("hit")
proc p2(a, b: string) =
  if cmp(a, b) == 3 and a == "abcd": symexTarget("hit")
proc p2d(a, b: string) =
  if a == "abcd" and b == "a" and cmp(a, b) + 1 != 4: symexTarget("hit")
proc p3(a, b: string) =
  let c = cmp(a, b)
  if c == -2 and b == "xy": symexTarget("hit")
proc p3d(a, b: string) =
  # the strings are fixed before the `let`: a `let` over free strings
  # reaches the differing-byte path too, which declines
  if a == "" and b == "xy":
    let c = cmp(a, b)
    if c != -2: symexTarget("hit")
proc p4(a, b: string): int =
  let c = cmp(a, b)
  c
proc p4c(a, b: string) =
  if a == "x" and b == "xyz" and p4(a, b) == -2: symexTarget("hit")
proc p4cd(a, b: string) =
  if a == "x" and b == "xyz" and p4(a, b) != -2: symexTarget("hit")
proc q1(a, b: string) =
  if a == "a" and b == "b" and cmp(a, b) == -1: symexTarget("hit")
proc q2(a, b: string) =
  let c = cmp(a, b)
  if c == -1: symexTarget("hit")

proc sc4(n: int) =
  let t = sorted(@["b", "c", "a"], proc (x, y: string): int = cmp(y, x))
  if t == @["c", "b", "a"] and n == 1: symexTarget("hit")
proc sc4d(n: int) =
  let t = sorted(@["b", "c", "a"], proc (x, y: string): int = cmp(y, x))
  if t == @["a", "b", "c"] and n == 1: symexTarget("hit")
proc sc6(x, y: string) =
  let t = sorted(@[x, y], proc (a, b: string): int = cmp(a, b))
  if t[0] == "q" and t[1] == "p": symexTarget("hit")
proc sc6s(x, y: string) =
  let t = sorted(@[x, y], proc (a, b: string): int = cmp(a, b))
  if t[0] == "p" and t[1] == "qq" and x != "p": symexTarget("hit")
proc sc7(n: int) =
  var t = @["bb", "a", "c"]
  t.sort(proc (x, y: string): int = cmp(x, y))
  if t == @["a", "bb", "c"] and n == 1: symexTarget("hit")
proc sc7d(n: int) =
  var t = @["bb", "a", "c"]
  t.sort(proc (x, y: string): int = cmp(x, y))
  if t != @["a", "bb", "c"] and n == 1: symexTarget("hit")
proc sc8(x: string) =
  if isSorted(@["a", x, "c"], proc (p, q: string): int = cmp(p, q)) and
     x.len == 1: symexTarget("hit")
proc sc8d(x: string) =
  if isSorted(@["a", x, "c"], proc (p, q: string): int = cmp(p, q)) and
     x == "d": symexTarget("hit")

proc sl1(a: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and a <= 3:
    s[a .. a] = @[0, 0]
    if s.len == 5 and s[a] == 0 and s[4] == 4: symexTarget("hit")
proc sl1d(a: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and a <= 3:
    s[a .. a] = @[0, 0]
    if s.len != 5: symexTarget("hit")
proc sl2(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 3:
    s[a .. a] = "xy"
    if s == "abxyd": symexTarget("hit")
proc sl2d(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 3:
    s[a .. a] = "xy"
    if s == "abxy": symexTarget("hit")
proc sl3(a, b: int) =
  var s = "abcd"
  if a >= 0 and a <= 4 and b >= -1 and b <= 3:
    s[a .. b] = "z"
    if s == "azd": symexTarget("hit")
proc sl3d(a, b: int) =
  var s = "abcd"
  if a >= 0 and a <= 4 and b >= -1 and b <= 3:
    s[a .. b] = "z"
    if s == "abcd": symexTarget("hit")

suite "W-36e: cmp past its sign, string comparators, symbolic slice bounds":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 634

  test "cmp on strings read past its sign is exact on the prefix path":
    check pinFind(p1, tLabel("hit")).status == sxSat
    check pinFind(p1d, tLabel("hit")).status == sxUnsat
    check pinFind(p2, tLabel("hit")).status == sxSat
    check pinFind(p2d, tLabel("hit")).status == sxUnsat
    check pinFind(p3, tLabel("hit")).status == sxSat
    check pinFind(p3d, tLabel("hit")).status == sxUnsat
    check pinFind(p4c, tLabel("hit")).status == sxSat
    check pinFind(p4cd, tLabel("hit")).status == sxUnsat

  test "cmp past a differing byte declines by name":
    # the magnitude there is `memcmp`'s, the C library's
    let c = cellKey(axStdlibBody, "system.cmp/string")
    pinDecline(q1, c, feUnsupportedOp, needle = render(c))
    let r = symexFind(q2, tLabel("hit"))
    check r.status == sxSat   # the prefix path reaches it ("" vs "x")
    check pinFind(q2, tLabel("hit")).status == sxSat

  test "a string comparator in sorted and sort is its sign":
    check pinFind(sc4, tLabel("hit")).status == sxSat
    check pinFind(sc4d, tLabel("hit")).status == sxUnsat
    check pinFind(sc6, tLabel("hit")).status == sxUnsat
    check pinFind(sc6s, tLabel("hit")).status == sxSat
    check pinFind(sc7, tLabel("hit")).status == sxSat
    check pinFind(sc7d, tLabel("hit")).status == sxUnsat

  test "W-36f: isSorted is walked; a string comparator in it still declines":
    # it declined `feUnadmitted` (no row) until W-36f; the walked body reads
    # the comparator's string `cmp` past its sign (`* order`) and is not yet
    # met as a sign-only comparator (W-36g)
    let c = cellKey(axStdlibBody, "system.cmp/string")
    pinDecline(sc8, c, feUnsupportedOp, needle = render(c))
    pinDecline(sc8d, c, feUnsupportedOp, needle = render(c))

  test "a slice assignment with a symbolic param bound is exact":
    check pinFind(sl1, tLabel("hit")).status == sxSat
    check pinFind(sl1d, tLabel("hit")).status == sxUnsat
    check pinFind(sl2, tLabel("hit")).status == sxSat
    check pinFind(sl2d, tLabel("hit")).status == sxUnsat
    check pinFind(sl3, tLabel("hit")).status == sxSat
    check pinFind(sl3d, tLabel("hit")).status == sxUnsat
