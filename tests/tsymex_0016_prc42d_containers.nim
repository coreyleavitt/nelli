## RFC-0016 PRC-42d: the remainder of PRC-42c. A Deque's `contains`, `$`,
## `toDeque` and `shrink` (the seq flavour), each verdict pinned against the
## compiled program's own run (`pinFind`), with a sat twin and a never-UNSAT
## twin; what is still not modelled (OrderedTable insertion order, CountTable
## extremes, flavored-table parameters, an `Option` of a proc, `get` of a
## `var` Option of a ref) is pinned as declined by name.
import std/[unittest, strutils, options, deques, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

proc c1(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if 3 in d: symexTarget("hit")
proc c1d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if 3 in d and n != 3: symexTarget("hit")
proc c2(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if 3 notin d and n == 4: symexTarget("hit")
proc c2d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if 3 notin d and n == 3: symexTarget("hit")
proc c3(n: int) =
  var d = initDeque[int]()
  if 5 in d: symexTarget("hit")
proc c3s(n: int) =
  var d = initDeque[int]()
  if 5 notin d and n == 1: symexTarget("hit")
proc c4(n: int) =
  var d = initDeque[string]()
  d.addLast("a")
  d.addFirst("b")
  if "b" in d and "a" in d and n == 1: symexTarget("hit")
proc c4d(n: int) =
  var d = initDeque[string]()
  d.addLast("a")
  d.addFirst("b")
  if "c" in d: symexTarget("hit")
proc c5(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  d.addLast(n)
  discard d.popFirst()
  if 1 in d and n != 1: symexTarget("hit")
proc c5s(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  d.addLast(n)
  discard d.popFirst()
  if 1 in d and n == 1: symexTarget("hit")
proc c6(n: int) =
  var d = initDeque[int]()
  d.addLast(7)
  if d.contains(n) and n == 7: symexTarget("hit")
proc c6d(n: int) =
  var d = initDeque[int]()
  d.addLast(7)
  if d.contains(n) and n != 7: symexTarget("hit")

proc s1(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if $d == "[3, 2]": symexTarget("hit")
proc s1d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if $d == "[3, 2]" and n != 3: symexTarget("hit")
proc s2(n: int) =
  var d = initDeque[int]()
  if $d == "[]" and n == 1: symexTarget("hit")
proc s2d(n: int) =
  var d = initDeque[int]()
  if $d != "[]": symexTarget("hit")
proc s3(n: int) =
  var d = initDeque[bool]()
  d.addLast(n > 0)
  d.addFirst(false)
  if $d == "[false, true]": symexTarget("hit")
proc s3d(n: int) =
  var d = initDeque[bool]()
  d.addLast(n > 0)
  d.addFirst(false)
  if $d == "[false, true]" and n <= 0: symexTarget("hit")
proc s4(n: int) =
  var d = initDeque[int]()
  d.addLast(-5)
  d.addLast(n)
  if $d == "[-5, 10]": symexTarget("hit")
proc s4d(n: int) =
  var d = initDeque[int]()
  d.addLast(-5)
  d.addLast(n)
  if $d == "[-5, 10]" and n != 10: symexTarget("hit")

proc t1(n: int) =
  var d = toDeque([1, 2, n])
  if d.len == 3 and d[2] == 5 and d[0] == 1: symexTarget("hit")
proc t1d(n: int) =
  var d = toDeque([1, 2, n])
  if d[0] == 2: symexTarget("hit")
proc t2(n: int) =
  var d = toDeque([1, 2, n])
  d.addFirst(9)
  if d.popLast() == 4 and d.len == 3 and d[0] == 9: symexTarget("hit")
proc t2d(n: int) =
  var d = toDeque([1, 2, n])
  if d.len == 4: symexTarget("hit")
proc t3(n: int) =
  var d = toDeque(["a", "b"])
  if d.len == 2 and d[1] == "b" and n == 1: symexTarget("hit")

proc h1(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 1)
  if d.len == 3 and d[0] == 2 and d[1] == 5: symexTarget("hit")
proc h1d(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 1)
  if d[0] == 1: symexTarget("hit")
proc h2(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromLast = 1)
  if d.len == 3 and d.peekLast == 6: symexTarget("hit")
proc h2d(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromLast = 1)
  if d.len == 4: symexTarget("hit")
proc h3(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 1, fromLast = 2)
  if d.len == 1 and d[0] == 2 and n == 3: symexTarget("hit")
proc h3d(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 1, fromLast = 2)
  if d.len == 1 and d[0] == 3 and n == 3: symexTarget("hit")
proc h4(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 3, fromLast = 2)
  if d.len == 0 and n == 1: symexTarget("hit")
proc h4d(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 3, fromLast = 2)
  if d.len == 1: symexTarget("hit")
proc h5(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = -1, fromLast = 1)
  if d.len == 3 and d[0] == 1 and n == 2: symexTarget("hit")
proc h5d(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = -1, fromLast = 1)
  if d.len == 4: symexTarget("hit")
proc h6(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 4, fromLast = 0)
  d.addLast(n)
  if d.len == 1 and d[0] == 8: symexTarget("hit")
proc h6d(n: int) =
  var d = toDeque([1, 2, n, 4])
  d.shrink(fromFirst = 4, fromLast = 0)
  if d.len == 1: symexTarget("hit")

# declined
# x1 (`$` of a string deque), x2 (`toDeque` of a seq) and x9 (a CountTable
# parameter) are decided in PRC-42e (`tsymex_0016_prc42e_counttable`).
proc x3(n: int) =
  var d = toDeque([1, 2, 3])
  d.shrink(fromFirst = n)
  if d.len == 1: symexTarget("hit")
proc x4(d: Deque[int]) =
  if d.len == 1: symexTarget("hit")
proc x5(n: int) =
  var d = toDeque([1, 2, 3])
  if hash(d) == 0: symexTarget("hit")
proc x6(n: int) =
  var d = toDeque([1.5, 2.5])
  if 1.5 in d: symexTarget("hit")
proc x7(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31: symexTarget("hit")
proc p1(t: OrderedTable[int, int]) =
  if t.len == 2 and t.hasKey(5) and t[5] == 7: symexTarget("hit")
proc p1d(t: OrderedTable[int, int]) =
  if t.len == 0 and t.hasKey(5): symexTarget("hit")
proc p1e(t: OrderedTable[int, int]) =
  if t.hasKey(5) and t[5] == 7 and t[5] != 7: symexTarget("hit")
proc p3(t: OrderedTable[string, int]) =
  if t.hasKey("a") and t["a"] == 2: symexTarget("hit")
proc p3d(t: OrderedTable[string, int]) =
  if t.hasKey("a") and t["a"] == 2 and t.len == 0: symexTarget("hit")
proc x10(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 5)
  if t.largest.key == 2: symexTarget("hit")


suite "PRC-42d: Deque contains":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 602
  test "x in d is the linear scan":
    check pinFind(c1, tLabel("hit")).status == sxSat
    check pinFind(c1d, tLabel("hit")).status == sxUnsat
    check pinFind(c2, tLabel("hit")).status == sxSat
    check pinFind(c2d, tLabel("hit")).status == sxUnsat
    check pinFind(c3, tLabel("hit")).status == sxUnsat
    check pinFind(c3s, tLabel("hit")).status == sxSat
    check pinFind(c4, tLabel("hit")).status == sxSat
    check pinFind(c4d, tLabel("hit")).status == sxUnsat
    check pinFind(c5, tLabel("hit")).status == sxUnsat
    check pinFind(c5s, tLabel("hit")).status == sxSat
    check pinFind(c6, tLabel("hit")).status == sxSat
    check pinFind(c6d, tLabel("hit")).status == sxUnsat

suite "PRC-42d: Deque $":
  test "$d is [a, b]":
    check pinFind(s1, tLabel("hit")).status == sxSat
    check pinFind(s1d, tLabel("hit")).status == sxUnsat
    check pinFind(s2, tLabel("hit")).status == sxSat
    check pinFind(s2d, tLabel("hit")).status == sxUnsat
    check pinFind(s3, tLabel("hit")).status == sxSat
    check pinFind(s3d, tLabel("hit")).status == sxUnsat
    check pinFind(s4, tLabel("hit")).status == sxSat
    check pinFind(s4d, tLabel("hit")).status == sxUnsat

suite "PRC-42d: Deque toDeque":
  test "toDeque of an array literal":
    check pinFind(t1, tLabel("hit")).status == sxSat
    check pinFind(t1d, tLabel("hit")).status == sxUnsat
    check pinFind(t2, tLabel("hit")).status == sxSat
    check pinFind(t2d, tLabel("hit")).status == sxUnsat
    check pinFind(t3, tLabel("hit")).status == sxSat

suite "PRC-42d: Deque shrink":
  test "shrink with literal counts":
    check pinFind(h1, tLabel("hit")).status == sxSat
    check pinFind(h1d, tLabel("hit")).status == sxUnsat
    check pinFind(h2, tLabel("hit")).status == sxSat
    check pinFind(h2d, tLabel("hit")).status == sxUnsat
    check pinFind(h3, tLabel("hit")).status == sxSat
    check pinFind(h3d, tLabel("hit")).status == sxUnsat
    check pinFind(h4, tLabel("hit")).status == sxSat
    check pinFind(h4d, tLabel("hit")).status == sxUnsat
    check pinFind(h5, tLabel("hit")).status == sxSat
    check pinFind(h5d, tLabel("hit")).status == sxUnsat
    check pinFind(h6, tLabel("hit")).status == sxSat
    check pinFind(h6d, tLabel("hit")).status == sxUnsat

suite "PRC-42d: OrderedTable parameters":
  test "the witness renders the entries in insertion-order type":
    check pinFind(p1, tLabel("hit")).status == sxSat
    check pinFind(p1d, tLabel("hit")).status == sxUnsat
    check pinFind(p1e, tLabel("hit")).status == sxUnsat
    check pinFind(p3, tLabel("hit")).status == sxSat
    check pinFind(p3d, tLabel("hit")).status == sxUnsat

suite "PRC-42d: what stays declined":
  test "OrderedTable iteration of a local is exact since PRC-42h":
    # keys 3 then 1 read 31: the insertion order, no replay gate
    let f = symexFind(x7, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status == sxSat
    check "feTableIterOrder" notin show(f.errors)
    check pinFind(x7, tLabel("hit")).status == sxSat
  test "named, not decided":
    for f in [symexFind(x3, tLabel("hit")), symexFind(x5, tLabel("hit")),
              symexFind(x6, tLabel("hit"))]:
      checkpoint show(f.errors)
      check f.status == sxUnknown
      check f.errors.named(feUnsupportedOp)
      check not f.trusted
  test "decided since PRC-42f: a Deque parameter, a unique CountTable extreme":
    # x4: the parameter's witness is its seq (`toDeque`); x10: `largest` of a
    # unique extreme (a tie or a negative count still declines)
    check pinFind(x4, tLabel("hit")).status == sxSat
    check pinFind(x10, tLabel("hit")).status == sxSat

suite "PRC-42d: the row's cell is exact":
  test "the cell":
    discard pinExact(c1, cellKey(axStdlibBody, "deques.Deque"))
