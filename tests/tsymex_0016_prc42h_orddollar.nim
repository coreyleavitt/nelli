## RFC-0016 PRC-42h (item 1, the rest): `$` and `==` of an OrderedTable.
## Insertion order is part of both (`dollarImpl` prints the pairs in order;
## `==` walks both linked lists in step and compares key and value pairwise),
## and a local OrderedTable carries its order (the first PRC-42h slice), so
## both are the walk of the keys in stamp order. A parameter table, a join of
## two orders and any other unknown-order table keep the free, replay-gated
## iteration: a sat is replayed natively, a refutation is `sxUnknown`.
## Every expected value is first asserted against the compiled program's own
## run (suite "native"), then each definite verdict is pinned with `pinFind`
## (which replays a witness natively), with a sat twin and a refuting twin.
import std/[unittest, strutils, options, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

proc mk(): OrderedTable[int, int] =
  result = initOrderedTable[int, int]()
  result[3] = 1
  result[1] = 2

# `$`
proc d1(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  if $o == "{3: 1, 1: 2}": symexTarget("hit")
proc d1d(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  if $o == "{1: 2, 3: 1}": symexTarget("hit")
proc d2(n: int) =
  var o = initOrderedTable[int, int]()
  if $o == "{:}": symexTarget("hit")
proc d2d(n: int) =
  var o = initOrderedTable[int, int]()
  if $o == "{}": symexTarget("hit")
proc d3(n: int) =
  var o = initOrderedTable[int, int]()
  o[7] = -4
  if $o == "{7: -4}": symexTarget("hit")
proc d3d(n: int) =
  var o = initOrderedTable[int, int]()
  o[7] = -4
  if $o == "{7: 4}": symexTarget("hit")
proc d4(n: int) =
  var o = initOrderedTable[string, string]()
  o["b"] = "x"
  o["a"] = "y"
  if $o == "{\"b\": \"x\", \"a\": \"y\"}": symexTarget("hit")
proc d4d(n: int) =
  var o = initOrderedTable[string, string]()
  o["b"] = "x"
  o["a"] = "y"
  if $o == "{\"a\": \"y\", \"b\": \"x\"}": symexTarget("hit")
proc d5(n: int) =
  # a present key keeps its place; del then re-insert goes last
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o[2] = 3
  o[3] = 9
  o.del(1)
  o[1] = 5
  if $o == "{3: 9, 2: 3, 1: 5}": symexTarget("hit")
proc d5d(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o[2] = 3
  o[3] = 9
  o.del(1)
  o[1] = 5
  if $o == "{3: 9, 1: 5, 2: 3}": symexTarget("hit")
proc d6(n: int) =
  # a symbolic key and value
  if n < -1000 or n > 1000: return   # no overflow in the body
  var o = initOrderedTable[int, int]()
  o[n] = n + 1
  o[2] = 3
  if $o == "{5: 6, 2: 3}": symexTarget("hit")
proc d6d(n: int) =
  if n < -1000 or n > 1000: return   # no overflow in the body
  var o = initOrderedTable[int, int]()
  o[n] = n + 1
  o[2] = 3
  if $o == "{2: 3, 5: 6}": symexTarget("hit")
proc d7(n: int) =
  # a call result is unknown-order: replay-gated
  var o = mk()
  if $o == "{3: 1, 1: 2}": symexTarget("hit")
proc d7d(n: int) =
  var o = mk()
  if $o == "{1: 2, 3: 1}": symexTarget("hit")
proc d8(o: OrderedTable[int, int]) =
  # the order is free: both prints may differ in the model, never natively
  if o.len == 2 and $o == "{3: 1, 1: 2}" and $o == "{1: 2, 3: 1}":
    symexTarget("hit")
proc d8s(o: OrderedTable[int, int]) =
  if o.len == 2 and $o == "{3: 1, 1: 2}": symexTarget("hit")

# `==`
proc e1(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[1] = 1; b[2] = 2
  if a == b: symexTarget("hit")
proc e1d(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[1] = 1; b[2] = 2
  if a != b: symexTarget("hit")
proc e2(n: int) =
  # the same content in another order is not equal
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[2] = 2; b[1] = 1
  if a != b: symexTarget("hit")
proc e2d(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[2] = 2; b[1] = 1
  if a == b: symexTarget("hit")
proc e3(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[1] = 1; b[2] = 3
  if a != b and n == 1: symexTarget("hit")
proc e3d(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[1] = 1; b[2] = 3
  if a == b: symexTarget("hit")
proc e4(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1
  if a != b and b.len == 0: symexTarget("hit")
proc e4d(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1
  if a == b: symexTarget("hit")
proc e5(n: int) =
  # two empty tables are equal
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  if a == b: symexTarget("hit")
proc e5d(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  if a != b: symexTarget("hit")
proc e6(n: int) =
  # a symbolic key: equal only when it is 2
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[1] = 1; b[n] = 2
  if a == b and n == 2: symexTarget("hit")
proc e6d(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2
  b[1] = 1; b[n] = 2
  if a == b and n != 2: symexTarget("hit")
proc e7(n: int) =
  # an overwrite keeps the position; the value is the last one
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2; a[1] = 5
  b[1] = 5; b[2] = 2
  if a == b: symexTarget("hit")
proc e7d(n: int) =
  var a = initOrderedTable[int, int]()
  var b = initOrderedTable[int, int]()
  a[1] = 1; a[2] = 2; a[1] = 5
  b[1] = 5; b[2] = 2
  if a != b: symexTarget("hit")
proc e8(a, b: OrderedTable[int, int]) =
  if a == b and a != b and a.len == 2: symexTarget("hit")
proc e8s(a, b: OrderedTable[int, int]) =
  if a == b and a.len == 2: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "PRC-42h dollar: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "PRC-42h dollar: native ground truth":
  test "the values the pins expect":
    var o = initOrderedTable[int, int]()
    o[3] = 1; o[1] = 2
    check $o == "{3: 1, 1: 2}"
    check $initOrderedTable[int, int]() == "{:}"
    var n = initOrderedTable[int, int]()
    n[7] = -4
    check $n == "{7: -4}"
    var s = initOrderedTable[string, string]()
    s["b"] = "x"; s["a"] = "y"
    check $s == "{\"b\": \"x\", \"a\": \"y\"}"
    var p = initOrderedTable[int, int]()
    p[3] = 1; p[1] = 2; p[2] = 3; p[3] = 9; p.del(1); p[1] = 5
    check $p == "{3: 9, 2: 3, 1: 5}"
    var a = initOrderedTable[int, int]()
    var b = initOrderedTable[int, int]()
    a[1] = 1; a[2] = 2
    b[2] = 2; b[1] = 1
    check a != b
    var c = initOrderedTable[int, int]()
    c[1] = 1; c[2] = 2
    check a == c
    var d = initOrderedTable[int, int]()
    d[1] = 1; d[2] = 3
    check a != d
    var e = initOrderedTable[int, int]()
    e[1] = 1
    check a != e
    check initOrderedTable[int, int]() == initOrderedTable[int, int]()
    var f = initOrderedTable[int, int]()
    var g = initOrderedTable[int, int]()
    f[1] = 1; f[2] = 2; f[1] = 5
    g[1] = 5; g[2] = 2
    check f == g

suite "PRC-42h dollar: `$` of a local OrderedTable":
  test "two entries in insertion order":
    sat(d1); unsat(d1d)
  test "the empty table":
    sat(d2); unsat(d2d)
  test "a negative value":
    sat(d3); unsat(d3d)
  test "string keys and values":
    sat(d4); unsat(d4d)
  test "overwrite keeps the place, del then insert goes last":
    sat(d5); unsat(d5d)
  test "a symbolic key and value":
    sat(d6); unsat(d6d)
  test "unknown order stays undecided":
    # a call result and a parameter have no known order
    sat(d7)
    let r = symexFind(d7d, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(feTableIterOrder)
    check not r.trusted
    sat(d8s)
    let q = symexFind(d8, tLabel("hit"))
    check q.status == sxUnknown
    check q.errors.named(feTableIterOrder)

suite "PRC-42h dollar: `==` of local OrderedTables":
  test "equal content and order":
    sat(e1); unsat(e1d)
  test "the same content in another order differs":
    sat(e2); unsat(e2d)
  test "a different value":
    sat(e3); unsat(e3d)
  test "a different length":
    sat(e4); unsat(e4d)
  test "two empty tables":
    sat(e5); unsat(e5d)
  test "a symbolic key":
    sat(e6); unsat(e6d)
  test "an overwrite keeps the position":
    sat(e7); unsat(e7d)
  test "parameter tables stay undecided":
    sat(e8s)
    let q = symexFind(e8, tLabel("hit"))
    check q.status == sxUnknown
    check q.errors.named(feTableIterOrder)
    check not q.trusted
