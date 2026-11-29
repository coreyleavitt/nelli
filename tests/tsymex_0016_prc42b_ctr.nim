## RFC-0016 PRC-42b: the containers PRC-42 left declined. `Option` of a
## pointer type is the one-field object `(val: T)` (`none` is a nil `val`),
## walked by `options`' own bodies. Each definite verdict is pinned against
## the compiled program's own run (`pinFind`/`pinExact`/`pinDecline`).
import std/[unittest, strutils, options, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

type R = ref object
  a: int

proc p1(n: int) =
  let o = if n > 0: some(R(a: n)) else: none(R)
  if o.isSome: symexTarget("hit")
proc p1d(n: int) =
  let o = if n > 0: some(R(a: n)) else: none(R)
  if o.isNone and n > 0: symexTarget("hit")
proc p2(n: int) =
  let o = option(R(a: n))
  if o.isSome:
    let r = o.get
    if r.a == 3: symexTarget("hit")
proc p3(n: int) =
  let q: R = if n > 0: R(a: n) else: nil
  let o = option(q)
  if o.isNone: symexTarget("hit")
proc p3d(n: int) =
  let q: R = if n > 0: R(a: n) else: nil
  let o = option(q)
  if o.isNone and n > 0: symexTarget("hit")
proc p4(n: int) =
  let q: R = if n > 0: R(a: n) else: nil
  let o = some(q)
  if n > 0: symexTarget("hit")
proc p5(n: int) =
  let o = none(R)
  if o.isNone and n == 1: symexTarget("hit")
proc p6(n: int) =
  let o = none(R)
  discard o.get
  if n == 1: symexTarget("hit")
proc p7(n: int) =
  let a = some(R(a: n))
  let b = a
  if a == b:
    let r = b.get
    if r.a == 9: symexTarget("hit")
proc otp(t: OrderedTable[int, int]) =
  if t.len == 1: symexTarget("hit")
proc ctp(t: CountTable[int]) =
  if t.len == 1: symexTarget("hit")
proc p8(n: int) =
  let o = option(R(a: n))
  if o.isSome and o.get.a == 3: symexTarget("hit")

proc ct1(n: int) =
  var t = initCountTable[int]()
  t.inc(n)
  t.inc(n)
  if t[n] == 2 and t.len == 1: symexTarget("hit")
proc ct1d(n: int) =
  var t = initCountTable[int]()
  t.inc(n)
  t.inc(n)
  if t[n] == 3: symexTarget("hit")
proc ct2(n: int) =
  var t = initCountTable[int]()
  if t[n] == 0 and not t.hasKey(n) and t.len == 0: symexTarget("hit")
proc ct2d(n: int) =
  var t = initCountTable[int]()
  if t[n] != 0: symexTarget("hit")
proc ct3(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 5)
  t.inc(n, -5)
  if not t.hasKey(n) and t.len == 0: symexTarget("hit")
proc ct3d(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 5)
  t.inc(n, -5)
  if t.hasKey(n): symexTarget("hit")
proc ct4(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 0)
  if t.len == 0: symexTarget("hit")
proc ct5(n: int) =
  var t = initCountTable[int]()
  t.inc(1)
  t.inc(2, 3)
  t.inc(n)
  if t[n] == 4 and t.len == 2: symexTarget("hit")
proc ct6(n: int) =
  var t = initCountTable[int]()
  t[n] = 7
  t[n] = 0
  if t.len == 0: symexTarget("hit")
proc ct7(n: int) =
  var t = initCountTable[string]()
  t.inc("a")
  t.inc("a")
  if t["a"] == 2 and t["b"] == 0 and n == 1: symexTarget("hit")
proc ct8(n: int) =
  var t = initCountTable[int]()
  t.inc(n, high(int))
  t.inc(n)
  symexTarget("hit")
proc ot1(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  t[2] = 5
  if t[1] == 7 and t.len == 2: symexTarget("hit")
proc ot1d(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  t[2] = 5
  if t[2] == 7: symexTarget("hit")
proc ot2(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 1
  t[n] = 2
  if t[n] == 2 and t.len == 1: symexTarget("hit")
proc ot3(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 1
  t.del(n)
  if not t.hasKey(n) and t.len == 0: symexTarget("hit")
proc ot4(n: int) =
  var t = initOrderedTable[int, int]()
  discard t[n]
  symexTarget("hit")
proc ot5(n: int) =
  var t = initOrderedTable[string, int]()
  t["a"] = n
  if t.getOrDefault("a") == 3 and t.getOrDefault("b", 9) == 9: symexTarget("hit")
proc ot6(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  var s = 0
  for k, v in t: s = k + v
  if s == 5: symexTarget("hit")

suite "PRC-42b: Option of a pointer type":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 582

  test "some, option and none over a ref":
    check pinFind(p1, tLabel("hit")).status == sxSat
    check pinFind(p1d, tLabel("hit")).status == sxUnsat
    check pinFind(p3, tLabel("hit")).status == sxSat
    check pinFind(p3d, tLabel("hit")).status == sxUnsat
    check pinFind(p5, tLabel("hit")).status == sxSat
    check pinFind(p4, tRaisedExn("AssertionDefect")).status == sxRaised

suite "PRC-42b: CountTable":
  test "inc and [] over a symbolic key":
    check pinFind(ct1, tLabel("hit")).status == sxSat
    check pinFind(ct1d, tLabel("hit")).status == sxUnsat
    check pinFind(ct5, tLabel("hit")).status == sxSat
    check pinFind(ct7, tLabel("hit")).status == sxSat
  test "an absent key reads 0, no KeyError":
    check pinFind(ct2, tLabel("hit")).status == sxSat
    check pinFind(ct2d, tLabel("hit")).status == sxUnsat
  test "a count that reaches 0 removes the key":
    check pinFind(ct3, tLabel("hit")).status == sxSat
    check pinFind(ct3d, tLabel("hit")).status == sxUnsat
    check pinFind(ct4, tLabel("hit")).status == sxSat
    check pinFind(ct6, tLabel("hit")).status == sxSat
  test "inc past high(int) raises OverflowDefect":
    check pinFind(ct8, tRaisedExn("OverflowDefect")).status == sxRaised

suite "PRC-42b: OrderedTable":
  test "store, lookup, del, len":
    check pinFind(ot1, tLabel("hit")).status == sxSat
    check pinFind(ot1d, tLabel("hit")).status == sxUnsat
    check pinFind(ot2, tLabel("hit")).status == sxSat
    check pinFind(ot3, tLabel("hit")).status == sxSat
    check pinFind(ot5, tLabel("hit")).status == sxSat
  test "a missing key raises KeyError":
    check pinFind(ot4, tRaisedExn("KeyError")).status == sxRaised
  test "iteration over one entry is exact":
    check pinFind(ot6, tLabel("hit")).status == sxSat

suite "PRC-42b: what stays declined (get of an Option of a ref moved to PRC-42c)":
  test "get of an Option of a ref is decided (PRC-42c)":
    # `get(o)` returns `lent R`; its `HiddenDeref` was read as a ref deref (the
    # pointee, a tuple) under a field read and in a `let`. PRC-42c.
    for f in [pinFind(p8, tLabel("hit")), pinFind(p2, tLabel("hit")),
              pinFind(p7, tLabel("hit"))]:
      check f.status == sxSat

  test "an OrderedTable parameter is decided (PRC-42d), a CountTable one is not":
    # PRC-42d renders an OrderedTable parameter's witness; a CountTable's
    # stays declined (the model's present array may hold a key at count 0).
    check pinFind(otp, tLabel("hit")).status == sxSat
    let f = symexFind(ctp, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status != sxSat
    check not f.trusted

suite "PRC-42b: the rows' cells are exact":
  test "the cells":
    discard pinExact(ot1, cellKey(axStdlibBody, "tables.OrderedTable"))
    discard pinExact(ct1, cellKey(axStdlibBody, "tables.CountTable"))
