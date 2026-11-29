## RFC-0016 PRC-42c: `deques.Deque`. A Deque is the seq of its elements front
## to back (`addFirst` an insert at 0, `popFirst` the read of index 0 and its
## removal); the ring buffer (`head`, `tail`, the power-of-two capacity) is not
## observable from the API. Each definite verdict is pinned against the
## compiled program's own run (`pinFind`/`pinExact`), each with a sat twin and a
## never-UNSAT twin; what is not modelled is declined by its name.
import std/[unittest, strutils, options, deques]
import nelli
import nelli/symex
import ./s8cu_helpers

proc d1(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(5)
  if d[0] == 5 and d[1] == 3 and d.len == 2: symexTarget("hit")
proc d1d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(5)
  if d[0] == n and n != 5: symexTarget("hit")
proc d2(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  d.addLast(n)
  d.addLast(9)
  if d.popFirst() == 1 and d.popLast() == 9 and d.len == 1 and d[0] == 4:
    symexTarget("hit")
proc d2d(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  d.addLast(n)
  if d.popLast() == 1 and n != 1: symexTarget("hit")
proc d3(n: int) =
  var d = initDeque[int]()
  discard d.popFirst()
  symexTarget("hit")
proc d3b(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.popLast()
  discard d.popLast()
  symexTarget("hit")
proc d4(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  if d[3] == 1: symexTarget("hit")
proc d4n(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  if d[n] == 1: symexTarget("hit")
proc d5(n: int) =
  var d = initDeque[int]()
  d.addLast(0)
  d.addLast(1)
  d.addLast(2)
  d.addLast(3)
  d.addLast(4)
  d.addLast(5)
  d.addFirst(n)
  if d[0] == 3 and d[6] == 5 and d.len == 7: symexTarget("hit")
proc d5d(n: int) =
  var d = initDeque[int]()
  d.addLast(0)
  d.addLast(1)
  d.addLast(2)
  d.addLast(3)
  d.addLast(4)
  d.addLast(5)
  d.addFirst(n)
  if d[6] == 4: symexTarget("hit")
proc d6(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  if d.peekFirst == 7 and d.peekLast == 7: symexTarget("hit")
proc d6b(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if d.peekFirst == 7 and d.peekLast == 2: symexTarget("hit")
proc d6d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(2)
  if d.peekLast == 7: symexTarget("hit")
proc d6e(n: int) =
  var d = initDeque[int]()
  discard d.peekFirst
  symexTarget("hit")
proc d7(n: int) =
  symexAssume(n >= 0 and n < 10)
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(1)
  var s = 0
  for x in d: s = s * 10 + x
  if s == 13: symexTarget("hit")
proc d7d(n: int) =
  symexAssume(n >= 0 and n < 10)
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(1)
  var s = 0
  for x in d: s = s * 10 + x
  if s == 31 and n != 3: symexTarget("hit")
proc d8(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(2)
  if n == 3 and d.len == 2: symexTarget("hit")
proc d8d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(2)
  if d.len == 3: symexTarget("hit")
proc d9(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.clear()
  if d.len == 0 and n == 3: symexTarget("hit")
proc d9d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.clear()
  if d.len == 1: symexTarget("hit")
proc d10(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d[0] = 4
  if d.peekFirst == 4 and n == 1: symexTarget("hit")
proc d10d(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d[0] = 4
  if d[0] == n and n != 4: symexTarget("hit")
proc d10e(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d[1] = 4
  symexTarget("hit")
proc d11(n: int) =
  var d: Deque[int]
  d.addFirst(n)
  d.addLast(8)
  if d.len == 2 and d[0] == 1 and d[1] == 8: symexTarget("hit")
proc d12(n: int) =
  var d = initDeque[int]()
  for i in 0 ..< 5:
    if i mod 2 == 0: d.addFirst(i) else: d.addLast(i)
  if d[0] == 4 and d[2] == 0 and d[4] == 3 and n == 1 and d.len == 5:
    symexTarget("hit")
proc d12d(n: int) =
  var d = initDeque[int]()
  for i in 0 ..< 5:
    if i mod 2 == 0: d.addFirst(i) else: d.addLast(i)
  if d[0] == 0: symexTarget("hit")
proc d13(n: int) =
  var d = initDeque[string]()
  d.addLast("a")
  d.addFirst("b")
  if d.popFirst() == "b" and d.popFirst() == "a" and n == 1: symexTarget("hit")
proc d14(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  d.addLast(2)
  var s = 0
  for i, x in d.pairs: s = s + i * 10 + x
  if s == 13 and n == 1: symexTarget("hit")

proc push(d: var Deque[int]; x: int) = d.addFirst(x)
proc d15(n: int) =
  var d = initDeque[int]()
  d.push(n)
  d.push(2)
  if d.popLast() == 7 and d.peekFirst == 2: symexTarget("hit")
proc d15d(n: int) =
  var d = initDeque[int]()
  d.push(n)
  d.push(2)
  if d.popFirst() == n and n != 2: symexTarget("hit")
proc d16(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  if d[n] == 1 and n < 0: symexTarget("hit")
proc d16b(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  if d[n] == 1: symexTarget("hit")

type R = ref object
  a: int
proc g1(n: int) =
  let o = option(R(a: n))
  if o.isSome and o.get.a == 3: symexTarget("hit")
proc g1d(n: int) =
  let o = option(R(a: n))
  if o.get.a != n: symexTarget("hit")
proc g2(n: int) =
  let o = option(R(a: n))
  let r = o.get
  if r.a == 3: symexTarget("hit")
proc g3(n: int) =
  let a = some(R(a: n))
  let b = a
  if a == b:
    let r = b.get
    if r.a == 9: symexTarget("hit")
proc g4(n: int) =
  let o = none(R)
  discard o.get
  symexTarget("hit")
proc g5(n: int) =
  let q: R = if n > 0: R(a: n) else: nil
  let o = option(q)
  if o.isSome and o.get.a == 5: symexTarget("hit")
proc g5d(n: int) =
  let q: R = if n > 0: R(a: n) else: nil
  let o = option(q)
  if o.isSome and o.get.a == 5 and n != 5: symexTarget("hit")
proc g6(n: int) =
  let o = none(R)
  try:
    discard o.get
  except UnpackDefect:
    if n == 1: symexTarget("hit")

proc g7(n: int) =
  var o = option(R(a: n))
  let r = o.get
  if r.a == 3: symexTarget("hit")

# declined
proc x6(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  if 3 in d: symexTarget("hit")
proc x1(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  if $d == "[3]": symexTarget("hit")
proc e1(n: int) =
  var d = initDeque[int]()
  var e = initDeque[int]()
  d.addLast(n)
  d.addFirst(1)
  e.addLast(1)
  e.addLast(3)
  if d == e: symexTarget("hit")
proc e1d(n: int) =
  var d = initDeque[int]()
  var e = initDeque[int]()
  d.addLast(n)
  d.addFirst(1)
  e.addLast(1)
  e.addLast(3)
  if d == e and n != 3: symexTarget("hit")
proc e2(n: int) =
  var d = initDeque[int]()
  var e = initDeque[int]()
  d.addLast(n)
  if d != e: symexTarget("hit")
proc x3(n: int) =
  var d = toDeque([1, 2, n])
  if d.len == 3: symexTarget("hit")
proc x4(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  d.addLast(n)
  d.shrink(fromFirst = 1)
  if d.len == 1: symexTarget("hit")
proc x5(d: Deque[int]) =
  if d.len == 1: symexTarget("hit")

suite "PRC-42c: Deque":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 603

  test "addFirst and addLast order, index, len":
    check pinFind(d1, tLabel("hit")).status == sxSat
    check pinFind(d1d, tLabel("hit")).status == sxUnsat
    check pinFind(d5, tLabel("hit")).status == sxSat
    check pinFind(d5d, tLabel("hit")).status == sxUnsat
    check pinFind(d11, tLabel("hit")).status == sxSat
    check pinFind(d12, tLabel("hit")).status == sxSat
    check pinFind(d12d, tLabel("hit")).status == sxUnsat
  test "popFirst and popLast":
    check pinFind(d2, tLabel("hit")).status == sxSat
    check pinFind(d2d, tLabel("hit")).status == sxUnsat
    check pinFind(d13, tLabel("hit")).status == sxSat
  test "an empty deque raises IndexDefect":
    check pinFind(d3, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(d3b, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(d4, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(d6e, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(d10e, tRaisedExn("IndexDefect")).status == sxRaised
  test "peekFirst and peekLast":
    check pinFind(d6, tLabel("hit")).status == sxSat
    check pinFind(d6b, tLabel("hit")).status == sxSat
    check pinFind(d6d, tLabel("hit")).status == sxUnsat
  test "iteration is front to back":
    check pinFind(d7, tLabel("hit")).status == sxSat
    check pinFind(d7d, tLabel("hit")).status == sxUnsat
    check pinFind(d14, tLabel("hit")).status == sxSat
  test "len, clear and []=":
    check pinFind(d8, tLabel("hit")).status == sxSat
    check pinFind(d8d, tLabel("hit")).status == sxUnsat
    check pinFind(d9, tLabel("hit")).status == sxSat
    check pinFind(d9d, tLabel("hit")).status == sxUnsat
    check pinFind(d10, tLabel("hit")).status == sxSat
    check pinFind(d10d, tLabel("hit")).status == sxUnsat

  test "a var Deque formal, a negative index (Natural)":
    check pinFind(d15, tLabel("hit")).status == sxSat
    check pinFind(d15d, tLabel("hit")).status == sxUnsat
    check pinFind(d16, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(d16b, tRaisedExn("IndexDefect")).status == sxRaised

suite "PRC-42c: ==":
  test "== is the elementwise comparison, front to back":
    check pinFind(e1, tLabel("hit")).status == sxSat
    check pinFind(e1d, tLabel("hit")).status == sxUnsat
    check pinFind(e2, tLabel("hit")).status == sxSat

suite "PRC-42c: get of an Option of a ref":
  test "get reads the pointer, a none raises UnpackDefect":
    check pinFind(g1, tLabel("hit")).status == sxSat
    check pinFind(g1d, tLabel("hit")).status == sxUnsat
    check pinFind(g2, tLabel("hit")).status == sxSat
    check pinFind(g3, tLabel("hit")).status == sxSat
    check pinFind(g5, tLabel("hit")).status == sxSat
    check pinFind(g5d, tLabel("hit")).status == sxUnsat
    check pinFind(g4, tRaisedExn("UnpackDefect")).status == sxRaised
    check pinFind(g6, tLabel("hit")).status == sxSat
  test "the lent result of get is the pointer, not the pointee":
    discard pinExact(g1, cellKey(axStdlibBody, "options.Option"))

suite "PRC-42c: what stays declined":
  test "get of a var Option of a ref is not decided (the by-value formal of isNone)":
    let f = symexFind(g7, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status == sxUnknown
    check not f.trusted

  test "$, in, toDeque, shrink and a parameter are not decided":
    for f in [symexFind(x1, tLabel("hit")),
              symexFind(x3, tLabel("hit")), symexFind(x4, tLabel("hit")), symexFind(x6, tLabel("hit")),
              symexFind(x5, tLabel("hit"))]:
      checkpoint show(f.errors)
      check f.status == sxUnknown
      check not f.trusted

suite "PRC-42c: the row's cell is exact":
  test "the cell":
    discard pinExact(d1, cellKey(axStdlibBody, "deques.Deque"))
