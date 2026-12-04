## RFC-0016 PRC-42f: the remainder of PRC-42e. A char Deque's `$`; a Deque
## PARAMETER (its seq witness, `toDeque`); a CountTable's `[]=` of a negative
## count (`assert val >= 0`, an AssertionDefect with assertions on), `==`
## (the same keys at the same counts, any insertion order) and `$` (up to one
## entry: two or more print in slot order); `merge` and `toCountTable`
## (order-independent); `largest` and `smallest` where the extreme is UNIQUE
## (a tie breaks by hash slot, never guessed: declined); a CountTable or
## OrderedTable nested in an object field; `get` of a `var` Option of a ref.
## Each definite verdict is pinned against the compiled program's own run
## (`pinFind`), with a sat twin and a refuting twin. Still declined, by name:
## `sort`, `Option[proc]`, a tie or a negative
## count at `largest`/`smallest`, a CountTable `$` of two entries (PRC-42g).
import std/[unittest, strutils, options, tables, deques]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  Box = object
    t: CountTable[int]
  OBox = object
    o: OrderedTable[int, int]
  Nd = ref object
    v: int

# ---- a char Deque's `$` ------------------------------------------------------
proc c1(n: int) =
  var d = initDeque[char]()
  d.addLast('a')
  d.addFirst('b')
  if $d == "['b', 'a']" and n == 1: symexTarget("hit")
proc c1d(n: int) =
  var d = initDeque[char]()
  d.addLast('a')
  d.addFirst('b')
  if $d == "['a', 'b']": symexTarget("hit")
proc c2(c: char) =
  var d = initDeque[char]()
  d.addLast(c)
  if $d == "['q']": symexTarget("hit")
proc c2d(c: char) =
  # a symbolic char may be a byte `addQuoted` escapes: the unsat side is not
  # decided, the sat side `c2` is
  var d = initDeque[char]()
  d.addLast(c)
  if $d == "['q']" and c != 'q': symexTarget("hit")
proc c3(n: int) =
  var d = initDeque[char]()
  d.addLast('\n')
  if $d == "x": symexTarget("hit")

# ---- a Deque parameter -------------------------------------------------------
proc dp1(d: Deque[int]) =
  if d.len == 2 and d[1] == 5: symexTarget("hit")
proc dp1d(d: Deque[int]) =
  if d.len == 2 and d[0] == d[1] and d[0] != d[1]: symexTarget("hit")
proc dp2(d: Deque[string]) =
  if d.len == 1 and d[0] == "hi": symexTarget("hit")
proc dp2d(d: Deque[string]) =
  if d.len == 1 and d[0] == "hi" and d[0] != "hi": symexTarget("hit")
proc dp3(d: Deque[int]) =
  var e = d
  discard e.popFirst()
proc dp3d(d: Deque[int]) =
  var e = d
  if e.len > 0: discard e.popFirst()
proc dp4(d: Deque[int]) =
  var e = d
  e.addFirst(9)
  if e.len == d.len + 1 and e[0] == 9 and d.len == 1: symexTarget("hit")
proc dp4d(d: Deque[int]) =
  var e = d
  e.addFirst(9)
  if e.len == d.len: symexTarget("hit")
proc dp5(d: Deque[bool]) =
  if d.len == 2 and d[0] and not d[1]: symexTarget("hit")
proc dp6(d: Deque[char]) =
  if d.len == 1 and $d == "['z']": symexTarget("hit")

# ---- CountTable `[]=` of a negative count ------------------------------------
proc n1(n: int) =
  var t = initCountTable[int]()
  t[1] = -3
  if n == 1: symexTarget("hit")
proc n1d(n: int) =
  var t = initCountTable[int]()
  if n >= 0: t[1] = n
  if n == 1: symexTarget("hit")
proc n1e(n: int) =
  var t = initCountTable[int]()
  t[1] = n
  if n == 1: symexTarget("hit")

# ---- CountTable `==` ---------------------------------------------------------
proc e1(n: int) =
  var t = initCountTable[int]()
  var u = initCountTable[int]()
  t.inc(1, 2)
  u.inc(1, 2)
  if t == u and n == 1: symexTarget("hit")
proc e2(n: int) =
  var t = initCountTable[int]()
  var u = initCountTable[int]()
  t.inc(1, 2)
  u.inc(1, 3)
  if t == u: symexTarget("hit")
proc e3(n: int) =
  var t = initCountTable[int]()
  var u = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 3)
  u.inc(2, 3)
  u.inc(1, 2)
  if t == u and n == 1: symexTarget("hit")
proc e3d(n: int) =
  var t = initCountTable[int]()
  var u = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 3)
  u.inc(2, 3)
  u.inc(1, 2)
  if t != u: symexTarget("hit")
proc e4(t, u: CountTable[int]) =
  if t == u and t.len == 1 and t.hasKey(4): symexTarget("hit")
proc e4d(t, u: CountTable[int]) =
  if t == u and t[4] != u[4]: symexTarget("hit")
proc e5(n: int) =
  var t = initCountTable[int]()
  var u = initCountTable[int]()
  t.inc(n, 2)
  u.inc(5, 2)
  if t == u and n == 5: symexTarget("hit")
proc e5d(n: int) =
  var t = initCountTable[int]()
  var u = initCountTable[int]()
  t.inc(n, 2)
  u.inc(5, 2)
  if t == u and n != 5: symexTarget("hit")
proc e6(n: int) =
  var t = initCountTable[int]()
  var u = initCountTable[int]()
  t.inc(1, 2)
  if t == u: symexTarget("hit")

# ---- CountTable `$` ----------------------------------------------------------
proc s1(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  if $t == "{1: 2}" and n == 1: symexTarget("hit")
proc s1d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  if $t == "{1: 3}": symexTarget("hit")
proc s2(n: int) =
  var t = initCountTable[int]()
  if $t == "{:}" and n == 1: symexTarget("hit")
proc s2d(n: int) =
  var t = initCountTable[int]()
  if $t != "{:}": symexTarget("hit")
proc s3(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  if $t == "{5: 2}": symexTarget("hit")
proc s3d(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  if $t == "{5: 2}" and n != 5: symexTarget("hit")
proc s4(n: int) =
  var t = initCountTable[string]()
  t.inc("a", 2)
  if $t == "{\"a\": 2}" and n == 1: symexTarget("hit")
proc s4d(n: int) =
  var t = initCountTable[string]()
  t.inc("a", 2)
  if $t == "{\"b\": 2}": symexTarget("hit")

# ---- largest / smallest ------------------------------------------------------
proc l1(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 5)
  if t.largest.key == 2 and t.largest.val == 5 and n == 1: symexTarget("hit")
proc l1d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 5)
  if t.largest.key == 1: symexTarget("hit")
proc l2(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 5)
  if t.smallest.key == 1 and t.smallest.val == 2 and n == 1: symexTarget("hit")
proc l2d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 5)
  if t.smallest.key == 2: symexTarget("hit")
proc l3(n: int) =
  var t = initCountTable[int]()
  t.inc(1, -2)
  t.inc(2, 3)
  if t.smallest.key == 2 and n == 1: symexTarget("hit")
proc l3d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, -2)
  t.inc(2, 3)
  if t.smallest.key == 1: symexTarget("hit")
proc l4(n: int) =
  var t = initCountTable[int]()
  discard t.largest
proc l4d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 1)
  discard t.largest
proc l5(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  t.inc(7, 5)
  if t.largest.key == 7 and n == 3: symexTarget("hit")
proc l5d(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  t.inc(7, 5)
  if t.largest.key == n and n != 7: symexTarget("hit")
proc l7(n: int) =
  var s = initCountTable[string]()
  s.inc("a", 1)
  s.inc("b", 4)
  if s.largest.key == "b" and s.smallest.key == "a" and n == 1:
    symexTarget("hit")

# ---- merge / toCountTable ----------------------------------------------------
proc m1(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  var u = initCountTable[int]()
  u.inc(1, 3)
  t.merge(u)
  if t[1] == 5 and n == 1: symexTarget("hit")
proc m1d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  var u = initCountTable[int]()
  u.inc(1, 3)
  t.merge(u)
  if t[1] != 5: symexTarget("hit")
proc m2(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  var u = initCountTable[int]()
  u.inc(1, -2)
  t.merge(u)
  if t.len == 0 and not t.hasKey(1) and n == 1: symexTarget("hit")
proc m2d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  var u = initCountTable[int]()
  u.inc(1, -2)
  t.merge(u)
  if t.hasKey(1): symexTarget("hit")
proc m3(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  var u = initCountTable[int]()
  u.inc(n, 3)
  u.inc(8, 1)
  t.merge(u)
  if t[n] == 5 and t.len == 2: symexTarget("hit")
proc m3d(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  var u = initCountTable[int]()
  u.inc(n, 3)
  u.inc(8, 1)
  t.merge(u)
  if t[n] != 5 and n != 8: symexTarget("hit")
proc m5(n: int) =
  var t = initCountTable[int]()
  t.inc(1, high(int))
  var u = initCountTable[int]()
  u.inc(1, 1)
  t.merge(u)
proc m5d(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 5)
  var u = initCountTable[int]()
  u.inc(1, 1)
  t.merge(u)
proc k1(n: int) =
  var t = toCountTable([1, 2, 2])
  if t[2] == 2 and t.len == 2 and n == 1: symexTarget("hit")
proc k1d(n: int) =
  var t = toCountTable([1, 2, 2])
  if t[2] == 1: symexTarget("hit")
proc k2(n: int) =
  var s = @[n, n, 3]
  var t = toCountTable(s)
  if t.len == 2 and t[n] == 2: symexTarget("hit")
proc k2d(n: int) =
  var s = @[n, n, 3]
  var t = toCountTable(s)
  if t.len == 3: symexTarget("hit")
proc k3(s: seq[int]) =
  var t = toCountTable(s)
  if s.len == 3 and t.len == 1 and t[4] == 3: symexTarget("hit")
proc k3d(s: seq[int]) =
  var t = toCountTable(s)
  if s.len == 3 and t.len == 1 and s[0] != s[1]: symexTarget("hit")

# ---- a CountTable or OrderedTable in an object field -------------------------
proc f1(n: int) =
  var b: Box
  b.t.inc(n, 2)
  if b.t.hasKey(n) and n == 3: symexTarget("hit")
proc f1d(n: int) =
  var b: Box
  b.t.inc(n, 2)
  if not b.t.hasKey(n): symexTarget("hit")
proc f2(n: int) =
  var b: Box
  b.t.inc(n, 2)
  b.t.inc(n, -2)
  if b.t.hasKey(n) or b.t.len != 0: symexTarget("hit")
proc f2s(n: int) =
  var b: Box
  b.t.inc(n, 2)
  b.t.inc(n, -2)
  if not b.t.hasKey(n) and b.t.len == 0: symexTarget("hit")
proc f3(n: int) =
  var b: Box
  b.t[n] = 5
  b.t[n] = 0
  if b.t.hasKey(n) or b.t.len != 0: symexTarget("hit")
proc f3s(n: int) =
  var b: Box
  b.t[n] = 5
  if b.t[n] == 5 and b.t.len == 1: symexTarget("hit")
proc f4(n: int) =
  var b: Box
  b.t[1] = -1
  if n == 1: symexTarget("hit")
proc f4d(n: int) =
  var b: Box
  b.t[1] = 4
  if n == 1: symexTarget("hit")
proc fp1(b: Box) =
  if b.t.hasKey(3) and b.t[3] == 2: symexTarget("hit")
proc fp1d(b: Box) =
  if b.t[3] == 0 and b.t.hasKey(3): symexTarget("hit")
proc fp2(b: OBox) =
  if b.o.hasKey(3) and b.o[3] == 2 and b.o.len == 1: symexTarget("hit")
proc fp2d(b: OBox) =
  if b.o.hasKey(3) and b.o[3] == 2 and not b.o.hasKey(3): symexTarget("hit")

# ---- `get` of a `var` Option of a ref -----------------------------------------
proc g1(n: int) =
  var o = some(Nd(v: n))
  if o.get.v == 3: symexTarget("hit")
proc g1d(n: int) =
  var o = some(Nd(v: n))
  if o.get.v == 3 and n != 3: symexTarget("hit")
proc g2(o: var Option[Nd]) =
  if o.isSome and o.get.v == 4: symexTarget("hit")

# ---- still declined ----------------------------------------------------------
proc x1(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 2)
  if t.largest.key == 1: symexTarget("hit")       # a tie: the slot order
proc x2(n: int) =
  var t = initCountTable[int]()
  t.inc(1, -2)
  if t.largest.key == 1: symexTarget("hit")       # a negative count
proc x3(n: int) =
  var t = initCountTable[int]()
  t.inc(1, -2)
  if t.smallest.key == 1: symexTarget("hit")      # no positive count: IndexDefect (W-19f)
proc x4(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 3)
  t.sort()
  if t.len == 2: symexTarget("hit")
proc x5(n: int) =
  var o = some(proc (x: int): int = x + 1)
  if o.isSome and n == 1: symexTarget("hit")
proc x6(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 3)
  if $t == "{1: 2, 2: 3}": symexTarget("hit")     # two entries: slot order
proc x7(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.merge(t)
  if t.len == 1: symexTarget("hit")               # merge into itself
# e4d (above): `==` of two PARAMETER tables walks the keys of one, a loop the
# unwind bound cuts, so the refuting side is not decided (the sat side is).
proc x8(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")                  # insertion order (PRC-42h: exact)

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template raised(f: untyped; e: string) =
  check pinFind(f, tRaisedExn(e)).status == sxRaised
template notRaised(f: untyped; e: string) =
  check pinFind(f, tRaisedExn(e)).status == sxUnsat

suite "PRC-42f: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 610

suite "PRC-42f: a char Deque's $":
  test "chars":
    sat(c1); unsat(c1d); sat(c2)
  test "an escape-capable symbolic char: the unsat side is not decided":
    let f = symexFind(c2d, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status == sxUnknown
    check f.errors.named(feUnsupportedOp)
    check not f.trusted
  test "a char the text escapes declines":
    let f = symexFind(c3, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status == sxUnknown
    check f.errors.named(feUnsupportedOp)
    check not f.trusted

suite "PRC-42f: a Deque parameter":
  test "int elements":
    sat(dp1); unsat(dp1d)
  test "string elements":
    sat(dp2); unsat(dp2d)
  test "popFirst of the empty parameter":
    raised(dp3, "IndexDefect"); notRaised(dp3d, "IndexDefect")
  test "a copy is its own deque":
    sat(dp4); unsat(dp4d)
  test "bool and char elements":
    sat(dp5); sat(dp6)

suite "PRC-42f: a CountTable's []= of a negative count":
  test "the assert":
    raised(n1, "AssertionDefect"); notRaised(n1d, "AssertionDefect")
    raised(n1e, "AssertionDefect")

suite "PRC-42f: a CountTable's ==":
  test "locals":
    sat(e1); unsat(e2); sat(e3); unsat(e3d); sat(e5); unsat(e5d); unsat(e6)
  test "parameters: the sat side is exact":
    sat(e4)

suite "PRC-42f: a CountTable's $":
  test "zero or one entry":
    sat(s1); unsat(s1d); sat(s2); unsat(s2d); sat(s3); unsat(s3d)
    sat(s4); unsat(s4d)

suite "PRC-42f: largest and smallest":
  test "a unique extreme":
    sat(l1); unsat(l1d); sat(l2); unsat(l2d); sat(l3); unsat(l3d)
    sat(l5); unsat(l5d); sat(l7)
  test "the empty table asserts":
    raised(l4, "AssertionDefect"); notRaised(l4d, "AssertionDefect")
suite "PRC-42f: merge and toCountTable":
  test "merge":
    sat(m1); unsat(m1d); sat(m2); unsat(m2d); sat(m3); unsat(m3d)
  test "merge overflows":
    raised(m5, "OverflowDefect"); notRaised(m5d, "OverflowDefect")
  test "toCountTable":
    sat(k1); unsat(k1d); sat(k2); unsat(k2d); sat(k3)

suite "PRC-42f: a table in an object field":
  test "CountTable local":
    sat(f1); unsat(f1d); unsat(f2); sat(f2s); unsat(f3); sat(f3s)
  test "negative count":
    raised(f4, "AssertionDefect"); notRaised(f4d, "AssertionDefect")
  test "parameters":
    sat(fp1); unsat(fp1d); sat(fp2); unsat(fp2d)

suite "PRC-42f: get of a var Option of a ref":
  test "stays declined (PRC-42g): `get`'s `isNone(self)` of a `var` formal":
    let f1 = symexFind(g1, tLabel("hit"))
    check f1.status == sxUnknown
    check f1.errors.named(feUnsupportedOp)
    check not f1.trusted
    let f2 = symexFind(g2, tLabel("hit"))
    check f2.status == sxUnknown
    check f2.errors.named(feUnsupportedOp)
    check not f2.trusted

suite "PRC-42f: what stays declined":
  test "named, not decided":
    for (f, k) in [(symexFind(x1, tLabel("hit")), feTableIterOrder),
                   (symexFind(x2, tLabel("hit")), feUnsupportedOp),
                   (symexFind(x4, tLabel("hit")), feUnadmitted),
                   (symexFind(x5, tLabel("hit")), feUnsupportedExprKind),
                   (symexFind(x6, tLabel("hit")), feTableIterOrder),
                   (symexFind(x7, tLabel("hit")), feUnsupportedOp)]:
      checkpoint show(f.errors)
      check f.status == sxUnknown
      check f.errors.named(k)
      check not f.trusted
  test "`smallest` with no positive count is `t.data[-1]`: IndexDefect (W-19f)":
    let r = pinFind(x3, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxRaised
    check "IndexDefect" in r.raisedTypeId
  test "a refuting verdict over parameter tables or a seq-built table is not decided":
    let f = symexFind(e4d, tLabel("hit"))
    block:
      let r = symexFind(k3d, tLabel("hit"))
      check r.status == sxUnknown
      check r.errors.named(beBudgetExhausted)
    checkpoint show(f.errors)
    check f.status == sxUnknown
    check f.errors.named(feTableIterOrder)
    check not f.trusted
  test "insertion order of a local is exact since PRC-42h":
    # keys 3 then 1 never read 13
    unsat(x8)

suite "PRC-42f: the row's cells are exact":
  test "the cells":
    discard pinExact(e1, cellKey(axStdlibBody, "tables.CountTable"))
    discard pinExact(c1, cellKey(axStdlibBody, "deques.Deque"))
