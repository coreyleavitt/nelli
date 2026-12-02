## RFC-0016 PRC-42e: a CountTable holds a key iff its count is not 0. Nim's
## own `rawGet` stops at a 0 cell, `inc` to 0 and `[]=` of 0 delete, and
## `inc(t, k, 0)` of an absent key inserts nothing. A LOCAL or a GLOBAL
## CountTable keeps that invariant by construction (`countTableInc`,
## `countTableSet`), pinned here by every operation that could leave a key at
## count 0; a PARAMETER is a free present/data array pair, so the invariant is
## a fact (`containerCardConds`: `present(k) => data(k) /= 0` at every key
## term), and a key no term names is rendered at count 1. Also: a Deque's `$`
## of string elements (`addQuoted`'s text), and `toDeque` of a seq variable.
## Each definite verdict is pinned against the compiled program's own run
## (`pinFind`), with a sat twin and a never-UNSAT twin.
import std/[unittest, strutils, options, tables, deques]
import nelli
import nelli/symex
import ./s8cu_helpers

type Box = object
  t: CountTable[int]
var g: CountTable[int]

# ---- priority 1: a local or a global at count 0 is never present ----------
proc a1(n: int) =
  var t = initCountTable[int]()
  t.inc(3, 0)
  if t[3] == 0 and t.hasKey(3): symexTarget("hit")
proc a1s(n: int) =
  var t = initCountTable[int]()
  t.inc(3, 0)
  if t[3] == 0 and not t.hasKey(3) and t.len == 0 and n == 1: symexTarget("hit")
proc a2(n: int) =
  var t = initCountTable[int]()
  t.inc(3, 2)
  t.inc(3, -2)
  if t[3] == 0 and t.hasKey(3): symexTarget("hit")
proc a2s(n: int) =
  var t = initCountTable[int]()
  t.inc(3, 2)
  t.inc(3, -2)
  if not t.hasKey(3) and t.len == 0 and n == 1: symexTarget("hit")
proc a3(n: int) =
  var t = initCountTable[int]()
  t[3] = 0
  if t[3] == 0 and t.hasKey(3): symexTarget("hit")
proc a3s(n: int) =
  var t = initCountTable[int]()
  t[3] = 0
  if not t.hasKey(3) and t.len == 0 and n == 1: symexTarget("hit")
proc a4(n: int) =
  var t = initCountTable[int]()
  t[3] = 5
  t[3] = 0
  if t.hasKey(3) or t.len != 0: symexTarget("hit")
proc a4s(n: int) =
  var t = initCountTable[int]()
  t[3] = 5
  t[3] = 0
  if not t.hasKey(3) and t.len == 0: symexTarget("hit")
proc a5(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 0)
  if t.hasKey(n) or t.len != 0: symexTarget("hit")
proc a5s(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 0)
  if not t.hasKey(n) and t.len == 0: symexTarget("hit")
proc a6(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  t.inc(n, -2)
  if t.hasKey(n) or t.len != 0: symexTarget("hit")
proc a6s(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 2)
  t.inc(n, -2)
  if not t.hasKey(n) and t.len == 0: symexTarget("hit")
proc a7(n: int) =
  var t = initCountTable[int]()
  t.inc(n, -2)
  if t.hasKey(n) and t[n] == -2 and t.len == 1: symexTarget("hit")
proc a7d(n: int) =
  var t = initCountTable[int]()
  t.inc(n, -2)
  if not t.hasKey(n): symexTarget("hit")
proc d1(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 5)
  t[n] = 0
  if t.hasKey(n) or t.len != 0: symexTarget("hit")
proc d1s(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 5)
  t[n] = 0
  if not t.hasKey(n) and t.len == 0: symexTarget("hit")
proc d2(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 5)
  t.inc(n, 0)
  if t[n] != 5 or t.len != 1: symexTarget("hit")
proc d2s(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 5)
  t.inc(n, 0)
  if t[n] == 5 and t.len == 1: symexTarget("hit")
proc b1(n: int) =
  g = initCountTable[int]()
  g.inc(n, 2)
  g.inc(n, -2)
  if g.hasKey(n) or g.len != 0: symexTarget("hit")
proc b1s(n: int) =
  g = initCountTable[int]()
  g.inc(n, 2)
  g.inc(n, -2)
  if not g.hasKey(n) and g.len == 0: symexTarget("hit")
proc b2(n: int) =
  g = initCountTable[int]()
  g[n] = 0
  if g.hasKey(n) or g.len != 0: symexTarget("hit")
proc b2s(n: int) =
  g = initCountTable[int]()
  g[n] = 0
  if not g.hasKey(n) and g.len == 0: symexTarget("hit")
proc b3(n: int) =
  g = initCountTable[int]()
  g.inc(n, 0)
  if g.hasKey(n) or g.len != 0: symexTarget("hit")
proc b3s(n: int) =
  g = initCountTable[int]()
  g.inc(n, 0)
  if not g.hasKey(n) and g.len == 0: symexTarget("hit")

# ---- a CountTable parameter ----------------------------------------------
proc q1(t: CountTable[int]) =
  if t[3] == 0 and t.hasKey(3): symexTarget("hit")
proc q1s(t: CountTable[int]) =
  if t[3] == 0 and not t.hasKey(3): symexTarget("hit")
proc q1d(t: CountTable[int]) =
  if t[3] != 0 and not t.hasKey(3): symexTarget("hit")
proc q2(t: CountTable[int]) =
  if t.hasKey(3) and t[3] == 2: symexTarget("hit")
proc q2d(t: CountTable[int]) =
  if t[3] == 2 and not t.hasKey(3): symexTarget("hit")
proc q3(t: CountTable[int]) =
  if t.len == 2 and t[1] == 0 and t[2] == 0: symexTarget("hit")
proc q3d(t: CountTable[int]) =
  if t.len == 1 and t.hasKey(1) and t[1] == 0: symexTarget("hit")
proc q4(t: CountTable[int]) =
  if t.len == 2 and t[5] == -3: symexTarget("hit")
proc q5(t: CountTable[int]) =
  if t[3] == 2:
    var u = t
    u.inc(3, -2)
    if not u.hasKey(3) and u.len == t.len - 1: symexTarget("hit")
proc q5d(t: CountTable[int]) =
  if t[3] == 2:
    var u = t
    u.inc(3, -2)
    if u.hasKey(3): symexTarget("hit")
proc q6(t: CountTable[string]) =
  if t.hasKey("a") and t["a"] == 4: symexTarget("hit")
proc q6d(t: CountTable[string]) =
  if t["a"] == 0 and t.hasKey("a"): symexTarget("hit")
proc q7(t: CountTable[int], k: int) =
  if t.hasKey(k) and t[k] == 2 and k == 7: symexTarget("hit")
proc q7d(t: CountTable[int], k: int) =
  if t.hasKey(k) and t[k] == 0: symexTarget("hit")
proc q8(t: CountTable[int], a, b: int) =
  if t[a] == 0 and t.hasKey(b) and a == b: symexTarget("hit")
proc q8s(t: CountTable[int], a, b: int) =
  if t[a] == 0 and t.hasKey(b) and a != b: symexTarget("hit")
proc q9(t: CountTable[int]) =
  if t.len == 3 and not t.hasKey(1) and not t.hasKey(2): symexTarget("hit")

# ---- Deque `$` of strings, `toDeque` of a seq variable --------------------
proc e1(n: int) =
  var d = initDeque[string]()
  d.addLast("a")
  d.addFirst("b")
  if $d == "[\"b\", \"a\"]" and n == 1: symexTarget("hit")
proc e1d(n: int) =
  var d = initDeque[string]()
  d.addLast("a")
  d.addFirst("b")
  if $d == "[\"a\", \"b\"]": symexTarget("hit")
proc e2(s: string) =
  var d = initDeque[string]()
  d.addLast(s)
  if $d == "[\"hi\"]": symexTarget("hit")
proc e2d(s: string) =
  # a symbolic string may hold a byte `addQuoted` escapes: the unsat side is
  # not decided (the decline is at the element), the sat side `e2` is
  var d = initDeque[string]()
  d.addLast(s)
  if $d == "[\"hi\"]" and s != "hi": symexTarget("hit")
proc e3(n: int) =
  var d = initDeque[string]()
  if $d == "[]" and n == 1: symexTarget("hit")
proc f1(n: int) =
  var s = @[1, n]
  var d = toDeque(s)
  if d.len == 2 and d[1] == 5: symexTarget("hit")
proc f1d(n: int) =
  var s = @[1, n]
  var d = toDeque(s)
  if d.len == 2 and d[1] == 5 and n != 5: symexTarget("hit")
proc f2(n: int) =
  var s = @[1, n]
  var d = toDeque(s)
  d.addLast(9)
  if s.len == 2 and d.len == 3: symexTarget("hit")
proc f2d(n: int) =
  var s = @[1, n]
  var d = toDeque(s)
  d.addLast(9)
  if s.len == 3: symexTarget("hit")
proc f3(s: seq[int]) =
  var d = toDeque(s)
  d.addFirst(0)
  if d.len == 3 and d[0] == 0 and d[2] == 4: symexTarget("hit")
proc f3d(s: seq[int]) =
  var d = toDeque(s)
  d.addFirst(0)
  if d.len == 3 and d[0] != 0: symexTarget("hit")

# ---- still declined --------------------------------------------------------
proc x1(n: int) =
  var b: Box
  b.t.inc(n, 2)
  if b.t.hasKey(n): symexTarget("hit")
proc x2(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  var u = initCountTable[int]()
  u.inc(1, -2)
  t.merge(u)
  if t.len == 0: symexTarget("hit")
proc x3(n: int) =
  var t = toCountTable([1, 2, 2])
  if t[2] == 2: symexTarget("hit")
proc x4(n: int) =
  var d = initDeque[string]()
  d.addLast("a\n")
  if $d == "x": symexTarget("hit")
proc x5(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 5)
  if t.largest.key == 2: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "PRC-42e: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 603

suite "PRC-42e: a local or global CountTable never holds a key at 0":
  test "local, every operation":
    unsat(a1); sat(a1s); unsat(a2); sat(a2s); unsat(a3); sat(a3s)
    unsat(a4); sat(a4s); unsat(a5); sat(a5s); unsat(a6); sat(a6s)
    unsat(d1); sat(d1s); unsat(d2); sat(d2s)
  test "a negative count is a key":
    sat(a7); unsat(a7d)
  test "global":
    unsat(b1); sat(b1s); unsat(b2); sat(b2s); unsat(b3); sat(b3s)

suite "PRC-42e: a CountTable parameter":
  test "a present key has a non-zero count":
    unsat(q1); sat(q1s); unsat(q1d)
    sat(q2); unsat(q2d)
    unsat(q3d)
  test "keys no term names are rendered at a non-zero count":
    sat(q3); sat(q9)
  test "a negative count":
    sat(q4)
  test "inc to 0 deletes":
    sat(q5); unsat(q5d)
  test "string keys":
    sat(q6); unsat(q6d)
  test "symbolic keys":
    sat(q7); unsat(q7d)
    unsat(q8); sat(q8s)

suite "PRC-42e: Deque":
  test "$ of string elements":
    sat(e1); unsat(e1d); sat(e2); sat(e3)
  test "toDeque of a seq variable":
    sat(f1); unsat(f1d); sat(f2); unsat(f2d); sat(f3); unsat(f3d)

suite "PRC-42e: what stays declined":
  test "named, not decided":
    for f in [symexFind(x4, tLabel("hit"))]:
      checkpoint show(f.errors)
      check f.status == sxUnknown
      check f.errors.named(feUnsupportedOp)
      check not f.trusted
  test "decided since PRC-42f: a field, merge, toCountTable, largest":
    check pinFind(x1, tLabel("hit")).status == sxSat
    check pinFind(x2, tLabel("hit")).status == sxSat
    check pinFind(x3, tLabel("hit")).status == sxSat
    check pinFind(x5, tLabel("hit")).status == sxSat

  test "an escape-capable symbolic string: the unsat side is not decided":
    let f = symexFind(e2d, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status == sxUnknown
    check f.errors.named(feUnsupportedOp)
    check not f.trusted

suite "PRC-42e: the row's cells are exact":
  test "the cells":
    discard pinExact(a1s, cellKey(axStdlibBody, "tables.CountTable"))
    discard pinExact(e1, cellKey(axStdlibBody, "deques.Deque"))
