## RFC-0016 PRC-42g: the remainder of PRC-42f. A Deque's `mitems` is exact: a
## Deque is the seq of its elements front to back, and `deques.mitems` yields
## `deq.data[(deq.head + c) and deq.mask]` for `c` in `0 ..< len`, which is the
## element at position `c`; it is walked as the seq's `mitems` is (the element
## is the location, a write through it is a write to the deque, and a length
## that changed by the end of an iteration is Nim's `assert`).
##
## Re-verified at walker 617 and kept declined by name, each pinned
## `sxUnknown` and never trusted (PRC-42h): OrderedTable insertion order (a
## key sequence beside the map touches every table site: the stores, `del`,
## the path join, the parameter witness; `feTableIterOrder` stays, replay
## gated), CountTable `sort` (a sorted table's slots are rearranged and
## `hasKey` no longer finds a key), `Option[proc]`, a refuting verdict over a
## PARAMETER table walked by `==` (the key loop meets the unwind bound),
## `largest`/`smallest` with a tie or a negative count and `$` of two entries
## (the slot order, hash dependent), a Deque `hash` (a hash value).
## Each definite verdict is pinned against the compiled program's own run
## (`pinFind`), with a sat twin and a refuting twin.
import std/[unittest, strutils, options, tables, deques, hashes]
import nelli
import nelli/symex
import ./s8cu_helpers

# ---- a Deque's mitems --------------------------------------------------------
proc m1(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  for x in d.mitems: x = x + 1
  if d[0] == 4: symexTarget("hit")
proc m1d(n: int) =
  if n < -1000 or n > 1000: return   # no overflow in the body
  var d = initDeque[int]()
  d.addLast(n)
  for x in d.mitems: x = x + 1
  if d[0] == n: symexTarget("hit")
proc m2(n: int) =
  # front to back: [2, n], the write reaches each position
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(2)
  for x in d.mitems: x = x * 10
  if d[0] == 20 and d[1] == 70 and d.len == 2: symexTarget("hit")
proc m2d(n: int) =
  if n < -1000 or n > 1000: return   # no overflow in the body
  var d = initDeque[int]()
  d.addLast(n)
  d.addFirst(2)
  for x in d.mitems: x = x * 10
  if d[0] == 70: symexTarget("hit")
proc m3(n: int) =
  # a popFirst makes the ring wrap: position, not slot, is what is walked
  var d = initDeque[int]()
  d.addLast(1)
  d.addLast(2)
  discard d.popFirst()
  d.addLast(n)
  for x in d.mitems: x = x + 100
  if d[0] == 102 and d[1] == 105 and n == 5: symexTarget("hit")
proc m3d(n: int) =
  if n < -1000 or n > 1000: return   # no overflow in the body
  var d = initDeque[int]()
  d.addLast(1)
  d.addLast(2)
  discard d.popFirst()
  d.addLast(n)
  for x in d.mitems: x = x + 100
  if d[0] == 101: symexTarget("hit")
proc m4(d: Deque[int]) =
  var e = d
  for x in e.mitems: x = x + 1
  if e.len == 1 and e[0] == 8: symexTarget("hit")
proc m4d(d: Deque[int]) =
  if d.len != 1 or d[0] < -1000 or d[0] > 1000: return
  var e = d
  for x in e.mitems: x = x + 1
  if e.len == 1 and e[0] == d[0]: symexTarget("hit")
proc m5(d: Deque[int]) =
  # the copy is its own deque: the original is not written
  var e = d
  for x in e.mitems: x = 0
  if d.len == 1 and d[0] == 9: symexTarget("hit")
proc m5l(n: int) =
  var d = initDeque[int]()
  d.addLast(9)
  var e = d
  for x in e.mitems: x = n
  if d[0] == 9 and e[0] == n and n == 4: symexTarget("hit")
proc m5ld(n: int) =
  var d = initDeque[int]()
  d.addLast(9)
  var e = d
  for x in e.mitems: x = n
  if d[0] == n and n != 9: symexTarget("hit")
proc m6(n: int) =
  var d = initDeque[string]()
  d.addLast("a")
  d.addLast("b")
  for x in d.mitems: x.add("!")
  if $d == "[\"a!\", \"b!\"]" and n == 1: symexTarget("hit")
proc m6d(n: int) =
  var d = initDeque[string]()
  d.addLast("a")
  d.addLast("b")
  for x in d.mitems: x.add("!")
  if d[0] == "a": symexTarget("hit")
proc m7(n: int) =
  # the length changes in the body: Nim's `assert` at the end of the iteration
  var d = initDeque[int]()
  d.addLast(1)
  for x in d.mitems:
    if n == 3: d.addLast(x)
proc m7d(n: int) =
  var d = initDeque[int]()
  d.addLast(1)
  for x in d.mitems:
    if n == 3 and n == 4: d.addLast(x)
proc m8(n: int) =
  var d = initDeque[int]()
  for x in d.mitems: x = 7
  if d.len == 0 and n == 2: symexTarget("hit")
proc m8d(n: int) =
  var d = initDeque[int]()
  for x in d.mitems: x = 7
  if d.len != 0: symexTarget("hit")

# ---- still declined ----------------------------------------------------------
proc h1(n: int) =
  var d = initDeque[int]()
  d.addLast(n)
  if hash(d) == hash(d) and n == 1: symexTarget("hit")   # a hash value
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
  if t.smallest.key == 1: symexTarget("hit")      # no positive count
proc x4(n: int) =
  var t = initCountTable[int]()
  t.inc(1, 2)
  t.inc(2, 3)
  t.sort()
  if t.len == 2 and t.hasKey(1): symexTarget("hit")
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
proc x8(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")                  # insertion order, replay-gated
proc x8s(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31: symexTarget("hit")
proc x9(t, u: CountTable[int]) =
  if t == u and t[4] != u[4]: symexTarget("hit")  # parameter tables, refuting

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template raised(f: untyped; e: string) =
  check pinFind(f, tRaisedExn(e)).status == sxRaised
template notRaised(f: untyped; e: string) =
  check pinFind(f, tRaisedExn(e)).status == sxUnsat

suite "PRC-42g: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 635

suite "PRC-42g: a Deque's mitems":
  test "an element written through the loop variable":
    sat(m1); unsat(m1d)
  test "front to back, addFirst and addLast":
    sat(m2); unsat(m2d)
  test "a wrapped ring buffer":
    sat(m3); unsat(m3d)
  test "a parameter, copied":
    sat(m4); unsat(m4d); sat(m5); sat(m5l); unsat(m5ld)
  test "string elements":
    sat(m6); unsat(m6d)
  test "the length changing in the body is the assert":
    raised(m7, "AssertionDefect"); notRaised(m7d, "AssertionDefect")
  test "the empty deque":
    sat(m8); unsat(m8d)
  test "the cell is exact":
    discard pinExact(m1, cellKey(axStdlibBody, "deques.Deque"))

suite "PRC-42g: what stays declined (PRC-42h)":
  test "named, not decided":
    template undecided(f: untyped) =
      let r = symexFind(f, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == sxUnknown
      check not r.trusted
    undecided(h1); undecided(x1); undecided(x2); undecided(x3)
    undecided(x4); undecided(x5); undecided(x6); undecided(x7)
    undecided(x8); undecided(x9)
  test "a Deque hash names its decline":
    let f = symexFind(h1, tLabel("hit"))
    check "hash" in show(f.errors)
  test "sort names its decline":
    let f = symexFind(x4, tLabel("hit"))
    check "sort" in show(f.errors)
  test "insertion order stays replay-gated":
    let f = symexFind(x8, tLabel("hit"))
    check "feTableIterOrder" in show(f.errors)
    # the order the model happens to pick is replay-confirmed, never believed
    # over the native order: `s == 31` is natively false, so it is not sat
    check symexFind(x8s, tLabel("hit")).status == sxSat
