## RFC-0016 PRC-05n step 4e. A key type whose `==` is not faithful.
##
## Nim's `Table` finds a key by its hash code and then the `==` its key type
## resolves to where the Table's routines are instantiated (`rawGetKnownHC`:
## `t.data[h].hcode == hc and t.data[h].key == key`). A `==` that is not an
## equivalence, or that holds for keys whose hashes differ, makes the Table
## keep duplicates, miss a key it holds, or merge distinct keys. The walker's
## general Table model keys entries by value, so it applies only where the
## instance reaches the library's `==`. Every definite verdict is `pinFind`ed
## against the compiled run.
import std/[unittest, strutils, tables, hashes]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05n_usereq")

# `==` never holds: every put inserts, nothing is found.
type G = enum g0, g1, g2, g3
proc `==`(a, b: G): bool = false

proc nePutTwice(n: int) =
  var t = initTable[G, int]()
  t[g1] = 1
  t[g1] = n
  if t.len == 2: symexTarget("two")
  if t.len == 1: symexTarget("one")

proc neHas(n: int) =
  var t = initTable[G, int]()
  t[g1] = n
  if not t.hasKey(g1): symexTarget("missing")
  if t.hasKey(g1): symexTarget("found")

proc neDel(n: int) =
  var t = initTable[G, int]()
  t[g1] = n
  t.del(g1)
  if t.len == 1: symexTarget("kept")
  if t.len == 0: symexTarget("gone")

proc neIter(n: int) =
  var t = initTable[G, int]()
  t[g1] = 1
  t[g1] = n
  var c = 0
  for k, v in t:
    inc c
  if c == 2: symexTarget("twice")
  if c == 1: symexTarget("once")

proc neGet(n: int) =
  var t = initTable[G, int]()
  t[g1] = n
  if n != 0 and t.getOrDefault(g1) == 0: symexTarget("lost")

# `==` always holds and every key hashes to 0: every key is one key.
type H = enum h0, h1, h2, h3
proc hash(x: H): Hash = 0
proc `==`(a, b: H): bool = true

proc aePut(n: int) =
  var t = initTable[H, int]()
  t[h1] = 1
  t[h2] = n
  if t.len == 1: symexTarget("one")
  if t.len == 2: symexTarget("two")

proc aeHas(n: int) =
  var t = initTable[H, int]()
  t[h1] = n
  if t.hasKey(h3): symexTarget("phantom")

proc aeGet(n: int) =
  var t = initTable[H, int]()
  t[h1] = 1
  t[h2] = n
  if n != 1 and t.getOrDefault(h1) == n: symexTarget("overwritten")

proc aeDel(n: int) =
  var t = initTable[H, int]()
  t[h1] = n
  t.del(h2)
  if t.len == 0: symexTarget("gone")

# `==` an equivalence the library's hash does not respect: i0 == i1, but
# their hashes differ, so the Table never compares them.
type I = enum i0, i1, i2, i3
proc `==`(a, b: I): bool = ord(a) div 2 == ord(b) div 2

proc coPut(n: int) =
  var t = initTable[I, int]()
  t[i0] = 1
  t[i1] = n
  if t.len == 2: symexTarget("two")
  if t.len == 1: symexTarget("one")

proc coHas(n: int) =
  var t = initTable[I, int]()
  t[i0] = n
  if not t.hasKey(i1): symexTarget("missing")

# A tuple key: system's tuple `==` compares the fields with their own `==`,
# G's here.
proc tuPutTwice(n: int) =
  var t = initTable[(G, int), int]()
  t[(g1, 0)] = 1
  t[(g1, 0)] = n
  if t.len == 2: symexTarget("two")

# An OrderedTable and a CountTable reach the key's `==` the same way.
proc ordPutTwice(n: int) =
  var t = initOrderedTable[G, int]()
  t[g1] = 1
  t[g1] = n
  if t.len == 2: symexTarget("two")

proc cntInc(n: int) =
  var t = initCountTable[G]()
  t.inc(g1)
  t.inc(g1)
  if t.len == 2: symexTarget("two")

proc inTwice(n: int) =
  var t = initTable[G, int]()
  t[g1] = n
  if g1 notin t: symexTarget("missing")

# A Table parameter only read by `len` and iterated: no routine comparing
# keys is called in the routine.
proc paramLen(t: Table[H, int]) =
  if t.len == 2: symexTarget("two")

proc paramIter(t: Table[H, int]) =
  var c = 0
  for k, v in t: inc c
  if c == 2: symexTarget("two")

# RFC-0016 INT-119: a template's product names its parameter `k {.inject.}`,
# a PragmaExpr that carries no type of its own; the scan reads the declared
# type and still sees the Table's key.
template tabP(name: untyped; K: typedesc) =
  proc name(t: Table[K, int]; k {.inject.}: int) =
    if t.len == 2 and k == 7: symexTarget("hit")
tabP(tmplUserEq, H)
tabP(tmplPlain, int)

suite "tsymex_0016_prc05n_usereq":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 757

  test "== never holds: duplicates, misses":
    pinDecline(nePutTwice, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(nePutTwice, declKey, feUnsupportedOp, tLabel("one"))
    pinDecline(neHas, declKey, feUnsupportedOp, tLabel("missing"))
    pinDecline(neHas, declKey, feUnsupportedOp, tLabel("found"))
    pinDecline(neDel, declKey, feUnsupportedOp, tLabel("kept"))
    pinDecline(neDel, declKey, feUnsupportedOp, tLabel("gone"))
    pinDecline(neIter, declKey, feUnsupportedOp, tLabel("twice"))
    pinDecline(neIter, declKey, feUnsupportedOp, tLabel("once"))
    pinDecline(neGet, declKey, feUnsupportedOp, tLabel("lost"))
    pinDecline(inTwice, declKey, feUnsupportedOp, tLabel("missing"))

  test "== always holds under one hash: keys merge":
    pinDecline(aePut, declKey, feUnsupportedOp, tLabel("one"))
    pinDecline(aePut, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(aeHas, declKey, feUnsupportedOp, tLabel("phantom"))
    pinDecline(aeGet, declKey, feUnsupportedOp, tLabel("overwritten"))
    pinDecline(aeDel, declKey, feUnsupportedOp, tLabel("gone"))

  test "an equivalence the hash does not respect":
    pinDecline(coPut, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(coPut, declKey, feUnsupportedOp, tLabel("one"))
    pinDecline(coHas, declKey, feUnsupportedOp, tLabel("missing"))

  test "a tuple key, an OrderedTable, a CountTable":
    pinDecline(tuPutTwice, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(ordPutTwice, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(cntInc, declKey, feUnsupportedOp, tLabel("two"))

  test "a Table parameter of a key type with its own ==":
    # The witness's Table is built natively with the program's `==`: two
    # keys the walk holds apart are one entry there.
    pinDecline(paramLen, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(paramIter, declKey, feUnsupportedOp, tLabel("two"))

  test "INT-119: a template's Table parameter named by a pragma expression":
    # The key type's `==` is the program's own: still a decline.
    pinDecline(tmplUserEq, declKey, feUnsupportedOp, tLabel("hit"),
               needle = "PRC-05n")

  test "INT-119: the same template over an int key is not declined":
    var t = initTable[int, int]()
    t[1] = 1
    t[2] = 2
    check native(tmplPlain(t, 7)) == "hit"
    let r = pinFind(tmplPlain, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    for e in r.errors: check "PRC-05n" notin e.msg
  test "INT-119: walker version floor":
    check parseInt(symexWalkerVersion) >= 770
