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

template probe(nm: string; body: untyped) =
  try:
    echo "PROBE ", nm, " ", body
  except CatchableError as e:
    echo "PROBE ", nm, " WRONG ", e.msg

suite "tsymex_0016_prc05n_usereq":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 815

  test "probe":
    probe("nePutTwice two", pinFind(nePutTwice, tLabel("two")).status)
    probe("nePutTwice one", pinFind(nePutTwice, tLabel("one")).status)
    probe("neHas missing", pinFind(neHas, tLabel("missing")).status)
    probe("neHas found", pinFind(neHas, tLabel("found")).status)
    probe("neDel kept", pinFind(neDel, tLabel("kept")).status)
    probe("neDel gone", pinFind(neDel, tLabel("gone")).status)
    probe("neIter twice", pinFind(neIter, tLabel("twice")).status)
    probe("neIter once", pinFind(neIter, tLabel("once")).status)
    probe("neGet lost", pinFind(neGet, tLabel("lost")).status)
    probe("aePut one", pinFind(aePut, tLabel("one")).status)
    probe("aePut two", pinFind(aePut, tLabel("two")).status)
    probe("aeHas phantom", pinFind(aeHas, tLabel("phantom")).status)
    probe("aeGet overwritten", pinFind(aeGet, tLabel("overwritten")).status)
    probe("aeDel gone", pinFind(aeDel, tLabel("gone")).status)
    probe("coPut two", pinFind(coPut, tLabel("two")).status)
    probe("coPut one", pinFind(coPut, tLabel("one")).status)
    probe("coHas missing", pinFind(coHas, tLabel("missing")).status)
