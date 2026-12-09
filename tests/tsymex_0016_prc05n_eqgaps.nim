## RFC-0016 PRC-05n step 4f. The gaps of the key `==` guard (step 4e).
##
## A module-level Table of a key type with its own `==`; builtin `int16` and
## `string` keys under a module-local `==`; a `HashSet` of an enum element
## with the program's `==`; a `distinct` key whose `==` is borrowed (the
## base's: faithful). Every definite verdict is `pinFind`ed natively.
import std/[unittest, strutils, tables, sets, hashes]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05n_eqgaps")

template probe(nm: string; body: untyped) =
  try:
    echo "PROBE ", nm, " ", body
  except CatchableError as e:
    echo "PROBE ", nm, " WRONG ", e.msg

# `==` never holds.
type G = enum g0, g1, g2, g3
proc `==`(a, b: G): bool = false

# `==` always holds and every key hashes to 0.
type H = enum h0, h1, h2, h3
proc hash(x: H): Hash = 0
proc `==`(a, b: H): bool = true

# A module-level Table: natively one entry (the two keys merge).
var gH = initTable[H, int]()
gH[h1] = 1
gH[h2] = 2

proc globLen(n: int) =
  if gH.len == 2: symexTarget("two")
  if gH.len == 1: symexTarget("one")

var gG = initTable[G, int]()

proc globPut(n: int) =
  gG.clear()
  gG[g1] = 1
  gG[g1] = n
  if gG.len == 2: symexTarget("two")
  if gG.len == 1: symexTarget("one")

# A builtin key under a module-local `==`.
proc `==`(a, b: int16): bool = false

proc i16Put(n: int) =
  var t = initTable[int16, int]()
  t[1'i16] = 1
  t[1'i16] = n
  if t.len == 2: symexTarget("two")
  if t.len == 1: symexTarget("one")

proc i16Has(n: int) =
  var t = initTable[int16, int]()
  t[1'i16] = n
  if not t.hasKey(1'i16): symexTarget("missing")
  if t.hasKey(1'i16): symexTarget("found")

proc i16Param(t: Table[int16, int]) =
  if t.len == 2: symexTarget("two")

# A HashSet of an enum element with the program's `==`.
proc hsIncl(n: int) =
  var s = initHashSet[G]()
  s.incl g1
  s.incl g1
  if s.len == 2: symexTarget("two")
  if s.len == 1: symexTarget("one")

proc hsHas(n: int) =
  var s = initHashSet[G]()
  s.incl g1
  if g1 notin s: symexTarget("missing")
  if g1 in s: symexTarget("found")

proc hsHMerge(n: int) =
  var s = initHashSet[H]()
  s.incl h1
  s.incl h2
  if s.len == 1: symexTarget("one")
  if s.len == 2: symexTarget("two")

proc hsParam(s: HashSet[H]) =
  if s.len == 2: symexTarget("two")

# A `distinct` key whose `==` and `hash` are borrowed: the base's own.
type D = distinct int
proc `==`(a, b: D): bool {.borrow.}
proc hash(x: D): Hash {.borrow.}

proc bPut(n: int) =
  var t = initTable[D, int]()
  t[D(1)] = 1
  t[D(n)] = 2
  if t.len == 1: symexTarget("one")
  if t.len == 2: symexTarget("two")

proc bParam(t: Table[D, int]) =
  if t.len == 2: symexTarget("two")

# A borrow whose base is G: G's own `==`.
type DG = distinct G
proc `==`(a, b: DG): bool {.borrow.}
proc hash(x: DG): Hash {.borrow.}

proc bgPut(n: int) =
  var t = initTable[DG, int]()
  t[DG(g1)] = 1
  t[DG(g1)] = n
  if t.len == 2: symexTarget("two")

proc bgParam(t: Table[DG, int]) =
  if t.len == 2: symexTarget("two")

suite "tsymex_0016_prc05n_eqgaps":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 815

  test "native":
    block:
      var t = initTable[int16, int]()
      t[1'i16] = 1
      t[1'i16] = 2
      echo "NATIVE i16 len ", t.len, " has ", t.hasKey(1'i16)
    block:
      var s = initHashSet[G]()
      s.incl g1
      s.incl g1
      echo "NATIVE hsG len ", s.len, " in ", g1 in s
    block:
      var s = initHashSet[H]()
      s.incl h1
      s.incl h2
      echo "NATIVE hsH len ", s.len
    echo "NATIVE gH len ", gH.len

  test "probe":
    probe("globLen two", pinFind(globLen, tLabel("two")).status)
    probe("globLen one", pinFind(globLen, tLabel("one")).status)
    probe("globPut two", pinFind(globPut, tLabel("two")).status)
    probe("globPut one", pinFind(globPut, tLabel("one")).status)
    probe("i16Put two", pinFind(i16Put, tLabel("two")).status)
    probe("i16Put one", pinFind(i16Put, tLabel("one")).status)
    probe("i16Has missing", pinFind(i16Has, tLabel("missing")).status)
    probe("i16Has found", pinFind(i16Has, tLabel("found")).status)
    probe("i16Param two", pinFind(i16Param, tLabel("two")).status)
    probe("hsIncl two", pinFind(hsIncl, tLabel("two")).status)
    probe("hsIncl one", pinFind(hsIncl, tLabel("one")).status)
    probe("hsHas missing", pinFind(hsHas, tLabel("missing")).status)
    probe("hsHas found", pinFind(hsHas, tLabel("found")).status)
    probe("hsHMerge one", pinFind(hsHMerge, tLabel("one")).status)
    probe("hsHMerge two", pinFind(hsHMerge, tLabel("two")).status)
    probe("hsParam two", pinFind(hsParam, tLabel("two")).status)
    probe("bPut one", pinFind(bPut, tLabel("one")).status)
    probe("bPut two", pinFind(bPut, tLabel("two")).status)
    probe("bParam two", pinFind(bParam, tLabel("two")).status)
    probe("bgPut two", pinFind(bgPut, tLabel("two")).status)
    probe("bgParam two", pinFind(bgParam, tLabel("two")).status)
