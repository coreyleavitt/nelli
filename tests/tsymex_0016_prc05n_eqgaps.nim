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

# A builtin key under a module-local `==` that always holds and one `hash`:
# natively a Table of it holds one entry, whatever is put.
proc `==`(a, b: uint8): bool = true
proc hash(x: uint8): Hash = 0

proc u8Param(t: Table[uint8, int]) =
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

proc hsBorrow(n: int) =
  var s = initHashSet[D]()
  s.incl D(1)
  s.incl D(n)
  if s.len == 1: symexTarget("one")
  if s.len == 2: symexTarget("two")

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

# RFC-0016 INT-103: a Table behind a type alias. The parameter scan
# (`tabParamUserEq`) read an alias of a seq or an array (its implementation a
# `seq[...]` / `array[...]` node) as holding nothing, read an alias of the
# Table itself through `getTypeImpl` (the Table's own object, no `Table[...]`
# in it), and read an instance of a generic type only by its arguments (a
# generic alias `GTab[H]`, an object `Box[H]` with a Table field), so the
# program's `==` on the key went unseen and `sxSat` was trusted.
type
  HRows = seq[Table[H, int]]
  HArr = array[2, Table[H, int]]
  HTab = Table[H, int]
  GTab[T] = Table[T, int]
  Box[T] = object
    t: Table[T, int]

proc rowsParam(r: HRows) =
  if r.len == 1 and r[0].len == 2: symexTarget("two")

proc arrParam(a: HArr) =
  if a[0].len == 2: symexTarget("two")

proc tabAliasParam(t: HTab) =
  if t.len == 2: symexTarget("two")

proc gtabParam(t: GTab[H]) =
  if t.len == 2: symexTarget("two")

proc boxParam(b: Box[H]) =
  if b.t.len == 2: symexTarget("two")

# The same aliases of a Table of `int` keys (the library's `==`): exact.
type
  IRows = seq[Table[int, int]]
  ITab = Table[int, int]

proc iRowsParam(r: IRows) =
  if r.len == 1 and r[0].len == 2: symexTarget("two")
  if r.len == 1 and r[0].len < 0: symexTarget("never")

proc iTabParam(t: ITab) =
  if t.len == 2: symexTarget("two")
  if t.len < 0: symexTarget("never")

proc iGTabParam(t: GTab[int]) =
  if t.len == 2: symexTarget("two")
  if t.len < 0: symexTarget("never")

proc iBoxParam(b: Box[int]) =
  if b.t.len == 2: symexTarget("two")
  if b.t.len < 0: symexTarget("never")

suite "tsymex_0016_prc05n_eqgaps":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 757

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
    block:
      var t = initTable[uint8, int]()
      t[1'u8] = 1
      t[2'u8] = 2
      echo "NATIVE u8 len ", t.len

  test "a module-level Table":
    # A module-level Table is not read by the walk at all.
    pinDecline(globLen, declKey, feGlobalReadUnmodelled, tLabel("two"))
    pinDecline(globLen, declKey, feGlobalReadUnmodelled, tLabel("one"))
    pinDecline(globPut, declKey, feUnsupportedOp, tLabel("two"),
               needle = "compares the")
    pinDecline(globPut, declKey, feUnsupportedOp, tLabel("one"),
               needle = "compares the")

  test "a builtin key under a module-local ==":
    # Natively the instance calls the module's `==` (`NATIVE i16 len 2`).
    pinDecline(i16Put, declKey, feUnsupportedOp, tLabel("two"),
               needle = "compares the")
    pinDecline(i16Put, declKey, feUnsupportedOp, tLabel("one"),
               needle = "compares the")
    pinDecline(i16Has, declKey, feUnsupportedOp, tLabel("missing"),
               needle = "compares the")
    pinDecline(i16Has, declKey, feUnsupportedOp, tLabel("found"),
               needle = "compares the")
    pinDecline(i16Param, declKey, feUnsupportedOp, tLabel("two"),
               needle = "whose `==` is the program's own")
    pinDecline(u8Param, declKey, feUnsupportedOp, tLabel("two"),
               needle = "whose `==` is the program's own")

  test "a HashSet of an enum with the program's ==":
    pinDecline(hsIncl, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(hsIncl, declKey, feUnsupportedOp, tLabel("one"))
    pinDecline(hsHas, declKey, feUnsupportedOp, tLabel("missing"))
    pinDecline(hsHas, declKey, feUnsupportedOp, tLabel("found"))
    pinDecline(hsHMerge, declKey, feUnsupportedOp, tLabel("one"))
    pinDecline(hsHMerge, declKey, feUnsupportedOp, tLabel("two"))
    pinDecline(hsParam, declKey, feUnsupportedOp, tLabel("two"))

  test "a borrowed == is the base's":
    # A distinct Table key is not modelled at all: the guard does not fire
    # (the borrowed `==` is int's), the key type declines.
    pinDecline(bPut, declKey, seUnsupportedTableKeyType, tLabel("one"),
               excluding = {feUnsupportedOp})
    pinDecline(bParam, declKey, feUnsupportedWitnessType, tLabel("two"),
               excluding = {feUnsupportedOp})
    # A HashSet of it is (HRV-81f): exact, the guard passes the borrow.
    check pinFind(hsBorrow, tLabel("one")).status == sxSat
    check pinFind(hsBorrow, tLabel("two")).status == sxSat
    # DG's borrowed `==` is G's own.
    pinDecline(bgPut, declKey, feUnsupportedOp, tLabel("two"),
               needle = "compares the")
    pinDecline(bgParam, declKey, feUnsupportedWitnessType, tLabel("two"))

  test "INT-103: a Table behind an alias":
    check parseInt(symexWalkerVersion) >= 865
    pinDecline(rowsParam, declKey, feUnsupportedOp, tLabel("two"),
               needle = "whose `==` is the program's own")
    pinDecline(arrParam, declKey, feUnsupportedOp, tLabel("two"),
               needle = "whose `==` is the program's own")
    pinDecline(tabAliasParam, declKey, feUnsupportedOp, tLabel("two"),
               needle = "whose `==` is the program's own")
    pinDecline(boxParam, declKey, feUnsupportedOp, tLabel("two"),
               needle = "whose `==` is the program's own")
    # A generic alias's parameter is declined as a type the walk does not
    # model before the scan's answer is read (the scan declines it too:
    # `tabGenericAlias`).
    pinDecline(gtabParam, declKey, feUnsupportedParamType, tLabel("two"))

  test "INT-103: the same aliases of an int-keyed Table stay exact":
    let r1 = pinFind(iRowsParam, tLabel("two"))
    let r2 = pinFind(iRowsParam, tLabel("never"))
    let r3 = pinFind(iTabParam, tLabel("two"))
    let r4 = pinFind(iTabParam, tLabel("never"))
    let r7 = pinFind(iBoxParam, tLabel("two"))
    let r8 = pinFind(iBoxParam, tLabel("never"))
    echo "I103 EXACT ", [r1.status, r2.status, r3.status, r4.status,
                         r7.status, r8.status]
    check r1.status == sxSat and r1.trusted
    check r2.status == sxUnsat and r2.trusted
    check r3.status == sxSat and r3.trusted
    check r4.status == sxUnsat and r4.trusted
    check r7.status == sxSat and r7.trusted
    check r8.status == sxUnsat and r8.trusted
    # A generic alias of an int-keyed Table: the walk's own parameter
    # decline (a precision gap outside INT-103, unchanged by it).
    pinDecline(iGTabParam, declKey, feUnsupportedParamType, tLabel("two"))
