## RFC-0016 W-19i (1) -- a Table `for` whose body changes the table at an
## earlier entry follows Nim's walk, where it is known at parse time.
##
## An OrderedTable's walk follows `next` from a saved slot index
## (`forAllOrderedPairs` reads it before the yield); `enlarge` (at
## `mustRehash`) relays the slots out by the capacity, and `del` rebuilds them
## in entry order, so the saved index reads another array. A plain Table's
## walk counts `0 .. high(t.data)` fixed at the start, over the current slots.
## The model enumerated the entries taken at the loop's start, so every such
## change declined by name (`for/table/lenChangedAssertOff`, "removed from the
## Table").
##
## Now, for a local Table or OrderedTable with integer keys built in the loop's
## own statement list by unconditional inserts and deletes on literal keys (a
## literal or default slot count), under a body whose changes are
## unconditional or decided by the loop key or the table's length, the parser
## runs `tables.nim`'s layout (`hashWangYi1`, the probe, `enlarge`, `del`'s
## rebuild or backshift: `smt/tabslots`) and unrolls the walk over the keys
## Nim yields, in Nim's order. A walk that never ends (`del(2); t[5] = 50` at
## the first of {1, 2}: an emptied slot's `next` is 0 and slot 0 is empty)
## keeps the named decline: the walker has no non-termination verdict.
##
## Every shape is run natively below (Nim 2.2.10, c); the hang is not.
import std/[unittest, tables, strutils]
import nelli
import nelli/symex
import ./w19g_fix_off   # OrderedTable[int16, int16] `keys`/`pairs` and
                        # Table[int16, int16] `keys`: no length assert
import ./s8cu_helpers

const removedKey = cellKey(faGeneric, "w19i_walkHangs")

proc wideUnwind(): SymexSettings =
  ## The literal-array inserts and the walks run past the default unwind (5).
  result = pinSettingsConst
  result.budget.maxLoopUnwind = 10
const wide = wideUnwind()

# ---- an insert that enlarges, then its delete, at an earlier entry --------

proc insGrowDel(v: int) =          # 8 slots: at 3, 20 enlarges to 16 and its
  if v == 4:                       # `del` relays the 16: 1, 2, 3, 7
    var t = initOrderedTable[int, int](2)
    for k in [1, 2, 3, 6, 7]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + k
      if k == 3:
        t[20] = 20
        t.del(20)
    if s == 1237: symexTarget("hit")
proc insGrowDelT(v: int) =
  if v == 4:
    var t = initOrderedTable[int, int](2)
    for k in [1, 2, 3, 6, 7]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + k
      if k == 3:
        t[20] = 20
        t.del(20)
    if s != 1237: symexTarget("hit")

proc insGrowDel16(v: int) =        # `int16` keys {1 .. 5}: only key 1's slot
  if v == 4:                       # moves, the walk reads 1 .. 5
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 4, 5]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + int(k)
      if k == 3:
        t[20] = 20
        t.del(20)
    if s == 12345: symexTarget("hit")
proc insGrowDel16T(v: int) =
  if v == 4:
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 4, 5]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + int(k)
      if k == 3:
        t[20] = 20
        t.del(20)
    if s != 12345: symexTarget("hit")

# ---- an insert that enlarges, kept ------------------------------------------

proc insGrowOff(v: int) =          # no assert (`int16`): the new key is
  if v == 4:                       # visited, 1 .. 6
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 4, 5]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + int(k)
      if k == 1 and t.len == 5: t[6] = 6
    if s == 123456: symexTarget("hit")
proc insGrowOffT(v: int) =
  if v == 4:
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 4, 5]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + int(k)
      if k == 1 and t.len == 5: t[6] = 6
    if s != 123456: symexTarget("hit")

proc insGrowOn(v: int) =           # with the assert (`int32`): AssertionDefect
  if v == 4:
    var t = initOrderedTable[int32, int32](2)
    for k in [1'i32, 2, 3, 4, 5]: t[k] = k
    for k, x in t.pairs:
      if k == 1 and t.len == 5: t[6] = 6
    symexTarget("hit")

# ---- a held key deleted and put back ----------------------------------------

proc delReput(v: int) =            # at 1: 2 is put back last, 3 is skipped:
  if v > 0 and v < 9:              # 1, 2, the value read live
    var t = initOrderedTable[int, int]()
    for k in [1, 2, 3]: t[k] = k
    var s = 0
    var sum = 0
    for k, x in t.pairs:
      s = s * 10 + k
      sum = sum + x
      if k == 1:
        t.del(2)
        t[2] = v
    if s == 12 and sum == 1 + v: symexTarget("hit")
proc delReputT(v: int) =
  if v > 0 and v < 9:
    var t = initOrderedTable[int, int]()
    for k in [1, 2, 3]: t[k] = k
    var s = 0
    var sum = 0
    for k, x in t.pairs:
      s = s * 10 + k
      sum = sum + x
      if k == 1:
        t.del(2)
        t[2] = v
    if s != 12 or sum != 1 + v: symexTarget("hit")

# ---- a plain Table: the slots, by the hashes --------------------------------

proc tabInsDel(v: int) =           # 8 slots: at 3, 20 enlarges to 16 and its
  if v == 4:                       # `del` backshifts: 3, 2, 6, 7 (1 skipped)
    var t = initTable[int, int](2)
    for k in [1, 2, 3, 6, 7]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + k
      if k == 3:
        t[20] = 20
        t.del(20)
    if s == 3267: symexTarget("hit")
proc tabInsDelT(v: int) =
  if v == 4:
    var t = initTable[int, int](2)
    for k in [1, 2, 3, 6, 7]: t[k] = k
    var s = 0
    for k, x in t.pairs:
      s = s * 10 + k
      if k == 3:
        t[20] = 20
        t.del(20)
    if s != 3267: symexTarget("hit")

# ---- a walk that never ends: declined ---------------------------------------

proc ordKeptHang(v: int) =         # `del` relays {1, 2}; the saved index is
  if v == 4:                       # 2's old slot, now empty, `next` 0, and
    var t = initOrderedTable[int, int]()   # slot 0 is empty: no end
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + x
      if k == 1:
        t.del(2)
        t[5] = 50
    if s == 60: symexTarget("hit")

template exactSat(f, fT: untyped) =
  check pinFind(f, tLabel("hit"), wide).status == sxSat
  check pinFind(fT, tLabel("hit"), wide).status == sxUnsat

suite "W-19i (1): natively (the walker's ground truth)":
  test "an insert that enlarges, then its delete":
    check native(insGrowDel(4)) == "hit"
    check native(insGrowDelT(4)) == "ran"
    check native(insGrowDel16(4)) == "hit"
    check native(insGrowDel16T(4)) == "ran"
  test "an insert that enlarges, kept":
    check native(insGrowOff(4)) == "hit"
    check native(insGrowOffT(4)) == "ran"
    check native(insGrowOn(4)) == "AssertionDefect"
  test "a held key deleted and put back":
    check native(delReput(7)) == "hit"
    check native(delReputT(7)) == "ran"
  test "a plain Table":
    check native(tabInsDel(4)) == "hit"
    check native(tabInsDelT(4)) == "ran"
    # `ordKeptHang` is not run: it never ends.

suite "W-19i (1): the walk at an earlier entry is exact":
  test "an insert that enlarges, then its delete: 1, 2, 3, 7":
    exactSat(insGrowDel, insGrowDelT)
  test "the same over `int16` {1 .. 5}: 1 .. 5":
    exactSat(insGrowDel16, insGrowDel16T)
  test "an insert that enlarges, no assert: 1 .. 6":
    exactSat(insGrowOff, insGrowOffT)
  test "an insert that enlarges, with the assert: AssertionDefect":
    let r = pinFind(insGrowOn, tLabel("hit"), wide)
    check r.status == sxRaised
    if r.status == sxRaised: check "AssertionDefect" in r.raisedTypeId
  test "a held key deleted and put back: 1, 2, the value live":
    exactSat(delReput, delReputT)
  test "a plain Table, an insert that enlarges then its delete: 3, 2, 6, 7":
    exactSat(tabInsDel, tabInsDelT)

suite "W-19i (1): a walk that never ends declines by name":
  test "`del(2); t[5] = 50` at the first of {1, 2}":
    pinDecline(ordKeptHang, removedKey, feUnsupportedOp,
               needle = "removed from the Table")

suite "W-19i (1): version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 752

