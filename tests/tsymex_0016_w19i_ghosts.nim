## RFC-0016 W-19i (2)-(3) -- what a container's storage holds where the API
## does not show it.
##
## (3) CountTable `largest` of an empty table, its `assert` compiled out
## (`tables.nim`, 2.2.10): `maxIdx = 0; for h in 1 .. high(t.data)`, then
## `t.data[maxIdx]`. With storage every empty slot is `(default(A), 0)`
## (`delImplIdx` and `clearImpl` reset the key they empty), so the result is
## `(default(A), 0)`; with none (`t.data` never allocated) the read is an
## IndexDefect. Storage appears only where a table first holds a key
## (`insertImpl`) or at `initCountTable`/`toCountTable`, and never goes but by
## an assignment. The walker keeps one ghost bit per local CountTable whose
## every mention it reads (`ctStoreDecl`): exact there; a table it does not
## track (a parameter, one passed by `var`) keeps the named decline.
##
## Every exact verdict is run natively below (Nim 2.2.10, c).
import std/[unittest, tables, deques, strutils]
import nelli
import nelli/symex
import ./w19f_fix_off   # Deque[int16], CountTable[int16]: no assert
import ./s8cu_helpers

const largestSlot0 = cellKey(faGeneric, "w19i_largestSlot0")

# ---- (3) CountTable `largest` of an empty table, no assert ----------------

proc ctEmptyInit(v: int) =         # allocated, never filled
  if v == 4:
    let t = initCountTable[int16]()
    if t.largest == (0'i16, 0): symexTarget("hit")
proc ctEmptyInitT(v: int) =
  if v == 4:
    let t = initCountTable[int16]()
    if t.largest != (0'i16, 0): symexTarget("hit")

proc ctEmptyDefault(v: int) =      # never allocated: IndexDefect
  if v == 4:
    var t: CountTable[int16]
    discard t.largest
    symexTarget("hit")

proc ctEmptied(v: int) =           # filled, then emptied: storage stays
  if v == 4:
    var t: CountTable[int16]
    t.inc(5)
    t.inc(7)
    t.inc(5, -1)
    t.del(7)
    if t.len == 0 and t.largest == (0'i16, 0): symexTarget("hit")
proc ctEmptiedT(v: int) =
  if v == 4:
    var t: CountTable[int16]
    t.inc(5)
    t.inc(7)
    t.inc(5, -1)
    t.del(7)
    if t.len == 0 and t.largest != (0'i16, 0): symexTarget("hit")

proc ctZeroCounts(v: int) =        # a zero count inserts nothing: no storage
  if v == 4:
    var t: CountTable[int16]
    t.inc(3, 0)
    t[4] = 0
    t.del(5)
    discard t.largest
    symexTarget("hit")

proc ctCond(v: int) =              # storage on one side only
  if v > 0 and v < 10:
    var t: CountTable[int16]
    if v > 5:
      t[3] = 2
      t[3] = 0
    if v > 5 and t.largest == (0'i16, 0) and v == 7: symexTarget("hit")
proc ctCondT(v: int) =
  if v > 0 and v < 10:
    var t: CountTable[int16]
    if v > 5:
      t[3] = 2
      t[3] = 0
    if v > 5 and t.largest != (0'i16, 0): symexTarget("hit")
proc ctCondNone(v: int) =          # the other side has none: IndexDefect
  if v > 0 and v < 10:
    var t: CountTable[int16]
    if v > 5:
      t[3] = 2
      t[3] = 0
    if v < 6:
      discard t.largest
      symexTarget("hit")

proc ctAssignNone(v: int) =        # an assignment drops the storage
  if v == 4:
    var u: CountTable[int16]       # declared first: `t = u` copies its bit
    var t = initCountTable[int16]()
    t = u
    discard t.largest
    symexTarget("hit")

proc ctAssignSome(v: int) =        # ... or brings it
  if v == 4:
    var u = toCountTable([3'i16])
    var t: CountTable[int16]
    u.del(3)
    t = u
    if t.largest == (0'i16, 0): symexTarget("hit")
proc ctAssignSomeT(v: int) =
  if v == 4:
    var u = toCountTable([3'i16])
    var t: CountTable[int16]
    u.del(3)
    t = u
    if t.largest != (0'i16, 0): symexTarget("hit")

proc ctMergeEmpty(v: int) =        # merging an empty table allocates nothing
  if v == 4:
    var t: CountTable[int16]
    let u = initCountTable[int16]()
    t.merge(u)
    discard t.largest
    symexTarget("hit")

proc fillAndEmpty(t: var CountTable[int16]) =
  t.inc(1)
  t.del(1)
proc ctByVar(v: int) =             # passed by `var`: not tracked, declined
  if v == 4:
    var t: CountTable[int16]
    fillAndEmpty(t)
    if t.largest == (0'i16, 0): symexTarget("hit")

template exactSat(f, fT: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
  check pinFind(fT, tLabel("hit")).status == sxUnsat

template exactRaise(f: untyped; exn: string) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxRaised
    if r.status == sxRaised:
      check exn in r.raisedTypeId
      check "AssertionDefect" notin r.raisedTypeId

suite "W-19i (3): natively (the walker's ground truth)":
  test "CountTable largest of an empty table, no assert":
    check native(ctEmptyInit(4)) == "hit"
    check native(ctEmptyInitT(4)) == "ran"
    check native(ctEmptyDefault(4)) == "IndexDefect"
    check native(ctEmptied(4)) == "hit"
    check native(ctEmptiedT(4)) == "ran"
    check native(ctZeroCounts(4)) == "IndexDefect"
    check native(ctCond(7)) == "hit"
    check native(ctCond(3)) == "ran"
    check native(ctCondT(7)) == "ran"
    check native(ctCondNone(3)) == "IndexDefect"
    check native(ctCondNone(7)) == "ran"
    check native(ctAssignNone(4)) == "IndexDefect"
    check native(ctAssignSome(4)) == "hit"
    check native(ctAssignSomeT(4)) == "ran"
    check native(ctMergeEmpty(4)) == "IndexDefect"
    check native(ctByVar(4)) == "hit"

suite "W-19i (3): CountTable largest of an empty table (was declined)":
  test "with storage: (default(A), 0)":
    exactSat(ctEmptyInit, ctEmptyInitT)
    exactSat(ctEmptied, ctEmptiedT)
    exactSat(ctAssignSome, ctAssignSomeT)
    exactSat(ctCond, ctCondT)
  test "without storage: IndexDefect":
    exactRaise(ctEmptyDefault, "IndexDefect")
    exactRaise(ctZeroCounts, "IndexDefect")
    exactRaise(ctAssignNone, "IndexDefect")
    exactRaise(ctMergeEmpty, "IndexDefect")
    exactRaise(ctCondNone, "IndexDefect")
  test "a table passed by var is not tracked: declined by name":
    pinDecline(ctByVar, largestSlot0, feUnsupportedOp,
               needle = "slot 0")

suite "W-19i (2)-(3): version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 754
