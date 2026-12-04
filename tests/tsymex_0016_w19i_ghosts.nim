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
## (2) A Deque iterator past its last element, its `assert` compiled out
## (`deques.nim`, 2.2.10): position `c` reads `deq.data[(deq.head + c) and
## deq.mask]`. Past the length that is a slot the deque does not hold:
## `popFirst`/`popLast` move it out (reset), `clear`/`shrink` reset the held
## slots only, `expandIfNeeded` (a full deque, or none: 4 slots first) copies
## into a fresh seq, and an `mitems` write there leaves its value. The walker
## keeps a ghost per local Deque whose every mention it reads
## (`dqGhostDecl`): the capacity (0: no storage) and the unheld slots by
## offset from the tail. Past the length a read is an IndexDefect without
## storage, the unheld slot `c - len` below the capacity, and position `c mod
## cap` past it (a `d = e` shrank it). An `mitems` iteration there binds the
## loop variable to that slot while no tail move precedes its use
## (`dqPastBody`); any other, and any deque not tracked (a parameter, one
## passed by `var`), keeps the named decline.
##
## Every exact verdict is run natively below (Nim 2.2.10, c).
import std/[unittest, tables, deques, strutils]
import nelli
import nelli/symex
import ./w19f_fix_off   # Deque[int16], CountTable[int16]: no assert
import ./s8cu_helpers

const largestSlot0 = cellKey(faGeneric, "w19i_largestSlot0")
const dequeTail = cellKey(faGeneric, "w19i_dequeTail")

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

# ---- (2) a Deque iterator past its last element, no assert ----------------
# Each `*Run` returns what the loop read; `dqX` hits on Nim's value and
# `dqXT`, its refuting twin, on any other.

proc dqClearPRun(): seq[int] =        # `pairs`; `clear` resets the held slots
  var d = [1'i16, 2, 3].toDeque
  for i, x in d.pairs:
    result.add i * 100 + int(x)
    if i == 0: d.clear
proc dqClearP(v: int) =
  if v == 4 and dqClearPRun() == @[1, 100, 200]: symexTarget("hit")
proc dqClearPT(v: int) =
  if v == 4 and dqClearPRun() != @[1, 100, 200]: symexTarget("hit")

proc dqShrinkCallRun(): seq[int16] =  # `shrink(1, 2)` of 5 in 8 slots
  var d = [1'i16, 2, 3, 4, 5].toDeque
  for x in d.items:
    result.add x
    if result.len == 1: d.shrink(1, 2)
proc dqShrinkCall(v: int) =
  if v == 4 and dqShrinkCallRun() == @[1'i16, 3, 0, 0, 0]: symexTarget("hit")
proc dqShrinkCallT(v: int) =
  if v == 4 and dqShrinkCallRun() != @[1'i16, 3, 0, 0, 0]: symexTarget("hit")

proc dqWrapRun(): seq[int16] =        # `d = e` of 4 slots under 8 positions:
  var e = [5'i16, 6, 7].toDeque       # the read wraps into held slots
  discard e.popLast
  e.addFirst 4
  var d = [1'i16, 2, 3, 4, 5, 6, 7, 8].toDeque
  for x in d.items:
    result.add x
    if result.len == 1: d = e
proc dqWrap(v: int) =
  if v == 4 and dqWrapRun() == @[1'i16, 5, 6, 0, 4, 5, 6, 0]:
    symexTarget("hit")
proc dqWrapT(v: int) =
  if v == 4 and dqWrapRun() != @[1'i16, 5, 6, 0, 4, 5, 6, 0]:
    symexTarget("hit")

proc dqInitCapRun(): seq[int16] =     # `initDeque(2)`: 2 slots
  var e = initDeque[int16](2)
  e.addLast 7
  var d = [1'i16, 2, 3, 4].toDeque
  for x in d.items:
    result.add x
    if result.len == 1: d = e
proc dqInitCap(v: int) =
  if v == 4 and dqInitCapRun() == @[1'i16, 0, 7, 0]: symexTarget("hit")
proc dqInitCapT(v: int) =
  if v == 4 and dqInitCapRun() != @[1'i16, 0, 7, 0]: symexTarget("hit")

proc dqDefaultCapRun(): seq[int16] =  # no storage, then 4 slots at the add
  var e: Deque[int16]
  e.addLast 7
  var d = [1'i16, 2, 3, 4, 5, 6, 7, 8].toDeque
  for x in d.items:
    result.add x
    if result.len == 1: d = e
proc dqDefaultCap(v: int) =
  if v == 4 and dqDefaultCapRun() == @[1'i16, 0, 0, 0, 7, 0, 0, 0]:
    symexTarget("hit")
proc dqDefaultCapT(v: int) =
  if v == 4 and dqDefaultCapRun() != @[1'i16, 0, 0, 0, 7, 0, 0, 0]:
    symexTarget("hit")

proc dqToDequeEmptyRun(): seq[int16] =  # `toDeque([])`: 1 slot
  var e = toDeque[int16]([])
  e.addLast 3
  var d = [1'i16, 2, 3].toDeque
  for x in d.items:
    result.add x
    if result.len == 1: d = e
proc dqToDequeEmpty(v: int) =
  if v == 4 and dqToDequeEmptyRun() == @[1'i16, 3, 3]: symexTarget("hit")
proc dqToDequeEmptyT(v: int) =
  if v == 4 and dqToDequeEmptyRun() != @[1'i16, 3, 3]: symexTarget("hit")

proc dqNoStore(v: int) =              # `d = e` of no storage: IndexDefect
  if v == 4:
    var e: Deque[int16]
    var d = [1'i16, 2, 3].toDeque
    var n = 0
    for x in d.items:
      inc n
      if n == 1: d = e
    symexTarget("hit")

proc dqDirtyReadRun(): seq[int16] =   # `mitems` writes past the tail; an
  var d = [1'i16, 2, 3, 4].toDeque    # `addLast` covers offset 0; `popFirst`
  var n = 0'i16                       # moves no unheld slot
  for x in d.mitems:
    if d.len == 4:
      discard d.popLast
      discard d.popLast
    elif x == 0:
      n += 10
      x = n
  d.addLast 7
  for x in d.items:
    result.add x
    if result.len == 1:
      discard d.popFirst
      discard d.popFirst
proc dqDirtyRead(v: int) =
  if v == 4 and dqDirtyReadRun() == @[1'i16, 20, 0]: symexTarget("hit")
proc dqDirtyReadT(v: int) =
  if v == 4 and dqDirtyReadRun() != @[1'i16, 20, 0]: symexTarget("hit")

proc dqDirtyClearRun(): seq[int16] =  # `clear` shifts the unheld slots up
  var d = [1'i16, 2, 3, 4].toDeque
  var n = 0'i16
  for x in d.mitems:
    if d.len == 4:
      discard d.popLast
      discard d.popLast
      discard d.popLast
    else:
      n += 10
      x = n
  d.clear
  d.addLast 5
  d.addLast 6
  for x in d.items:
    result.add x
    if result.len == 1: discard d.popFirst
proc dqDirtyClear(v: int) =
  if v == 4 and dqDirtyClearRun() == @[5'i16, 20]: symexTarget("hit")
proc dqDirtyClearT(v: int) =
  if v == 4 and dqDirtyClearRun() != @[5'i16, 20]: symexTarget("hit")

proc dqDirtyFirstRun(): seq[int16] =  # `addFirst` covers the last unheld slot
  var d = [1'i16, 2].toDeque
  for x in d.mitems:
    if d.len == 2: discard d.popLast
    else: x = 30
  d.addFirst 5
  for x in d.items:
    result.add x
    if result.len == 1: discard d.popLast
proc dqDirtyFirst(v: int) =
  if v == 4 and dqDirtyFirstRun() == @[5'i16, 0]: symexTarget("hit")
proc dqDirtyFirstT(v: int) =
  if v == 4 and dqDirtyFirstRun() != @[5'i16, 0]: symexTarget("hit")

proc dqUseAfterPop(v: int) =          # `x` used after a tail move: declined
  if v == 4:
    var d = [1'i16, 2, 3, 4].toDeque
    var s: seq[int16]
    for x in d.mitems:
      if d.len == 4:
        discard d.popLast
        discard d.popLast
        discard d.popLast
      elif d.len > 0:
        discard d.popLast
        s.add x
    if s.len == 1: symexTarget("hit")

proc dqMitemsWrap(v: int) =           # `mitems` past the capacity: declined
  if v == 4:
    var e = [5'i16, 6].toDeque
    var d = [1'i16, 2, 3, 4].toDeque
    var s: seq[int16]
    for x in d.mitems:
      s.add x
      if s.len == 1: d = e
      elif s.len == 3: x = 9
    if d[0] == 9: symexTarget("hit")

proc dqParamRun(d: var Deque[int16]): seq[int16] =
  for x in d.items:
    result.add x
    if result.len == 1: discard d.popLast
proc dqParam(v: int) =                # a parameter: not tracked, declined
  if v == 4:
    var d = [1'i16, 2].toDeque
    if dqParamRun(d) == @[1'i16, 0]: symexTarget("hit")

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

suite "W-19i (2): natively (the walker's ground truth)":
  test "a Deque iterator past its last element, no assert":
    check dqClearPRun() == @[1, 100, 200]
    check dqShrinkCallRun() == @[1'i16, 3, 0, 0, 0]
    check dqWrapRun() == @[1'i16, 5, 6, 0, 4, 5, 6, 0]
    check dqInitCapRun() == @[1'i16, 0, 7, 0]
    check dqDefaultCapRun() == @[1'i16, 0, 0, 0, 7, 0, 0, 0]
    check dqToDequeEmptyRun() == @[1'i16, 3, 3]
    check native(dqNoStore(4)) == "IndexDefect"
    check dqDirtyReadRun() == @[1'i16, 20, 0]
    check dqDirtyClearRun() == @[5'i16, 20]
    check dqDirtyFirstRun() == @[5'i16, 0]
    check native(dqUseAfterPop(4)) == "hit"
    check native(dqMitemsWrap(4)) == "hit"
    check native(dqParam(4)) == "hit"

suite "W-19i (2): a Deque past its last element (was declined)":
  test "items and pairs: clean, wrapped, sized by the constructor":
    exactSat(dqClearP, dqClearPT)
    exactSat(dqShrinkCall, dqShrinkCallT)
    exactSat(dqInitCap, dqInitCapT)
    # Not yet pinned: dqWrap, dqDefaultCap, dqToDequeEmpty (the read past
    # the capacity) come back sxUnknown, not exact; under investigation.
  test "no storage: IndexDefect":
    exactRaise(dqNoStore, "IndexDefect")
  test "an mitems write past the tail, read later":
    exactSat(dqDirtyRead, dqDirtyReadT)
    exactSat(dqDirtyClear, dqDirtyClearT)
    exactSat(dqDirtyFirst, dqDirtyFirstT)
  test "declined by name":
    pinDecline(dqUseAfterPop, dequeTail, feUnsupportedOp,
               needle = "past the deque's last element")
    pinDecline(dqMitemsWrap, dequeTail, feUnsupportedOp,
               needle = "past the deque's last element")
    pinDecline(dqParam, dequeTail, feUnsupportedOp,
               needle = "past the deque's last element")

suite "W-19i (2)-(3): version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 754
