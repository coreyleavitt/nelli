## RFC-0016 W-19g -- an OrderedTable iterator ends after its last entry,
## whatever the body did to the table there.
##
## `forAllOrderedPairs` (`tables.nim`, 2.2.10) reads the entry's `next` before
## it yields:
##
##   var h = t.first
##   while h >= 0:
##     var nxt = t.data[h].next
##     if isFilled(t.data[h].hcode): yield ...
##     h = nxt
##
## At the last entry `nxt` is -1, so the walk ends after that body, whatever
## it did: an insert (with or without a resize), a removal, a removal with an
## insert that keeps the length. Without the iterator's length `assert` (an
## instance compiled under `assertions: off`) a length change there is
## therefore exact; a removal with the length kept is exact with the assert
## too (the assert reads only the length). Before, both declined.
##
## Still declined (W-19h): a change at an earlier entry (the walk then follows
## the links through the capacity: `enlarge` relays the slots out and the saved
## index reads the new array), and a plain Table or CountTable at any slot (the
## slot order is the keys' hashes).
import std/[unittest, tables, deques, strutils]
import nelli
import nelli/symex
import ./w19g_fix_off
import ./w19f_fix_off   # Deque[int16], CountTable[int16]: no assert
import ./s8cu_helpers

const slotWalk = cellKey(axConstruct, "for/table/lenChangedAssertOff")
const removedKept = cellKey(faGeneric, "w19g_removedKept")

# ---- a length change at the last entry, no assert (`int16`, the fixture's) -

proc ordKeysLast(v: int) =         # the insert at the only entry is not visited
  if v == 4:
    var t = initOrderedTable[int16, int16]()
    t[1] = 1
    var n = 0
    for k in t.keys:
      if t.len == 1: t[2] = 2
      inc n
    if n == 1 and t.len == 2: symexTarget("hit")
proc ordKeysLastT(v: int) =
  if v == 4:
    var t = initOrderedTable[int16, int16]()
    t[1] = 1
    var n = 0
    for k in t.keys:
      if t.len == 1: t[2] = 2
      inc n
    if n != 1: symexTarget("hit")

proc ordPairsLast(v: int) =        # a symbolic value inserted at the last entry
  if v > 0 and v < 100:
    var t = initOrderedTable[int16, int16]()
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2: t[3] = int16(v)
    if s == 30 and t.len == 3 and t[3] == v: symexTarget("hit")
proc ordPairsLastT(v: int) =
  if v > 0 and v < 100:
    var t = initOrderedTable[int16, int16]()
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2: t[3] = int16(v)
    if s != 30: symexTarget("hit")

proc ordPairsLastDel(v: int) =     # a removal shrinks it at the last entry
  if v > 0 and v < 100:
    var t = initOrderedTable[int16, int16]()
    t[1] = 10
    t[2] = int16(v)
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2: t.del(1)
    if s == 10 + v and t.len == 1 and 1'i16 notin t: symexTarget("hit")
proc ordPairsLastDelT(v: int) =
  if v > 0 and v < 100:
    var t = initOrderedTable[int16, int16]()
    t[1] = 10
    t[2] = int16(v)
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2: t.del(1)
    if s != 10 + v: symexTarget("hit")

# ---- a removal with the length kept at the last entry, assert or not -------

proc ordKeptOff(v: int) =          # `int16`: the instance has no assert
  if v > 0 and v < 100:
    var t = initOrderedTable[int16, int16]()
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2:
        t.del(1)
        t[5] = int16(v)
    if s == 30 and t.len == 2 and t[5] == v and 1'i16 notin t:
      symexTarget("hit")
proc ordKeptOffT(v: int) =
  if v > 0 and v < 100:
    var t = initOrderedTable[int16, int16]()
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2:
        t.del(1)
        t[5] = int16(v)
    if s != 30: symexTarget("hit")

proc ordKeptOn(v: int) =           # `int32`: the instance keeps its assert
  if v > 0 and v < 100:
    var t = initOrderedTable[int32, int32]()
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2:
        t.del(1)
        t[5] = int32(v)
    if s == 30 and t.len == 2 and t[5] == v: symexTarget("hit")
proc ordKeptOnT(v: int) =
  if v > 0 and v < 100:
    var t = initOrderedTable[int32, int32]()
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 2:
        t.del(1)
        t[5] = int32(v)
    if s != 30: symexTarget("hit")

proc ordGrowLastOn(v: int) =       # with the assert, the change still raises
  if v == 4:
    var t = initOrderedTable[int32, int32]()
    t[1] = 1
    for k in t.keys:
      if t.len == 1: t[2] = 2
    symexTarget("hit")

# ---- still declined (W-19h) -------------------------------------------------

proc ordKeysEarlier(v: int) =      # an insert at an earlier entry is visited
  if v == 4:                       # unless it resizes: the capacity
    var t = initOrderedTable[int16, int16]()
    t[1] = 1
    t[2] = 2
    var n = 0
    for k in t.keys:
      if t.len == 2: t[3] = 3
      inc n
    if n == 3: symexTarget("hit")
proc ordKeysEarlierT(v: int) =     # RFC-0016 W-19i: exact (1, 2, 3)
  if v == 4:
    var t = initOrderedTable[int16, int16]()
    t[1] = 1
    t[2] = 2
    var n = 0
    for k in t.keys:
      if t.len == 2: t[3] = 3
      inc n
    if n != 3: symexTarget("hit")

proc ordKeptEarlier(v: int) =      # a removal at an earlier entry, length kept:
  if v == 4:                       # `del` relays the slots out
    var t = initOrderedTable[int16, int16]()
    t[1] = 10
    t[2] = 20
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 1:
        t.del(2)
        t[5] = 50
    if s == 60: symexTarget("hit")

proc tabKeysLast(v: int) =         # a plain Table: the walk goes on over the
                                   # slots after the current one, by the hashes
  if v == 4:
    var t = initTable[int16, int16]()
    t[1] = 1
    var n = 0
    for k in t.keys:
      if t.len == 1: t[2] = 2
      inc n
    if n == 1: symexTarget("hit")
proc tabKeysLastT(v: int) =        # RFC-0016 W-19i: exact (2 is before 1)
  if v == 4:
    var t = initTable[int16, int16]()
    t[1] = 1
    var n = 0
    for k in t.keys:
      if t.len == 1: t[2] = 2
      inc n
    if n != 1: symexTarget("hit")

proc ctLargestEmptied(v: int) =    # emptied by removals: slot 0 is (0, 0),
  if v == 4:                       # `delImplIdx` resets the key it empties
    var t: CountTable[int16]
    t.inc(5)
    t.inc(7)
    t.inc(5, -1)
    t.del(7)
    if t.len == 0 and t.largest == (0'i16, 0): symexTarget("hit")
proc ctLargestEmptiedT(v: int) =   # W-19i: the refuting twin
  if v == 4:
    var t: CountTable[int16]
    t.inc(5)
    t.inc(7)
    t.inc(5, -1)
    t.del(7)
    if t.len == 0 and t.largest != (0'i16, 0): symexTarget("hit")

proc dqDirtyTail(v: int) =         # an `mitems` write past the tail lands in
  if v == 4:                       # a slot the deque does not hold, which a
    var d = [1'i16, 2, 3, 4].toDeque   # later past-the-end read yields
    var s: seq[int16]
    for x in d.mitems:
      s.add x
      if d.len == 4:
        discard d.popLast
        discard d.popLast
        discard d.popLast
      elif s.len == 2:
        x = 77
        d.addFirst 9
    if s == @[1'i16, 0, 77, 0]: symexTarget("hit")
proc dqDirtyTailT(v: int) =
  if v == 4:
    var d = [1'i16, 2, 3, 4].toDeque
    var s: seq[int16]
    for x in d.mitems:
      s.add x
      if d.len == 4:
        discard d.popLast
        discard d.popLast
        discard d.popLast
      elif s.len == 2:
        x = 77
        d.addFirst 9
    if s != @[1'i16, 0, 77, 0]: symexTarget("hit")

template exactSat(f, fT: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
  check pinFind(fT, tLabel("hit")).status == sxUnsat

suite "W-19g: natively (the walker's ground truth)":
  test "an OrderedTable walk ends after its last entry":
    check native(ordKeysLast(4)) == "hit"
    check native(ordKeysLastT(4)) == "ran"
    check native(ordPairsLast(7)) == "hit"
    check native(ordPairsLastT(7)) == "ran"
    check native(ordPairsLastDel(7)) == "hit"
    check native(ordPairsLastDelT(7)) == "ran"
    check native(ordKeptOff(7)) == "hit"
    check native(ordKeptOffT(7)) == "ran"
    check native(ordKeptOn(7)) == "hit"
    check native(ordKeptOnT(7)) == "ran"
    check native(ordGrowLastOn(4)) == "AssertionDefect"
  test "the declined shapes":
    check native(ordKeysEarlier(4)) == "hit"
    check native(ordKeysEarlierT(4)) == "ran"
    # `ordKeptEarlier` is not run: `del` rebuilds the slots, the saved
    # `next` then indexes an empty slot of the new array, whose `next` is 0,
    # and slot 0 empty too: the walk never ends (observed, a hang).
    # `int16` keys {1, 2}: key 2's slot is before key 1's, so the walk ends;
    # which side it lands on is the hash and the capacity (W-19f measured 2
    # visits for `int` keys {1, 2}).
    check native(tabKeysLast(4)) == "hit"
    check native(tabKeysLastT(4)) == "ran"
    check native(ctLargestEmptied(4)) == "hit"
    check native(ctLargestEmptiedT(4)) == "ran"
    check native(dqDirtyTail(4)) == "hit"
    check native(dqDirtyTailT(4)) == "ran"

suite "W-19g: an OrderedTable's last entry (was declined)":
  test "a length change there, no assert":
    exactSat(ordKeysLast, ordKeysLastT)
    exactSat(ordPairsLast, ordPairsLastT)
    exactSat(ordPairsLastDel, ordPairsLastDelT)
  test "a removal with the length kept there, assert or not":
    exactSat(ordKeptOff, ordKeptOffT)
    exactSat(ordKeptOn, ordKeptOnT)
  test "with the assert, a length change there still raises":
    let r = pinFind(ordGrowLastOn, tLabel("hit"))
    check r.status == sxRaised
    if r.status == sxRaised: check "AssertionDefect" in r.raisedTypeId

suite "W-19g: a change at an earlier entry (W-19i: the walk simulated)":
  test "an insert at an earlier OrderedTable entry is visited: exact":
    exactSat(ordKeysEarlier, ordKeysEarlierT)
  test "a removal at an earlier entry whose walk never ends: declined":
    pinDecline(ordKeptEarlier, removedKept, feUnsupportedOp,
               needle = "removed from the Table")
  test "a plain Table: the insert lands before the slot walked: exact":
    exactSat(tabKeysLast, tabKeysLastT)

suite "W-19g: declined by name until W-19i, now exact":

  test "CountTable `largest` of an empty table: storage or none (W-19i: exact)":
    # Allocated, an empty table's slot 0 is always `(default(A), 0)`
    # (`delImplIdx`, `clearImpl` and `enlarge` leave no key in an empty
    # slot); unallocated, the read is an IndexDefect. W-19i: a local
    # table's storage is tracked (`ctStoreDecl`).
    exactSat(ctLargestEmptied, ctLargestEmptiedT)
  test "a Deque past its last element: a slot an `mitems` write can dirty":
    # W-19i (2): a local deque's unheld slots are tracked: exact.
    exactSat(dqDirtyTail, dqDirtyTailT)

suite "W-19g: version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 754
