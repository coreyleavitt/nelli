## RFC-0016 W-19h -- a Table's slot count is part of its value.
##
## A `for` over a Table walks its slots: an OrderedTable follows the `next`
## links from a saved slot index (`forAllOrderedPairs` reads `next` before it
## yields), a plain Table counts `0 .. high(t.data)` fixed at the loop's start.
## The slot layout is the key history and the slot count: `initTable(n)` and
## its kin start at `slotsNeeded(n)` slots (64 by default), `enlarge` doubles
## them at `mustRehash`, `clear` keeps them.
##
## The walk models the iteration as an enumeration of the entries taken at the
## loop's start, and reads a removal in the body off the presence array's term
## (`presenceRemoved`). A wholesale assignment `t = u` of a table with `t`'s
## key history but another slot count produced the SAME term (Z3 shares equal
## terms, and the empty presence array was one constant for every count), so
## the walk went on over entries Nim's saved index no longer reads: a false
## `sxSat` (W-19h step 1; measured natively below, Nim 2.2.10, assertions on
## and off: a skipped key, an IndexDefect, a hang). The empty table now carries
## its slot count in its presence term (`zvCap`, `tagTableCapacity`), so the
## assignment reads as a change and declines by name; the same count is still
## the same term, and stays exact.
##
## Checked on the way (the shape W-19g flagged): an insert at an earlier entry
## that resizes, then a delete of that key, keeps the length and removes no
## entry key, yet declines -- the `false` store of a key the array held is a
## removal (`presenceRemoved`) -- natively the walk skips a key (`insResDel`).
## Its neighbours decline or raise as Nim does.
import std/[unittest, tables, strutils]
import nelli
import nelli/symex
import ./w19g_fix_off   # OrderedTable[int16, int16] and Table[int16, int16]
                        # `keys`/`pairs`: no length assert
import ./s8cu_helpers

const removedKey = cellKey(faGeneric, "w19h_removedKept")
const slotWalk = cellKey(axConstruct, "for/table/lenChangedAssertOff")

# ---- a wholesale assignment of another slot count (was a false sxSat) ------

proc capOrd16over8(v: int) =       # natively 1, 5: the saved index (6's
  if v == 4:                       # slot of 8) holds 5 in the 16 slots
    var t = initOrderedTable[int16, int16](2)     # 8 slots
    var u = initOrderedTable[int16, int16](8)     # 16 slots
    for k in [1'i16, 6, 5]:
      t[k] = k
      u[k] = k
    var saw6 = false
    var n = 0
    for k in t.keys:
      inc n
      if k == 6: saw6 = true
      if n == 1: t = u
    if saw6: symexTarget("hit")

proc capOrd16over64(v: int) =      # natively an IndexDefect: the saved index
  if v == 4:                       # (key 2's slot of 64) past 16 slots
    var t = initOrderedTable[int16, int16]()      # 64 slots
    var u = initOrderedTable[int16, int16](8)     # 16 slots
    for k in [1'i16, 2]:
      t[k] = k
      u[k] = k
    var n = 0
    for k in t.keys:
      inc n
      if n == 1: t = u
    symexTarget("hit")

proc capOrdCleared(v: int) =       # `clear` keeps u's 8 slots: natively an
  if v == 4:                       # IndexDefect (6's slot of 64 is 37)
    var t = initOrderedTable[int16, int16]()
    var u = initOrderedTable[int16, int16](2)
    u[9] = 9
    u.clear()
    for k in [1'i16, 6, 5]:
      t[k] = k
      u[k] = k
    var n = 0
    for k in t.keys:
      inc n
      if n == 1: t = u
    symexTarget("hit")

proc capTab16over8(v: int) =       # a plain Table: the walk counts the old
  if v == 4:                       # 8 slots over the new 16: key 1 (slot 13)
    var t = initTable[int16, int16](2)            # is never reached
    var u = initTable[int16, int16](8)
    for k in [1'i16, 2]:
      t[k] = k
      u[k] = k
    var n = 0
    for k in t.keys:
      inc n
      if n == 1: t = u
    if n == 1: symexTarget("hit")

# ---- the same slot count: the same term, exact ------------------------------

proc capOrdSame(v: int) =          # 8 slots each: Nim's walk goes on, 1, 6, 5
  if v == 4:
    var t = initOrderedTable[int16, int16](2)
    var u = initOrderedTable[int16, int16](3)     # slotsNeeded(3) = 8 too
    for k in [1'i16, 6, 5]:
      t[k] = k
      u[k] = k
    var saw6 = false
    var n = 0
    for k in t.keys:
      inc n
      if k == 6: saw6 = true
      if n == 1: t = u
    if saw6 and n == 3: symexTarget("hit")
proc capOrdSameT(v: int) =
  if v == 4:
    var t = initOrderedTable[int16, int16](2)
    var u = initOrderedTable[int16, int16](3)
    for k in [1'i16, 6, 5]:
      t[k] = k
      u[k] = k
    var n = 0
    for k in t.keys:
      inc n
      if n == 1: t = u
    if n != 3: symexTarget("hit")

proc capOrdDefault(v: int) =       # 64 slots each (`initOrderedTable(32)` is
  if v > 0 and v < 100:            # the default): exact, with a value
    var t = initOrderedTable[int16, int16]()
    var u = initOrderedTable[int16, int16](32)
    t[1] = 10
    t[2] = 20
    u[1] = 10
    u[2] = int16(v)
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 1: t = u
    if s == 10 + v: symexTarget("hit")
proc capOrdDefaultT(v: int) =
  if v > 0 and v < 100:
    var t = initOrderedTable[int16, int16]()
    var u = initOrderedTable[int16, int16](32)
    t[1] = 10
    t[2] = 20
    u[1] = 10
    u[2] = int16(v)
    var s = 0
    for k, x in t.pairs:
      s = s + int(x)
      if k == 1: t = u
    if s != 10 + v: symexTarget("hit")

# ---- W-19g's flagged shape and its neighbours, at an earlier entry ----------

proc insResDel(v: int) =           # 8 slots, 5 keys: 20 enlarges to 16, its
  if v == 4:                       # `del` relays the 16: natively 1, 2, 3, 7
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 6, 7]: t[k] = k
    var saw6 = false
    for k, x in t.pairs:
      if k == 6: saw6 = true
      if k == 3:
        t[20] = 20
        t.del(20)
    if not saw6: symexTarget("hit")
proc insResDelT(v: int) =          # RFC-0016 W-19i: exact
  if v == 4:
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 6, 7]: t[k] = k
    var saw6 = false
    for k, x in t.pairs:
      if k == 6: saw6 = true
      if k == 3:
        t[20] = 20
        t.del(20)
    if saw6: symexTarget("hit")

proc insResOff(v: int) =           # an insert that resizes, no assert:
  if v == 4:                       # natively 1 .. 6, the new key visited
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 4, 5]: t[k] = k
    var saw6 = false
    for k, x in t.pairs:
      if k == 6: saw6 = true
      if k == 1 and t.len == 5: t[6] = 6
    if saw6: symexTarget("hit")
proc insResOffT(v: int) =          # RFC-0016 W-19i: exact
  if v == 4:
    var t = initOrderedTable[int16, int16](2)
    for k in [1'i16, 2, 3, 4, 5]: t[k] = k
    var saw6 = false
    for k, x in t.pairs:
      if k == 6: saw6 = true
      if k == 1 and t.len == 5: t[6] = 6
    if not saw6: symexTarget("hit")

proc insResOn(v: int) =            # with the assert: AssertionDefect
  if v == 4:
    var t = initOrderedTable[int32, int32](2)
    for k in [1'i32, 2, 3, 4, 5]: t[k] = k
    for k, x in t.pairs:
      if k == 1 and t.len == 5: t[6] = 6
    symexTarget("hit")

proc delReput(v: int) =            # 2 put back at the first entry: natively
  if v == 4:                       # 1, 2 (2 is now last; 3 is skipped)
    var t = initOrderedTable[int16, int16]()
    for k in [1'i16, 2, 3]: t[k] = k
    var saw3 = false
    var n = 0
    for k, x in t.pairs:
      inc n
      if k == 3: saw3 = true
      if n == 1:
        t.del(2)
        t[2] = 2
    if not saw3: symexTarget("hit")

proc wideUnwind(): SymexSettings =
  ## RFC-0016 W-19i: the five literal inserts and the walks run past the
  ## default unwind (5).
  result = pinSettingsConst
  result.budget.maxLoopUnwind = 10
const wide = wideUnwind()

template exactSat(f, fT: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
  check pinFind(fT, tLabel("hit")).status == sxUnsat

suite "W-19h: natively (the walker's ground truth)":
  test "another slot count under the walk":
    check native(capOrd16over8(4)) == "ran"
    check native(capOrd16over64(4)) == "IndexDefect"
    check native(capOrdCleared(4)) == "IndexDefect"
    check native(capTab16over8(4)) == "hit"
  test "the same slot count":
    check native(capOrdSame(4)) == "hit"
    check native(capOrdSameT(4)) == "ran"
    check native(capOrdDefault(7)) == "hit"
    check native(capOrdDefaultT(7)) == "ran"
  test "a change at an earlier entry":
    check native(insResDel(4)) == "hit"
    check native(insResDelT(4)) == "ran"
    check native(insResOff(4)) == "hit"
    check native(insResOffT(4)) == "ran"
    check native(insResOn(4)) == "AssertionDefect"
    check native(delReput(4)) == "hit"

suite "W-19h: another slot count assigned under the walk declines":
  test "an OrderedTable of 16 slots over 8 (was a false sxSat)":
    pinDecline(capOrd16over8, removedKey, feUnsupportedOp,
               needle = "removed from the Table")
  test "16 slots over 64: natively an IndexDefect (was a false sxSat)":
    pinDecline(capOrd16over64, removedKey, feUnsupportedOp,
               needle = "removed from the Table")
  test "`clear` keeps the slots: an unknown count":
    pinDecline(capOrdCleared, removedKey, feUnsupportedOp,
               needle = "removed from the Table")
  test "a plain Table of 16 slots over 8":
    pinDecline(capTab16over8, removedKey, feUnsupportedOp,
               needle = "removed from the Table")

suite "W-19h: the same slot count stays exact":
  test "8 slots each":
    exactSat(capOrdSame, capOrdSameT)
  test "64 slots each (the default, and `initOrderedTable(32)`)":
    exactSat(capOrdDefault, capOrdDefaultT)

suite "W-19h: a change at an earlier entry (W-19i: exact where simulated)":
  test "an insert that resizes, then its delete (W-19g's flag): exact":
    check pinFind(insResDel, tLabel("hit"), wide).status == sxSat
    check pinFind(insResDelT, tLabel("hit"), wide).status == sxUnsat
  test "an insert that resizes, no assert: exact":
    check pinFind(insResOff, tLabel("hit"), wide).status == sxSat
    check pinFind(insResOffT, tLabel("hit"), wide).status == sxUnsat
  test "an insert that resizes, with the assert: AssertionDefect":
    let r = pinFind(insResOn, tLabel("hit"), wide)
    check r.status == sxRaised
    if r.status == sxRaised: check "AssertionDefect" in r.raisedTypeId
  test "an existing key deleted and put back at a counted step: declines":
    pinDecline(delReput, removedKey, feUnsupportedOp,
               needle = "removed from the Table")

suite "W-19h: version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 752
