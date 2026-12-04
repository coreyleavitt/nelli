## RFC-0016 W-19f -- what a stdlib container does with its assert compiled out.
##
## W-19e read a stdlib routine's `assert` per instance (`instanceAssert`). Where
## the instance has none, the walker now follows Nim's body:
##
## - A Deque iterator (`items`, `pairs`, `mitems`) yields
##   `deq.data[(deq.head + c) and deq.mask]` for `c` below the length at the
##   loop's start. While `c` is below the deque's length at that yield, that
##   slot is the deque's element `c` whatever was added in front or behind
##   and whatever the capacity: exact. Past the length (the deque shrank) it
##   is a slot the deque does not hold, whose content (zero, or the storage
##   gone) the seq of its elements does not carry: declined by name. Before,
##   `items`/`pairs` raised `IndexDefect` there, which native never does.
##   (W-19i (2): a local deque's unheld slots are tracked: exact.)
## - CountTable `[]=` of a negative count stores it (a non-zero count);
##   `smallest` with no positive count (empty, or every count negative) reads
##   `t.data[-1]`: an `IndexDefect`, whatever the capacity, assert or not.
##
## Declined by name (W-19g): `largest` of an empty CountTable without the
## assert reads slot 0 of the table's storage (an `IndexDefect` when it was
## never allocated, else the key left there), and a Table or OrderedTable
## iterator without the assert over a table whose length changed walks the
## slots, in the order of the keys' hashes and the capacity. (W-19g: an
## OrderedTable's walk ends after its last entry, whatever the body did
## there: `ordKeysGrowOff` is exact.)
import std/[unittest, deques, tables, strutils]
import nelli
import nelli/symex
import ./w19f_fix_off
import ./s8cu_helpers

# ---- Deque iterators, no assert (`Deque[int16]`, the fixture's) -----------

proc dqGrowLastM(v: int) =         # mitems: the appended element is not reached
  if v == 4:
    var d = [1'i16, 2, 3].toDeque
    var n = 0
    for x in d.mitems:
      x = x * 10
      if d.len == 3: d.addLast 9
      inc n
    if n == 3 and d.len == 4 and d[2] == 30 and d[3] == 9: symexTarget("hit")
proc dqGrowLastMT(v: int) =
  if v == 4:
    var d = [1'i16, 2, 3].toDeque
    var n = 0
    for x in d.mitems:
      x = x * 10
      if d.len == 3: d.addLast 9
      inc n
    if n != 3 or d[3] != 9: symexTarget("hit")

proc dqGrowFirstI(v: int) =        # items: position c is the grown deque's
  if v == 4:
    var d = [1'i16, 2, 3].toDeque
    var s = 0
    for x in d.items:
      s = s * 10 + int(x)
      if d.len == 3: d.addFirst 9
    if s == 112: symexTarget("hit")
proc dqGrowFirstIT(v: int) =
  if v == 4:
    var d = [1'i16, 2, 3].toDeque
    var s = 0
    for x in d.items:
      s = s * 10 + int(x)
      if d.len == 3: d.addFirst 9
    if s != 112: symexTarget("hit")

proc dqGrowFirstP(v: int) =        # pairs, the value read through a symbol
  if v > 0 and v < 100:
    var d = [1'i16, 2, 3].toDeque
    var s = 0
    for i, x in d.pairs:
      s = s + int(x)
      if i == 0: d.addFirst int16(v)
    if s == 4: symexTarget("hit")
proc dqGrowFirstPT(v: int) =
  if v > 0 and v < 100:
    var d = [1'i16, 2, 3].toDeque
    var s = 0
    for i, x in d.pairs:
      s = s + int(x)
      if i == 0: d.addFirst int16(v)
    if s != 4: symexTarget("hit")

proc dqShrinkIRun(): int =         # items past the tail: the slot `popLast`
  var d = [1'i16, 2, 3, 4].toDeque  # reset (W-19i; was IndexDefect, then
  for x in d.items:                 # declined)
    result = result * 10 + int(x)
    if d.len == 4: discard d.popLast
proc dqShrinkI(v: int) =
  if v == 4 and dqShrinkIRun() == 1230: symexTarget("hit")
proc dqShrinkIT(v: int) =
  if v == 4 and dqShrinkIRun() != 1230: symexTarget("hit")

proc dqShrinkMRun(): int =         # mitems past the tail: the slot `popFirst`
  var d = [1'i16, 2, 3, 4].toDeque  # reset (W-19i; was declined)
  for x in d.mitems:
    result = result * 10 + int(x)
    if d.len == 4: discard d.popFirst
proc dqShrinkM(v: int) =
  if v == 4 and dqShrinkMRun() == 1340: symexTarget("hit")
proc dqShrinkMT(v: int) =
  if v == 4 and dqShrinkMRun() != 1340: symexTarget("hit")

# ---- CountTable, no assert (`CountTable[int16]`, the fixture's) -----------

proc ctNegOff(v: int) =            # `[]=` of a negative count stores it
  if v == 4:
    var t: CountTable[int16]
    t[3] = -2
    if t[3] == -2 and t.len == 1 and 3'i16 in t: symexTarget("hit")
proc ctNegOffT(v: int) =
  if v == 4:
    var t: CountTable[int16]
    t[3] = -2
    if t[3] != -2 or t.len != 1: symexTarget("hit")

proc ctNegSym(v: int) =            # a symbolic count
  if v < 0:
    var t = initCountTable[int16]()
    t[3] = v
    t.inc(3, 1)
    if t[3] == v + 1 and t.len == (if v == -1: 0 else: 1): symexTarget("hit")
proc ctNegSymT(v: int) =
  if v < 0:
    var t = initCountTable[int16]()
    t[3] = v
    if 3'i16 notin t: symexTarget("hit")

proc ctSmallestEmptyOff(v: int) =  # `t.data[-1]`, whatever the capacity
  if v == 4:
    let t = initCountTable[int16]()
    discard t.smallest
    symexTarget("hit")
proc ctSmallestDefaultOff(v: int) =
  if v == 4:
    var t: CountTable[int16]
    discard t.smallest
    symexTarget("hit")

proc ctSmallestAllNegOff(v: int) = # every count negative: no positive slot
  if v < 0 and v > -100:
    var t: CountTable[int16]
    t.inc(4, v)
    discard t.smallest
    symexTarget("hit")
proc ctSmallestAllNegOn(v: int) =  # the same with the assert (`int32`)
  if v < 0 and v > -100:
    var t: CountTable[int32]
    t.inc(4, v)
    discard t.smallest
    symexTarget("hit")
proc ctSmallestMixedOn(v: int) =   # a positive count is found
  if v < 0 and v > -100:
    var t: CountTable[int32]
    t.inc(4, v)
    t.inc(5, 2)
    if t.smallest == (5'i32, 2): symexTarget("hit")
proc ctSmallestMixedOnT(v: int) =
  if v < 0 and v > -100:
    var t: CountTable[int32]
    t.inc(4, v)
    t.inc(5, 2)
    if t.smallest != (5'i32, 2): symexTarget("hit")

proc ctLargestEmptyOff(v: int) =   # slot 0 of an allocated table: (0, 0)
  if v == 4:                       # (W-19i: was declined)
    let t = initCountTable[int16]()
    discard t.largest
    symexTarget("hit")
proc ctLargestEmptyOffT(v: int) =
  if v == 4:
    let t = initCountTable[int16]()
    if t.largest != (0'i16, 0): symexTarget("hit")
proc ctLargestDefaultOff(v: int) = # no storage at all: IndexDefect (W-19i)
  if v == 4:
    var t: CountTable[int16]
    discard t.largest
    symexTarget("hit")

# ---- an OrderedTable's walk, no assert: its last entry ends it (W-19g) -----

proc ordKeysGrowOff(v: int) =
  if v == 4:
    var t = initOrderedTable[int16, int16]()
    t[1] = 1
    var n = 0
    for k in t.keys:
      if t.len == 1: t[2] = 2
      inc n
    if n == 1: symexTarget("hit")   # `next` is read before the yield
proc ordKeysGrowOffT(v: int) =
  if v == 4:
    var t = initOrderedTable[int16, int16]()
    t[1] = 1
    var n = 0
    for k in t.keys:
      if t.len == 1: t[2] = 2
      inc n
    if n != 1: symexTarget("hit")

template exactSat(f, fT: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
  check pinFind(fT, tLabel("hit")).status == sxUnsat

template exactRaise(f: untyped; exn, other: string) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxRaised
    if r.status == sxRaised:
      check exn in r.raisedTypeId
      check other notin r.raisedTypeId

suite "W-19f: natively (the walker's ground truth)":
  test "Deque iterators without the assert":
    check native(dqGrowLastM(4)) == "hit"
    check native(dqGrowFirstI(4)) == "hit"
    check native(dqGrowFirstP(7)) == "hit"
    check native(dqShrinkI(4)) == "hit"
    check native(dqShrinkIT(4)) == "ran"
    check native(dqShrinkM(4)) == "hit"
    check native(dqShrinkMT(4)) == "ran"
  test "CountTable without the assert":
    check native(ctNegOff(4)) == "hit"
    check native(ctNegSym(-5)) == "hit"
    check native(ctNegSym(-1)) == "hit"
    check native(ctSmallestEmptyOff(4)) == "IndexDefect"
    check native(ctSmallestDefaultOff(4)) == "IndexDefect"
    check native(ctSmallestAllNegOff(-3)) == "IndexDefect"
    check native(ctSmallestAllNegOn(-3)) == "IndexDefect"
    check native(ctSmallestMixedOn(-3)) == "hit"
    check native(ctLargestEmptyOff(4)) == "hit"
    check native(ctLargestEmptyOffT(4)) == "ran"
    check native(ctLargestDefaultOff(4)) == "IndexDefect"
    check native(ordKeysGrowOff(4)) == "hit"
    check native(ordKeysGrowOffT(4)) == "ran"

suite "W-19f: a Deque iterator without the assert":
  test "below the length at the yield, position c is element c (was declined)":
    exactSat(dqGrowLastM, dqGrowLastMT)
  test "items and pairs over a deque grown in front":
    exactSat(dqGrowFirstI, dqGrowFirstIT)
    exactSat(dqGrowFirstP, dqGrowFirstPT)
  test "past the length: a slot the deque does not hold (W-19i: exact)":
    # `items` raised IndexDefect here before, which native never does; then
    # declined by name; W-19i (2) tracks a local deque's unheld slots.
    exactSat(dqShrinkI, dqShrinkIT)
    exactSat(dqShrinkM, dqShrinkMT)

suite "W-19f: a CountTable without the assert":
  test "`[]=` of a negative count stores it (was declined)":
    exactSat(ctNegOff, ctNegOffT)
    exactSat(ctNegSym, ctNegSymT)
  test "`smallest` with no positive count reads `t.data[-1]`":
    exactRaise(ctSmallestEmptyOff, "IndexDefect", "AssertionDefect")
    exactRaise(ctSmallestDefaultOff, "IndexDefect", "AssertionDefect")
    exactRaise(ctSmallestAllNegOff, "IndexDefect", "AssertionDefect")
    exactRaise(ctSmallestAllNegOn, "IndexDefect", "AssertionDefect")
    exactSat(ctSmallestMixedOn, ctSmallestMixedOnT)
  test "`largest` of an empty table reads slot 0 of its storage (W-19i)":
    # Was declined by name; a local table's storage is now tracked
    # (`ctStoreDecl`, `tsymex_0016_w19i_ghosts`).
    exactSat(ctLargestEmptyOff, ctLargestEmptyOffT)
    exactRaise(ctLargestDefaultOff, "IndexDefect", "AssertionDefect")

suite "W-19f: an OrderedTable's walk without the assert (exact since W-19g)":
  test "OrderedTable keys grown at its last entry: the walk ends":
    # W-19g: was declined `for/table/lenChangedAssertOff`; a change at an
    # earlier entry still is (`tsymex_0016_w19g_ordlast`).
    exactSat(ordKeysGrowOff, ordKeysGrowOffT)

suite "W-19f: version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 754
