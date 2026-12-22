## RFC-0016 W-19e -- a stdlib iterator's length assert, read per instance.
##
## A generic's `assert` expands where its instance is first semchecked, under
## the options open there, and every later use of the same arguments shares
## that instance (W-19d). The walker read it per program: any user module
## that may compile `assert` out made every such assert unknown, so a loop
## over a changed seq declined (`feCheckOption`) whether its instance had the
## assert or not. Walker 687 reads the instance the loop names
## (`dsl_parser.instanceAssert`): its typed body holds the expanded
## `failedAssertImpl(...)` or nothing. With the assert, the raise; without it,
## the loop goes on to the length at its start and each `yield a[i]` checks
## the index (Nim's iterator body), both exact. A Table's slot walk without
## the assert stays declined (W-19f).
##
## This program imports `w19e_fix_off`, which instantiates `mitems[int16]`,
## `mpairs[int8]`, `items[uint16]` and `Table[int16, int16]` iterators under
## `{.push assertions: off.}`; every other instance is clean. Each row runs
## natively beside the walker's verdict (`pinFind`), with a refuting twin.
import std/[unittest, tables, strutils]
import nelli
import nelli/symex
import ./w19e_fix_off
import ./s8cu_helpers

const slotWalk = cellKey(axConstruct, "for/table/lenChangedAssertOff")
  ## RFC-0016 W-19f: the cell of a Table walk over a changed length with the
  ## assert compiled out; W-19i simulates the slot order, so its pins are exact.

# ---- instances first compiled under the fixture's push: no assert ---------

proc mitemsGrowOff(v: int) =       # grows: the loop runs to the old length
  if v == 4:
    var s = @[1'i16, 2, 3]
    var n = 0
    for x in s.mitems:
      if s.len == 3: s.add 9
      inc n
    if n == 3 and s.len == 4: symexTarget("hit")
proc mitemsGrowOffT(v: int) =      # twin: the loop does not see the new slot
  if v == 4:
    var s = @[1'i16, 2, 3]
    var n = 0
    for x in s.mitems:
      if s.len == 3: s.add 9
      inc n
    if n != 3: symexTarget("hit")

proc mpairsGrowOff(v: int) =
  if v == 4:
    var s = @[1'i8, 2, 3]
    var last = -1
    for i, x in s.mpairs:
      if s.len == 3: s.add 9
      last = i
    if last == 2: symexTarget("hit")
proc mpairsGrowOffT(v: int) =
  if v == 4:
    var s = @[1'i8, 2, 3]
    var last = -1
    for i, x in s.mpairs:
      if s.len == 3: s.add 9
      last = i
    if last != 2: symexTarget("hit")

proc mitemsShrinkOff(v: int) =     # shrinks: the third `yield a[2]` is past it
  if v == 4:
    var s = @[1'i16, 2, 3]
    for x in s.mitems:
      discard s.pop()
    symexTarget("hit")

proc mitemsUseAfterGrow(v: int) =  # the element of a later iteration is live
  if v == 4:
    var s = @[1'i16, 2, 3]
    var found = false
    for x in s.mitems:
      if x == 3 and s.len == 4: found = true
      if s.len == 3: s.add 9
    if found: symexTarget("hit")
proc mitemsUseAfterGrowT(v: int) =
  if v == 4:
    var s = @[1'i16, 2, 3]
    var found = false
    for x in s.mitems:
      if x == 9: found = true
      if s.len == 3: s.add 9
    if found: symexTarget("hit")

proc itemsShrinkOff(v: int) =      # `items`: the index read at the yield
  if v == 4:
    var s = @[1'u16, 2, 3]
    for x in s:
      discard s.pop()
    symexTarget("hit")

proc keysGrowOff(v: int) =         # a Table's slot walk: exact (W-19i)
  if v == 4:
    var t = initTable[int16, int16]()
    t[1] = 1
    for k in t.keys:
      if t.len == 1: t[2] = 2
    symexTarget("hit")

# ---- instances first compiled clean: the assert is there -------------------

proc mitemsGrowOn(v: int) =
  if v == 4:
    var s = @[1'i32, 2, 3]
    for x in s.mitems:
      if s.len == 3: s.add 9
    symexTarget("hit")

proc stringGrowOn(v: int) =
  if v == 4:
    var s = "ab"
    for c in s:
      if s.len == 2: s.add 'x'
    symexTarget("hit")

proc keysGrowOn(v: int) =
  if v == 4:
    var t = initTable[int32, int32]()
    t[1] = 1
    for k in t.keys:
      if t.len == 1: t[2] = 2
    symexTarget("hit")

proc countNegOn(v: int) =
  if v == 4:
    var t = initCountTable[int32]()
    t[1] = -1
    symexTarget("hit")

proc largestEmptyOn(v: int) =
  if v == 4:
    let t = initCountTable[int32]()
    discard t.largest
    symexTarget("hit")

# A routine under its own push whose loop shares the clean `mitems[int32]`
# instance above: the module's text says off, the instance says on.
{.push assertions: off.}
proc mitemsSharedOn(v: int) =
  if v == 4:
    var s = @[1'i32, 2, 3]
    for x in s.mitems:
      if s.len == 3: s.add 9
    symexTarget("hit")
{.pop.}

template exactSat(f: untyped) =
  check pinFind(f, tLabel("hit"), cell = slotWalk).status == sxSat
  check pinFind(f, tRaisedExn("AssertionDefect")).status == sxUnsat

template exactRaise(f: untyped; exn, other: string) =
  ## The label is not reached: the walk raises `exn` (replayed natively by
  ## `pinFind`), not `other`.
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxRaised
    check exn in r.raisedTypeId
    check other notin r.raisedTypeId

suite "W-19e: an instance first compiled under a push has no length assert":
  test "natively":
    check native(mitemsGrowOff(4)) == "hit"
    check native(mpairsGrowOff(4)) == "hit"
    check native(mitemsShrinkOff(4)) == "IndexDefect"
    check native(mitemsUseAfterGrow(4)) == "hit"
    check native(itemsShrinkOff(4)) == "IndexDefect"
    check native(keysGrowOff(4)) == "hit"

  test "mitems and mpairs over a grown seq run to the old length (was feCheckOption)":
    exactSat(mitemsGrowOff)
    check pinFind(mitemsGrowOffT, tLabel("hit")).status == sxUnsat
    exactSat(mpairsGrowOff)
    check pinFind(mpairsGrowOffT, tLabel("hit")).status == sxUnsat

  test "each yield checks the index: a shrunk seq is an IndexDefect":
    exactRaise(mitemsShrinkOff, "IndexDefect", "AssertionDefect")
    exactRaise(itemsShrinkOff, "IndexDefect", "AssertionDefect")

  test "an element is guarded by the length at its own yield":
    exactSat(mitemsUseAfterGrow)
    check pinFind(mitemsUseAfterGrowT, tLabel("hit")).status == sxUnsat

  test "a Table's slot walk without the assert is exact (W-19i)":
    # Without the assert Nim walks the changed table's slots, whose order is
    # the hashes' and the capacity's (RFC-0016 W-19f): declined until W-19i
    # simulated a local int-keyed table's slot layout at build time
    # (`tabslots.nim`); natively the call reaches the label and raises
    # nothing, so the label is sat and the AssertionDefect unsat, both judged
    check pinFind(keysGrowOff, tLabel("hit")).status == sxSat
    let r = symexFind(keysGrowOff, tRaisedExn("AssertionDefect"), pinSettingsConst)
    check r.status == sxUnsat and r.trusted

suite "W-19e: an instance first compiled clean keeps its assert":
  test "natively":
    check native(mitemsGrowOn(4)) == "AssertionDefect"
    check native(stringGrowOn(4)) == "AssertionDefect"
    check native(keysGrowOn(4)) == "AssertionDefect"
    check native(countNegOn(4)) == "AssertionDefect"
    check native(largestEmptyOn(4)) == "AssertionDefect"
    check native(mitemsSharedOn(4)) == "AssertionDefect"

  test "in a program with a pushing module (was feCheckOption)":
    exactRaise(mitemsGrowOn, "AssertionDefect", "IndexDefect")
    exactRaise(stringGrowOn, "AssertionDefect", "IndexDefect")
    exactRaise(keysGrowOn, "AssertionDefect", "IndexDefect")
    exactRaise(countNegOn, "AssertionDefect", "IndexDefect")
    exactRaise(largestEmptyOn, "AssertionDefect", "IndexDefect")

  test "under the routine's own push, the shared instance decides":
    exactRaise(mitemsSharedOn, "AssertionDefect", "IndexDefect")

  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 687
