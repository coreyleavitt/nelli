## RFC-0016 W-19d -- S8cu scan misses with no pin.
##
## Item 1: an iterator instance (`mitems[int16]`) is first instantiated by a
## helper module under `{.push assertions: off.}`, and the SUT module, which
## has no push, loops over the same instance and changes the seq's length.
## Each row runs natively beside the walker's verdict (`pinFind`).
import std/[unittest, tables, strutils]
import nelli
import nelli/symex
import ./w19d_fix_mitems
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "w19d_scanmiss")

proc mitemsAfterHelper(v: int) =
  if v == 4:
    var s = @[1'i16, 2, 3]
    for x in s.mitems:
      if s.len == 3: s.add 9
    symexTarget("hit")

proc mpairsAfterHelper(v: int) =
  if v == 4:
    var s = @[1'i8, 2, 3]
    for i, x in s.mpairs:
      if s.len == 3: s.add 9
    symexTarget("hit")

proc keysAfterHelper(v: int) =
  if v == 4:
    var t = initTable[int16, int16]()
    t[1] = 1
    for k in t.keys:
      if t.len == 1: t[2] = 2
    symexTarget("hit")

# `int32` is instantiated by no helper, so natively its assert is on; the
# scan cannot tell, and declines (the conservative reading, pinned).
proc mitemsControl(v: int) =
  if v == 4:
    var s = @[1'i32, 2, 3]
    for x in s.mitems:
      if s.len == 3: s.add 9
    symexTarget("hit")

suite "W-19d: an iterator instance first compiled under a push in another module":
  test "natively the shared instance has no assert":
    check native(mitemsAfterHelper(4)) == "hit"
    check native(mpairsAfterHelper(4)) == "hit"
    check native(keysAfterHelper(4)) == "hit"
    check native(mitemsControl(4)) == "AssertionDefect"

  test "the walker declines: it was a trusted sxRaised (AssertionDefect)":
    # The scan read only this module's text, which has no push. The helper is
    # compiled first and instantiates the iterator under `assertions: off`.
    # Walker 694: any user module of the program that may compile `assert`
    # out makes the length assert of a shared instance unknown (`feCheckOption`).
    pinDecline(mitemsAfterHelper, declKey, feCheckOption)
    pinDecline(mpairsAfterHelper, declKey, feCheckOption)
    pinDecline(keysAfterHelper, declKey, feCheckOption)
    # An element type no helper instantiates declines too: the scan cannot
    # tell which instances a helper's text shares (the conservative reading).
    pinDecline(mitemsControl, declKey, feCheckOption)
    # The refuting twin: the raise the old verdict claimed is never decided.
    for r in [symexFind(mitemsAfterHelper, tRaisedExn("AssertionDefect"), pinSettingsConst),
              symexFind(mpairsAfterHelper, tRaisedExn("AssertionDefect"), pinSettingsConst),
              symexFind(keysAfterHelper, tRaisedExn("AssertionDefect"), pinSettingsConst)]:
      check r.status != sxRaised and r.status != sxSat
      check not (r.status == sxUnsat and r.trusted)

  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 694
