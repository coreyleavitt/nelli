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

# `int32` is instantiated by no helper, so natively its assert is on (W-19e:
# read off the instance, exact).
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

  test "the walker reads the instance: it was a trusted sxRaised (AssertionDefect)":
    # The scan read only this module's text, which has no push. The helper is
    # compiled first and instantiates the iterator under `assertions: off`.
    # Walker 668 declined (`feCheckOption`) wherever a user module of the
    # program may compile `assert` out. Walker 712 (W-19e) reads the instance
    # the loop names: no assert, so the loop runs to the old length.
    check pinFind(mitemsAfterHelper, tLabel("hit")).status == sxSat
    check pinFind(mpairsAfterHelper, tLabel("hit")).status == sxSat
    # The refuting twin: the raise the old verdict claimed is refuted.
    check pinFind(mitemsAfterHelper, tRaisedExn("AssertionDefect")).status == sxUnsat
    check pinFind(mpairsAfterHelper, tRaisedExn("AssertionDefect")).status == sxUnsat
    # A Table's slot walk with no assert: declined (RFC-0016 W-19f) until
    # W-19i simulated a local int-keyed table's slot layout; exact now
    check pinFind(keysAfterHelper, tLabel("hit")).status == sxSat
    check pinFind(keysAfterHelper, tRaisedExn("AssertionDefect")).status == sxUnsat
    let r = symexFind(keysAfterHelper, tRaisedExn("AssertionDefect"), pinSettingsConst)
    check r.status == sxUnsat and r.trusted
    # An element type no helper instantiates keeps its assert: exact now.
    block:
      let r = pinFind(mitemsControl, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == sxRaised and "AssertionDefect" in r.raisedTypeId

  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 668
