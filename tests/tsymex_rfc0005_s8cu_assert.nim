## RFC-0005 S8cu -- assertions, and a global's initialiser under a push.
##
## A routine's own `assert` is decided at its definition's semantic pass, so the
## typed AST the walker reads already has it or lacks it. The walker's own model
## of a stdlib iterator's `assert` (`mitems`, `pairs`: the length check) cannot be
## read off the routine: the iterator's instance takes the options of its first
## instantiation. RFC-0016 W-19e (walker 712): it is read off the instance the
## loop names, whose typed body holds the expanded check or not.
##
## Each row runs the routine natively on this build beside the walker's verdict.
import std/[unittest, sets, strutils]
import nelli
import nelli/symex
import ./s8cu_fix_assert
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "s8cu_assert")

# A module with no assertions push: the iterator's assert is modelled. `uint16`
# is instantiated nowhere else under a push.
proc mitemsClean(v: int) =
  if v == 4:
    var s = @[1'u16, 2, 3]
    for x in s.mitems:
      if s.len == 3: s.add 9
    symexTarget("hit")

suite "S8cu: assertions":

  test "a routine's own assert follows its definition's push":
    check native(aOff(4)) == "hit"
    decides(aOff, sxSat)
    check native(aOn(4)) == "AssertionDefect"
    decides(aOn, sxRaised)

  test "doAssert is never compiled out":
    check native(daOff(4)) == "AssertionDefect"
    decides(daOff, sxRaised)

  test "a generic's assert follows the instantiation site":
    check native(viaGAOff(4)) == "AssertionDefect"
    decides(viaGAOff, sxRaised)
    check native(viaGACleanInPush(4)) == "hit"
    decides(viaGACleanInPush, sxSat)

  test "a template's assert follows the expansion site":
    check native(viaTAOff(4)) == "AssertionDefect"
    decides(viaTAOff, sxRaised)
    check native(viaTAClean(4)) == "hit"
    decides(viaTAClean, sxSat)

  test "`push checks: off` drops assert too, and the routine declines":
    check native(aChecksOff(4)) == "hit"
    # RFC-0016 int6 and int6-o: the range, bound, field, object and overflow
    # checks it pushes off are modelled, so the label is reached as native does.
    let r = pinFind(aChecksOff, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat

  test "an iterator's first instantiation under the push: no assert":
    # Was a false sxRaised: the walker modelled the length check; then a
    # decline (`feCheckOption`). W-19e: the instance has no assert, so the
    # loop runs to the old length: exact.
    check native(mitemsFirstOff(4)) == "hit"
    check pinFind(mitemsFirstOff, tLabel("hit")).status == sxSat
    check pinFind(mitemsFirstOff, tRaisedExn("AssertionDefect")).status == sxUnsat
    # A Table's slot walk with no assert: declined (RFC-0016 W-19f) until
    # W-19i simulated a local int-keyed table's slot layout; exact now
    check native(pairsFirstOff(4)) == "hit"
    check pinFind(pairsFirstOff, tLabel("hit")).status == sxSat
    check pinFind(pairsFirstOff, tRaisedExn("AssertionDefect")).status == sxUnsat

  test "outside the push, in the same module, the instance keeps its assert":
    check native(mitemsOutside(4)) == "AssertionDefect"
    block:
      let r = pinFind(mitemsOutside, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == sxRaised and "AssertionDefect" in r.raisedTypeId

  test "a clean module whose program imports a pushing module (W-19d, W-19e)":
    # Natively `uint16` is instantiated nowhere under the push, so the assert
    # is on. Walker 668 declined it (`feCheckOption`: any user module that may
    # compile `assert` out made a shared instance's assert unknown); walker
    # 712 reads the instance: exact.
    check native(mitemsClean(4)) == "AssertionDefect"
    block:
      let r = pinFind(mitemsClean, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == sxRaised and "AssertionDefect" in r.raisedTypeId

suite "S8cu: a global's initialiser under a push":

  test "is not evaluated: the global is havoc":
    check native(readWrapped(4)) == "hit"
    let r = symexFind(readWrapped, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status in {sxSat, sxUnknown}
    check r.errors.named(feGlobalHavoc)
    check native(readWrappedNot(4)) == "ran"
    pinDecline(readWrappedNot, declKey, feGlobalHavoc)
