## RFC-0005 W3 (WA-3), split out of `tsymex_rfc0005_w3_seqiter` by RFC-0016
## W-19d: a program with a user module that may compile `assert` out (the
## fixture) declined every shared-iterator length assert, so this row could
## not share a program with the exact rows there. RFC-0016 W-19e reads each
## instance: both rows are exact.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers
import ./w3_fix_assertoff

const declKey = cellKey(faGeneric, "w3_seqiter")

suite "W3 (WA-3): seq iterators in a module that may compile assert out":
  test "each loop is decided by its own instance (S8cu, W-19e)":
    # Walker 668 declined both (`feCheckOption`). Walker 712 reads the
    # instance each loop names: `items[uint8]` first compiled under the push
    # has no assert, so the third `yield a[2]` is past the popped seq; the
    # `int8` instance keeps it.
    check native(itemsPopOff(4)) == "IndexDefect"
    block:
      let r = pinFind(itemsPopOff, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == sxRaised and "IndexDefect" in r.raisedTypeId
      check "AssertionDefect" notin r.raisedTypeId
    check native(itemsPopOutside(4)) == "AssertionDefect"
    block:
      let r = pinFind(itemsPopOutside, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == sxRaised and "AssertionDefect" in r.raisedTypeId
