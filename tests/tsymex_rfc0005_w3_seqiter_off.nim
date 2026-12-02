## RFC-0005 W3 (WA-3), split out of `tsymex_rfc0005_w3_seqiter` by RFC-0016
## W-19d: a program with a user module that may compile `assert` out (the
## fixture) declines every shared-iterator length assert, so this row cannot
## share a program with the exact rows there.
import std/unittest
import nelli
import nelli/symex
import ./s8cu_helpers
import ./w3_fix_assertoff

const declKey = cellKey(faGeneric, "w3_seqiter")

suite "W3 (WA-3): seq iterators in a module that may compile assert out":
  test "a module that may compile assert out declines (S8cu)":
    let nat = native(itemsPopOff(4))
    checkpoint "native " & nat
    check nat in ["IndexDefect", "AssertionDefect"]
    pinDecline(itemsPopOff, declKey, feCheckOption)
    check native(itemsPopOutside(4)) == "AssertionDefect"
    pinDecline(itemsPopOutside, declKey, feCheckOption)
