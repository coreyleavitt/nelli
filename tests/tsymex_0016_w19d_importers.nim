## RFC-0016 W-19d item 2 -- an importer outside the scan's module graph.
##
## Each module `w19d_zN` imports `w19d_xN` under `{.push overflowChecks: off.}`,
## so `plusOneN` is compiled unchecked and its overflow is undefined in C, not
## an `OverflowDefect`. This file reaches each `w19d_zN` by a different import
## shape. A scan that missed the importer would read `plusOneN` as checked and
## report a trusted `sxRaised` that native never produces.
import std/unittest
import nelli
import nelli/symex
import ./s8cu_helpers

import ./w19d_z1 as z1
import ./w19d_z2 except nothing
when true:
  import ./w19d_z3
include ./w19d_inc4
from ./w19d_z7 import plusOne7
import "w19d_z8"
import ./w19d_dir/[w19d_z9]
when not defined(nelliW19dImportOff):  # an import under `when defined` (a user flag, never set; no platform arm)
  import ./w19d_z10

template shape(n: int; viaShape, call: untyped) =
  proc viaShape(v: int) =
    if v == high(int):
      let w = call(v)
      if w < 0: symexTarget("hit")
  test "shape " & $n & ": the importer is seen, `plusOne" & $n & "` runs unchecked":
    check native(viaShape(high(int))) == "hit"
    let r = symexFind(viaShape, tLabel("hit"))
    checkpoint "shape " & $n & " " & $r.status & " trusted=" & $r.trusted & " " &
               show(r.errors)
    check r.status != sxRaised
    check not (r.status == sxUnsat and r.trusted)
    check r.errors.named(feOverflowCheckOption) or r.errors.named(ubSignedOverflow)
    check r.status == sxUnknown

suite "W-19d: importer shapes":
  shape(1, viaShape1, plusOne1)
  shape(2, viaShape2, plusOne2)
  shape(3, viaShape3, plusOne3)
  shape(4, viaShape4, plusOne4)
  shape(7, viaShape7, plusOne7)
  shape(8, viaShape8, plusOne8)
  shape(9, viaShape9, plusOne9)
  shape(10, viaShape10, plusOne10)
