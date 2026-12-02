## RFC-0016 W-19d item 2 -- an importer outside the scan's module graph.
##
## Shapes 5 and 6 (a template- or macro-built import) are the ones the scan cannot
## read: the importing statement is a call it does not expand, so the module's
## routines decline (`feCheckOption`) rather than being read against a guess.
## Each module `w19d_zN` imports `w19d_xN` under `{.push overflowChecks: off.}`,
## so `plusOneN` is compiled unchecked and its overflow is undefined in C, not
## an `OverflowDefect`. This file reaches each `w19d_zN` by a different import
## shape. A scan that missed the importer would read `plusOneN` as checked and
## report a trusted `sxRaised` that native never produces.
import std/[macros, os, unittest]
import nelli
import nelli/symex
import ./s8cu_helpers

template impZ5() = import ./w19d_z5
impZ5()
macro impZ6() = newTree(nnkImportStmt, newStrLitNode(currentSourcePath().parentDir / "w19d_z6"))
impZ6()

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
    check r.status == sxUnknown
    check r.errors.named(feCheckOption)

suite "W-19d: importer shapes":
  shape(5, viaShape5, plusOne5)
  shape(6, viaShape6, plusOne6)
