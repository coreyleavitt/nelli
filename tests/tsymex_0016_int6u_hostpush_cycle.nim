## RFC-0016 CR4-H1 round 6 (review round 5, R5-4): an import cycle the scan
## sees is an OPEN scope on the member met second, pinned.
##
## Round 4's review (R4A-4) reasoned that a module built while a cycle member
## is active meets it as open, so a name no text in scope defines is
## incomplete through it, and the importing module is open; nothing pinned
## it. The compiler admits no recursive module dependency, so the cycle is
## one the scan alone sees: `s0016_int6u_cycb` imports `s0016_int6u_cyca`
## under a `when` the compiler decides false and the scan cannot decide (it
## reads every branch, fail closed).
##
## In an open module a routine a local template produces, whose body names
## identifiers no text defines (`acc`, `symexTarget`), declines, and the
## reason names the cycle; a routine in the block of a template the cycle
## member defines and the scan reads whole is read (a found name is judged on
## its body); a plain module-level routine is read.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6u_cyca

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "int6u_hostpush_open")

cycWrap:
  proc innerCycTop(w: int): int = int(R(w))
proc outerCycTop(v: int) =
  if innerCycTop(v) == 300: symexTarget("hit")

template prodRow(acc) =
  acc = acc + 7
template prodProc(name, body: untyped) {.dirty.} =
  proc name(a: int) =
    var acc = 0
    body
    if acc == a: symexTarget("hit")
prodProc(outerProdCyc): prodRow(acc)

proc innerNoCallCyc(w: int): int = int(R(w))
proc outerNoCallCyc(v: int) =
  if innerNoCallCyc(v) == 300: symexTarget("hit")

suite "int6-u (cycle): an import cycle the scan sees opens the member met second":
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "a local template's product declines, naming the cycle":
    check native(outerProdCyc(7)) == "hit"
    pinDecline(outerProdCyc, sk, feCheckOption, needle = "import cycle")

  test "a routine in a cycle member's non-pushing template block is read (control)":
    check native(outerCycTop(300)) == "RangeDefect"
    let x = pinFind(outerCycTop, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "a plain module-level routine is read (control)":
    check native(outerNoCallCyc(300)) == "RangeDefect"
    let x = pinFind(outerNoCallCyc, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "walker version floor >= 495":
    check parseInt(symexWalkerVersion) >= 495
