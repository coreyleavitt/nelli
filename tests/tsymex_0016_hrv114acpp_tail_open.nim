## RFC-0016 slice 114ac''': a counted loop (a table `for`) on the tail walk
## over a table whose length the pins leave open. The guard is open, so the
## tail walk forks both ways and the loop is no longer exempt from
## `maxLoopUnwind` (`pinsDecide` cleared): the walk ends, and the read of
## `a` after the loop still reports `ubIndeterminateRead` on the witness
## (x == 7 leaves `a` unwritten), as `tsymex_0016_cr2_h2_noinit_tail` pins
## for a loop-free tail.
import std/[unittest, tables, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

var sink: int
var tailOrd: OrderedTable[int, int]

proc openParam(x: int; t: OrderedTable[int, int]) =
  if x == 7: symexTarget("hit")
  var c = 0
  for k in t.keys:
    c = c + 1
  var a {.noinit.}: int
  if x > 100: a = 1
  sink = a + c

proc openGlobal(x: int) =
  if x == 7: symexTarget("hit")
  var c = 0
  for k in tailOrd.keys:
    c = c + 1
  var a {.noinit.}: int
  if x > 100: a = 1
  sink = a + c

suite "114ac''' an open counted loop on the tail walk":
  test "floor":
    check parseInt(symexWalkerVersion) >= 966
  test "a table parameter: the unwritten read is reported":
    let r = pinFind(openParam, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    checkpoint $r.soundness
    check r.status == sxSat
    check r.errors.len == 0
    check not r.trusted
    check UbKind(ubIndeterminateRead) in r.soundness.undefinedKinds
  test "a global table: the unwritten read is reported":
    let r = pinFind(openGlobal, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    checkpoint $r.soundness
    check r.status == sxSat
    check r.errors.len == 0
    check not r.trusted
    check UbKind(ubIndeterminateRead) in r.soundness.undefinedKinds
