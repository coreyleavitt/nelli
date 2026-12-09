## RFC-0016 PRC-05n step 4d. A routine that reaches a Table other than
## through a parameter: a closure capturing it, called with no actual naming
## it. `tableWalkSim` reads a statement that does not name the Table as
## leaving it unchanged (`simTabReadOnly`), so a closure's change must keep
## the simulation from being taken at all.
##
## Keys (`hash(k) and 63` in a 64-slot `initTable()`, see
## `tsymex_0016_prc05n_backshift`): 5 -> 6, 7 -> 6, 60 -> 63. So {5, 7}
## collide (5 at slot 6, 7 at slot 7, the walk yields 5 first). Every
## definite verdict is `pinFind`ed against the compiled run.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05n_capture")

# ---- (1) a held view after a closure removes its key -------------------------
# The view is on 5 (slot 6); the closure deletes 5 and 7 backshifts into
# slot 6: the view reads 7's value.
proc capPre(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  proc f() = t.del(5)
  for k, v in t.mpairs:
    f()
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    if v == 1: symexTarget("stale")
    break

# The closure declared in the loop body.
proc capBody(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    proc f() = t.del(5)
    f()
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    if v == 1: symexTarget("stale")
    break

# A proc value capturing the Table, called with the loop key.
proc capVal(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  let f = proc (d: int) = t.del(d)
  for k, v in t.mpairs:
    f(k)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    if v == 1: symexTarget("stale")
    break

# ---- (2) the walk's order after a closure changes the Table -----------------
# At 5 (slot 6) the closure deletes 7 and puts 60 (slot 63), keeping the
# length: the walk goes on past slot 7 (now empty) and yields 60.
proc capOrder(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  proc f() =
    t.del(7)
    t[60] = 3
  for k, v in t.pairs:
    if k == 5: f()
    if k == 60: symexTarget("sixty")
    if k == 7: symexTarget("seven")

proc capOrderBody(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.pairs:
    proc f() =
      t.del(7)
      t[60] = 3
    if k == 5: f()
    if k == 60: symexTarget("sixty")
    if k == 7: symexTarget("seven")

suite "tsymex_0016_prc05n_capture":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 757

  # No route reaches a routine local Table without naming it: a closure or
  # a pointer is made by a statement naming the Table, which `simHistory`
  # (before the loop) and `simBody` (in it) refuse, so these loops take no
  # parse-time layout and keep the free, replay-gated choice. A top-level
  # routine (`simCall`) captures no local, and a `var` formal is never
  # captured. No verdict below rests on the simulation.
  test "a held view after a closure removes its key":
    check pinFind(capPre, tLabel("moved")).status == sxSat
    check pinFind(capPre, tLabel("stale")).status == sxUnsat
    pinDecline(capPre, declKey, feTableIterOrder, tLabel("emptied"))
    check pinFind(capBody, tLabel("moved")).status == sxSat
    check pinFind(capBody, tLabel("stale")).status == sxUnsat
    pinDecline(capBody, declKey, feTableIterOrder, tLabel("emptied"))
    pinDecline(capVal, declKey, feTableIterOrder, tLabel("moved"))
    pinDecline(capVal, declKey, feTableIterOrder, tLabel("stale"))
    pinDecline(capVal, declKey, feTableIterOrder, tLabel("emptied"))

  test "the walk's order after a closure changes the Table":
    pinDecline(capOrder, declKey, feTableIterOrder, tLabel("sixty"))
    pinDecline(capOrder, declKey, feTableIterOrder, tLabel("seven"))
    pinDecline(capOrderBody, declKey, feTableIterOrder, tLabel("sixty"))
    pinDecline(capOrderBody, declKey, feTableIterOrder, tLabel("seven"))
