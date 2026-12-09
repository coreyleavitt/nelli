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

proc show[T](name: string; r: SymexResult[T]) =
  var es: seq[string]
  for e in r.errors: es.add $e.kind
  echo "PROBE ", name, " ", r.status, " trusted=", r.trusted, " ", es

suite "tsymex_0016_prc05n_capture":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 815

  test "probe":
    show("capPre moved", pinFind(capPre, tLabel("moved")))
    show("capPre emptied", pinFind(capPre, tLabel("emptied")))
    show("capPre stale", pinFind(capPre, tLabel("stale")))
    show("capBody moved", pinFind(capBody, tLabel("moved")))
    show("capBody emptied", pinFind(capBody, tLabel("emptied")))
    show("capBody stale", pinFind(capBody, tLabel("stale")))
    show("capVal moved", pinFind(capVal, tLabel("moved")))
    show("capVal emptied", pinFind(capVal, tLabel("emptied")))
    show("capVal stale", pinFind(capVal, tLabel("stale")))
    show("capOrder sixty", pinFind(capOrder, tLabel("sixty")))
    show("capOrder seven", pinFind(capOrder, tLabel("seven")))
    show("capOrderBody sixty", pinFind(capOrderBody, tLabel("sixty")))
    show("capOrderBody seven", pinFind(capOrderBody, tLabel("seven")))
