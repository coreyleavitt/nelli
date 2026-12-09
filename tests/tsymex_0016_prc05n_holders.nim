## RFC-0016 PRC-05n step 3. A callee or a pointer holding an `mpairs` view
## past a key removed from a Table of two or more entries.
##
## Nim's `del` (`delImplIdx`, `tableimpl.nim`, 2.2.10) empties the deleted
## slot (its value reset to the default) and backshifts the rest of its probe
## cluster, so the slot a view is on afterwards holds one present entry or
## none. A callee given the view (a `var` formal) and the Table, and a pointer
## to the view (`addr v`) handed to a callee with the Table, see the slot as
## the loop variable does: past a removal it holds the default (a write lands
## in the dead slot and is invisible through `t`) or one present entry. The
## callee does not know the layout: a free choice replay-gated under
## `feTableIterOrder` (a candidate Nim's layout does not reach declines; an
## `sxUnsat` holds). The key of the entry the holder's slot holds is carried
## per path, not in the frame's address entry.
##
## Keys (`hash(k) and 63` in a 64-slot `initTable()`, see
## `tsymex_0016_prc05n_backshift`): 4 -> 3, 5 -> 6, 7 -> 6. So {5, 7}
## collide (5 at slot 6, 7 at slot 7, the walk yields 5 first) and {4, 5} do
## not (4 at slot 3, yielded first). Every definite verdict is `pinFind`ed
## against the compiled run.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05n_holders")

# ---- (1) a gone slot handed to a callee --------------------------------------
# Every key deleted: the view's slot is empty (exact). The callee's write
# through the view lands in the dead slot; the Table stays empty.
proc wrV(v: var int; t: var Table[int, int]) =
  v = 9

proc goneWrite(n: int) =
  var t = initTable[int, int]()
  t[5] = n
  t[7] = n
  for k, v in t.mpairs:
    t.del(5)
    t.del(7)
    wrV(v, t)
    if t.len != 0: symexTarget("grew")
    if v == 9: symexTarget("wrote")
    break

# Every key deleted, then the callee puts 4 back (home slot 3, not the view's
# slot 6) and reads the view: the default.
proc putRd(v: var int; t: var Table[int, int]): int =
  t[4] = 3
  v

proc goneRead(n: int) =
  if n == 0: return
  var t = initTable[int, int]()
  t[5] = n
  t[7] = n
  for k, v in t.mpairs:
    t.del(5)
    t.del(7)
    let r = putRd(v, t)
    if r == n: symexTarget("stale")
    if r == 0: symexTarget("zero")
    break

# The callee empties the Table and puts the view's key back. A one-entry
# Table's entry is at its home slot, but here the view is on 7 at slot 7
# (home 6, taken by 5 when 7 went in): 7 put back lands on slot 6, and the
# view's slot stays empty.
proc clrPut(v: var int; t: var Table[int, int]): int =
  t.clear()
  t[7] = 3
  v

proc clearPutCol(n: int) =
  if n == 0 or n == 3: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    if k == 7:
      let r = clrPut(v, t)
      if r == 3: symexTarget("stale")
      if r == 0: symexTarget("zero")
      break

# ---- (2) a callee removing a key while holding the view ----------------------
proc rmRd(v: var int; t: var Table[int, int]; d: int): int =
  t.del(d)
  v

# The view is on 5 (slot 6); the callee deletes 5 and 7 moves into slot 6.
proc calleeRmCol(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    let r = rmRd(v, t, 5)
    if r == n: symexTarget("moved")
    if r == 0: symexTarget("emptied")
    if r == 1: symexTarget("stale")
    break

# The view is on 4 (slot 3); the callee deletes 4 and the slot empties.
proc calleeRmNonCol(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = n
  for k, v in t.mpairs:
    let r = rmRd(v, t, 4)
    if r == 0: symexTarget("emptied")
    if r == n: symexTarget("moved")
    if r == 1: symexTarget("stale")
    break

# The view is on 5 (slot 6); the callee deletes 7 (slot 7): slot 6 keeps 5.
proc calleeRmOther(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    let r = rmRd(v, t, 7)
    if r == 1: symexTarget("kept")
    if r == n: symexTarget("other")
    break

# The callee deletes 5 (the view's key) and writes through the view: the
# write is to 7, moved into the slot.
proc rmWr(v: var int; t: var Table[int, int]; d, x: int) =
  t.del(d)
  v = x

proc calleeRmWrite(n: int) =
  if n == 2: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    rmWr(v, t, 5, n)
    if t.getOrDefault(7) == n: symexTarget("hit")
    if n != 0 and t.getOrDefault(5) == n: symexTarget("back")
    break

# ---- (3) a pointer to the view -------------------------------------------------
type Hold = object
  w: ptr int

proc ptrRd(h: Hold; t: var Table[int, int]): int =
  h.w[]

proc rmPtrRd(h: Hold; t: var Table[int, int]; d: int): int =
  t.del(d)
  h.w[]

# A `del` in the loop body, then the callee reads through the pointer.
proc ptrBodyCol(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    t.del(k)
    let r = ptrRd(Hold(w: addr v), t)
    if r == n: symexTarget("moved")
    if r == 1: symexTarget("stale")
    break

proc ptrBodyNonCol(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = n
  for k, v in t.mpairs:
    t.del(k)
    let r = ptrRd(Hold(w: addr v), t)
    if r == 0: symexTarget("emptied")
    if r == 1: symexTarget("stale")
    break

# A `del` in the callee, then the read through the pointer.
proc ptrCalleeCol(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    let r = rmPtrRd(Hold(w: addr v), t, 5)
    if r == n: symexTarget("moved")
    if r == 1: symexTarget("stale")
    break

proc ptrCalleeNonCol(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = n
  for k, v in t.mpairs:
    let r = rmPtrRd(Hold(w: addr v), t, 4)
    if r == 0: symexTarget("emptied")
    if r == 1: symexTarget("stale")
    break

# ---- (4) a call in the loop body that changes the Table (step 4c) -----------
# `tableWalkSim` reads through a call handing the Table to a routine of the
# program: the routine's changes, a formal given a key literal or the loop key
# reading as it, are the body's. A change it cannot read keeps the free
# choice.
proc rmOnly(t: var Table[int, int]; d: int) =
  t.del(d)

proc rmCalc(t: var Table[int, int]; d: int) =
  t.del(d + 2)

proc callRmKey(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    rmOnly(t, k)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    if v == 1: symexTarget("stale")
    break

proc callRmLit(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = n
  for k, v in t.mpairs:
    rmOnly(t, 4)
    if v == 0: symexTarget("emptied")
    if v == n: symexTarget("moved")
    if v == 1: symexTarget("stale")
    break

# Deletes 5 (`3 + 2`): a key the simulation does not compute.
proc callRmCalc(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    rmCalc(t, 3)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    if v == 1: symexTarget("stale")
    break

# The loop key handed over in an expression (`k + 0`): the formal is not
# bound, so the removal is not read.
proc callRmExpr(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    rmOnly(t, k + 0)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    if v == 1: symexTarget("stale")
    break

# `clear` in the body, then 7 put back on its home slot, the view's.
proc clearPutBody(n: int) =
  if n == 0 or n == 1 or n == 3: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    t.clear()
    t[7] = 3
    if v == 3: symexTarget("landed")
    if v == 1: symexTarget("stale")
    break

# ---- (5) a dead slot written through the view, then `clear` (step 4d) -------
# `clearImpl` resets every slot, the view's dead one included: a value
# written through the view after its key left reads zero past a `clear`,
# whether the Table had entries left or not.
proc goneClearBody(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    t.del(5)
    t.del(7)
    v = 9
    t.clear()
    if v == 9: symexTarget("kept")
    if v == 0: symexTarget("zeroed")
    break

# The view on 4 (slot 3), 5 left in the Table when the clear runs.
proc goneClearRm(n: int) =
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = 2
  for k, v in t.mpairs:
    t.del(4)
    v = 9
    t.clear()
    if v == 9: symexTarget("kept")
    if v == 0: symexTarget("zeroed")
    break

proc wrClr(v: var int; t: var Table[int, int]): int =
  v = 9
  t.clear()
  v

# The write and the clear in a callee given the view.
proc goneClearCallee(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    t.del(5)
    t.del(7)
    let r = wrClr(v, t)
    if r == 9: symexTarget("kept")
    if r == 0: symexTarget("zeroed")
    break

proc clrPutOther(t: var Table[int, int]) =
  t.clear()
  t[60] = 3

# The clear in a callee not given the view, then 60 put in (slot 63): the
# Table's keys after the call are as they were after the write, but the
# slot was reset in between.
proc goneClearCall(n: int) =
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = 2
  for k, v in t.mpairs:
    t.del(4)
    t.del(5)
    t[60] = 3
    v = 9
    clrPutOther(t)
    if v == 9: symexTarget("kept")
    if v == 0: symexTarget("zeroed")
    break
proc rmWrV(v: var int; t: var Table[int, int]) =
  t.del(4)
  v = 9

# The callee removes the view's key (4, slot 3, emptied) and writes through
# the view: the write stays in the dead slot, read by the caller.
proc calleeRmWrV(n: int) =
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = 2
  for k, v in t.mpairs:
    rmWrV(v, t)
    if v == 9: symexTarget("kept")
    if v == 0: symexTarget("zeroed")
    break

proc putDel(t: var Table[int, int]) =
  t[4] = 7
  t.del(4)

# 4's slot (3) is the view's dead slot: a put fills it, the del resets it.
proc gonePutDelCall(n: int) =
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = 2
  for k, v in t.mpairs:
    t.del(4)
    v = 9
    putDel(t)
    if v == 9: symexTarget("kept")
    if v == 0: symexTarget("zeroed")
    break

suite "tsymex_0016_prc05n_holders":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 815

  test "a gone slot handed to a callee":
    check pinFind(goneWrite, tLabel("grew")).status == sxUnsat
    check pinFind(goneWrite, tLabel("wrote")).status == sxSat
    # Step 4d: the loop's simulated layout goes into the callee with the
    # view (`cViewTraces`), so its read is of the slot Nim's layout leaves
    # (was a `feTableIterOrder` decline).
    check pinFind(goneRead, tLabel("stale")).status == sxUnsat
    check pinFind(goneRead, tLabel("zero")).status == sxSat

  test "a Table emptied in a callee, the view's key put back off its slot":
    # Step 4d: the loop's simulated layout goes into the callee with the
    # view (`cViewTraces`), so its read is of the slot Nim's layout leaves
    # (was a `feTableIterOrder` decline).
    check pinFind(clearPutCol, tLabel("stale")).status == sxUnsat
    check pinFind(clearPutCol, tLabel("zero")).status == sxSat

  test "a callee removing the view's key, colliding":
    check pinFind(calleeRmCol, tLabel("moved")).status == sxSat
    check pinFind(calleeRmCol, tLabel("stale")).status == sxUnsat
    check pinFind(calleeRmCol, tLabel("emptied")).status == sxUnsat

  test "a callee removing the view's key, not colliding":
    check pinFind(calleeRmNonCol, tLabel("emptied")).status == sxSat
    check pinFind(calleeRmNonCol, tLabel("stale")).status == sxUnsat
    check pinFind(calleeRmNonCol, tLabel("moved")).status == sxUnsat

  test "a callee removing another key":
    check pinFind(calleeRmOther, tLabel("kept")).status == sxSat

  test "a callee removing the view's key, then writing through it":
    check pinFind(calleeRmWrite, tLabel("hit")).status == sxSat
    check pinFind(calleeRmWrite, tLabel("back")).status == sxUnsat

  test "a pointer read after a del in the loop body":
    # Step 4c: the call (`ptrRd`, no change) is read through, so the loop
    # takes the parse-time layout and the slot is exact.
    check pinFind(ptrBodyCol, tLabel("moved")).status == sxSat
    check pinFind(ptrBodyCol, tLabel("stale")).status == sxUnsat
    check pinFind(ptrBodyNonCol, tLabel("emptied")).status == sxSat
    check pinFind(ptrBodyNonCol, tLabel("stale")).status == sxUnsat

  test "a call in the body removing the view's key":
    # The removal is read through the call: the slot is exact.
    check pinFind(callRmKey, tLabel("moved")).status == sxSat
    check pinFind(callRmKey, tLabel("stale")).status == sxUnsat
    check pinFind(callRmKey, tLabel("emptied")).status == sxUnsat
    check pinFind(callRmLit, tLabel("emptied")).status == sxSat
    check pinFind(callRmLit, tLabel("stale")).status == sxUnsat
    check pinFind(callRmLit, tLabel("moved")).status == sxUnsat

  test "a call in the body whose change is not read":
    # The loop keeps the free choice: the slot emptied, or holding the
    # entry left (`stale`, the removed key's own, is ruled out without the
    # layout). `emptied` is unreachable natively; it declines.
    check pinFind(callRmCalc, tLabel("moved")).status == sxSat
    check pinFind(callRmCalc, tLabel("stale")).status == sxUnsat
    pinDecline(callRmCalc, declKey, feTableIterOrder, tLabel("emptied"))
    check pinFind(callRmExpr, tLabel("moved")).status == sxSat
    # The walk does not read `k + 0` as the view's own key either: `stale`
    # (unreachable natively) stays unknown.
    check pinFind(callRmExpr, tLabel("stale")).status == sxUnknown
    pinDecline(callRmExpr, declKey, feTableIterOrder, tLabel("emptied"))

  test "a clear in the body, then a put on the view's slot":
    check pinFind(clearPutBody, tLabel("landed")).status == sxSat
    check pinFind(clearPutBody, tLabel("stale")).status == sxUnsat

  test "a pointer read after a del in a callee":
    check pinFind(ptrCalleeCol, tLabel("moved")).status == sxSat
    check pinFind(ptrCalleeCol, tLabel("stale")).status == sxUnsat
    check pinFind(ptrCalleeNonCol, tLabel("emptied")).status == sxSat
    check pinFind(ptrCalleeNonCol, tLabel("stale")).status == sxUnsat

  # Trusted wrong verdicts before step 4d (`goneClearBody` `zeroed`,
  # `calleeRmWrV` `kept`, `gonePutDelCall` `zeroed` were `sxUnsat`, judged
  # natively): a dead slot's value was kept past a `clear`, past a callee
  # that wrote it, and past a call that filled and emptied it.
  test "a dead slot written through the view, then a clear in the body":
    check pinFind(goneClearBody, tLabel("zeroed")).status == sxSat
    check pinFind(goneClearBody, tLabel("kept")).status == sxUnsat
    check pinFind(goneClearRm, tLabel("zeroed")).status == sxSat
    check pinFind(goneClearRm, tLabel("kept")).status == sxUnsat

  test "a dead slot written through the view, then a clear in a callee":
    check pinFind(goneClearCallee, tLabel("zeroed")).status == sxSat
    check pinFind(goneClearCallee, tLabel("kept")).status == sxUnsat
    check pinFind(goneClearCall, tLabel("zeroed")).status == sxSat
    # `kept` is unreachable natively, but the simulated trace is not exact
    # here: the keys after the call are those after `t[60] = 3`, the slot empty
    # at both points, reset only at the second (`ViewState.reset`). Step 4g
    # selects by the body statement, but the call's position also holds the
    # point it began at (`byPos`), so the two still share a position: a
    # free, replay-gated choice.
    pinDecline(goneClearCall, declKey, feTableIterOrder, tLabel("kept"))

  test "a callee writing through the view after removing its key":
    check pinFind(calleeRmWrV, tLabel("kept")).status == sxSat
    check pinFind(calleeRmWrV, tLabel("zeroed")).status == sxUnsat

  test "a call filling and emptying the view's dead slot":
    check pinFind(gonePutDelCall, tLabel("zeroed")).status == sxSat
    # `kept` is unreachable natively, but the simulated trace is not exact
    # here: the keys after the call are those after `del(4)`, the slot empty
    # at both points, reset only at the second (`ViewState.reset`). Step 4g
    # selects by the body statement, but the call's position also holds the
    # point it began at (`byPos`), so the two still share a position: a
    # free, replay-gated choice.
    pinDecline(gonePutDelCall, declKey, feTableIterOrder, tLabel("kept"))
