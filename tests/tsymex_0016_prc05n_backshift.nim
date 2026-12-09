## RFC-0016 PRC-05n. A key removed from a Table of two or more entries while
## an `mpairs` view is held.
##
## Nim's `del` (`delImplIdx`, `tableimpl.nim`, 2.2.10) empties the deleted
## slot and backshifts the rest of its probe cluster: an entry whose home slot
## (`hash(key) and (slots - 1)`; `hash` of an integer is `hashWangYi1`, of a
## string FarmHash) is not cyclically in the gap moves into it. So the slot a
## view is on may afterwards be empty or hold another entry, as the keys'
## hashes and the insertion history decide. Where the layout is known at
## parse time (a local Table built from `initTable()` by literal-key puts and
## dels, a body whose changes are literal or on the loop key: W-19i's
## `tableWalkSim`) the walk is Nim's and the slot exact (step 2, `tabslots`;
## a string key hashed by its FarmHash port). Elsewhere the walk does not
## model the layout: past such a removal the slot holds any present entry or
## none, a free choice replay-gated under `feTableIterOrder`. An `sxUnsat`
## holds (every real layout is one of the choices); a candidate is replayed
## natively and one Nim does not reach declines. A table emptied (`clear`,
## every key deleted) is exact: no slot is filled.
##
## Keys used here (`hash(k) and 63` in a 64-slot `initTable()`, checked in
## `tsymex_0016_prc05n_farmhash`): 4 -> 3, 9 -> 3, 5 -> 6, 7 -> 6, 60 -> 63,
## 79 -> 63, "a" -> 35, "b" -> 22. So {5, 7} collide (5 at slot 6, 7 at slot
## 7) and {4, 5} do not. Every definite verdict is `pinFind`ed against the compiled
## run (c and cpp).
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05n_backshift")

# 5 and 7 share home slot 6: the view is on 5 (slot 6) and `del(5)` moves 7
# into it.
proc colDel(n: int) =
  if n == 0: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    if v != 0 and v != 1 and v != n: symexTarget("other")
    break

# 4 (slot 3) and 5 (slot 6): the view is on 4 and its slot is emptied.
proc nonColDel(n: int) =
  if n == 0: return
  var t = initTable[int, int]()
  t[4] = 1
  t[5] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == 0: symexTarget("emptied")
    if v == n: symexTarget("moved")
    if v != 0 and v != 1 and v != n: symexTarget("other")
    break

# A write through the view after the move is a write to the entry moved in.
proc colWrite(n: int) =
  if n == 2: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    t.del(k)
    v = n
    if t.getOrDefault(7) == n: symexTarget("hit")
    break

# The deleted entry is before the view's slot: on the second iteration the
# view is on 7 (slot 7), `del(5)` moves 7 back to slot 6 and empties slot 7.
proc colBefore(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  for k, v in t.mpairs:
    if k == 7:
      t.del(5)
      if v == 0: symexTarget("emptied")
      break

# PRC-05n step 2: where the layout is known at parse time the slot is exact.
# 4 and 9 share home slot 3: the view is on 4 and `del(4)` moves 9 into it.
proc col49(n: int) =
  if n == 0: return
  var t = initTable[int, int]()
  t[4] = 1
  t[9] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    break

# The deleted entry is after the view's slot: the view is on 5 (slot 6),
# `del(7)` empties slot 7 and leaves slot 6 alone.
proc colAfter(n: int) =
  if n == 0: return
  var t = initTable[int, int]()
  t[5] = n
  t[7] = 1
  for k, v in t.mpairs:
    t.del(7)
    if v == n: symexTarget("kept")
    if v == 0: symexTarget("emptied")
    break

# String keys: "a" homes at slot 35, "b" at 22. The view is on "b" (slot 22)
# and its slot is emptied.
proc strDel(n: int) =
  if n == 0: return
  var t = initTable[string, int]()
  t["a"] = n
  t["b"] = 1
  for k, v in t.mpairs:
    t.del(k)
    if v == 0: symexTarget("emptied")
    if v == n: symexTarget("moved")
    break

# A probe chain wrapping at slot 63: 60 and 79 both home at slot 63, so 79
# sits at slot 0 and the walk yields it first. `del(60)` moves 79 back to
# slot 63 and empties slot 0, the view's.
proc wrapDel(n: int) =
  if n == 0: return
  var t = initTable[int, int]()
  t[60] = 1
  t[79] = n
  for k, v in t.mpairs:
    t.del(60)
    if v == 0: symexTarget("emptied")
    if v == n: symexTarget("kept")
    break

# A second table write after the removal: the slot holds 7, moved in, and the
# write to 7 is a write to the view's slot.
proc twoWrites(n: int) =
  if n == 0 or n == 2: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    t.del(k)
    t[7] = n
    if v == n: symexTarget("same")
    if v != n: symexTarget("differ")
    break

# The layout not known at parse time (a key from a variable): the free choice.
proc colDelVar(n: int) =
  if n == 0: return
  var five = 5
  var t = initTable[int, int]()
  t[five] = 1
  t[7] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == 0: symexTarget("emptied")
    break

# Every key deleted: no slot is filled, the view reads zero (exact).
proc delBoth(n: int) =
  var t = initTable[int, int]()
  t[5] = n
  t[7] = n
  for k, v in t.mpairs:
    t.del(5)
    t.del(7)
    if v == 0: symexTarget("zero")
    if v != 0: symexTarget("nonzero")
    break

suite "tsymex_0016_prc05n_backshift":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 815

  test "a colliding pair: the entry moved into the view's slot":
    check pinFind(colDel, tLabel("moved")).status == sxSat
    check pinFind(colWrite, tLabel("hit")).status == sxSat
    check pinFind(colBefore, tLabel("emptied")).status == sxSat

  test "a non-colliding pair: the view's slot emptied":
    check pinFind(nonColDel, tLabel("emptied")).status == sxSat

  test "no layout gives another value: unsat":
    check pinFind(colDel, tLabel("other")).status == sxUnsat
    check pinFind(nonColDel, tLabel("other")).status == sxUnsat

  test "a layout known at parse time: the slot is exact":
    # PRC-05n step 2: exact via tabslots
    check pinFind(colDel, tLabel("emptied")).status == sxUnsat
    check pinFind(nonColDel, tLabel("moved")).status == sxUnsat
    check pinFind(col49, tLabel("moved")).status == sxSat
    check pinFind(col49, tLabel("emptied")).status == sxUnsat
    check pinFind(colAfter, tLabel("kept")).status == sxSat
    check pinFind(colAfter, tLabel("emptied")).status == sxUnsat
    check pinFind(colBefore, tLabel("emptied")).status == sxSat
    check pinFind(wrapDel, tLabel("emptied")).status == sxSat
    check pinFind(wrapDel, tLabel("kept")).status == sxUnsat
    check pinFind(twoWrites, tLabel("same")).status == sxSat
    check pinFind(twoWrites, tLabel("differ")).status == sxUnsat

  test "a layout not known at parse time: replayed and declined":
    pinDecline(colDelVar, declKey, feTableIterOrder, tLabel("emptied"),
               needle = "backshift")

  test "string keys: the slot is exact":
    check pinFind(strDel, tLabel("emptied")).status == sxSat
    check pinFind(strDel, tLabel("moved")).status == sxUnsat

  test "a table emptied: exact":
    check pinFind(delBoth, tLabel("zero")).status == sxSat
    check pinFind(delBoth, tLabel("nonzero")).status == sxUnsat
