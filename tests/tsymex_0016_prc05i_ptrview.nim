## RFC-0016 PRC-05i: a pointer to an `mpairs` view (`Hold(w: addr v)`) with
## a call receiving the Table.
##
## In Nim the pointer's cell is the slot's cell while the Table never grows:
## a write through `h.w[]` in the callee is read by `t[k]` there, and a write
## to `t[k]` is read through `h.w[]`. The walk keeps the pointer's cell and
## the Table's value at the key equal statement by statement in the callee.
## A key added while the pointer is held may rehash the Table (by a capacity
## the walk does not model), leaving the pointer on the old slots: declined
## by name.
##
## Measured natively (c and cpp, orc and arc, x in -3..3, identical): the
## callee's `h.w[] += 1; t[k]` reads x + 1 and leaves the view and `t["a"]`
## at x + 1; `t[k] = t[k] + 5; h.w[]` reads x + 5; a write to another key
## (`t["b"] = 100`) leaves `h.w[]` at x; `p[] = 9` before a key is added
## leaves `t["a"]` at 9.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05i")

template guardT(): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100: return

type Hold = object
  w: ptr int

# ---- behaviour 1: the pointer's cell is the slot's cell ----------------------
proc viaPtr(h: Hold; t: var Table[string, int]; k: string): int =
  h.w[] += 1
  t[k]
proc ptrThenTab(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    let r = viaPtr(Hold(w: addr v), t, k)
    if r == x + 1: symexTarget("seen")
    if r == x: symexTarget("stale")
    if v == x + 1: symexTarget("viewSeen")
    if v == x: symexTarget("viewStale")
  if t["a"] == x + 1: symexTarget("tabSeen")
  if t["a"] == x: symexTarget("tabStale")

proc viaTab(h: Hold; t: var Table[string, int]; k: string): int =
  t[k] = t[k] + 5
  h.w[]
proc tabThenPtr(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    let r = viaTab(Hold(w: addr v), t, k)
    if r == x + 5: symexTarget("seen")
    if r == x: symexTarget("stale")
    if v == x + 5: symexTarget("viewSeen")
    if v == x: symexTarget("viewStale")
  if t["a"] == x + 5: symexTarget("tabSeen")
  if t["a"] == x: symexTarget("tabStale")

# ---- behaviour 2: the callee writes another key ------------------------------
proc otherKey(h: Hold; t: var Table[string, int]; j: string): int =
  t[j] = 100
  h.w[]
proc ptrOtherKey(t0: Table[string, int]) =
  if t0.len != 2 or "a" notin t0 or "b" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100 or x == 100: return
  var t = t0
  for k, v in t.mpairs:
    if k == "a":
      let r = otherKey(Hold(w: addr v), t, "b")
      if r == x: symexTarget("kept")
      if r == 100: symexTarget("leak")

# ---- behaviour 3: a key added under the pointer, then a write through it -----
proc ptrGrow1(t0: Table[string, int]) =
  guardT()
  if x == 9: return
  var t = t0
  for k, v in t.mpairs:
    let p = addr v
    t["b"] = 1
    p[] = 9
    break
  if t["a"] != 9: symexTarget("hit")

# ---- behaviour 4: a callee adds a key, the pointer never read after -----------
proc addKey(t: var Table[string, int]) =
  t["z"] = 1
proc ptrThenGrow(t0: Table[string, int]) =
  guardT()
  if x == 9: return
  var t = t0
  for k, v in t.mpairs:
    let p = addr v
    p[] = 9
    addKey(t)
    break
  if t["a"] == 9: symexTarget("hit")

suite "PRC-05i: a pointer to an `mpairs` view with a call receiving the Table":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 776

  test "a write through the pointer is read through the Table: exact":
    check pinFind(ptrThenTab, tLabel("seen")).status == sxSat
    check pinFind(ptrThenTab, tLabel("stale")).status == sxUnsat
    check pinFind(ptrThenTab, tLabel("viewSeen")).status == sxSat
    check pinFind(ptrThenTab, tLabel("viewStale")).status == sxUnsat
    check pinFind(ptrThenTab, tLabel("tabSeen")).status == sxSat
    check pinFind(ptrThenTab, tLabel("tabStale")).status == sxUnsat

  test "a write through the Table is read through the pointer: exact":
    check pinFind(tabThenPtr, tLabel("seen")).status == sxSat
    check pinFind(tabThenPtr, tLabel("stale")).status == sxUnsat
    check pinFind(tabThenPtr, tLabel("viewSeen")).status == sxSat
    check pinFind(tabThenPtr, tLabel("viewStale")).status == sxUnsat
    check pinFind(tabThenPtr, tLabel("tabSeen")).status == sxSat
    check pinFind(tabThenPtr, tLabel("tabStale")).status == sxUnsat

  test "a write to another key leaves the pointer's cell: exact":
    check pinFind(ptrOtherKey, tLabel("kept")).status == sxSat
    check pinFind(ptrOtherKey, tLabel("leak")).status == sxUnsat

  test "a key added under the pointer declines, naming the rehash":
    # By design: a pointer into a slot after an insertion that may rehash is
    # dangling natively (the slot may move, by a capacity not modelled).
    pinDecline(ptrGrow1, declKey, feUnsupportedOp,
               needle = "may move the slot")

  test "a callee adding a key while the pointer is held declines":
    # By design: the walk does not prove that nothing reads through the
    # pointer past the possible rehash (it may be stored anywhere), so the
    # growth declines where it happens, even when nothing reads it after.
    pinDecline(ptrThenGrow, declKey, feUnsupportedOp, needle = "rehash")
