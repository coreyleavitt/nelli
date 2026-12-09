## RFC-0016 PRC-05m. A Table's capacity, for a slot a callee holds by address
## while a key is added.
##
## Nim's `[]=` of a new key doubles the store when `mustRehash` holds
## (`slots < counter + counter div 2 or slots - counter < 4`), and `enlarge`
## moves every entry into the new store and frees the old one. A callee that
## holds a slot by address (a `var` formal bound to `t[k]`, a by-value record
## over three words, PRC-05l, or an `mpairs` loop variable, PRC-05c) and adds
## a key that rehashes is left on freed memory: reading or writing it is
## undefined natively, so the walk declines that path by name. Where the
## capacity is known (`initTable(n)`, a default table, `toTable`, then inserts
## the walk follows), the add that does not rehash keeps the slot exact; a
## parameter's capacity is a fresh unknown held to Nim's invariants (a power
## of two, at least 4, large enough that its last insert did not have to
## rehash), so an add to it rehashes where the solver says it may.
##
## The undefined shapes are never run natively (`pinDecline`); every definite
## verdict is `pinFind`ed against the compiled run (c and cpp).
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05m_capacity")

type
  O4 = object
    a, b, c, d: int

template guardX(): untyped {.dirty.} =
  if x == 5 or x > 100 or x < -100: return

proc rdAdd(v: O4; t: var Table[string, O4]; k: string): int =
  t[k] = O4(a: 5)
  v.a

proc rdAddV(v: var int; t: var Table[string, int]; k: string): int =
  t[k] = 5
  v

proc wrAddV(v: var int; t: var Table[string, int]; k: string) =
  t[k] = 5
  v = 7

# ---- a rehash under a held slot: undefined natively, declined ---------------
proc rehashByAddr(x: int) =
  # `initTable(0)` has 4 slots; the second key rehashes (4 - 1 < 4).
  guardX()
  var t = initTable[string, O4](0)
  t["a"] = O4(a: x)
  let r = rdAdd(t["a"], t, "b")
  if r == x: symexTarget("x")
  if r == 5: symexTarget("w")

proc rehashToTable(x: int) =
  # `toTable` of one pair has 8 slots; the sixth key rehashes (8 - 5 < 4).
  guardX()
  var t = {"a": O4(a: x)}.toTable
  for k in ["b", "c", "d", "e"]: t[k] = O4()
  let r = rdAdd(t["a"], t, "f")
  if r == x: symexTarget("x")

proc rehashMpairs(x: int) =
  guardX()
  var t = initTable[string, int](0)
  t["a"] = x
  try:
    for k, v in t.mpairs:
      let r = rdAddV(v, t, "b")
      if r == x: symexTarget("x")
  except AssertionDefect:
    discard

proc rehashWrite(x: int) =
  guardX()
  var t = initTable[string, int](0)
  t["a"] = x
  try:
    for k, v in t.mpairs:
      wrAddV(v, t, "b")
      if t["a"] == 7: symexTarget("x")
  except AssertionDefect:
    discard

proc paramAdd(t0: Table[string, O4]) =
  # A one-entry parameter may have 4 slots (`initTable(0)`): "b" may rehash.
  # Where it does not (the witness's `initTable()` has 64), `v` still reads
  # the slot: `w` is sat at `t0["a"].a == 5`. `y` (the read differs from
  # the slot's value) is reachable only through the freed store.
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"].a
  var t = t0
  let r = rdAdd(t["a"], t, "b")
  if r == 5: symexTarget("w")
  if r != x: symexTarget("y")

# ---- no rehash on the path: exact ------------------------------------------
proc paramSix(t0: Table[string, O4]) =
  # A six-entry parameter has at least 16 slots (8 - 5 < 4: its sixth key
  # could not have gone into 8), so a seventh key does not rehash.
  if t0.len != 6 or "a" notin t0: return
  let x = t0["a"].a
  guardX()
  var t = t0
  let r = rdAdd(t["a"], t, "z")
  if r == x: symexTarget("x")
  if r == 5: symexTarget("w")

proc keepDefault(x: int) =
  guardX()
  var t = initTable[string, O4]()
  t["a"] = O4(a: x)
  let r = rdAdd(t["a"], t, "b")
  if r == x: symexTarget("x")
  if r == 5: symexTarget("w")

proc keepUninit(x: int) =
  guardX()
  var t: Table[string, O4]
  t["a"] = O4(a: x)
  let r = rdAdd(t["a"], t, "b")
  if r == x: symexTarget("x")
  if r == 5: symexTarget("w")

proc keepToTable(x: int) =
  # The fifth key at 8 slots does not rehash (8 - 4 = 4).
  guardX()
  var t = {"a": O4(a: x)}.toTable
  for k in ["b", "c", "d"]: t[k] = O4()
  let r = rdAdd(t["a"], t, "e")
  if r == x: symexTarget("x")
  if r == 5: symexTarget("w")

proc keepSized(x: int) =
  # `initTable(8)` has 16 slots (`slotsNeeded(8)`).
  guardX()
  var t = initTable[string, O4](8)
  t["a"] = O4(a: x)
  let r = rdAdd(t["a"], t, "b")
  if r == x: symexTarget("x")
  if r == 5: symexTarget("w")

proc keepMpairs(x: int) =
  guardX()
  var t = initTable[string, int]()
  t["a"] = x
  try:
    for k, v in t.mpairs:
      let r = rdAddV(v, t, "b")
      if r == x: symexTarget("x")
      if r == 5: symexTarget("w")
  except AssertionDefect:
    discard

proc keepSmallSame(x: int) =
  # The key is already present: no insert, no rehash at 4 slots.
  guardX()
  var t = initTable[string, int](0)
  t["a"] = x
  for k, v in t.mpairs:
    let r = rdAddV(v, t, "a")
    if r == 5: symexTarget("w")
    if r == x: symexTarget("x")

proc keepWrite(x: int) =
  # A write through the view after an add that cannot rehash (64 slots).
  guardX()
  var t = initTable[string, int]()
  t["a"] = x
  try:
    for k, v in t.mpairs:
      wrAddV(v, t, "b")
      if t["a"] == 7: symexTarget("w")
      if t["a"] == x: symexTarget("x")
  except AssertionDefect:
    discard

# ---- the caller's own `mpairs` loop: a read of the variable after an add ----
proc loopReadRehash(x: int) =
  # `initTable(0)` has 4 slots; the body's add of "b" rehashes, and the
  # variable then views the freed store (undefined natively).
  guardX()
  var t = initTable[string, int](0)
  t["a"] = x
  try:
    for k, v in t.mpairs:
      t["b"] = 5
      if v == x: symexTarget("x")
  except AssertionDefect:
    discard

proc loopReadKeep(x: int) =
  # 64 slots: the add does not rehash; the variable is still the slot.
  guardX()
  var t = initTable[string, int]()
  t["a"] = x
  try:
    for k, v in t.mpairs:
      t["b"] = 5
      if v == x: symexTarget("x")
      if v == 5: symexTarget("w")
  except AssertionDefect:
    discard

proc loopClearKeep(x: int) =
  # `clear` keeps the store (`clearImpl`): the variable reads the emptied
  # slot, zero.
  guardX()
  var t = initTable[string, int](0)
  t["a"] = x
  try:
    for k, v in t.mpairs:
      t.clear()
      if v == 0: symexTarget("z")
      if v == x and x != 0: symexTarget("x")
  except AssertionDefect:
    discard

template exact(fn: typed; lbl: static string; want: SymexStatusKind) =
  block:
    let r = pinFind(fn, tLabel(lbl))
    var parts: seq[string]
    for e in r.errors: parts.add $e.kind & ": " & e.msg
    checkpoint astToStr(fn) & " " & lbl & " " & $r.status & " [" &
               parts.join(", ") & "]"
    check r.status == want

suite "tsymex_0016_prc05m_capacity":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 755

  test "a held slot read or written after a rehash: declined":
    pinDecline(rehashByAddr, declKey, feUnsupportedOp, target = tLabel("x"),
               needle = "rehash")
    pinDecline(rehashByAddr, declKey, feUnsupportedOp, target = tLabel("w"),
               needle = "rehash")

  test "declined: rehashToTable":
    pinDecline(rehashToTable, declKey, feUnsupportedOp, target = tLabel("x"),
               needle = "rehash")

  test "declined: rehashMpairs":
    pinDecline(rehashMpairs, declKey, feUnsupportedOp, target = tLabel("x"),
               needle = "rehash")

  test "declined: rehashWrite":
    pinDecline(rehashWrite, declKey, feUnsupportedOp, target = tLabel("x"),
               needle = "rehash")

  test "a parameter's add: declined where it may rehash, exact where not":
    # Moved at walker 810 (PRC-05m): the parameter's slot count is a solver
    # term held to Nim's invariants, so the no-rehash path is followed and
    # `w` is found (the native witness has 64 slots and does not rehash).
    exact(paramAdd, "w", sxSat)
    pinDecline(paramAdd, declKey, feUnsupportedOp, target = tLabel("y"),
               needle = "rehash")

  test "no rehash on the path: the slot is exact":
    exact(keepDefault, "x", sxSat)
    exact(keepDefault, "w", sxUnsat)
    exact(keepUninit, "x", sxSat)
    exact(keepUninit, "w", sxUnsat)
    exact(keepToTable, "x", sxSat)
    exact(keepToTable, "w", sxUnsat)
    exact(keepSized, "x", sxSat)
    exact(keepSized, "w", sxUnsat)
    exact(keepMpairs, "x", sxSat)
    exact(keepMpairs, "w", sxUnsat)
    exact(paramSix, "x", sxSat)
    exact(paramSix, "w", sxUnsat)

  test "a write through an `mpairs` view in the callee, no rehash: exact":
    exact(keepSmallSame, "w", sxSat)
    exact(keepSmallSame, "x", sxUnsat)
    exact(keepWrite, "w", sxSat)
    exact(keepWrite, "x", sxSat)   # x == 7

  test "the loop's own variable read after a rehash: declined":
    pinDecline(loopReadRehash, declKey, feUnsupportedOp, target = tLabel("x"),
               needle = "rehash")

  test "the loop's own variable read after an add that keeps the slot: exact":
    exact(loopReadKeep, "x", sxSat)
    exact(loopReadKeep, "w", sxUnsat)
    exact(loopClearKeep, "z", sxSat)
    exact(loopClearKeep, "x", sxUnsat)
