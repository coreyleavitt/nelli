## RFC-0016 PRC-05k: `t.clear()` and `t.pop(k, v)` of a Table, OrderedTable
## and CountTable. `clear` is the empty table; `pop` is `hasKey`, then (only
## when present) `v` takes the stored value and the key is deleted. Each
## definite verdict is pinned against the compiled program's own run
## (`pinFind`). With a live view the slot after the change depends on the
## hashes, so the view forms stay declined by name (PRC-05n).
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05k_clearpop")

template guardT(): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100: return

# ---- clear ---------------------------------------------------------------------
proc clearPlain(t0: Table[string, int]) =
  guardT()
  var t = t0
  t.clear()
  if t.len == 0: symexTarget("hit")
proc clearPlainD(t0: Table[string, int]) =
  guardT()
  var t = t0
  t.clear()
  if t.len != 0 or "a" in t: symexTarget("hit")
proc clearThenSet(n: int) =
  var t = initTable[int, int]()
  t[1] = n
  t[2] = 5
  t.clear()
  t[3] = 7
  if t.len == 1 and t[3] == 7 and not t.hasKey(1): symexTarget("hit")
proc clearThenMissing(n: int) =
  var t = initTable[int, int]()
  t[n] = 1
  t.clear()
  discard t[n]
  symexTarget("hit")
proc clearOrdered(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 1
  t.clear()
  if t.len == 0 and not t.hasKey(n): symexTarget("hit")
proc clearOrderedD(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 1
  t.clear()
  if t.hasKey(n): symexTarget("hit")
proc clearCount(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 3)
  t.clear()
  if t.len == 0 and t[n] == 0: symexTarget("hit")
proc clearCountD(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 3)
  t.clear()
  if t[n] == 3: symexTarget("hit")
proc clearEmpty(n: int) =
  var t = initTable[int, int]()
  t.clear()
  if t.len == 0 and n == 4: symexTarget("hit")

# ---- pop -----------------------------------------------------------------------
proc popPlain(t0: Table[string, int]) =
  guardT()
  var t = t0
  var y = 0
  if t.pop("a", y) and y == x and t.len == 0: symexTarget("hit")
proc popPlainD(t0: Table[string, int]) =
  guardT()
  var t = t0
  var y = 0
  if t.pop("a", y) and y != x: symexTarget("hit")
proc popPlainKeep(t0: Table[string, int]) =
  guardT()
  var t = t0
  var y = 0
  if t.pop("a", y) and "a" in t: symexTarget("hit")
proc popAbsent(n: int) =
  var t = initTable[int, int]()
  t[1] = 10
  var y = n
  if not t.pop(2, y) and y == n and t.len == 1 and t[1] == 10:
    symexTarget("hit")
proc popAbsentD(n: int) =
  var t = initTable[int, int]()
  t[1] = 10
  var y = n
  if not t.pop(2, y) and y != n: symexTarget("hit")
proc popSymKey(n: int) =
  var t = initTable[int, int]()
  t[1] = 10
  t[2] = 20
  var y = 0
  if t.pop(n, y) and y == 20 and t.len == 1 and n == 2: symexTarget("hit")
proc popSymKeyD(n: int) =
  var t = initTable[int, int]()
  t[1] = 10
  t[2] = 20
  var y = 0
  if t.pop(n, y) and y == 20 and n != 2: symexTarget("hit")
proc popTwice(n: int) =
  var t = initTable[int, int]()
  t[n] = 5
  var y = 0
  let a = t.pop(n, y)
  let b = t.pop(n, y)
  if a and not b and y == 5: symexTarget("hit")
proc popTwiceD(n: int) =
  var t = initTable[int, int]()
  t[n] = 5
  var y = 0
  let a = t.pop(n, y)
  let b = t.pop(n, y)
  if b: symexTarget("hit")
proc popDiscard(n: int) =
  var t = initTable[int, int]()
  t[n] = 5
  var y = 0
  discard t.pop(n, y)
  if y == 5 and t.len == 0: symexTarget("hit")
proc popShort(n: int) =
  # `and` short-circuits: the pop does not run for n <= 0.
  var t = initTable[int, int]()
  t[1] = 10
  var y = 99
  if n > 0 and t.pop(1, y): discard
  if n <= 0 and y == 99 and t.len == 1: symexTarget("hit")
proc popShortD(n: int) =
  var t = initTable[int, int]()
  t[1] = 10
  var y = 99
  if n > 0 and t.pop(1, y): discard
  if n <= 0 and (y != 99 or t.len != 1): symexTarget("hit")
proc popTake(n: int) =
  var t = initTable[int, int]()
  t[n] = 5
  var y = 0
  if t.take(n, y) and y == 5: symexTarget("hit")
proc popString(n: int) =
  var t = initTable[string, string]()
  t["k"] = "v" & $n
  var y = ""
  if t.pop("k", y) and y == "v3" and n == 3: symexTarget("hit")
proc popOrdered(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 5
  var y = 0
  if t.pop(n, y) and y == 5 and t.len == 0: symexTarget("hit")
proc popOrderedD(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 5
  var y = 0
  if t.pop(n, y) and y != 5: symexTarget("hit")
proc popCount(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 4)
  var y = 0
  if t.pop(n, y) and y == 4 and t.len == 0 and t[n] == 0: symexTarget("hit")
proc popCountD(n: int) =
  var t = initCountTable[int]()
  t.inc(n, 4)
  var y = 0
  if t.pop(n, y) and y != 4: symexTarget("hit")
proc popCountAbsent(n: int) =
  var t = initCountTable[int]()
  var y = 7
  if not t.pop(n, y) and y == 7: symexTarget("hit")

# ---- a live view ----------------------------------------------------------------
# One entry: the removal empties the slot the view is on (as `del`, PRC-05n's
# one-entry case), the view reads zero, and the iterator's length check raises
# AssertionDefect at the end of the iteration.
proc clearView(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    t.clear()
    if v == 5: symexTarget("hit")
proc clearViewZ(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    t.clear()
    if v == 0: symexTarget("hit")
proc popView(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    var y = 0
    discard t.pop("a", y)
    if v == 5: symexTarget("hit")
proc popViewZ(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    var y = 0
    discard t.pop("a", y)
    if v == 0 and y == x: symexTarget("hit")
proc popViewEnd(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    var y = 0
    discard t.pop("a", y)
  symexTarget("hit")
# Two entries: the slot the view is on depends on the hashes (PRC-05n).
proc clearViewTwo(n: int) =
  var t = initTable[string, int]()
  t["a"] = n
  t["b"] = 2
  for k, v in t.mpairs:
    t.clear()
    if v == 0: symexTarget("hit")
proc popViewTwo(n: int) =
  var t = initTable[string, int]()
  t["a"] = n
  t["b"] = 2
  for k, v in t.mpairs:
    var y = 0
    discard t.pop("a", y)
    if v == 0: symexTarget("hit")

suite "PRC-05k: clear and pop":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 584

  test "clear is the empty table":
    check pinFind(clearPlain, tLabel("hit")).status == sxSat
    check pinFind(clearPlainD, tLabel("hit")).status == sxUnsat
    check pinFind(clearThenSet, tLabel("hit")).status == sxSat
    check pinFind(clearThenMissing, tRaisedExn("KeyError")).status == sxRaised
    check pinFind(clearEmpty, tLabel("hit")).status == sxSat
  test "clear of an OrderedTable and a CountTable":
    check pinFind(clearOrdered, tLabel("hit")).status == sxSat
    check pinFind(clearOrderedD, tLabel("hit")).status == sxUnsat
    check pinFind(clearCount, tLabel("hit")).status == sxSat
    check pinFind(clearCountD, tLabel("hit")).status == sxUnsat

  test "pop of a present key returns true, writes v and removes the key":
    check pinFind(popPlain, tLabel("hit")).status == sxSat
    check pinFind(popPlainD, tLabel("hit")).status == sxUnsat
    check pinFind(popPlainKeep, tLabel("hit")).status == sxUnsat
    check pinFind(popSymKey, tLabel("hit")).status == sxSat
    check pinFind(popSymKeyD, tLabel("hit")).status == sxUnsat
    check pinFind(popDiscard, tLabel("hit")).status == sxSat
    check pinFind(popString, tLabel("hit")).status == sxSat
    check pinFind(popTake, tLabel("hit")).status == sxSat
  test "pop of an absent key returns false and leaves v and the table":
    check pinFind(popAbsent, tLabel("hit")).status == sxSat
    check pinFind(popAbsentD, tLabel("hit")).status == sxUnsat
  test "a second pop of the same key finds nothing":
    check pinFind(popTwice, tLabel("hit")).status == sxSat
    check pinFind(popTwiceD, tLabel("hit")).status == sxUnsat
  test "a pop under a short-circuit runs only when reached":
    check pinFind(popShort, tLabel("hit")).status == sxSat
    check pinFind(popShortD, tLabel("hit")).status == sxUnsat
  test "pop of an OrderedTable and a CountTable":
    check pinFind(popOrdered, tLabel("hit")).status == sxSat
    check pinFind(popOrderedD, tLabel("hit")).status == sxUnsat
    check pinFind(popCount, tLabel("hit")).status == sxSat
    check pinFind(popCountD, tLabel("hit")).status == sxUnsat
    check pinFind(popCountAbsent, tLabel("hit")).status == sxSat

  test "a live view over one entry is exact (the view reads zero; the length check raises)":
    # RFC-0016 PRC-05m: `clear` keeps the store (`clearImpl`), and a
    # parameter's slot count, unknown but fixed, is carried through it: no
    # key is added, so no rehash, and the view reads the emptied slot.
    check pinFind(clearView, tLabel("hit")).status == sxRaised
    check pinFind(clearViewZ, tLabel("hit")).status == sxSat
    check pinFind(popView, tLabel("hit")).status == sxRaised
    check pinFind(popViewZ, tLabel("hit")).status == sxSat
    check pinFind(popViewEnd, tRaisedExn("AssertionDefect")).status == sxRaised
  test "a live view over two entries (PRC-05n, walker 815)":
    # `clear` leaves no slot filled: the view reads zero, exact. After `pop`
    # the slot holds any present entry or none (replay-gated): Nim lays "b"
    # (slot 22) before "a" (slot 35), so the view is on "b", untouched, and
    # reads 2; the length check then raises at the end of the iteration on
    # every layout, which the walk finds and the replay confirms.
    check parseInt(symexWalkerVersion) >= 757
    check pinFind(clearViewTwo, tLabel("hit")).status == sxSat
    check pinFind(popViewTwo, tLabel("hit")).status == sxRaised
