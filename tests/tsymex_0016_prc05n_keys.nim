## RFC-0016 PRC-05n step 4a. The walk Nim takes over a Table whose layout is
## known at parse time (W-19i's `tableWalkSim`), for the key literals and the
## loops step 2 left to the replay-gated free choice (`feTableIterOrder`):
##
## - char, enum and bool keys. `hash` of each is `hashWangYi1(ord(key))`
##   (`hash[T: Ordinal|enum]`, Nim 2.2.10), a holey enum's by its declared
##   ordinal (checked natively in `tsymex_0016_prc05n_farmhash`);
## - `pairs`, `keys` and `values` over a Table keyed by `string` (FarmHash);
## - `pop` and `take`, which remove through the same `delImplIdx` backshift
##   as `del`, in the history and in the loop body.
##
## Home slots in a 64-slot `initTable()` (`hash(k) and 63`): 'E' -> 4,
## 'X' -> 4, ordinal 5 -> 6, 7 -> 6, false (0) -> 41, true (1) -> 61, 4 -> 3,
## 9 -> 3, "a" -> 35, "b" -> 22. Every definite verdict is `pinFind`ed
## against the compiled run.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

type Holey = enum h0, h5 = 5, h6, h7

# 'E' and 'X' share home slot 4: the view is on 'E' and `del` moves 'X' in.
proc charCol(n: int) =
  if n == 0: return
  var t = initTable[char, int]()
  t['E'] = 1
  t['X'] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    break

# h5 and h7 (a holey enum: ordinals 5 and 7) share home slot 6.
proc enumCol(n: int) =
  if n == 0: return
  var t = initTable[Holey, int]()
  t[h5] = 1
  t[h7] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    break

# The second iteration is on h7 (slot 7); `del(h5)` moves it back to slot 6.
proc enumBefore(n: int) =
  if n == 0: return
  var t = initTable[Holey, int]()
  t[h5] = 1
  t[h7] = n
  for k, v in t.mpairs:
    if k == h7:
      t.del(h5)
      if v == 0: symexTarget("emptied")
      if v == n: symexTarget("kept")
      break

# false (slot 41) and true (slot 61) do not collide: the view is emptied.
proc boolDel(n: int) =
  if n == 0: return
  var t = initTable[bool, int]()
  t[false] = 1
  t[true] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == 0: symexTarget("emptied")
    if v == n: symexTarget("moved")
    break

# A string-keyed Table walked by `keys`, `pairs` and `values`: "b" (slot 22)
# comes before "a" (slot 35).
proc strKeys(n: int) =
  if n < 0: return
  var t = initTable[string, int]()
  t["a"] = 1
  t["b"] = 2
  var order = ""
  for k in t.keys: order.add k
  if order == "ba": symexTarget("ba")
  if order == "ab": symexTarget("ab")

proc strPairs(n: int) =
  if n < 0: return
  var t = initTable[string, int]()
  t["a"] = 1
  t["b"] = 2
  var order = ""
  for k, v in t.pairs: order.add k
  if order == "ba": symexTarget("ba")
  if order == "ab": symexTarget("ab")

proc strValues(n: int) =
  if n == 1: return
  var t = initTable[string, int]()
  t["a"] = 1
  t["b"] = n
  var first = 0
  var seen = false
  for v in t.values:
    if not seen:
      first = v
      seen = true
  if first == n: symexTarget("bFirst")
  if first == 1: symexTarget("aFirst")

# `pop` in the body: the same backshift as `del`, and the value returned.
proc popBody(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = n
  var x = 0
  for k, v in t.mpairs:
    discard t.pop(k, x)
    if v == n and x == 1: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    break

# `take` in the history: 9 (home 3, at slot 4) moves back to slot 3, so the
# walk yields 9 before 5 (slot 6).
proc takeHist(n: int) =
  var t = initTable[int, int]()
  t[4] = n
  t[9] = 2
  t[5] = 3
  var x = 0
  discard t.take(4, x)
  var first = -1
  for k, v in t.pairs:
    if first == -1: first = k
  if first == 9 and x == n: symexTarget("nine")
  if first == 5: symexTarget("five")

suite "tsymex_0016_prc05n_keys":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 815

  test "char keys: the slot is exact":
    check pinFind(charCol, tLabel("moved")).status == sxSat
    check pinFind(charCol, tLabel("emptied")).status == sxUnsat

  test "enum keys (holey): the slot is exact":
    check pinFind(enumCol, tLabel("moved")).status == sxSat
    check pinFind(enumCol, tLabel("emptied")).status == sxUnsat
    check pinFind(enumBefore, tLabel("emptied")).status == sxSat
    check pinFind(enumBefore, tLabel("kept")).status == sxUnsat

  test "bool keys: the slot is exact":
    check pinFind(boolDel, tLabel("emptied")).status == sxSat
    check pinFind(boolDel, tLabel("moved")).status == sxUnsat

  test "string keys: keys, pairs and values walk in Nim's order":
    check pinFind(strKeys, tLabel("ba")).status == sxSat
    check pinFind(strKeys, tLabel("ab")).status == sxUnsat
    check pinFind(strPairs, tLabel("ba")).status == sxSat
    check pinFind(strPairs, tLabel("ab")).status == sxUnsat
    check pinFind(strValues, tLabel("bFirst")).status == sxSat
    check pinFind(strValues, tLabel("aFirst")).status == sxUnsat

  test "pop and take backshift as del does":
    check pinFind(popBody, tLabel("moved")).status == sxSat
    check pinFind(popBody, tLabel("emptied")).status == sxUnsat
    check pinFind(takeHist, tLabel("nine")).status == sxSat
    check pinFind(takeHist, tLabel("five")).status == sxUnsat
