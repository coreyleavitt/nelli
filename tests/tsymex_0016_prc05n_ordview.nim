## RFC-0016 PRC-05n step 4f. An `mpairs` view of an OrderedTable past a
## `del`.
##
## Nim 2.2.10's `OrderedTable.del` (tables.nim) rebuilds the store whenever
## the Table is not empty: a new seq is swapped in, the kept entries are put
## back into it, and the old one is destroyed at the routine's exit. A `del`
## of an absent key does so too, and `pop` of a present key calls it. The loop variable of an `mpairs` / `mvalues` loop views a slot of the
## old store, so a read or a write through it afterwards is a use of freed
## memory: undefined. Every such use declines (`pinDecline` only: these reads
## are never run natively). `clear` keeps the store (`clearImpl` resets its
## slots), so the view reads the reset value: pinned natively. A `del` past
## which the view is not used is defined, and pinned natively.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05n_ordview")

proc bump(x: var int) = inc x

proc delPresent(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  t[2] = 20
  for k, v in t.mpairs:
    if k == 1:
      t.del(2)
      if v == 7: symexTarget("hit")
      break

proc delAbsent(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  t[2] = 20
  for k, v in t.mpairs:
    t.del(99)
    if v == 7: symexTarget("hit")

proc delOwn(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    t.del(1)
    if v == 0: symexTarget("hit")
    break

proc delPutBack(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    t.del(1)
    t[1] = 5
    if v == 5: symexTarget("hit")

proc popPresent(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  t[2] = 20
  for k, v in t.mpairs:
    var y = 0
    if k == 1:
      discard t.pop(2, y)
      if v == 7: symexTarget("hit")
      break

proc writeAfter(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    t.del(99)
    v = 3
  if t[1] == 3: symexTarget("hit")

proc callAfter(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    t.del(99)
    bump(v)
  if t[1] == n + 1: symexTarget("hit")

proc mvaluesAfter(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for v in t.mvalues:
    t.del(99)
    if v == 7: symexTarget("hit")

proc addrAfter(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    let p = addr v
    t.del(99)
    if p[] == 7: symexTarget("hit")

proc delInCallee(t: var OrderedTable[int, int]) = t.del(99)

proc calleeDel(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    delInCallee(t)
    if v == 7: symexTarget("hit")

proc delRead(t: var OrderedTable[int, int]; x: var int) =
  t.del(99)
  if x == 7: symexTarget("hit")

proc calleeBoth(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    delRead(t, v)

proc reinitView(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    t = initOrderedTable[int, int]()
    if v == 0: symexTarget("hit")
    break

# Defined: no use of the view past the `del`, or no `del`.
proc delNoUse(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  t[2] = 20
  for k, v in t.mpairs:
    if k == 1:
      t.del(2)
      break
  if t.len == 1 and t[1] == n: symexTarget("hit")

proc popAbsent(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    var y = 0
    discard t.pop(99, y)
    if v == 7: symexTarget("hit")

proc popAbsentD(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    var y = 0
    discard t.pop(99, y)
    if v != n: symexTarget("hit")

proc clearView(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    t.clear()
    if v == 0: symexTarget("hit")
    break

proc clearViewD(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = n
  for k, v in t.mpairs:
    t.clear()
    if v != 0: symexTarget("hit")
    break

suite "tsymex_0016_prc05n_ordview":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 815

  test "a view used past an OrderedTable del declines":
    const why = "freed the store"
    try:
      pinDecline(delPresent, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL delPresent ", e.msg
    try:
      pinDecline(delAbsent, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL delAbsent ", e.msg
    try:
      pinDecline(delOwn, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL delOwn ", e.msg
    try:
      pinDecline(delPutBack, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL delPutBack ", e.msg
    try:
      pinDecline(popPresent, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL popPresent ", e.msg
    try:
      pinDecline(writeAfter, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL writeAfter ", e.msg
    try:
      pinDecline(callAfter, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL callAfter ", e.msg
    try:
      pinDecline(mvaluesAfter, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL mvaluesAfter ", e.msg
    try:
      pinDecline(addrAfter, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL addrAfter ", e.msg
    try:
      pinDecline(calleeDel, declKey, feUnsupportedOp, needle = why)
    except CatchableError as e:
      echo "PROBEFAIL calleeDel ", e.msg
    try:
      pinDecline(calleeBoth, declKey, feUnsupportedOp)
    except CatchableError as e:
      echo "PROBEFAIL calleeBoth ", e.msg
    try:
      pinDecline(reinitView, declKey, feUnsupportedOp)
    except CatchableError as e:
      echo "PROBEFAIL reinitView ", e.msg

  test "no use past a del, a pop of an absent key, a clear":
    check pinFind(delNoUse, tLabel("hit")).status == sxSat
    check pinFind(popAbsent, tLabel("hit")).status == sxSat
    check pinFind(popAbsentD, tLabel("hit")).status == sxUnsat
    check pinFind(clearView, tLabel("hit")).status == sxSat
    check pinFind(clearViewD, tLabel("hit")).status == sxUnsat
