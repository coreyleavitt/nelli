## RFC-0016 PRC-05n-b. An `mpairs` loop whose body branches on a condition
## the Table simulation does not decide (one on a parameter).
##
## `tableWalkSim` decided an `if` only on the loop key or the Table's `len`
## against a literal; any other condition left the loop with no simulated
## layout, so every reload of the view past a removal was the
## `feTableIterOrder` free choice. Such an `if` now splits the trace: each
## outcome (an arm, or the fall-through) is simulated, and the loop records
## the outcome taken at run time (a path code, one digit per undecided `if`
## executed), which selects the trace's points at each reload. The condition
## must call nothing but a builtin `len`, `high` or `low`, and must not read
## the Table or the view.
##
## Keys (`hash(k) and 63` in a 64-slot `initTable()`, see
## `tsymex_0016_prc05n_backshift`): 5 -> 6, 7 -> 6. 5 sits at slot 6 and 7
## at slot 7; the walk yields 5 first. `del(5)` backshifts 7 into slot 6
## (the view's). Every definite verdict is `pinFind`ed against the compiled
## run.
import std/[unittest, strutils, tables, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05nb_undecided")

# `tsymex_0016_prc05n_tracepos`'s `holdSwapIf` under `n > 0`: the arm's
# changes leave slot 6 holding 5 again (`v == 3`); past the fall-through the
# view is untouched (`v == 1`).
proc holdSwapIfParam(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

# Each arm changes the Table differently: past the `if` the keys are {5}
# under `n > 0` (slot 6 holds 5, `v == 1`) and {5, 7} otherwise (`del(5)`
# backshifts 7 into slot 6, `t[5] = 3` lands at slot 7: `v == 2`). The read
# after the join selects over both arms' points; no path holds 5's new
# value (`v == 3`).
proc armsDiffer(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      t.del(7)
    else:
      t.del(5)
      t[5] = 3
    if v == 1: symexTarget("keep")
    if v == 2: symexTarget("moved")
    if v == 3: symexTarget("five")
    break

# An undecided `if` inside another's arm: three paths, three slot contents
# (`del(7)` leaves 5 with its new value; `t[7] = 4` lands at slot 7 and
# `del(5)` backshifts it into slot 6). The reads follow the outer `if`. The
# original shape, the outer arm putting a key back and an inner `if`'s arm
# reading the view, took the free choice until PRC-05n-d gave an arm's
# statements positions of their own (`tsymex_0016_prc05nd_armpos`'s
# `nestedIfRead`).
proc nestedIf(n, m: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      t.del(7)
      t[5] = 3
      if m > 0:
        t[7] = 4
        t.del(5)
    if v == 1: symexTarget("none")
    if v == 3: symexTarget("outer")
    if v == 4: symexTarget("inner")
    if v == 2: symexTarget("stale")
    break

# An `elif` and an `else`, each its own layout: under `n > 0` slot 6 holds
# 7 (`v == 2`), under `n < -5` it holds 5 with its old value (`v == 1`),
# else 5 put back (`v == 3`).
proc elseArm(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      t.del(5)
      t[5] = 3
    elif n < -5:
      t[7] = 4
    else:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 2: symexTarget("then")
    if v == 1: symexTarget("elif")
    if v == 3: symexTarget("other")
    if v == 4: symexTarget("seven")
    break

# A condition mixing the loop key with a parameter: decided per iteration
# at run time, recorded where it runs.
proc keyParam(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if k > n:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

# A condition reading the Table: its value hangs on the layout simulated,
# so no split: the free choice, as before.
proc condTable(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if t.len > n:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

# A condition reading the view: likewise.
proc condView(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if v > n:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

# A condition calling a builtin that has no side effect (`len` of a
# parameter seq): split like any other, and exact.
proc condLen(s: seq[int]) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if s.len > 0:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

type Bag = object
  n: int
# The side effect is a plain store, not `inc`: a module-level int global is a
# carried witness input (K9d-gN), so an `inc` on it overflows at the entry
# value `high(int)` and the walker's trusted `sxRaised` is right
# (`condUserLenInc`, `condCallInc` below pin that). A store cannot raise, so
# the routine still has a side effect the walker must respect and the
# condition stays undecided.
var lenCalls = 0
proc len(b: Bag): int =
  lenCalls = b.n
  b.n

type BagInc = object
  n: int
var lenIncCalls = 0
proc len(b: BagInc): int =
  inc lenIncCalls
  b.n

# The program's own `len`: a routine call like any other, no split.
proc condUserLen(b: Bag) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if b.len > 0:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

var bumps = 0
proc bump(): int =
  bumps = 1
  bumps

var bumpsInc = 0
proc bumpInc(): int =
  inc bumpsInc
  bumpsInc

# A condition calling a routine with a side effect: no split.
proc condCall(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if bump() > n:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

proc condUserLenInc(b: BagInc) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if b.len > 0:
      t.del(5)
      t[5] = 3
    if v == 3: symexTarget("five")
    break

proc condCallInc(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if bumpInc() > n:
      t.del(5)
      t[5] = 3
    if v == 3: symexTarget("five")
    break

suite "tsymex_0016_prc05nb_undecided":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 758

  test "an arm on a parameter: the read after it is exact":
    let five = pinFind(holdSwapIfParam, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(holdSwapIfParam, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)

  test "arms that leave different keys, read after the join":
    block:
      let r = pinFind(armsDiffer, tLabel("keep"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    block:
      let r = pinFind(armsDiffer, tLabel("moved"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    let five = pinFind(armsDiffer, tLabel("five"), pinSettingsConst)
    check five.status == sxUnsat
    check five.errors.allIt(it.kind != feTableIterOrder)

  test "an undecided if nested in another's arm":
    block:
      let r = pinFind(nestedIf, tLabel("none"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    block:
      let r = pinFind(nestedIf, tLabel("outer"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    block:
      let r = pinFind(nestedIf, tLabel("inner"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(nestedIf, tLabel("stale"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)

  test "an elif and an else arm":
    block:
      let r = pinFind(elseArm, tLabel("then"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    block:
      let r = pinFind(elseArm, tLabel("elif"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    block:
      let r = pinFind(elseArm, tLabel("other"), pinSettingsConst)
      check r.status == sxSat
      check r.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(elseArm, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)

  test "a condition on the loop key and a parameter":
    let five = pinFind(keyParam, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(keyParam, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)

  test "a condition reading the Table, the view or calling a routine declines":
    pinDecline(condTable, declKey, feTableIterOrder, tLabel("seven"))
    pinDecline(condView, declKey, feTableIterOrder, tLabel("seven"))
    pinDecline(condCall, declKey, feTableIterOrder, tLabel("seven"))

  test "a builtin call without side effects (`len`) splits; the program's own `len` declines":
    let five = pinFind(condLen, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(condLen, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)
    pinDecline(condUserLen, declKey, feTableIterOrder, tLabel("seven"))

  test "the `inc` forms of the routine calls overflow at the carried entry value":
    # k9d-witness: a raise, not a SAT; the carried entry value is read back
    # through entryApply and the global is checked restored.
    block:
      let r = symexFind(condCallInc, tLabel("five"), pinSettingsConst)
      var entry = -1
      if r.entryApply.apply != nil:
        r.entryApply.apply()
        entry = bumpsInc
        r.entryApply.restore()
      check r.status == sxRaised
      check r.trusted
      check r.soundness.replay == rsConfirmed
      if r.status == sxRaised:
        check r.raisedTypeId.endsWith("OverflowDefect")
      check entry == high(int)
      check bumpsInc == 0
    block:
      let r = symexFind(condUserLenInc, tLabel("five"), pinSettingsConst)
      var entry = -1
      if r.entryApply.apply != nil:
        r.entryApply.apply()
        entry = lenIncCalls
        r.entryApply.restore()
      check r.status == sxRaised
      check r.trusted
      check r.soundness.replay == rsConfirmed
      if r.status == sxRaised:
        check r.raisedTypeId.endsWith("OverflowDefect")
      check entry == high(int)
      check lenIncCalls == 0

  # "two undecided ifs are within the cap, three past it" is
  # `tsymex_0016_prc05nb_undecided_cap` (INT-124): about 200 s of the walk.
