## RFC-0016 PRC-05n-c. A split `if` (PRC-05n-b) of a simulated `mpairs`
## body that hands the Table to a routine, and an undecided `if` inside such
## a routine.
##
## (1) An arm whose changes are a call (`simCall`): the callee's points carry
## the arm's path code, as the arm's own changes do.
## (2) An `if` inside the callee on a parameter: the parsed loop records the
## outcome at the call, from the condition over the call's actuals (a
## formal of the callee is fixed for the whole call). The condition compares
## scalar formals, literals and constants only, and the actuals read nothing
## a call or a raise could change in between.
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

let declKey = cellKey(faGeneric, "prc05nc_callee")

# ---- (1) an arm calling a routine ------------------------------------------

proc change(t: var Table[int, int]) =
  t.del(5)
  t[5] = 3
  t.del(7)
  t[7] = 4

# `tsymex_0016_prc05nb_undecided`'s `holdSwapIfParam`, the arm's changes in
# `change`: slot 6 holds 5 again (`v == 3`) under `n > 0`, else untouched.
proc holdSwapIfCall(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      change(t)
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

proc dropSeven(t: var Table[int, int]) =
  t.del(7)

proc putFive(t: var Table[int, int]) =
  t.del(5)
  t[5] = 3

# Each arm a different callee: the keys past the `if` are {5} under `n > 0`
# (slot 6 holds 5, `v == 1`) and {5, 7} otherwise (7 backshifted into slot
# 6, `v == 2`). No path holds 5's new value.
proc armsDifferCall(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      dropSeven(t)
    else:
      putFive(t)
    if v == 1: symexTarget("keep")
    if v == 2: symexTarget("moved")
    if v == 3: symexTarget("five")
    break

# The arms leave the same keys {5, 7} at different slots: under `n > 0`
# (`putFive`) 7 was backshifted into slot 6 (`v == 2`), else (`change`) 5
# is back in it (`v == 3`). Only the path code tells the two apart.
proc sameKeysCall(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      putFive(t)
    else:
      change(t)
    if n > 0 and v == 2: symexTarget("seven")
    if n <= 0 and v == 3: symexTarget("five")
    if n > 0 and v != 2: symexTarget("cross")
    break

# ---- (2) an undecided `if` inside the callee --------------------------------

proc changeIf(t: var Table[int, int]; n: int) =
  if n > 0:
    t.del(5)
    t[5] = 3
    t.del(7)
    t[7] = 4

# `holdSwapIfParam` with the `if` in the callee.
proc calleeIf(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    changeIf(t, n)
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

proc dropOrPut(t: var Table[int, int]; n: int) =
  if n > 0:
    t.del(7)
  else:
    t.del(5)
    t[5] = 3

# `armsDiffer` with the `if` and its `else` in the callee.
proc calleeElse(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    dropOrPut(t, n)
    if v == 1: symexTarget("keep")
    if v == 2: symexTarget("moved")
    if v == 3: symexTarget("five")
    break

proc swapOne(t: var Table[int, int]; n: int) =
  if n > 0:
    t.del(5)
    t[5] = 3
  else:
    t.del(5)
    t[5] = 3
    t.del(7)
    t[7] = 4

# `sameKeysCall` with the `if` in the callee.
proc sameKeysInCallee(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    swapOne(t, n)
    if n > 0 and v == 2: symexTarget("seven")
    if n <= 0 and v == 3: symexTarget("five")
    if n > 0 and v != 2: symexTarget("cross")
    break

proc toggle(t: var Table[int, int]; n: int) =
  if n > 0:
    t.del(5)
  else:
    t[5] = 3

# One callee called twice, each call its own digit. Under `n > 0` 5 is gone
# and 7 sits in slot 6 (`v == 2`) whatever `m` does (`t[5] = 3` lands at
# slot 7); under `n <= 0` 5 takes 3 in place, and `m > 0` then removes it,
# backshifting 7 into slot 6. So `v == 3` only under `n <= 0` and `m <= 0`.
proc toggleTwice(n, m: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    toggle(t, n)
    toggle(t, m)
    if v == 3: symexTarget("five")
    if n > 0 and v == 3: symexTarget("early")
    if m > 0 and v != 2: symexTarget("late")
    break

# A loop-level split arm calling a callee that splits again.
proc nestedCall(n, m: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      changeIf(t, m)
    if v == 3: symexTarget("five")
    if m <= 0 and v == 3: symexTarget("stale")
    break

# ---- declines ---------------------------------------------------------------

proc changeIfVar(t: var Table[int, int]; n: var int) =
  if n > 0:
    t.del(5)
    t[5] = 3
    t.del(7)
    t[7] = 4

# A condition on a `var` formal: the callee could change it before the
# `if`; not split, the free choice as before.
proc calleeVarFormal(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  var m = n
  for k, v in t.mpairs:
    changeIfVar(t, m)
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

var gate = 0

proc changeIfGlobal(t: var Table[int, int]; n: int) =
  if gate > n:
    t.del(5)
    t[5] = 3
    t.del(7)
    t[7] = 4

# A condition on a global: likewise.
proc calleeGlobal(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  gate = n
  for k, v in t.mpairs:
    changeIfGlobal(t, 0)
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

proc sign(x: int): int =
  if x > 0: 1 else: -1

# An actual that calls a routine: likewise.
proc calleeCallActual(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    changeIf(t, sign(n))
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

template exact(fn, lbl, want: untyped) =
  ## The verdict is `want`, `pinFind`ed natively, and no free choice was
  ## taken.
  block:
    let r = pinFind(fn, tLabel(lbl), pinSettingsConst)
    check r.status == want
    check r.errors.allIt(it.kind != feTableIterOrder)

suite "tsymex_0016_prc05nc_callee":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 840

  test "an arm calling a routine: the read after it is exact":
    let five = pinFind(holdSwapIfCall, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(holdSwapIfCall, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)

  test "each arm a different routine":
    exact(armsDifferCall, "keep", sxSat)
    exact(armsDifferCall, "moved", sxSat)
    exact(armsDifferCall, "five", sxUnsat)

  test "arms calling routines that leave the same keys, apart by the code":
    exact(sameKeysCall, "seven", sxSat)
    exact(sameKeysCall, "five", sxSat)
    exact(sameKeysCall, "cross", sxUnsat)

  test "an undecided if inside the callee":
    let five = pinFind(calleeIf, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(calleeIf, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)

  test "an if and its else inside the callee":
    exact(calleeElse, "keep", sxSat)
    exact(calleeElse, "moved", sxSat)
    exact(calleeElse, "five", sxUnsat)

  test "a callee's outcomes leave the same keys, apart by the code":
    exact(sameKeysInCallee, "seven", sxSat)
    exact(sameKeysInCallee, "five", sxSat)
    exact(sameKeysInCallee, "cross", sxUnsat)

  test "one callee called twice, a digit per call":
    exact(toggleTwice, "five", sxSat)
    exact(toggleTwice, "early", sxUnsat)
    exact(toggleTwice, "late", sxUnsat)

  test "a split arm calling a callee that splits":
    exact(nestedCall, "five", sxSat)
    exact(nestedCall, "stale", sxUnsat)

  test "a var formal, a global or a calling actual keeps the free choice":
    pinDecline(calleeVarFormal, declKey, feTableIterOrder, tLabel("seven"))
    pinDecline(calleeGlobal, declKey, feTableIterOrder, tLabel("seven"))
    pinDecline(calleeCallActual, declKey, feTableIterOrder, tLabel("seven"))
