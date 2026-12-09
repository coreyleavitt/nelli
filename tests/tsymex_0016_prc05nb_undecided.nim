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
## must call nothing and must not read the Table or the view.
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

suite "tsymex_0016_prc05nb_undecided":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 820

  test "an arm on a parameter: the read after it is exact":
    let five = pinFind(holdSwapIfParam, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(holdSwapIfParam, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)
