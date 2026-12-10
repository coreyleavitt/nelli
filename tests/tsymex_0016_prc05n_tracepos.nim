## RFC-0016 PRC-05n step 4g. An `mpairs` view's slot, simulated at parse
## time (`tabslots.viewTrace`), selected by the loop body's statement too.
##
## Two points of one iteration can share the keys present and differ in what
## the view's slot holds: before and after a `del` and a put back, the keys
## are the same, the slot another entry's. The reload after a statement read
## the trace by the iteration and the keys present alone, so such a trace was
## not exact: a free choice, replay-gated under `feTableIterOrder`. Each point
## now names the top-level body statement it is under, and the reload after a
## statement selects among that statement's points only. Step 4h: a
## statement has two positions, while it runs and after it; the reload that
## is a statement's last act (after an `if` arm's last change too) reads the
## point after it alone. Reloads inside one statement (an `if` arm's earlier
## changes) shared its first position; since PRC-05n-d an arm's statements
## have positions of their own (`tsymex_0016_prc05nd_armpos`). Step 4i: a reload whose value
## nothing reads before the next reload overwrites it constrains nothing; it
## no longer takes a choice, so the arm's earlier reloads leave the path
## exact. One read between two reloads keeps the earlier one.
##
## Keys (`hash(k) and 63` in a 64-slot `initTable()`, see
## `tsymex_0016_prc05n_backshift`): 5 -> 6, 7 -> 6. 5 sits at slot 6 and 7
## at slot 7; the walk yields 5 first. `del(5)` backshifts 7 into slot 6
## (the view's); `t[5] = 3` then lands at slot 7. Every definite verdict is
## `pinFind`ed against the compiled run.
import std/[unittest, strutils, tables, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

# The yield point and the point after the put back share the keys {5, 7}:
# slot 6 holds 5 at the first, 7 at the second.
proc holdSwap(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    t.del(5)
    t[5] = 3
    if v == 2: symexTarget("seven")
    if v == 3: symexTarget("five")
    if v == 1: symexTarget("stale")
    break

# Then 7 out and back: slot 6 holds 5 again (backshifted from 7), and 7
# lands at slot 7. The keys {5, 7} at three points, two slot contents.
proc holdSwap4(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    t.del(5)
    t[5] = 3
    t.del(7)
    t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

# The same four changes in one `if` arm: one top-level statement, two of its
# points with the keys {5, 7} and different slot contents. The arm's
# condition is one the simulation decides (the loop key against a literal);
# under a condition it does not (`n > 0`) no layout is simulated at all.
proc holdSwapIf(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if k == 5:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if v == 3: symexTarget("five")
    if v == 4: symexTarget("seven")
    break

# The same arm with a read of the view after `t[5] = 3`: that reload runs
# while the `if` does, where the yield point and the one after it share the
# keys {5, 7}; its value is read. Step 4h took the free choice there;
# PRC-05n-d reads it at the arm statement's own position: the slot holds 7
# (`v == 2`), never 5's entry (`v == 3`).
proc holdSwapIfRead(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if k == 5:
      t.del(5)
      t[5] = 3
      if v == 2: symexTarget("mid")
      if v == 3: symexTarget("midfive")
      t.del(7)
      t[7] = 4
    if v == 4: symexTarget("seven")
    break

suite "tsymex_0016_prc05n_tracepos":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 757

  test "a key put back: the keys of the yield, another slot content":
    check pinFind(holdSwap, tLabel("seven"), pinSettingsConst).status == sxSat
    check pinFind(holdSwap, tLabel("five"), pinSettingsConst).status == sxUnsat
    check pinFind(holdSwap, tLabel("stale"), pinSettingsConst).status == sxUnsat

  test "two keys out and back, each its own statement":
    check pinFind(holdSwap4, tLabel("five"), pinSettingsConst).status == sxSat
    check pinFind(holdSwap4, tLabel("seven"), pinSettingsConst).status == sxUnsat

  test "two keys out and back in one statement":
    # The reload after the arm's last change reads the point after the `if`
    # alone (step 4h); those after `del(5)`, `t[5] = 3` and `del(7)` run
    # while the statement does, where the yield point and the one after
    # `t[5] = 3` share the keys {5, 7} and differ in the slot, but nothing
    # reads them before the next reload: no choice (step 4i), so no
    # replay-gated free choice on any path.
    let five = pinFind(holdSwapIf, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(holdSwapIf, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)

  test "a read between two reloads keeps the earlier one":
    # The reload after `t[5] = 3` is read, at the arm statement's own
    # position (PRC-05n-d): exact, no free choice.
    check parseInt(symexWalkerVersion) >= 762
    let mid = pinFind(holdSwapIfRead, tLabel("mid"), pinSettingsConst)
    check mid.status == sxSat
    check mid.errors.allIt(it.kind != feTableIterOrder)
    let midfive = pinFind(holdSwapIfRead, tLabel("midfive"), pinSettingsConst)
    check midfive.status == sxUnsat
    check midfive.errors.allIt(it.kind != feTableIterOrder)
