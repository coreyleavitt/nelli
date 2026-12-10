## RFC-0016 PRC-05n-d. A reload of an `mpairs` view inside one statement
## of a simulated body, where the statement removes a key and puts it back
## (an `if` arm's changes).
##
## Positions were per top-level body statement (PRC-05n step 4h, two each):
## a reload inside an `if` arm shared its statement's position with the
## arm's entry and every change the arm made, so a key removed and put back
## left two slot contents under one set of keys there, and the reload took
## the free choice. Each statement of an arm that changes the Table now has
## positions of its own (numbered past the body's top-level statements),
## which the parsed arm marks as the body marks its statements; a reload in
## the arm selects that statement's points. A statement of an arm the path
## does not take adds no point.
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

# PRC-05n-b's original `nestedIf`: the outer arm removes 5 and puts it back
# (slot 6 then holds 7, `v == 2`), and an inner `if`'s arm reads the view.
proc nestedIfRead(n, m: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      t.del(5)
      t[5] = 3
      if m > 0:
        if v == 1: symexTarget("one")
        if v == 2: symexTarget("two")
        if v == 3: symexTarget("three")
    break

# The inner `if` is split too and changes the Table: `del(7)` empties slot 6
# and backshifts 5 (at slot 7) into it (`v == 3`). Read inside the inner arm
# and after the inner `if`, still in the outer arm.
proc nestedSplitRead(n, m: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      t.del(5)
      t[5] = 3
      if m > 0:
        t.del(7)
        if v == 3: symexTarget("inFive")
        if v == 2: symexTarget("inSeven")
      if v == 3: symexTarget("afterFive")
      if v == 2: symexTarget("afterSeven")
      if v == 1: symexTarget("afterOld")
    break

# A decided arm, skipped by the first iteration (key 5) and taken by the
# second (key 7, at slot 7): `del(5)` backshifts 7 into slot 6, emptying
# slot 7, and `t[5] = 3` lands there (`v == 3`).
proc skipArm(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if k == 7:
      t.del(5)
      t[5] = 3
      if v == 3: symexTarget("five")
      if v == 2: symexTarget("seven")

proc touch(x: int) =
  discard x

# A statement of the arm that does not change the Table (a call, which
# reloads the view) reads at its own position: the point it began at.
proc callInArm(n: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if n > 0:
      t.del(5)
      t[5] = 3
      touch(n)
      if v == 2: symexTarget("two")
      if v == 3: symexTarget("three")
    break

template exact(fn, lbl, want: untyped) =
  ## The verdict is `want`, `pinFind`ed natively, and no free choice was
  ## taken.
  block:
    let r = pinFind(fn, tLabel(lbl), pinSettingsConst)
    check r.status == want
    check r.errors.allIt(it.kind != feTableIterOrder)

suite "tsymex_0016_prc05nd_armpos":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 762

  test "a reload in a split arm, read in an inner if's arm":
    exact(nestedIfRead, "two", sxSat)
    exact(nestedIfRead, "three", sxUnsat)
    exact(nestedIfRead, "one", sxUnsat)

  test "a reload in an inner split arm, and after the inner if":
    exact(nestedSplitRead, "inFive", sxSat)
    exact(nestedSplitRead, "inSeven", sxUnsat)
    exact(nestedSplitRead, "afterFive", sxSat)
    exact(nestedSplitRead, "afterSeven", sxSat)
    exact(nestedSplitRead, "afterOld", sxUnsat)

  test "a decided arm one iteration skips":
    exact(skipArm, "five", sxSat)
    exact(skipArm, "seven", sxUnsat)

  test "an arm statement that leaves the Table alone":
    exact(callInArm, "two", sxSat)
    exact(callInArm, "three", sxUnsat)
