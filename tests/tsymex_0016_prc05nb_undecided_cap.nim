## RFC-0016 INT-124: the path-cap half of `tsymex_0016_prc05nb_undecided`.
## Two undecided `if`s in an `mpairs` body are within `tabSimMaxVisits`, so
## their reads are exact; three are past it, so the free choice
## (`feTableIterOrder`) stands. The one test walks 16 paths and then 64, and
## is about 200 s of a 300 s file (the other suite's tests are a second or
## two each), which with a loaded sweep's 3x slowdown is the 900 s bound: so
## it is a file of its own. Same cell key as the parent.
import std/[unittest, tables, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05nb_undecided")

# Two undecided `if`s a body, no `break`: four paths an iteration, sixteen
# over the walk's two iterations, 32 visits in all, within
# `tabSimMaxVisits` (64). Each arm's four changes leave 5 at slot 6 and 7 at
# slot 7, so every path yields 5 then 7; the first iteration's view holds 5.
proc twoIfs(a, b: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if a > 0:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if b > 0:
      t.del(5)
      t[5] = 5
      t.del(7)
      t[7] = 6
    if k == 5 and (v == 1 or v == 3 or v == 5): symexTarget("five")
    if k == 5 and (v == 4 or v == 6): symexTarget("seven")

# Three: 64 paths, 128 visits, past the cap: the free choice, as before.
proc threeIfs(a, b, c: int) =
  var t = initTable[int, int]()
  t[5] = 1
  t[7] = 2
  for k, v in t.mpairs:
    if a > 0:
      t.del(5)
      t[5] = 3
      t.del(7)
      t[7] = 4
    if b > 0:
      t.del(5)
      t[5] = 5
      t.del(7)
      t[7] = 6
    if c > 0:
      t.del(5)
      t[5] = 7
      t.del(7)
      t[7] = 8
    if k == 5 and (v == 1 or v == 3 or v == 5 or v == 7):
      symexTarget("five")
    if k == 5 and (v == 4 or v == 6 or v == 8): symexTarget("seven")

suite "tsymex_0016_prc05nb_undecided_cap":
  test "two undecided ifs are within the cap, three past it":
    let five = pinFind(twoIfs, tLabel("five"), pinSettingsConst)
    check five.status == sxSat
    check five.errors.allIt(it.kind != feTableIterOrder)
    let seven = pinFind(twoIfs, tLabel("seven"), pinSettingsConst)
    check seven.status == sxUnsat
    check seven.errors.allIt(it.kind != feTableIterOrder)
    pinDecline(threeIfs, declKey, feTableIterOrder, tLabel("seven"))
