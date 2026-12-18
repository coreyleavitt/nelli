## RFC-0016 W-19i -- a hash container's slot layout under a `for`.
##
## (0) A HashSet's `items` counts `0 .. high(s.data)` fixed at the loop's
## start and yields each filled slot, so a wholesale assignment `s = u` in
## the body, `u` of `s`'s keys and another slot count (`initHashSet(n)`,
## `clear`, which keeps the slots, `toHashSet` sized by its argument), reads
## the other layout: natively a stop after one key or an IndexDefect. This
## is the hole W-19h closed for tables (`tagTableCapacity`). The walker never
## iterates a HashSet: the `for` declines by name (`sets.HashSet/iteration
## Order`, a `never` cell: the order is the hash order), whatever the counts,
## so no set verdict depended on the count and the sets stay untagged. A
## HashSet's `clear` has no stdlib row: it declines `feUnadmitted` before the
## loop. An OrderedSet (slice 114ac'') is the OrderedTable map of its
## elements, so its walk under another slot count takes W-19h's decline, as
## an OrderedTable's does (`capOrd16over8`).
import std/[unittest, sets, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

const setOrder = cellKey(axStdlibBody, "sets.HashSet/iterationOrder")
const removedKey = cellKey(faGeneric, "w19h_removedKept")

# ---- (0) a HashSet under a wholesale assignment of another slot count ------

proc setCap16over8(v: int) =       # 8 slots {2@4, 1@5}; at 2, s = u of 16
  if v == 4:                       # slots (1@13): h runs 5 .. 7 over u, empty
    var s = initHashSet[int16](2)
    var u = initHashSet[int16](8)
    for k in [1'i16, 2]:
      s.incl k
      u.incl k
    var n = 0
    for k in s:
      inc n
      if n == 1: s = u
    if n == 1: symexTarget("hit")

proc setCap16over64(v: int) =      # 64 slots {2@20, 1@61}: h = 21 reads
  if v == 4:                       # past u's 16 slots
    var s = initHashSet[int16]()
    var u = initHashSet[int16](8)
    for k in [1'i16, 2]:
      s.incl k
      u.incl k
    var n = 0
    for k in s.items:
      inc n
      if n == 1: s = u
    symexTarget("hit")

proc setCleared(v: int) =          # `clear` keeps u's 8 slots
  if v == 4:
    var s = initHashSet[int16]()
    var u = initHashSet[int16](2)
    u.incl 9
    u.clear()
    for k in [1'i16, 2]:
      s.incl k
      u.incl k
    var n = 0
    for k in s:
      inc n
      if n == 1: s = u
    symexTarget("hit")

proc setToHashSet(v: int) =        # `toHashSet` of 2 keys: 8 slots
  if v == 4:
    var s = initHashSet[int16]()
    s.incl 1
    s.incl 2
    var u = toHashSet([1'i16, 2])
    var n = 0
    for k in s:
      inc n
      if n == 1: s = u
    symexTarget("hit")

proc setSameCount(v: int) =        # 8 slots each: natively both keys
  if v == 4:
    var s = initHashSet[int16](2)
    var u = initHashSet[int16](3)
    for k in [1'i16, 2]:
      s.incl k
      u.incl k
    var n = 0
    for k in s:
      inc n
      if n == 1: s = u
    if n == 2: symexTarget("hit")

proc ordSetCap16over8(v: int) =    # the OrderedTable walk: 1, then 5 (6's
  if v == 4:                       # saved slot of 8 holds 5 in the 16)
    var s = initOrderedSet[int16](2)
    var u = initOrderedSet[int16](8)
    for k in [1'i16, 6, 5]:
      s.incl k
      u.incl k
    var saw6 = false
    var n = 0
    for k in s:
      inc n
      if k == 6: saw6 = true
      if n == 1: s = u
    if saw6: symexTarget("hit")

template unadmitted(f: untyped; needle: string) =
  ## Declined before the loop: a routine with no stdlib row, `feUnadmitted`
  ## (K9c: the kind is named), its message naming the routine.
  block:
    let r = symexFind(f, tLabel("hit"), pinSettingsConst)
    check not r.trusted
    check r.status != sxSat
    var named = false
    for e in r.errors:
      if e.kind == feUnadmitted and needle in e.msg: named = true
    check named

suite "W-19i: natively (the walker's ground truth)":
  test "a HashSet of another slot count under the walk":
    check native(setCap16over8(4)) == "hit"
    check native(setCap16over64(4)) == "IndexDefect"
    check native(setCleared(4)) == "IndexDefect"
    check native(setToHashSet(4)) == "IndexDefect"
    check native(setSameCount(4)) == "hit"
  test "an OrderedSet of another slot count under the walk":
    check native(ordSetCap16over8(4)) == "ran"

suite "W-19i (0): a HashSet `for` declines by name, whatever its slot count":
  test "16 slots over 8":
    pinDecline(setCap16over8, setOrder, feUnsupportedStmtKind,
               needle = "sets.HashSet/iterationOrder")
  test "16 slots over 64, `items` named":
    pinDecline(setCap16over64, setOrder, feUnsupportedStmtKind,
               needle = "sets.HashSet/iterationOrder")
  test "`clear` keeps the slots: HashSet `clear` has no stdlib row":
    unadmitted(setCleared, "stdlib:sets.clear")
  test "`toHashSet` sized by its argument":
    pinDecline(setToHashSet, setOrder, feUnsupportedStmtKind,
               needle = "sets.HashSet/iterationOrder")
  test "the same slot count":
    pinDecline(setSameCount, setOrder, feUnsupportedStmtKind,
               needle = "sets.HashSet/iterationOrder")
  test "an OrderedSet declines as an OrderedTable of 16 slots over 8 does":
    # slice 114ac'': was `feUnadmitted` (`stdlib:sets.initOrderedSet`)
    pinDecline(ordSetCap16over8, removedKey, feUnsupportedOp,
               needle = "removed from the Table")

suite "W-19i: version":
  test "measured against walker 751 or later":
    check parseInt(symexWalkerVersion) >= 723
