## RFC-0016 PRC-05q: a `lent` loop whose body writes the container where the
## loop variable is last read BEFORE the write.
##
## Natively (probed on default, orc and refc, c): a seq `items` is
##   `var i = 0; let L = len(a); while i < L: yield a[i]; inc i;
##    assert(len(a) == L, "the length of the seq changed while iterating over it")`
## and a Table's `values` / `keys` carry the same assert on the table, so a body
## that changes the size ends the iteration in `AssertionDefect` after the
## statement's own body, and a write that keeps the size lets the next step
## read the container afresh (`x=20, x=30` after `s = @[10, 20, 30]`). What the
## variable reads AFTER such a write is the old storage (`after x=1`), freed
## memory under orc: not modelled, so a body that names the variable from the
## first writing statement on keeps its decline.
##
## So a variable read only before the first statement that may write the
## container (a callee by name, a pointer, a `var` formal, a resize, a whole
## assignment) is the element as the iteration began, and the size change is
## the iterator's raise (`readsEndBeforeWrite`). Each definite verdict is
## pinned (`pinFind`) with a sat twin and a refuting twin.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05q_lent")

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7 or n == 19 or n == 20: return

template guardT(): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100 or x == 99: return

var gs: seq[int]
var gp: ptr seq[int]

proc wrGrow(v: var seq[int]) = v.add 1
proc wgGrow() = gs.add 1
proc wg() = gs[0] = 99
proc wp() = gp[][0] = 99

# ---- a resize after the last read: the iterator's assert ----------------------
proc rAdd(n: int) =
  guardN()
  var s = @[n]
  var seen = 0
  try:
    for x in s:
      seen = x
      s.add 1
  except AssertionDefect:
    if seen == n: symexTarget("hit")
proc rAddNot(n: int) =
  guardN()
  var s = @[n]
  var seen = 0
  try:
    for x in s:
      seen = x
      s.add 1
  except AssertionDefect:
    if seen != n: symexTarget("hit")
proc rAddAfter(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    let a = x
    s.add a
  symexTarget("hit")    # unreached: the assert raises
proc rWholeSame(n: int) =
  guardN()
  var s = @[n, n + 1]
  var tot = 0
  for x in s:
    tot += x
    s = @[10, 20]
  if tot == n + 20: symexTarget("hit")
proc rWholeSameNot(n: int) =
  guardN()
  var s = @[n, n + 1]
  var tot = 0
  for x in s:
    tot += x
    s = @[10, 20]
  if tot == 2 * n + 1: symexTarget("hit")
proc rWholeGrow(n: int) =
  guardN()
  var s = @[n]
  var seen = 0
  try:
    for x in s:
      seen = x
      s = @[1, 2]
  except AssertionDefect:
    if seen == n: symexTarget("hit")
proc rWholeGrowNot(n: int) =
  guardN()
  var s = @[n]
  try:
    for x in s:
      s = @[1, 2]
    symexTarget("hit")
  except AssertionDefect:
    discard
proc rVarCallee(n: int) =
  guardN()
  var s = @[n]
  var seen = 0
  try:
    for x in s:
      seen = x
      wrGrow(s)
  except AssertionDefect:
    if seen == n: symexTarget("hit")
proc rVarCalleeNot(n: int) =
  guardN()
  var s = @[n]
  var seen = 0
  try:
    for x in s:
      seen = x
      wrGrow(s)
  except AssertionDefect:
    if seen != n: symexTarget("hit")
proc rFormal(a: var seq[int]; n: int) =
  var seen = 0
  try:
    for x in a:
      seen = x
      a.add 1
  except AssertionDefect:
    if seen == n: symexTarget("hit")
proc rFormalNot(a: var seq[int]; n: int) =
  var seen = 0
  try:
    for x in a:
      seen = x
      a.add 1
  except AssertionDefect:
    if seen != n: symexTarget("hit")
proc rFormalCall(n: int) =
  guardN()
  var s = @[n]
  rFormal(s, n)
proc rFormalCallNot(n: int) =
  guardN()
  var s = @[n]
  rFormalNot(s, n)
proc rGlobalGrow(n: int) =
  guardN()
  gs = @[n]
  var seen = 0
  try:
    for x in gs:
      seen = x
      wgGrow()
  except AssertionDefect:
    if seen == n: symexTarget("hit")
proc rGlobalGrowNot(n: int) =
  guardN()
  gs = @[n]
  var seen = 0
  try:
    for x in gs:
      seen = x
      wgGrow()
  except AssertionDefect:
    if seen != n: symexTarget("hit")
# ---- a store that keeps the size, by a callee or a pointer, after the read ----
proc rGlobalStore(n: int) =
  guardN()
  gs = @[n, n + 1]
  var tot = 0
  for x in gs:
    tot += x
    wg()
  if tot == 2 * n + 1: symexTarget("hit")
proc rGlobalStoreNot(n: int) =
  guardN()
  gs = @[n, n + 1]
  var tot = 0
  for x in gs:
    tot += x
    wg()
  if tot == n + 100: symexTarget("hit")
proc rGlobalPtr(n: int) =
  guardN()
  gs = @[n, n + 1]
  gp = addr gs
  var tot = 0
  for x in gs:
    tot += x
    wp()
  if tot == 2 * n + 1: symexTarget("hit")
proc rGlobalPtrNot(n: int) =
  guardN()
  gs = @[n, n + 1]
  gp = addr gs
  var tot = 0
  for x in gs:
    tot += x
    wp()
  if tot == n + 100: symexTarget("hit")
# ---- an element store, the read, then a resize --------------------------------
proc rLentGrow(n: int) =
  guardN()
  var s = @[n]
  var seen = false
  try:
    for x in s:
      s[0] = 99
      seen = x == 99
      s.add 1
  except AssertionDefect:
    if seen: symexTarget("hit")
proc rLentGrowNot(n: int) =
  guardN()
  var s = @[n]
  var seen = false
  try:
    for x in s:
      s[0] = 99
      seen = x == 99
      s.add 1
  except AssertionDefect:
    if not seen: symexTarget("hit")

# ---- a Table whose size changes after the last read ----------------------------
proc tAdd(t0: Table[string, int]) =
  guardT()
  var t = t0
  var seen = 0
  try:
    for v in t.values:
      seen = v
      t["b"] = 99
  except AssertionDefect:
    if seen == x: symexTarget("hit")
proc tAddNot(t0: Table[string, int]) =
  guardT()
  var t = t0
  var seen = 0
  try:
    for v in t.values:
      seen = v
      t["b"] = 99
  except AssertionDefect:
    if seen != x: symexTarget("hit")
proc tDel(t0: Table[string, int]) =
  guardT()
  var t = t0
  var seen = 0
  try:
    for v in t.values:
      seen = v
      t.del("a")
  except AssertionDefect:
    if seen == x: symexTarget("hit")
proc tDelNot(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    let b = v
    t.del("a")
    if b == x: discard
  symexTarget("hit")    # unreached: the assert raises
proc tWhole(t0: Table[string, int]) =
  guardT()
  var t = t0
  var seen = 0
  try:
    for v in t.values:
      seen = v
      t = initTable[string, int]()
  except AssertionDefect:
    if seen == x: symexTarget("hit")
proc tWholeNot(t0: Table[string, int]) =
  guardT()
  var t = t0
  var seen = 0
  try:
    for v in t.values:
      seen = v
      t = initTable[string, int]()
  except AssertionDefect:
    if seen != x: symexTarget("hit")
proc kAdd(t0: Table[string, int]) =
  guardT()
  var t = t0
  var seen = ""
  try:
    for k in t.keys:
      seen = k
      t["b"] = 99
  except AssertionDefect:
    if seen == "a": symexTarget("hit")
proc kAddNot(t0: Table[string, int]) =
  guardT()
  var t = t0
  var seen = ""
  try:
    for k in t.keys:
      seen = k
      t["b"] = 99
  except AssertionDefect:
    if seen != "a": symexTarget("hit")

# ---- still declined: the variable is read after the write ---------------------
proc dGrowAfter(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    s.add 1
    if x == n: symexTarget("hit")
proc dWholeAfter(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    s = @[99]
    if x == 99: symexTarget("hit")
proc dGlobalAfter(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wg()
    if x == 99: symexTarget("hit")
proc dTabAfter(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    t["b"] = 99
    if v == x: symexTarget("hit")
proc dTabAfterOld(t0: Table[string, int]) =
  # `break`: the next step's length check would raise first (a Defect, a
  # trusted `sxRaised` on every path).
  guardT()
  var t = t0
  for v in t.values:
    t["b"] = 99
    if v != x: symexTarget("hit")
    break
proc dBranchWrite(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    if x == n:
      s.add 1
    if x == n: symexTarget("hit")

suite "PRC-05q: a lent loop read before its container is written":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 612

  test "a seq resized or reassigned after the last read":
    check pinFind(rAdd, tLabel("hit")).status == sxSat
    check pinFind(rAddNot, tLabel("hit")).status == sxUnsat
    check pinFind(rAddAfter, tLabel("hit")).status == sxRaised
    check pinFind(rWholeSame, tLabel("hit")).status == sxSat
    check pinFind(rWholeSameNot, tLabel("hit")).status == sxUnsat
    check pinFind(rWholeGrow, tLabel("hit")).status == sxSat
    check pinFind(rWholeGrowNot, tLabel("hit")).status == sxUnsat

  test "a var actual, a var formal and a global resized by a callee":
    check pinFind(rVarCallee, tLabel("hit")).status == sxSat
    check pinFind(rVarCalleeNot, tLabel("hit")).status == sxUnsat
    check pinFind(rFormalCall, tLabel("hit")).status == sxSat
    check pinFind(rFormalCallNot, tLabel("hit")).status == sxUnsat
    check pinFind(rGlobalGrow, tLabel("hit")).status == sxSat
    check pinFind(rGlobalGrowNot, tLabel("hit")).status == sxUnsat

  test "a store by a callee by name or a global pointer after the read":
    check pinFind(rGlobalStore, tLabel("hit")).status == sxSat
    check pinFind(rGlobalStoreNot, tLabel("hit")).status == sxUnsat
    check pinFind(rGlobalPtr, tLabel("hit")).status == sxSat
    check pinFind(rGlobalPtrNot, tLabel("hit")).status == sxUnsat

  test "an element store, the read, then a resize":
    check pinFind(rLentGrow, tLabel("hit")).status == sxSat
    check pinFind(rLentGrowNot, tLabel("hit")).status == sxUnsat

  test "a Table's values and keys with the size changed after the read":
    check pinFind(tAdd, tLabel("hit")).status == sxSat
    check pinFind(tAddNot, tLabel("hit")).status == sxUnsat
    check pinFind(tDel, tLabel("hit")).status == sxSat
    check pinFind(tDelNot, tLabel("hit")).status == sxRaised
    check pinFind(tWhole, tLabel("hit")).status == sxSat
    check pinFind(tWholeNot, tLabel("hit")).status == sxUnsat
    check pinFind(kAdd, tLabel("hit")).status == sxSat
    check pinFind(kAddNot, tLabel("hit")).status == sxUnsat

  test "the variable read after the write keeps its decline":
    pinDecline(dGrowAfter, declKey, feUnsupportedOp, needle = "memory")
    pinDecline(dWholeAfter, declKey, feUnsupportedOp, needle = "memory")
    # Moved at walker 860 (RFC-0016 PRC-05r): `wg` stores only elements of
    # `gs` (`calleeStoresElementsOnly`): the variable reads the store.
    check parseInt(symexWalkerVersion) >= 767
    check pinFind(dGlobalAfter, tLabel("hit")).status == sxSat
    # Moved at walker 810 (RFC-0016 PRC-05m): the parameter's slot count is
    # a solver term; where the add does not rehash (the witness has 64
    # slots) `v` still reads the slot, so `v == x` is found. A read that
    # differs is reachable only through the store a rehash freed.
    check parseInt(symexWalkerVersion) >= 755
    check pinFind(dTabAfter, tLabel("hit")).status == sxSat
    pinDecline(dTabAfterOld, declKey, feUnsupportedOp, needle = "rehashed")
    pinDecline(dBranchWrite, declKey, feUnsupportedOp, needle = "memory")
