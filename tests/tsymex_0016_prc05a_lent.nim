## RFC-0016 PRC-05a and PRC-05d: a `lent` loop whose body writes the container,
## and `pairs` / an array's `items` over a non-scalar with a write in the body.
##
## Natively (`tsymex_rfc0005_s8cn_lentnative`, probed again here on refc, orc
## and arc): `items` over a seq or an openArray, and a Table's `values` and
## `keys`, yield the slot's own memory, so a write in the body is read through
## the variable. `pairs` and an array's `items` copy the element: a flat record
## on every setting, an element holding a seq or a string by a deep copy under
## orc and arc (the verified builds; `refc` shares the payload and is refused,
## D-0016-7).
##
## The walk spells the `lent` variable as the element's location (`c[k]`, what
## `mitems` already does), so the write is seen through it, when the body
## writes only elements of a seq variable the body's own names can reach. A
## Table's `values` is read again after each statement that may write the
## Table (`reload`), and `keys` declines where a key is added or removed. A
## resize or a whole assignment (the variable stays on the old storage), a
## pointer, an `addr`, a callee that reaches the seq by name and a proc value
## keep their named decline. `pairs` and an array's `items` bind a copy, exact
## when no name but the body's reaches the container (cursor inference).
## Each definite verdict is pinned against the compiled run (`pinFind`), and
## each sat has a never-UNSAT twin.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05a_lent")

type
  Obj2 = object
    a: int
    b: seq[int]
  Rec = object
    a, b: int

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7: return

template guardT(): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100 or x == 99: return

var gs: seq[int]
var gp: ptr seq[int]
var go: seq[Obj2]

proc wr(v: var seq[int]) = v[0] = 99
proc wrGrow(v: var seq[int]) = v.add 1
proc wg() = gs[0] = 99
proc wgo() = go[0].b[0] = 99
proc wp() = gp[][0] = 99

# ---- PRC-05a: `items` over a seq variable, the body stores an element ---------
proc lDirect(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    s[0] = 99
    if x == 99: symexTarget("hit")
proc lDirectOld(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    s[0] = 99
    if x == n: symexTarget("hit")
proc lBefore(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    let a = x
    s[0] = 99
    if a == n and x == 99: symexTarget("hit")
proc lBeforeOld(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    let a = x
    s[0] = 99
    if a == 99 or x == n: symexTarget("hit")
proc lSecond(n: int) =
  guardN()
  var s = @[n, n + 1]
  var seen = 0
  for x in s:
    s[1] = 99
    if x == 99: inc seen
  if seen == 1: symexTarget("hit")
proc lSecondNot(n: int) =
  guardN()
  var s = @[n, n + 1]
  var seen = 0
  for x in s:
    s[1] = 99
    if x == 99: inc seen
  if seen == 2: symexTarget("hit")
proc lVarCallee(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    wr(s)
    if x == 99: symexTarget("hit")
proc lVarCalleeOld(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    wr(s)
    if x == n: symexTarget("hit")
proc lGlobalName(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    gs[0] = 99
    if x == 99: symexTarget("hit")
proc lGlobalNameOld(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    gs[0] = 99
    if x == n: symexTarget("hit")
proc lNested(n: int) =
  guardN()
  var s = @[Obj2(a: n, b: @[n])]
  for x in s:
    s[0].b[0] = 99
    if x.b[0] == 99 and x.a == n: symexTarget("hit")
proc lNestedOld(n: int) =
  guardN()
  var s = @[Obj2(a: n, b: @[n])]
  for x in s:
    s[0].b[0] = 99
    if x.b[0] == n: symexTarget("hit")
proc lField(n: int) =
  guardN()
  var s = @[Rec(a: n, b: 2)]
  for x in s:
    s[0].a = 99
    if x.a == 99 and x.b == 2: symexTarget("hit")
proc lFieldOld(n: int) =
  guardN()
  var s = @[Rec(a: n, b: 2)]
  for x in s:
    s[0].a = 99
    if x.a == n: symexTarget("hit")
proc oaLoop(a: openArray[int]; n: int) =
  var s = @[n]
  for x in s:
    s[0] = 99
    if x == 99 and a.len >= 0: symexTarget("hit")
proc lOpenArray(n: int) =
  guardN()
  oaLoop(@[n], n)

# ---- PRC-05a: `values` and `keys` of a Table variable --------------------------
proc tVal(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    t["a"] = 99
    if v == 99: symexTarget("hit")
proc tValOld(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    t["a"] = 99
    if v == x: symexTarget("hit")
proc tValBefore(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    let b = v
    t["a"] = 99
    if b == x and v == 99: symexTarget("hit")
proc tKey(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k in t.keys:
    t["a"] = 99
    if k == "a" and t["a"] == 99: symexTarget("hit")
proc tKeyNot(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k in t.keys:
    t["a"] = 99
    if k != "a": symexTarget("hit")

# ---- PRC-05d: `pairs` and an array's `items`, a copy ---------------------------
proc pRec(n: int) =
  guardN()
  var s = @[Rec(a: n, b: 2)]
  for i, x in s:
    s[0].a = 99
    if x.a == n: symexTarget("hit")
proc pRecNot(n: int) =
  guardN()
  var s = @[Rec(a: n, b: 2)]
  for i, x in s:
    s[0].a = 99
    if x.a == 99: symexTarget("hit")
proc pObj(n: int) =
  guardN()
  var s = @[Obj2(a: n, b: @[n])]
  for i, x in s:
    s[0].b[0] = 99
    if x.b[0] == n: symexTarget("hit")
proc pObjNot(n: int) =
  guardN()
  var s = @[Obj2(a: n, b: @[n])]
  for i, x in s:
    s[0].b[0] = 99
    if x.b[0] == 99: symexTarget("hit")
proc aObj(n: int) =
  guardN()
  var a = [Obj2(a: n, b: @[n])]
  for x in a:
    a[0].b[0] = 99
    if x.b[0] == n: symexTarget("hit")
proc aObjNot(n: int) =
  guardN()
  var a = [Obj2(a: n, b: @[n])]
  for x in a:
    a[0].b[0] = 99
    if x.b[0] == 99: symexTarget("hit")
proc aRec(n: int) =
  guardN()
  var a = [Rec(a: n, b: 2)]
  for x in a:
    a[0].a = 99
    if x.a == n: symexTarget("hit")
proc aRecNot(n: int) =
  guardN()
  var a = [Rec(a: n, b: 2)]
  for x in a:
    a[0].a = 99
    if x.a == 99: symexTarget("hit")

# ---- still declined ------------------------------------------------------------
proc dPtrLocal(n: int) =
  guardN()
  var s = @[n]
  let p = addr s
  for x in s:
    p[][0] = 99
    if x == 99: symexTarget("hit")
proc dElemPtr(n: int) =
  guardN()
  var s = @[n]
  let p = addr s[0]
  for x in s:
    p[] = 99
    if x == 99: symexTarget("hit")
proc dPtrLocalOld(n: int) =
  guardN()
  var s = @[n]
  let p = addr s
  for x in s:
    p[][0] = 99
    if x == n: symexTarget("hit")
proc dElemPtrOld(n: int) =
  guardN()
  var s = @[n]
  let p = addr s[0]
  for x in s:
    p[] = 99
    if x == n: symexTarget("hit")
proc dGlobalCallee(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wg()
    if x == 99: symexTarget("hit")
proc dGlobalPtr(n: int) =
  guardN()
  gs = @[n]
  gp = addr gs
  for x in gs:
    wp()
    if x == 99: symexTarget("hit")
proc dWhole(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    s = @[99]
    if x == 99: symexTarget("hit")
proc dGrowCallee(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    wrGrow(s)
    if x == 99: symexTarget("hit")
proc dFormal(a: var seq[int]; n: int) =
  for x in a:
    a[0] = 99
    if x == 99: symexTarget("hit")
proc dFormalCall(n: int) =
  guardN()
  var s = @[n]
  dFormal(s, n)
proc dTabDel(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    t.del("a")
    if v == x: symexTarget("hit")
proc dTabAdd(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    t["b"] = 99
    if v == x: symexTarget("hit")
proc dTabAddOld(t0: Table[string, int]) =
  # `break`: the next step's length check would raise first (a Defect, a
  # trusted `sxRaised` on every path).
  guardT()
  var t = t0
  for v in t.values:
    t["b"] = 99
    if v != x: symexTarget("hit")
    break
proc dTabWhole(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    t = initTable[string, int]()
    t["a"] = 99
    if v == 99: symexTarget("hit")
proc dPairsCallee(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgo()
    if x.b[0] == 99: symexTarget("hit")

suite "PRC-05a, PRC-05d: a lent loop that writes its container":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 608

  test "items over a seq: a stored element is read through the variable":
    check pinFind(lDirect, tLabel("hit")).status == sxSat
    check pinFind(lDirectOld, tLabel("hit")).status == sxUnsat
    check pinFind(lBefore, tLabel("hit")).status == sxSat
    check pinFind(lBeforeOld, tLabel("hit")).status == sxUnsat
    check pinFind(lSecond, tLabel("hit")).status == sxSat
    check pinFind(lSecondNot, tLabel("hit")).status == sxUnsat
    check pinFind(lNested, tLabel("hit")).status == sxSat
    check pinFind(lNestedOld, tLabel("hit")).status == sxUnsat
    check pinFind(lField, tLabel("hit")).status == sxSat
    check pinFind(lFieldOld, tLabel("hit")).status == sxUnsat
    check pinFind(lOpenArray, tLabel("hit")).status == sxSat

  test "a callee that stores through a var actual, and a global by name":
    check pinFind(lVarCallee, tLabel("hit")).status == sxSat
    check pinFind(lVarCalleeOld, tLabel("hit")).status == sxUnsat
    check pinFind(lGlobalName, tLabel("hit")).status == sxSat
    check pinFind(lGlobalNameOld, tLabel("hit")).status == sxUnsat

  test "a Table's values and keys":
    check pinFind(tVal, tLabel("hit")).status == sxSat
    check pinFind(tValOld, tLabel("hit")).status == sxUnsat
    check pinFind(tValBefore, tLabel("hit")).status == sxSat
    check pinFind(tKey, tLabel("hit")).status == sxSat
    check pinFind(tKeyNot, tLabel("hit")).status == sxUnsat

  test "PRC-05d: pairs and an array's items copy the element":
    check pinFind(pRec, tLabel("hit")).status == sxSat
    check pinFind(pRecNot, tLabel("hit")).status == sxUnsat
    check pinFind(pObj, tLabel("hit")).status == sxSat
    check pinFind(pObjNot, tLabel("hit")).status == sxUnsat
    check pinFind(aObj, tLabel("hit")).status == sxSat
    check pinFind(aObjNot, tLabel("hit")).status == sxUnsat
    check pinFind(aRec, tLabel("hit")).status == sxSat
    check pinFind(aRecNot, tLabel("hit")).status == sxUnsat

  test "a callee that stores an element of a global by name":
    # Moved at walker 860 (RFC-0016 PRC-05r): `wg` stores only elements of
    # `gs` (`calleeStoresElementsOnly`), so the variable is the element's
    # location and reads the store, as the compiled run does.
    check parseInt(symexWalkerVersion) >= 860
    check pinFind(dGlobalCallee, tLabel("hit")).status == sxSat
  test "a global pointer a callee stores an element through":
    # Moved at walker 860 (RFC-0016 PRC-05r): every store through a pointer
    # is into an element (the read-only table on `rrLentView`,
    # `lentview/elem-store`), so the variable is the element's location and
    # reads the store.
    check parseInt(symexWalkerVersion) >= 860
    check pinFind(dGlobalPtr, tLabel("hit")).status == sxSat
  test "a var formal the body stores an element of":
    # Moved at walker 860 (RFC-0016 PRC-05r): only the body's own uses of the
    # formal reach its location (`formalOnlyAlias`), so the variable is the
    # element's location and reads the store.
    check parseInt(symexWalkerVersion) >= 860
    check pinFind(dFormalCall, tLabel("hit")).status == sxSat
  test "pairs over a global a callee stores an element of: a copy":
    # Moved at walker 860 (RFC-0016 PRC-05r): `wgo` stores only elements of
    # `go` (`calleeStoresElementsOnly`), and Nim copies the element, so
    # `x.b[0]` keeps the old value: the new value is refuted.
    check parseInt(symexWalkerVersion) >= 860
    check pinFind(dPairsCallee, tLabel("hit")).status == sxUnsat

  test "a resize or a whole assignment keeps its decline":
    pinDecline(dWhole, declKey, feUnsupportedOp, needle = "memory")
    pinDecline(dGrowCallee, declKey, feUnsupportedOp, needle = "memory")
    pinDecline(dTabWhole, declKey, feUnsupportedOp, needle = "memory")

  test "a key removed or added under a values view declines where it happens":
    pinDecline(dTabDel, declKey, feUnsupportedOp, needle = "memory")
    # Moved at walker 810 (RFC-0016 PRC-05m): a parameter's slot count is a
    # solver term, so the add that does not rehash (the witness has 64
    # slots) keeps the slot and `v == x` is found; a read that differs is
    # reachable only through the store a rehash freed, and declines.
    check parseInt(symexWalkerVersion) >= 755
    check pinFind(dTabAdd, tLabel("hit")).status == sxSat
    pinDecline(dTabAddOld, declKey, feUnsupportedOp, needle = "rehashed")

  test "a local pointer to the seq or an element: the write is read through":
    # `addr s` / `addr s[0]` of a local the routine holds is a modelled
    # address (S8ch), so the pointer's write lands on the element the loop
    # variable is. Probed at walker 608: each verdict matches the compiled run
    # (new value sat, old value unsat).
    check pinFind(dPtrLocal, tLabel("hit")).status == sxSat
    check pinFind(dPtrLocalOld, tLabel("hit")).status == sxUnsat
    check pinFind(dElemPtr, tLabel("hit")).status == sxSat
    check pinFind(dElemPtrOld, tLabel("hit")).status == sxUnsat
