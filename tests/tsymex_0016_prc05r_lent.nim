## RFC-0016 PRC-05r: a `lent` loop whose variable is read AFTER the body
## writes the container by a callee, a pointer or a `var` formal.
##
## `items` over a seq yields the slot's own memory (`tsymex_rfc0005_s8cn_lentnative`),
## so a write that keeps the storage, an element store whoever makes it, is
## read through the variable at its next read. That is PRC-05a's read-again
## path: the walk spells the variable as the element's location (`c[k]`), so
## the effect scan only has to prove the write stores elements and nothing
## more (`elementOnlyCallees`): no resize, no whole assignment, no add or del
## anywhere the callee reaches the seq.
##
## A resize or a whole assignment leaves the variable on the OLD storage
## (`after x=1`), freed under orc and arc, the verified builds (D-0016-7
## refuses refc): undefined, so it keeps its named decline. Each definite
## verdict is pinned (`pinFind`) with a sat twin and a refuting twin.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05r_lent")

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7: return

type
  Obj2 = object
    a: int
    b: seq[int]

var gs: seq[int]
type ObjR = object
  r: ref int
  k: int
var go: seq[Obj2]
var gr: seq[ObjR]
var gp: ptr seq[int]

proc wg() = gs[0] = 99
proc wgSecond() = gs[1] = 99
proc wgNest() = wg()
proc wgGrow() = gs.add 1
proc wgWhole() = gs = @[99]
proc wgNestGrow() = wgGrow()
proc wgo() = go[0].b[0] = 99
proc wp() = gp[][0] = 99
proc wpGrow() = gp[].add 1
proc wpWhole() = gp[] = @[99]
proc wgoGrow() = go.add Obj2(a: 1, b: @[1])
proc wgoWhole() = go = @[Obj2(a: 0, b: @[99])]
proc wgoShrink() = go.setLen(0)
proc wgoNestGrow() = wgoGrow()
proc wgrGrow() = gr.add ObjR(r: nil, k: 1)

# ---- a callee that stores elements of a global by name ------------------------
proc cGlobal(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wg()
    if x == 99: symexTarget("hit")
proc cGlobalOld(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wg()
    if x == n: symexTarget("hit")
proc cSecond(n: int) =
  guardN()
  gs = @[n, n + 1]
  var seen = 0
  for x in gs:
    wgSecond()
    if x == 99: inc seen
  if seen == 1: symexTarget("hit")
proc cSecondNot(n: int) =
  guardN()
  gs = @[n, n + 1]
  var seen = 0
  for x in gs:
    wgSecond()
    if x == 99: inc seen
  if seen != 1: symexTarget("hit")
proc cNested(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wgNest()
    if x == 99: symexTarget("hit")
proc cNestedOld(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wgNest()
    if x == n: symexTarget("hit")

# ---- still declined: a callee that resizes or reassigns, then the read --------
proc dCalleeGrow(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wgGrow()
    if x == n: symexTarget("hit")
proc dCalleeWhole(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wgWhole()
    if x == 99: symexTarget("hit")
proc dCalleeNestGrow(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    wgNestGrow()
    if x == n: symexTarget("hit")

# ---- `pairs`: the variable is a copy (probed at walker 762, orc: 5, not 99) ---
proc pCallee(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgo()
    if x.b[0] == n and go[0].b[0] == 99: symexTarget("hit")
proc pCalleeNew(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgo()
    if x.b[0] == 99: symexTarget("hit")
proc pGrow(n: int) =
  ## PRC-05s: the callee resizes the global the loop iterates; the variable is
  ## Nim's copy (a global is never a cursor source), so it keeps its value.
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoGrow()
    if x.b[0] == n: symexTarget("hit")
    break
proc pGrowNew(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoGrow()
    if x.b[0] == 99: symexTarget("hit")
    break
proc pWhole(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoWhole()
    if x.b[0] == n: symexTarget("hit")
    break
proc pWholeNew(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoWhole()
    if x.b[0] == 99: symexTarget("hit")
    break
proc pShrink(n: int) =
  ## `setLen(0)` would put a view's index out of range; the copy is valid.
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoShrink()
    if x.b[0] == n: symexTarget("hit")
    break
proc pShrinkNew(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoShrink()
    if x.b[0] == 99: symexTarget("hit")
    break
proc pNestGrow(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoNestGrow()
    if x.b[0] == n: symexTarget("hit")
    break
proc pNestGrowNew(n: int) =
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoNestGrow()
    if x.b[0] == 99: symexTarget("hit")
    break
proc pBodyGrowIdx(n: int) =
  ## the index variable is the position, the copy's `a` the old element
  guardN()
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoGrow()
    if x.a == n and i == 0: symexTarget("hit")
    break

# Natively run: the variable keeps the element as the iteration began.
proc nGrow(n: int): int =
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoGrow()
    return x.b[0]
proc nWhole(n: int): int =
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoWhole()
    return x.b[0]
proc nShrink(n: int): int =
  go = @[Obj2(a: n, b: @[n])]
  for i, x in go:
    wgoShrink()
    return x.b[0]

# Not admitted: a local reached by a nested routine (cursor inference may
# borrow from a local), a `var` formal, an element holding a `ref` (the copy
# shares the referent).
proc dLocalNested(n: int) =
  guardN()
  var l = @[Obj2(a: n, b: @[n])]
  proc grow() = l.add Obj2(a: 1, b: @[1])
  for i, x in l:
    grow()
    if x.b[0] == n: symexTarget("hit")
    break
proc dFormalPairs(a: var seq[Obj2]; n: int) =
  for i, x in a:
    a.add Obj2(a: 1, b: @[1])
    if x.b[0] == n: symexTarget("hit")
    break
proc dFormalPairsCall(n: int) =
  guardN()
  var s = @[Obj2(a: n, b: @[n])]
  dFormalPairs(s, n)
proc dRefElem(n: int) =
  guardN()
  gr = @[ObjR(r: nil, k: n)]
  for i, x in gr:
    wgrGrow()
    if x.k == n: symexTarget("hit")
    break

# ---- a `var` formal the body stores elements of --------------------------------
proc fStore(a: var seq[int]) =
  for x in a:
    a[0] = 99
    if x == 99: symexTarget("hit")
proc fStoreOld(a: var seq[int]; n: int) =
  for x in a:
    a[0] = 99
    if x == n: symexTarget("hit")
proc fCall(n: int) =
  guardN()
  var s = @[n]
  fStore(s)
proc fCallOld(n: int) =
  guardN()
  var s = @[n]
  fStoreOld(s, n)
proc fTwo(a, b: var seq[int]) =
  for x in a:
    b.add 1
    if x == 99: symexTarget("hit")
proc fTwoCall(n: int) =
  # Two distinct actuals: the walk reads them at the call (a resize of `b`
  # leaves `a` where it is); the loop takes the old path, unchanged.
  guardN()
  var s = @[n]
  var t = @[n]
  fTwo(s, t)
proc fGlob(a: var seq[int]) =
  for x in a:
    wgGrow()
    if x == 99: symexTarget("hit")
proc dFormalGlobal(n: int) =
  # `a` is the global a callee resizes by name.
  guardN()
  gs = @[n]
  fGlob(gs)

# ---- a global pointer a callee stores elements through ------------------------
proc gPtr(n: int) =
  guardN()
  gs = @[n]
  gp = addr gs
  for x in gs:
    wp()
    if x == 99: symexTarget("hit")
proc gPtrOld(n: int) =
  guardN()
  gs = @[n]
  gp = addr gs
  for x in gs:
    wp()
    if x == n: symexTarget("hit")
proc dPtrGrow(n: int) =
  guardN()
  gs = @[n]
  gp = addr gs
  for x in gs:
    wpGrow()
    if x == n: symexTarget("hit")
proc dPtrWhole(n: int) =
  guardN()
  gs = @[n]
  gp = addr gs
  for x in gs:
    wpWhole()
    if x == 99: symexTarget("hit")

# ---- a write under an `if` the read follows -----------------------------------
proc bStore(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    if x == n:
      wg()
    if x == 99: symexTarget("hit")
proc bStoreOld(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    if x == n:
      wg()
    if x == n: symexTarget("hit")
proc dBranchGrow(n: int) =
  guardN()
  gs = @[n]
  for x in gs:
    if x == n:
      wgGrow()
    if x == n: symexTarget("hit")

suite "PRC-05r: a lent loop read after its container is written":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 875

  test "a callee that stores elements of a global by name":
    check pinFind(cGlobal, tLabel("hit")).status == sxSat
    check pinFind(cGlobalOld, tLabel("hit")).status == sxUnsat
    check pinFind(cSecond, tLabel("hit")).status == sxSat
    check pinFind(cSecondNot, tLabel("hit")).status == sxUnsat
    check pinFind(cNested, tLabel("hit")).status == sxSat
    check pinFind(cNestedOld, tLabel("hit")).status == sxUnsat

  test "a callee that resizes or reassigns keeps its decline":
    pinDecline(dCalleeGrow, declKey, feUnsupportedOp, needle = "memory")
    pinDecline(dCalleeWhole, declKey, feUnsupportedOp, needle = "memory")
    pinDecline(dCalleeNestGrow, declKey, feUnsupportedOp, needle = "memory")

  test "pairs over a global a callee stores elements of: a copy":
    check pinFind(pCallee, tLabel("hit")).status == sxSat
    check pinFind(pCalleeNew, tLabel("hit")).status == sxUnsat

  test "pairs over a global a callee resizes or reassigns: the variable is a copy":
    check pinFind(pGrow, tLabel("hit")).status == sxSat
    check pinFind(pGrowNew, tLabel("hit")).status == sxUnsat
    check pinFind(pWhole, tLabel("hit")).status == sxSat
    check pinFind(pWholeNew, tLabel("hit")).status == sxUnsat
    check pinFind(pShrink, tLabel("hit")).status == sxSat
    check pinFind(pShrinkNew, tLabel("hit")).status == sxUnsat
    check pinFind(pNestGrow, tLabel("hit")).status == sxSat
    check pinFind(pNestGrowNew, tLabel("hit")).status == sxUnsat
    check pinFind(pBodyGrowIdx, tLabel("hit")).status == sxSat
    # Nim agrees: the variable keeps the element the iteration began with.
    check nGrow(5) == 5
    check nWhole(5) == 5
    check nShrink(5) == 5

  test "pairs over a local a nested routine resizes stays declined":
    pinDecline(dLocalNested, declKey, feUnsupportedOp, needle = "memory")

  test "pairs over a var formal the body resizes stays declined":
    pinDecline(dFormalPairsCall, declKey, feUnsupportedOp, needle = "memory")

  test "pairs over a global of ref-holding elements a callee resizes stays declined":
    pinDecline(dRefElem, declKey, feUnsupportedOp, needle = "memory")

  test "a var formal the body stores elements of":
    check pinFind(fCall, tLabel("hit")).status == sxSat
    check pinFind(fCallOld, tLabel("hit")).status == sxUnsat
    check pinFind(fTwoCall, tLabel("hit")).status == sxUnsat
    # `gs` passed as the formal while the body's callee resizes it by name:
    # declined at the call (copy-in/copy-out cannot see the direct write).
    pinDecline(dFormalGlobal, declKey, feUnsupportedOp,
               needle = "copy-in/copy-out")

  test "a global pointer a callee stores elements through":
    check pinFind(gPtr, tLabel("hit")).status == sxSat
    check pinFind(gPtrOld, tLabel("hit")).status == sxUnsat
    pinDecline(dPtrGrow, declKey, feUnsupportedOp, needle = "memory")
    pinDecline(dPtrWhole, declKey, feUnsupportedOp, needle = "memory")

  test "a write under an if the read follows":
    check pinFind(bStore, tLabel("hit")).status == sxSat
    check pinFind(bStoreOld, tLabel("hit")).status == sxUnsat
    pinDecline(dBranchGrow, declKey, feUnsupportedOp, needle = "memory")
