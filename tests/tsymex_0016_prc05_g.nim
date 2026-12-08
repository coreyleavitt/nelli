## RFC-0016 PRC-05g: an element of a module-level seq passed as a `var`
## actual (`sqG(gsq[i])`) to a callee that also reads the seq by the global's
## name.
##
## Natively the formal is the element's own cell, so the callee's write
## through the formal is seen by a read of `gsq[...]` and the other way round.
## The walk passes the element by copy-in/copy-out and used to withhold the
## global (`feUnsupportedOp` "reached by a callee both through ..."). The
## global is the root of a `slot` entry (`AddrCellEntry.slot`, the machinery of
## an `mpairs` view and its Table): the frame keeps the formal and the global's
## element at that index equal statement by statement. A callee that resizes or
## reassigns the seq while it holds the element keeps its decline, as does one
## that passes the formal on to a callee that reaches the global.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05_g")

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7: return

var gsq: seq[int]

proc sqG(v: var int; i: int): int =
  v += 1
  gsq[i]
proc viaMpairs(n: int) =
  guardN()
  gsq = @[n]
  for i, x in gsq.mpairs:
    if sqG(x, i) == n + 1: symexTarget("hit")
proc viaMpairsNot(n: int) =
  guardN()
  gsq = @[n]
  for i, x in gsq.mpairs:
    if sqG(x, i) == n: symexTarget("hit")
proc viaIndex(n: int) =
  guardN()
  gsq = @[n, n]
  if sqG(gsq[1], 1) == n + 1: symexTarget("hit")
proc viaIndexNot(n: int) =
  guardN()
  gsq = @[n, n]
  if sqG(gsq[1], 1) == n: symexTarget("hit")
proc viaOther(n: int) =           # the name reads another element
  guardN()
  gsq = @[n, 3]
  if sqG(gsq[1], 0) == n: symexTarget("hit")
proc viaOtherNot(n: int) =
  guardN()
  gsq = @[n, 3]
  if sqG(gsq[1], 0) == n + 1: symexTarget("hit")

proc wrN(v: var int; i: int): int =   # the name writes, the formal reads
  gsq[i] = 50
  v
proc nameWrites(n: int) =
  guardN()
  gsq = @[n]
  if wrN(gsq[0], 0) == 50: symexTarget("hit")
proc nameWritesNot(n: int) =
  guardN()
  gsq = @[n]
  if wrN(gsq[0], 0) == n and n != 50: symexTarget("hit")

proc both(v: var int; i: int): int =
  v += 1
  gsq[i] += 10
  v
proc bothW(n: int) =
  guardN()
  gsq = @[n, n]
  if both(gsq[0], 0) == n + 11: symexTarget("hit")
proc bothWNot(n: int) =
  guardN()
  gsq = @[n, n]
  if both(gsq[0], 0) == n + 1: symexTarget("hit")


proc symIxHit(n, j: int) =
  guardN()
  gsq = @[n, 3]
  if j < 0 or j > 1: return
  if sqG(gsq[1], j) == 4: symexTarget("hit")
proc symIxNone(n, j: int) =         # j == 0 reads n, never 4 unless n == 4 (j == 1 reads 4)
  guardN()
  gsq = @[n, 3]
  if j < 0 or j > 1: return
  if sqG(gsq[1], j) == 4 and j == 0 and n != 4: symexTarget("hit")

proc retWrites(v: var int; i: int): int =
  v = 5
  return gsq[i] + 1
proc viaReturn(n: int) =
  guardN()
  gsq = @[n]
  if retWrites(gsq[0], 0) == 6: symexTarget("hit")
proc viaReturnNot(n: int) =
  guardN()
  gsq = @[n]
  if retWrites(gsq[0], 0) == n + 1 and n != 5: symexTarget("hit")

proc helperW() = gsq[0] = 40
proc viaHelperW(v: var int): int =
  helperW()
  v
proc helperCall(n: int) =
  guardN()
  gsq = @[n]
  if viaHelperW(gsq[0]) == 40: symexTarget("hit")
proc helperCallNot(n: int) =
  guardN()
  gsq = @[n]
  if viaHelperW(gsq[0]) == n: symexTarget("hit")

# ---- still declined ---------------------------------------------------------
proc grow(v: var int): int =
  gsq.add 1
  v += 1
  gsq[0]
proc growCall(n: int) =
  guardN()
  gsq = @[n]
  if grow(gsq[0]) == n + 1: symexTarget("hit")
proc whole(v: var int): int =
  gsq = @[8]
  v += 1
  gsq[0]
proc wholeCall(n: int) =
  guardN()
  gsq = @[n]
  if whole(gsq[0]) == 8: symexTarget("hit")
proc inner(v: var int): int =
  v += 1
  gsq[0]
proc passOn(v: var int): int = inner(v)
proc passOnCall(n: int) =
  guardN()
  gsq = @[n]
  if passOn(gsq[0]) == n + 1: symexTarget("hit")

suite "PRC-05g: an element of a global seq passed as var, the name read":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 578

  test "the formal write is seen by name: exact":
    check pinFind(viaMpairs, tLabel("hit")).status == sxSat
    check pinFind(viaMpairsNot, tLabel("hit")).status == sxUnsat
    check pinFind(viaIndex, tLabel("hit")).status == sxSat
    check pinFind(viaIndexNot, tLabel("hit")).status == sxUnsat
    check pinFind(viaOther, tLabel("hit")).status == sxSat
    check pinFind(viaOtherNot, tLabel("hit")).status == sxUnsat

  test "the name's write is seen by the formal: exact":
    check pinFind(nameWrites, tLabel("hit")).status == sxSat
    check pinFind(nameWritesNot, tLabel("hit")).status == sxUnsat
    check pinFind(bothW, tLabel("hit")).status == sxSat
    check pinFind(bothWNot, tLabel("hit")).status == sxUnsat

  test "a symbolic index and a return":
    check pinFind(symIxHit, tLabel("hit")).status == sxSat
    check pinFind(symIxNone, tLabel("hit")).status == sxUnsat
    check pinFind(viaReturn, tLabel("hit")).status == sxSat
    check pinFind(viaReturnNot, tLabel("hit")).status == sxUnsat

  test "a callee that resizes or reassigns the seq, or passes the formal on":
    # RFC-0016 PRC-05g-b: a helper's element write by name and the formal
    # passed on are exact (`tsymex_0016_prc05_gb`); a header write declines.
    check pinFind(helperCall, tLabel("hit")).status == sxSat
    # The formal reads the helper's 40, so this hits only at n = 40 (the
    # refuting twin with `n != 40` is `tsymex_0016_prc05_gb`'s).
    check pinFind(helperCallNot, tLabel("hit")).status == sxSat
    pinDecline(growCall, declKey, feUnsupportedOp, needle = "resized or assigned whole")
    pinDecline(wholeCall, declKey, feUnsupportedOp, needle = "resized or assigned whole")
    check pinFind(passOnCall, tLabel("hit")).status == sxSat
