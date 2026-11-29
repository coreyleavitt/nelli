## RFC-0016 PRC-05c: a by-value seq actual the callee reaches by NAME and
## writes elements of (`wrG(gsq)` with `gsq[0] = 99; s[0]`).
##
## Native (probed: refc, orc and arc, c and cpp): a seq passed by value is its
## header, the payload shared, so the formal reads the element the name wrote.
## The callee is specialised with the formal spelled as the global
## (`globalAliasBinds`). A callee that writes the seq whole, adds, or sets its
## length keeps the decline (the formal keeps the old header). A string, an
## array and a larger object are PRC-05c-b.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05_cg")

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7: return

var gsq: seq[int]

proc wrG(s: seq[int]): int =
  gsq[0] = 99
  s[0]
proc cgBy(n: int) =
  guardN()
  gsq = @[n]
  if wrG(gsq) == 99: symexTarget("hit")
proc cgByNot(n: int) =
  guardN()
  gsq = @[n]
  if wrG(gsq) == n: symexTarget("hit")

proc wrI(s: seq[int]; i: int): int =
  gsq[i] = 7
  s[i] + s[0]
proc cgIdx(n: int) =
  guardN()
  gsq = @[n, n]
  if wrI(gsq, 1) == 7 + n: symexTarget("hit")
proc cgIdxNot(n: int) =
  guardN()
  gsq = @[n, n]
  if wrI(gsq, 1) == 7 + 7: symexTarget("hit")

proc readThenWrite(s: seq[int]): int =
  let a = s[0]
  gsq[0] = 99
  a + s[0]
proc cgRtw(n: int) =
  guardN()
  gsq = @[n]
  if readThenWrite(gsq) == n + 99: symexTarget("hit")
proc cgRtwNot(n: int) =
  guardN()
  gsq = @[n]
  if readThenWrite(gsq) == 2 * n: symexTarget("hit")

proc helperW() = gsq[0] = 99
proc viaHelper(s: seq[int]): int =
  helperW()
  s[0]
proc cgHelper(n: int) =
  guardN()
  gsq = @[n]
  if viaHelper(gsq) == 99: symexTarget("hit")

proc loopSum(s: seq[int]): int =
  for i in 0 ..< s.len:
    gsq[i] = gsq[i] + 1
    result += s[i]
proc cgLoop(n: int) =
  guardN()
  gsq = @[n, n]
  if loopSum(gsq) == 2 * n + 2: symexTarget("hit")
proc cgLoopNot(n: int) =
  guardN()
  gsq = @[n, n]
  if loopSum(gsq) == 2 * n: symexTarget("hit")

# ---- still declined: the header changes -----------------------------------
proc wrAdd(s: seq[int]): int =
  gsq.add 1
  gsq[0] = 99
  s.len
proc cgAdd(n: int) =
  guardN()
  gsq = @[n]
  if wrAdd(gsq) == 1: symexTarget("hit")
proc wrWhole(s: seq[int]): int =
  gsq = @[7]
  s[0]
proc cgWhole(n: int) =
  guardN()
  gsq = @[n]
  if wrWhole(gsq) == n: symexTarget("hit")

suite "PRC-05c: a by-value seq the callee writes by name":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 574

  test "the callee's element write is read through the formal: exact":
    check pinFind(cgBy, tLabel("hit")).status == sxSat
    check pinFind(cgByNot, tLabel("hit")).status == sxUnsat
    check pinFind(cgIdx, tLabel("hit")).status == sxSat
    check pinFind(cgIdxNot, tLabel("hit")).status == sxUnsat
    check pinFind(cgRtw, tLabel("hit")).status == sxSat
    check pinFind(cgRtwNot, tLabel("hit")).status == sxUnsat

  test "a write through a helper and in a loop: exact":
    check pinFind(cgHelper, tLabel("hit")).status == sxSat
    check pinFind(cgLoop, tLabel("hit")).status == sxSat
    check pinFind(cgLoopNot, tLabel("hit")).status == sxUnsat

  test "a callee that adds or reassigns the seq keeps its decline":
    pinDecline(cgAdd, declKey, feUnsupportedOp, needle = "reaches by name")
    pinDecline(cgWhole, declKey, feUnsupportedOp, needle = "reaches by name")
