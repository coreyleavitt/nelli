## RFC-0016 W-40d: a closure iterator value that escapes its binding: passed
## to a proc that calls it, and aliased. The value is state cells the caller
## binds (`__gl:`-named, threaded through every call), so a callee's `c()`
## and `finished(c)` and an alias's `d()` advance the one state the caller
## reads next. Every definite verdict is pinned against the compiled run on c
## and cpp, each with a reachable and an unreachable twin. A value stored in
## a field, a capture, an iterator with arguments, a call after a raise stay
## declined by name (W-40e).
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/admission
import nelli/smt/errorkind
import ./s8cu_helpers

iterator cnt3(): int {.closure.} =
  yield 1
  yield 2
  yield 3
iterator cntN(n: int): int {.closure.} =
  var i = 0
  while i < n:
    yield i
    inc i
iterator divs(): int {.closure.} =
  var z = 0
  yield 1
  yield 10 div z
  yield 3

type Mach = object
  it: iterator(): int

const
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1])

proc drain(c: iterator(): int): int =
  var s = 0
  while true:
    let v = c()
    if finished(c): break
    s += v
  s
proc pull(c: iterator(): int, a: bool): int =
  if a: c() else: -1
proc pullTwo(c: iterator(): int) =
  discard c()
  discard c()
proc forward(c: iterator(): int): int =
  pullTwo(c)
  c()
proc isDone(c: iterator(): int): bool = finished(c)
proc raiser(c: iterator(): int) =
  discard c()
  discard c()
proc callArg(c: iterator(n: int): int): int = c(2)
proc withN(c: iterator(): int, b: int): int = c() + b

# ---- passed to a proc that calls it
proc pDrain(k: int) =
  if drain(cnt3) == 6 and k == 0: symexTarget("hit")
proc pDrainNeg(k: int) =
  if drain(cnt3) == 7 and k == 0: symexTarget("hit")
proc pBoundDrain(k: int) =
  let c = cnt3
  if drain(c) == 6 and k == 0: symexTarget("hit")
proc pBoundDrainNeg(k: int) =
  let c = cnt3
  if drain(c) == 5 and k == 0: symexTarget("hit")
proc pPartial(k: int) =
  ## the caller calls it once, the callee drains the rest
  let c = cnt3
  let a = c()
  let r = drain(c)
  if a == 1 and r == 5 and k == 0: symexTarget("hit")
proc pPartialNeg(k: int) =
  let c = cnt3
  let a = c()
  let r = drain(c)
  if r == 6 and k == 0: symexTarget("hit")
proc pAfterPass(k: int) =
  ## the callee calls it twice, the caller calls it again: the third yield
  let c = cnt3
  pullTwo(c)
  if c() == 3 and not finished(c) and k == 0: symexTarget("hit")
proc pAfterPassNeg(k: int) =
  let c = cnt3
  pullTwo(c)
  if c() == 1 and k == 0: symexTarget("hit")
proc pAfterDrain(k: int) =
  ## drained by the callee: finished in the caller, the default after
  let c = cnt3
  discard drain(c)
  let e = c()
  if e == 0 and finished(c) and k == 0: symexTarget("hit")
proc pAfterDrainNeg(k: int) =
  let c = cnt3
  discard drain(c)
  if not finished(c) and k == 0: symexTarget("hit")
proc pBranchPull(k: int) =
  ## the callee's call is on a symbolic branch
  let c = cnt3
  let a = pull(c, k > 2)
  let b = c()
  if k > 2 and a == 1 and b == 2: symexTarget("hit")
proc pBranchPullNot(k: int) =
  let c = cnt3
  let a = pull(c, k > 2)
  let b = c()
  if k <= 2 and a == -1 and b == 1: symexTarget("hit")
proc pBranchPullNeg(k: int) =
  let c = cnt3
  let a = pull(c, k > 2)
  let b = c()
  if k <= 2 and b == 2: symexTarget("hit")
proc pForward(k: int) =
  let c = cnt3
  if forward(c) == 3 and k == 0: symexTarget("hit")
proc pForwardNeg(k: int) =
  let c = cnt3
  if forward(c) == 2 and k == 0: symexTarget("hit")
proc pFinishedIn(k: int) =
  let c = cnt3
  discard c()
  discard c()
  discard c()
  discard c()
  if isDone(c) and k == 0: symexTarget("hit")
proc pFinishedInNeg(k: int) =
  let c = cnt3
  discard c()
  if isDone(c) and k == 0: symexTarget("hit")
proc pScalar(k: int) =
  ## a symbolic scalar argument beside the iterator
  let c = cnt3
  let s = withN(c, k)
  if s == 3 and k == 2: symexTarget("hit")
proc pScalarNeg(k: int) =
  let c = cnt3
  let s = withN(c, k)
  if s == 4 and k == 2: symexTarget("hit")
proc pTwoValues(k: int) =
  let a = cnt3
  let b = cnt3
  pullTwo(a)
  if b() == 1 and a() == 3 and k == 0: symexTarget("hit")
proc pTwoValuesNeg(k: int) =
  let a = cnt3
  let b = cnt3
  pullTwo(a)
  if b() == 3 and k == 0: symexTarget("hit")
proc pFreshPerPass(k: int) =
  ## each pass of a fresh iterator is a fresh value
  if drain(cnt3) == drain(cnt3) and drain(cnt3) == 6 and k == 0:
    symexTarget("hit")
proc pLoopFresh(k: int) =
  var t = 0
  for r in 0 ..< 2:
    let c = cnt3
    pullTwo(c)
    t += c()
  if t == 6 and k == 0: symexTarget("hit")
proc pLoopFreshNeg(k: int) =
  var t = 0
  for r in 0 ..< 2:
    let c = cnt3
    pullTwo(c)
    t += c()
  if t == 9 and k == 0: symexTarget("hit")

# ---- aliased
proc pAlias(k: int) =
  let c = cnt3
  let d = c
  if d() == 1 and k == 0: symexTarget("hit")
proc pAliasShared(k: int) =
  ## a call on either name advances the one state
  let c = cnt3
  let d = c
  let a = c()
  let b = d()
  let e = c()
  if a == 1 and b == 2 and e == 3 and k == 0: symexTarget("hit")
proc pAliasSharedNeg(k: int) =
  let c = cnt3
  let d = c
  let a = c()
  let b = d()
  if b == 1 and k == 0: symexTarget("hit")
proc pAliasFinished(k: int) =
  let c = cnt3
  let d = c
  discard c()
  discard c()
  discard c()
  discard d()
  if finished(c) and finished(d) and k == 0: symexTarget("hit")
proc pAliasFinishedNeg(k: int) =
  let c = cnt3
  let d = c
  discard c()
  if finished(d) and k == 0: symexTarget("hit")
proc pAliasPass(k: int) =
  let c = cnt3
  let d = c
  pullTwo(d)
  if c() == 3 and k == 0: symexTarget("hit")
proc pAliasArgs(k: int) =
  let c = cntN
  let d = c
  let a = c(3)
  let b = d(3)
  if a == 0 and b == 1 and k == 0: symexTarget("hit")
proc pAliasArgsNeg(k: int) =
  let c = cntN
  let d = c
  let a = c(3)
  let b = d(3)
  if b == 0 and k == 0: symexTarget("hit")

suite "W-40d: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 600

suite "W-40d: passed to a proc":
  test "drain(it)": discard pinExact(pDrain, cv, domain = small)
  test "drain(it), unreachable": discard pinExact(pDrainNeg, cv, domain = small)
  test "bound, drained": discard pinExact(pBoundDrain, cv, domain = small)
  test "bound, drained, unreachable": discard pinExact(pBoundDrainNeg, cv, domain = small)
  test "the caller calls once, the callee drains the rest": discard pinExact(pPartial, cv, domain = small)
  test "partial, unreachable": discard pinExact(pPartialNeg, cv, domain = small)
  test "the callee calls twice, the caller again": discard pinExact(pAfterPass, cv, domain = small)
  test "after the callee, unreachable": discard pinExact(pAfterPassNeg, cv, domain = small)
  test "drained by the callee, finished in the caller": discard pinExact(pAfterDrain, cv, domain = small)
  test "not finished after a drain, unreachable": discard pinExact(pAfterDrainNeg, cv, domain = small)
  test "a call on a symbolic branch in the callee": discard pinExact(pBranchPull, cv, domain = small)
  test "the branch not taken": discard pinExact(pBranchPullNot, cv, domain = small)
  test "the branch not taken, unreachable": discard pinExact(pBranchPullNeg, cv, domain = small)
  test "forwarded to a second callee": discard pinExact(pForward, cv, domain = small)
  test "forwarded, unreachable": discard pinExact(pForwardNeg, cv, domain = small)
  test "finished read in the callee": discard pinExact(pFinishedIn, cv, domain = small)
  test "finished in the callee, unreachable": discard pinExact(pFinishedInNeg, cv, domain = small)
  test "a symbolic scalar beside it": discard pinExact(pScalar, cv, domain = small)
  test "a symbolic scalar, unreachable": discard pinExact(pScalarNeg, cv, domain = small)
  test "two values, one passed": discard pinExact(pTwoValues, cv, domain = small)
  test "two values, unreachable": discard pinExact(pTwoValuesNeg, cv, domain = small)
  test "a fresh value per pass": discard pinExact(pFreshPerPass, cv, domain = small)
  test "a fresh value per loop trip": discard pinExact(pLoopFresh, cv, domain = small)
  test "a fresh value per trip, unreachable": discard pinExact(pLoopFreshNeg, cv, domain = small)

suite "W-40d: aliased":
  test "an alias": discard pinExact(pAlias, cv, domain = small)
  test "one state under two names": discard pinExact(pAliasShared, cv, domain = small)
  test "one state, unreachable": discard pinExact(pAliasSharedNeg, cv, domain = small)
  test "finished through both names": discard pinExact(pAliasFinished, cv, domain = small)
  test "finished, unreachable": discard pinExact(pAliasFinishedNeg, cv, domain = small)
  test "an alias passed": discard pinExact(pAliasPass, cv, domain = small)
  test "an alias with arguments": discard pinExact(pAliasArgs, cv, domain = small)
  test "an alias with arguments, unreachable": discard pinExact(pAliasArgsNeg, cv, domain = small)

# ---- declined by name (W-40e)
proc pField(k: int) =
  var m = Mach(it: cnt3)
  let v = m.it()
  if v == 1 and k == 0: symexTarget("hit")
proc pArgsPassed(k: int) =
  let c = cntN
  if callArg(c) == 0 and k == 0: symexTarget("hit")
proc pRaisePassed(k: int) =
  let c = divs
  try: raiser(c)
  except DivByZeroDefect: discard
  discard c()
  if k == 0: symexTarget("hit")

suite "W-40d: declined by name (W-40e)":
  test "stored in a field":
    pinDecline(pField, cv, feGlobalReadUnmodelled, needle = "cnt3")
  test "an iterator with arguments, passed":
    pinDecline(pArgsPassed, cv, feUnsupportedStmtKind, needle = "takes arguments")
  test "a call after a callee's raise":
    pinDecline(pRaisePassed, cv, feUnsupportedStmtKind, needle = "after a call that raised")
