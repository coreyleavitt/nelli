## RFC-0016 W-40b: a closure iterator held in a value.
##
## `let c = it; c()` with `finished(c)`: probed natively (c and cpp, the
## same). `c()` yields the values in order with `finished(c)` false; the call
## after the last yield returns the default value with `finished(c)` true,
## and so does every later one; an iterator that yields nothing is finished
## on its first call; the arguments are those of the first call; two values
## of one iterator are independent. The model is a state (the yields handed
## out, `done`) and each call a replay of the iterator's expansion. An
## iterator passed to a proc and aliased are exact since W-40d (tsymex_0016_w40d_iterescape);
## stored in a field is exact since W-40e, called with other arguments since W-40f
## (tsymex_0016_w40f_resumable); impure and a `try` around a yield are exact since W-40g. Every verdict is pinned
## against the compiled run.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/admission
import nelli/smt/errorkind
import ./s8cu_helpers

var gHits = 0

iterator cnt3(): int {.closure.} =
  yield 1
  yield 2
  yield 3
iterator cntN(n: int): int {.closure.} =
  var i = 0
  while i < n:
    yield i
    inc i
iterator nothing(): int {.closure.} =
  for i in 0 ..< 0: yield i
iterator retEarly(n: int): int {.closure.} =
  yield 1
  if n == 5: return
  yield 2
iterator grid(): int {.closure.} =
  for i in 0 ..< 2:
    for j in 0 ..< 2:
      yield i * 10 + j
iterator dirty(): int {.closure.} =
  inc gHits
  yield gHits
iterator withFin(): int {.closure.} =
  try:
    yield 1
  finally:
    gHits += 1

iterator divs(n: int): int {.closure.} =
  yield 1
  yield 10 div n
  yield 3

type Mach = object
  it: iterator(): int

const
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1])

proc pLoop(k: int) =
  var s = 0
  let c = cnt3
  while true:
    let v = c()
    if finished(c): break
    s += v
  if s == 6 and k == 0: symexTarget("hit")
proc pLoopNeg(k: int) =
  var s = 0
  let c = cnt3
  while true:
    let v = c()
    if finished(c): break
    s += v
  if s == 7 and k == 0: symexTarget("hit")
proc pInOrder(k: int) =
  let c = cnt3
  let a = c()
  let b = c()
  let d = c()
  if a == 1 and b == 2 and d == 3 and not finished(c) and k == 0:
    symexTarget("hit")
proc pEndsOnNext(k: int) =
  let c = cnt3
  discard c()
  discard c()
  discard c()
  let e = c()
  if e == 0 and finished(c) and k == 0: symexTarget("hit")
proc pEndsOnNextNeg(k: int) =
  let c = cnt3
  discard c()
  discard c()
  discard c()
  if finished(c) and k == 0: symexTarget("hit")
proc pAfterEnd(k: int) =
  let c = cnt3
  for _ in 0 .. 3: discard c()
  let e = c()
  let f = c()
  if e == 0 and f == 0 and finished(c) and k == 0: symexTarget("hit")
proc pNothing(k: int) =
  let c = nothing
  let a = c()
  if a == 0 and finished(c) and k == 0: symexTarget("hit")
proc pNotFinishedFirst(k: int) =
  let c = nothing
  if not finished(c) and k == 0: symexTarget("hit")
proc pParam(k: int) =
  let c = cntN
  let a = c(k)
  let b = c(k)
  if a == 0 and b == 1 and not finished(c): symexTarget("hit")
proc pParamEnds(k: int) =
  let c = cntN
  let a = c(k)
  let b = c(k)
  if b == 0 and finished(c): symexTarget("hit")
proc pParamSum(k: int) =
  var s = 0
  let c = cntN
  while true:
    let v = c(k)
    if finished(c): break
    s += v
  if s == 3: symexTarget("hit")
proc pReturn(k: int) =
  let c = retEarly
  let a = c(k)
  let b = c(k)
  if a == 1 and b == 0 and finished(c): symexTarget("hit")
proc pReturnNot(k: int) =
  let c = retEarly
  let a = c(k)
  let b = c(k)
  if a == 1 and b == 2 and not finished(c): symexTarget("hit")
proc pGrid(k: int) =
  let c = grid
  discard c()
  discard c()
  let x = c()
  if x == 10 and k == 0: symexTarget("hit")
proc pGridNeg(k: int) =
  let c = grid
  discard c()
  discard c()
  let x = c()
  if x == 11 and k == 0: symexTarget("hit")
proc pTwo(k: int) =
  let a = cnt3
  let b = cnt3
  discard a()
  discard a()
  let x = b()
  if x == 1 and k == 0: symexTarget("hit")
proc pTwoNeg(k: int) =
  let a = cnt3
  let b = cnt3
  discard a()
  discard a()
  let x = b()
  if x == 3 and k == 0: symexTarget("hit")
proc pFresh(k: int) =
  var s = 0
  for r in 0 ..< 2:
    let c = cnt3
    s += c()
    s += c()
  if s == 6 and k == 0: symexTarget("hit")
proc pBranchCall(k: int) =
  let c = cnt3
  var v = 0
  if k > 2: v = c() else: v = c() + c()
  if v == 3 and k <= 2: symexTarget("hit")
proc pBranchCallNeg(k: int) =
  let c = cnt3
  var v = 0
  if k > 2: v = c() else: v = c() + c()
  if v == 1 and k <= 2: symexTarget("hit")

suite "W-40b: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 580

suite "W-40b: a closure iterator held in a let":
  test "drained": discard pinExact(pLoop, cv, domain = small)
  test "drained, wrong sum": discard pinExact(pLoopNeg, cv, domain = small)
  test "in order, not finished": discard pinExact(pInOrder, cv, domain = small)
  test "finished on the call that ends it": discard pinExact(pEndsOnNext, cv, domain = small)
  test "not finished before it": discard pinExact(pEndsOnNextNeg, cv, domain = small)
  test "defaults after the end": discard pinExact(pAfterEnd, cv, domain = small)
  test "yields nothing": discard pinExact(pNothing, cv, domain = small)
  test "not finished before a call": discard pinExact(pNotFinishedFirst, cv, domain = small)
  test "a parameter, symbolic": discard pinExact(pParam, cv, domain = small)
  test "a parameter, ends": discard pinExact(pParamEnds, cv, domain = small)
  test "a parameter, drained": discard pinExact(pParamSum, cv, domain = small)
  test "return ends it": discard pinExact(pReturn, cv, domain = small)
  test "return not taken": discard pinExact(pReturnNot, cv, domain = small)
  test "nested loops": discard pinExact(pGrid, cv, domain = small)
  test "nested loops, unreachable": discard pinExact(pGridNeg, cv, domain = small)
  test "two values are independent": discard pinExact(pTwo, cv, domain = small)
  test "two values, unreachable": discard pinExact(pTwoNeg, cv, domain = small)
  test "a fresh value per loop trip": discard pinExact(pFresh, cv, domain = small)
  test "a call on one branch": discard pinExact(pBranchCall, cv, domain = small)
  test "a call on one branch, unreachable": discard pinExact(pBranchCallNeg, cv, domain = small)

proc drain(c: iterator(): int): int =
  var s = 0
  while true:
    let v = c()
    if finished(c): break
    s += v
  s

proc pRaiseRecall(k: int) =
  let c = divs
  var r = 0
  discard c(k)
  try: discard c(k)
  except DivByZeroDefect: r = 1
  discard c(k)
  if r == 1: symexTarget("hit")
proc pRaiseCaught(k: int) =
  ## the raise is caught and the iterator is not called again: exact
  let c = divs
  var r = 0
  discard c(k)
  try: discard c(k)
  except DivByZeroDefect: r = 1
  if r == 1 and k == 0: symexTarget("hit")
proc pRaiseCaughtNeg(k: int) =
  let c = divs
  var r = 0
  discard c(k)
  try: discard c(k)
  except DivByZeroDefect: r = 1
  if r == 1 and k != 0: symexTarget("hit")
proc pPassed(k: int) =
  if drain(cnt3) == 6 and k == 0: symexTarget("hit")
proc pField(k: int) =
  var m = Mach(it: cnt3)
  let v = m.it()
  if v == 1 and k == 0: symexTarget("hit")
proc pAlias(k: int) =
  let c = cnt3
  let d = c
  if d() == 1 and k == 0: symexTarget("hit")
proc pOtherArgs(k: int) =
  let c = cntN
  let a = c(2)
  let b = c(3)
  if a == 0 and b == 1 and k == 0: symexTarget("hit")
proc pLocalArg(k: int) =
  var j = 2
  if k > 5: j = 3
  let c = cntN
  if c(j) == 0 and k == 0: symexTarget("hit")
proc pImpure(k: int) =
  ## the caller seeds the global: a read of its entry value taints the path
  gHits = 100
  let c = dirty
  let a = c()
  if a == 101 and gHits == 101 and k == 0: symexTarget("hit")
proc pImpureNeg(k: int) =
  gHits = 100
  let c = dirty
  let a = c()
  if a == 102 and k == 0: symexTarget("hit")

proc pFin(k: int) =
  gHits = 100
  let c = withFin
  if c() == 1 and k == 0: symexTarget("hit")
proc pFinNeg(k: int) =
  gHits = 100
  let c = withFin
  if c() == 2 and k == 0: symexTarget("hit")
proc pVar(k: int) =
  var c = cnt3
  if c() == 1 and k == 0: symexTarget("hit")

suite "W-40b: declined by name (W-40c; the pass and the alias are W-40d)":
  test "a call after a call that raised":
    pinDecline(pRaiseRecall, cv, feUnsupportedStmtKind, needle = "after a call that raised")
  test "a raise caught, no further call": discard pinExact(pRaiseCaught, cv, domain = small)
  test "a raise caught, unreachable": discard pinExact(pRaiseCaughtNeg, cv, domain = small)
  test "passed to a proc (exact since W-40d)":
    discard pinExact(pPassed, cv, domain = small)
  test "stored in a field (exact since W-40e)":
    discard pinExact(pField, cv, domain = small)
  test "aliased (exact since W-40d)":
    discard pinExact(pAlias, cv, domain = small)
  test "called with other arguments (exact since W-40f)":
    discard pinExact(pOtherArgs, cv, domain = small)
  test "called with a local (exact since W-40e)":
    discard pinExact(pLocalArg, cv, domain = small)
  test "an iterator that writes a global (exact since W-40g)":
    discard pinExact(pImpure, cv, domain = small)
  test "an iterator that writes a global, unreachable":
    discard pinExact(pImpureNeg, cv, domain = small)
  test "an iterator with a finally (exact since W-40g)":
    discard pinExact(pFin, cv, domain = small)
  test "an iterator with a finally, unreachable":
    discard pinExact(pFinNeg, cv, domain = small)
  test "a var binding":
    pinDecline(pVar, cv, feUnsupportedStmtKind, needle = "can be reassigned")
