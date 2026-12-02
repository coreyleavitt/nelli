## RFC-0016 W-40g: the resumable body of a closure iterator value
## (W-40f) takes a `case` and a nested `for` around a yield and a `try`
## around one. A call resumes at the yield the last call left, entering the
## `case` arm, the loops and the `try` that hold it without evaluating a
## selector, a guard or a start; the iterator's `finally` runs only when the
## body ends by itself (a yield leaves the expansion, which is not an end:
## the abandon flag, PRC-ITER-b). Every definite verdict is pinned against
## the compiled run on c and cpp (`pinExact`), each with a reachable and an
## unreachable twin. A global the iterator writes is seeded by the caller
## first (a read of its entry value taints the path `feGlobalHavoc`, which no
## unreachable twin stands on), so no shape depends on what an earlier test
## left in it.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/admission
import nelli/smt/errorkind
import ./s8cu_helpers

var gFin = 0
var gErr = 0

iterator casey(n: int): int {.closure.} =
  ## a `case` arm with two yields, an arm with none, a yield after the loop
  var i = 0
  while i < n:
    case i mod 3
    of 0: yield 10
    of 1:
      yield 20
      yield 21
    else: discard
    inc i
  yield -1
iterator caseRebound(m: int): int {.closure.} =
  ## resumed inside an arm: the selector is not read again
  case m
  of 1:
    yield 1
    yield 2
  else:
    yield 3
  yield 4
iterator grid(n: int): int {.closure.} =
  for i in 0 ..< n:
    for j in 0 ..< 2:
      yield i * 10 + j
iterator gridJump(n: int): int {.closure.} =
  ## `continue` and `break` in the loops around a yield, a yield after them
  for i in 0 .. n:
    if i == 1: continue
    for j in 1 .. 2:
      if j == 2 and i == 2: break
      yield i * 10 + j
  yield 99
iterator tried(): int {.closure.} =
  try:
    yield 1
    yield 2
  finally:
    inc gFin
  yield 3
iterator tryEx(n: int): int {.closure.} =
  try:
    yield 1
    if n > 5: raise newException(ValueError, "big")
    yield 2
  except ValueError:
    inc gErr
  yield 10
iterator bigBound(n: int): int {.closure.} =
  for j in 0 ..< n * 2:
    yield j

const
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1])

# ---- case
proc caseSeq(k: int) =
  let c = casey
  let a = c(4)
  let b = c(4)
  let d = c(4)
  let e = c(4)
  let f = c(4)
  if a == 10 and b == 20 and d == 21 and e == 10 and f == -1 and k == 0:
    symexTarget("hit")
proc caseSeqNeg(k: int) =
  let c = casey
  let a = c(4)
  let b = c(4)
  let d = c(4)
  if a == 10 and b == 20 and d == 20 and k == 0: symexTarget("hit")
proc caseEnd(k: int) =
  let c = casey
  discard c(4)
  discard c(4)
  discard c(4)
  discard c(4)
  discard c(4)
  let g = c(4)
  if g == 0 and finished(c) and k == 0: symexTarget("hit")
proc caseEndNeg(k: int) =
  let c = casey
  discard c(4)
  discard c(4)
  discard c(4)
  discard c(4)
  discard c(4)
  let g = c(4)
  if g == 0 and not finished(c) and k == 0: symexTarget("hit")
proc caseRes(k: int) =
  ## the second call's formal selects the other arm, but the call resumes
  ## inside the first
  let c = caseRebound
  let a = c(1)
  let b = c(5)
  let d = c(5)
  if a == 1 and b == 2 and d == 4 and k == 0: symexTarget("hit")
proc caseResNeg(k: int) =
  let c = caseRebound
  let a = c(1)
  let b = c(5)
  if a == 1 and b == 3 and k == 0: symexTarget("hit")
proc caseElse(k: int) =
  let c = caseRebound
  let a = c(5)
  let b = c(1)
  if a == 3 and b == 4 and k == 0: symexTarget("hit")
proc caseElseNeg(k: int) =
  let c = caseRebound
  let a = c(5)
  let b = c(1)
  if a == 3 and b == 2 and k == 0: symexTarget("hit")
proc caseSym(k: int) =
  if k < 0 or k > 20: return
  let c = casey
  let a = c(k)
  let b = c(k)
  if a == 10 and b == 20 and k == 2: symexTarget("hit")
proc caseSymNeg(k: int) =
  ## `k == 1` yields 10 then ends the loop: the second call is -1
  if k < 0 or k > 20: return
  let c = casey
  let a = c(k)
  let b = c(k)
  if a == 10 and b == 20 and k == 1: symexTarget("hit")

suite "W-40g: a case around a yield":
  test "resumed into an arm": discard pinExact(caseSeq, cv, domain = small)
  test "resumed into an arm, unreachable": discard pinExact(caseSeqNeg, cv, domain = small)
  test "the loop and the yield after it": discard pinExact(caseEnd, cv, domain = small)
  test "the loop and the yield after it, unreachable": discard pinExact(caseEndNeg, cv, domain = small)
  test "the selector is not read again": discard pinExact(caseRes, cv, domain = small)
  test "the selector is not read again, unreachable": discard pinExact(caseResNeg, cv, domain = small)
  test "the else arm": discard pinExact(caseElse, cv, domain = small)
  test "the else arm, unreachable": discard pinExact(caseElseNeg, cv, domain = small)
  test "symbolic argument": discard pinExact(caseSym, cv, domain = small)
  test "symbolic argument, unreachable": discard pinExact(caseSymNeg, cv, domain = small)

# ---- nested for
proc gridSeq(k: int) =
  let c = grid
  let a = c(2)
  let b = c(2)
  let d = c(2)
  let e = c(2)
  let f = c(2)
  if a == 0 and b == 1 and d == 10 and e == 11 and f == 0 and finished(c) and
     k == 0: symexTarget("hit")
proc gridSeqNeg(k: int) =
  let c = grid
  let a = c(2)
  let b = c(2)
  let d = c(2)
  if a == 0 and b == 1 and d == 11 and k == 0: symexTarget("hit")
proc gridRebound(k: int) =
  ## the outer bound is read by every test: `c(1)` ends it after row 0
  let c = grid
  let a = c(2)
  let b = c(2)
  let d = c(1)
  if a == 0 and b == 1 and d == 0 and finished(c) and k == 0: symexTarget("hit")
proc gridReboundNeg(k: int) =
  let c = grid
  let a = c(2)
  let b = c(2)
  let d = c(1)
  if a == 0 and b == 1 and d == 10 and k == 0: symexTarget("hit")
proc jumpSeq(k: int) =
  let c = gridJump
  let a = c(2)
  let b = c(2)
  let d = c(2)
  let e = c(2)
  let f = c(2)
  if a == 1 and b == 2 and d == 21 and e == 99 and f == 0 and finished(c) and
     k == 0: symexTarget("hit")
proc jumpSeqNeg(k: int) =
  let c = gridJump
  let a = c(2)
  let b = c(2)
  let d = c(2)
  if a == 1 and b == 2 and d == 11 and k == 0: symexTarget("hit")
proc gridSym(k: int) =
  if k < 0 or k > 5: return
  let c = grid
  let a = c(k)
  let b = c(k)
  let d = c(k)
  if a == 0 and b == 1 and d == 10 and k == 3: symexTarget("hit")
proc gridSymNeg(k: int) =
  if k < 0 or k > 5: return
  let c = grid
  let a = c(k)
  let b = c(k)
  let d = c(k)
  if a == 0 and b == 1 and d == 10 and k == 1: symexTarget("hit")
proc bigB(k: int) =
  ## not resumable (the bound is copied once): a pure body replays (W-40b)
  let c = bigBound
  let a = c(3)
  let b = c(3)
  if a == 0 and b == 1 and k == 0: symexTarget("hit")
proc bigBNeg(k: int) =
  let c = bigBound
  let a = c(3)
  let b = c(3)
  if a == 0 and b == 2 and k == 0: symexTarget("hit")

suite "W-40g: a nested for around a yield":
  test "rows and columns": discard pinExact(gridSeq, cv, domain = small)
  test "rows and columns, unreachable": discard pinExact(gridSeqNeg, cv, domain = small)
  test "the outer bound is a rebound formal": discard pinExact(gridRebound, cv, domain = small)
  test "the outer bound, unreachable": discard pinExact(gridReboundNeg, cv, domain = small)
  test "continue and break around a yield": discard pinExact(jumpSeq, cv, domain = small)
  test "continue and break, unreachable": discard pinExact(jumpSeqNeg, cv, domain = small)
  test "symbolic bound": discard pinExact(gridSym, cv, domain = small)
  test "symbolic bound, unreachable": discard pinExact(gridSymNeg, cv, domain = small)
  test "a computed bound replays": discard pinExact(bigB, cv, domain = small)
  test "a computed bound replays, unreachable": discard pinExact(bigBNeg, cv, domain = small)

# ---- try
proc tryFin(k: int) =
  ## the `finally` runs only when the body ends by itself
  gFin = 100
  let g0 = gFin
  let c = tried
  let a = c()
  let b = c()
  let g1 = gFin
  let d = c()
  if a == 1 and b == 2 and g1 == g0 and d == 3 and gFin == g0 + 1 and k == 0:
    symexTarget("hit")
proc tryFinNeg(k: int) =
  ## a yield is no end: the `finally` has not run after two calls
  gFin = 100
  let g0 = gFin
  let c = tried
  discard c()
  discard c()
  if gFin == g0 + 1 and k == 0: symexTarget("hit")
proc tryFinNeg2(k: int) =
  gFin = 100
  let g0 = gFin
  let c = tried
  discard c()
  discard c()
  discard c()
  if gFin == g0 + 2 and k == 0: symexTarget("hit")
proc tryFinStep(k: int) =
  ## the call that ends the `try` runs the `finally` before the next yield
  gFin = 100
  let g0 = gFin
  let c = tried
  discard c()
  let b = c()
  let d = c()
  if b == 2 and d == 3 and gFin == g0 + 1 and k == 0: symexTarget("hit")
proc tryCaught(k: int) =
  gErr = 100   # seeded: the handler's `inc` reads the entry value
  ## a raise after the first yield, caught by the handler, resumes at the
  ## yield after it
  if k < 0 or k > 20: return
  let c = tryEx
  let a = c(0)
  let b = c(k)
  if a == 1 and b == 10 and k == 9: symexTarget("hit")
proc tryCaughtNeg(k: int) =
  gErr = 100   # seeded: the handler's `inc` reads the entry value
  if k < 0 or k > 20: return
  let c = tryEx
  let a = c(0)
  let b = c(k)
  if a == 1 and b == 2 and k == 9: symexTarget("hit")
proc tryNotRaised(k: int) =
  gErr = 100   # seeded: the handler's `inc` reads the entry value
  if k < 0 or k > 20: return
  let c = tryEx
  let a = c(0)
  let b = c(k)
  let d = c(k)
  if a == 1 and b == 2 and d == 10 and k == 3: symexTarget("hit")
proc tryNotRaisedNeg(k: int) =
  gErr = 100   # seeded: the handler's `inc` reads the entry value
  if k < 0 or k > 20: return
  let c = tryEx
  let a = c(0)
  let b = c(k)
  let d = c(k)
  if a == 1 and b == 2 and d == 10 and k == 9: symexTarget("hit")
proc tryHandlerRuns(k: int) =
  gErr = 100
  let e0 = gErr
  let c = tryEx
  discard c(0)
  discard c(7)
  if gErr == e0 + 1 and k == 0: symexTarget("hit")
proc tryHandlerRunsNeg(k: int) =
  gErr = 100
  let e0 = gErr
  let c = tryEx
  discard c(0)
  discard c(2)
  if gErr == e0 + 1 and k == 0: symexTarget("hit")

suite "W-40g: a try around a yield":
  test "the finally runs at the natural end": discard pinExact(tryFin, cv, domain = small)
  test "the finally, not at a yield": discard pinExact(tryFinNeg, cv, domain = small)
  test "the finally, once": discard pinExact(tryFinNeg2, cv, domain = small)
  test "the finally before the next yield": discard pinExact(tryFinStep, cv, domain = small)
  test "a raise caught after a yield": discard pinExact(tryCaught, cv, domain = small)
  test "a raise caught, unreachable": discard pinExact(tryCaughtNeg, cv, domain = small)
  test "no raise": discard pinExact(tryNotRaised, cv, domain = small)
  test "no raise, unreachable": discard pinExact(tryNotRaisedNeg, cv, domain = small)
  test "the handler runs": discard pinExact(tryHandlerRuns, cv, domain = small)
  test "the handler, unreachable": discard pinExact(tryHandlerRunsNeg, cv, domain = small)

suite "W-40g: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 698
