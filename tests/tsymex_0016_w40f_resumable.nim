## RFC-0016 W-40f: a closure iterator value with a resumable body. Its
## locals are state cells and each call resumes the body at the yield the
## last call left (not a replay from the top), so a call whose arguments
## differ from the first call's (native rebinds the formals while the locals
## persist) and an iterator whose locals persist across calls are exact.
## Every definite verdict is pinned against the compiled run on c and cpp
## (`pinExact`), each with a reachable and an unreachable twin. An iterator
## that reads a global still declines by name: the body resumes, but the
## route proof (RFC-0005 S8cs) opens every global for a value of a closure
## iterator type (`feGlobalRouteUnproved`); a value captured by a closure,
## an object that escapes, a recursive binder, a `try` around a yield and an
## iterator declared inside a routine stay declined by name (W-40g).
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
iterator pair(a: int): int {.closure.} =
  yield a
  yield a + 1
iterator twoLocals(n: int): int {.closure.} =
  var i = 0
  var acc = 100
  while i < n:
    acc += i
    yield acc
    inc i
iterator branchy(n: int): int {.closure.} =
  ## a yield under an `if` inside a `while`, another after it
  var i = 0
  while i < n:
    if i mod 2 == 0:
      yield i * 10
    else:
      yield i
    inc i
  yield -1
var gHits = 0
iterator impure(): int {.closure.} =
  inc gHits
  yield gHits
  yield gHits + 1
iterator accum(): int {.closure.} =
  var s = 0
  s += gHits
  yield s
  s += gHits
  yield s
var gFin = 0
iterator withFinally(): int {.closure.} =
  try:
    yield 1
    yield 2
  finally:
    inc gFin
proc mk(k: int): iterator(): int =
  var base = k
  return iterator(): int {.closure.} =
    yield base
    inc base
    yield base

type
  Mach = object
    it: iterator(): int
  MachA = object
    it: iterator(n: int): int

const
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1])

# ---- (d) a call whose arguments differ from the first call's
proc dTwo(k: int) =
  let c = cntN
  let a = c(3)
  let b = c(4)
  if a == 0 and b == 1 and k == 0: symexTarget("hit")
proc dTwoNeg(k: int) =
  let c = cntN
  let a = c(3)
  let b = c(4)
  if a == 0 and b == 2 and k == 0: symexTarget("hit")
proc dEnd(k: int) =
  ## the loop guard reads the rebound formal: `c(1)` ends it at `i == 2`
  let c = cntN
  discard c(3)
  discard c(4)
  let d = c(1)
  if d == 0 and finished(c) and k == 0: symexTarget("hit")
proc dEndNeg(k: int) =
  let c = cntN
  discard c(3)
  discard c(4)
  let d = c(1)
  if d == 0 and not finished(c) and k == 0: symexTarget("hit")
proc dPair(k: int) =
  let p = pair
  let a = p(5)
  let b = p(7)
  if a == 5 and b == 8 and k == 0: symexTarget("hit")
proc dPairNeg(k: int) =
  let p = pair
  let a = p(5)
  let b = p(7)
  if a == 5 and b == 6 and k == 0: symexTarget("hit")
proc dSym(k: int) =
  if k < 0 or k > 50: return
  let c = cntN
  let a = c(k)
  let b = c(k + 1)
  if a == 0 and b == 1 and k == 2: symexTarget("hit")
proc dSymNeg(k: int) =
  ## `c(0)` yields nothing and ends the iterator; `c(1)` after is the default
  if k < 0 or k > 50: return
  let c = cntN
  let a = c(k)
  let b = c(k + 1)
  if a == 0 and b == 1 and k == 0: symexTarget("hit")
proc dExpr(k: int) =
  ## an argument that is an expression, evaluated on each call
  if k < 0 or k > 50: return
  let c = pair
  let a = c(k * 2)
  let b = c(k * 2 + 5)
  if a == 2 * k and b == 2 * k + 6 and k == 1: symexTarget("hit")
proc dExprNeg(k: int) =
  if k < 0 or k > 50: return
  let c = pair
  let a = c(k * 2)
  let b = c(k * 2 + 5)
  if a == 2 * k and b == 2 * k + 1 and k == 1: symexTarget("hit")
proc callDiff(c: iterator(n: int): int, x: int): int = c(x) + c(x + 1)
proc dPassed(k: int) =
  if k < 0 or k > 50: return
  let c = pair
  if callDiff(c, k) == 2 * k + 2 and k == 3: symexTarget("hit")
proc dPassedNeg(k: int) =
  if k < 0 or k > 50: return
  let c = pair
  if callDiff(c, k) == 2 * k + 1 and k == 3: symexTarget("hit")
proc dField(k: int) =
  var m = MachA(it: pair)
  let a = m.it(k)
  let b = m.it(k + 1)
  if a == k and b == k + 2 and k == 3: symexTarget("hit")
proc dFieldNeg(k: int) =
  var m = MachA(it: pair)
  let a = m.it(k)
  let b = m.it(k + 1)
  if a == k and b == k + 1 and k == 3: symexTarget("hit")
proc dBranchy(k: int) =
  ## resumed into a `while`, an `if` arm and after the loop
  let c = branchy
  let a = c(3)
  let b = c(3)
  let d = c(3)
  let e = c(3)
  let f = c(3)
  if a == 0 and b == 1 and d == 20 and e == -1 and f == 0 and finished(c) and
     k == 0: symexTarget("hit")
proc dBranchyNeg(k: int) =
  let c = branchy
  let a = c(3)
  let b = c(3)
  let d = c(3)
  let e = c(3)
  if a == 0 and b == 1 and d == 20 and e == 0 and k == 0: symexTarget("hit")
proc dBranchyRebound(k: int) =
  ## the second call's `n` ends the loop early: the yield after it is next
  let c = branchy
  let a = c(3)
  let b = c(1)
  if a == 0 and b == -1 and k == 0: symexTarget("hit")
proc dBranchyReboundNeg(k: int) =
  let c = branchy
  let a = c(3)
  let b = c(1)
  if a == 0 and b == 1 and k == 0: symexTarget("hit")

suite "W-40f (d): arguments that differ between calls":
  test "the second call's argument": discard pinExact(dTwo, cv, domain = small)
  test "the second call's argument, unreachable": discard pinExact(dTwoNeg, cv, domain = small)
  test "a rebound formal ends the loop": discard pinExact(dEnd, cv, domain = small)
  test "a rebound formal ends the loop, unreachable": discard pinExact(dEndNeg, cv, domain = small)
  test "the formal read by a later yield": discard pinExact(dPair, cv, domain = small)
  test "a later yield, unreachable": discard pinExact(dPairNeg, cv, domain = small)
  test "symbolic arguments": discard pinExact(dSym, cv, domain = small)
  test "symbolic arguments, unreachable": discard pinExact(dSymNeg, cv, domain = small)
  test "an expression argument": discard pinExact(dExpr, cv, domain = small)
  test "an expression argument, unreachable": discard pinExact(dExprNeg, cv, domain = small)
  test "a callee calls with other arguments": discard pinExact(dPassed, cv, domain = small)
  test "a callee, unreachable": discard pinExact(dPassedNeg, cv, domain = small)
  test "a field called with other arguments": discard pinExact(dField, cv, domain = small)
  test "a field, unreachable": discard pinExact(dFieldNeg, cv, domain = small)
  test "resumed into a while and an if": discard pinExact(dBranchy, cv, domain = small)
  test "resumed into a while and an if, unreachable": discard pinExact(dBranchyNeg, cv, domain = small)
  test "a rebound formal ends a loop a yield sits in": discard pinExact(dBranchyRebound, cv, domain = small)
  test "ends a loop, unreachable": discard pinExact(dBranchyReboundNeg, cv, domain = small)

# ---- (e) the locals persist across calls; an impure iterator (a global) declines by name
proc eImpure(k: int) =
  gHits = 0
  let c = impure
  let a = c()
  let b = c()
  if a == 1 and b == 2 and gHits == 1 and k == 0: symexTarget("hit")
proc eTwo(k: int) =
  ## two values of one impure iterator interleaved
  gHits = 0
  let c = impure
  let d = impure
  let a = c()
  let b = d()
  let e = c()
  if a == 1 and b == 2 and e == 3 and gHits == 2 and k == 0: symexTarget("hit")
proc eLocals(k: int) =
  let c = twoLocals
  let a = c(3)
  let b = c(3)
  let d = c(2)
  if a == 100 and b == 101 and d == 0 and finished(c) and k == 0: symexTarget("hit")
proc eLocalsNeg(k: int) =
  let c = twoLocals
  let a = c(3)
  let b = c(3)
  let d = c(2)
  if a == 100 and b == 101 and d == 103 and k == 0: symexTarget("hit")
proc eCallerWrites(k: int) =
  ## the caller writes the global between calls: the local keeps the old sum
  gHits = 1
  let c = accum
  let a = c()
  gHits = 10
  let b = c()
  if a == 1 and b == 11 and k == 0: symexTarget("hit")
proc eField(k: int) =
  gHits = 0
  var m = Mach(it: impure)
  let a = m.it()
  let b = m.it()
  if a == 1 and b == 2 and k == 0: symexTarget("hit")
proc pullOne(c: iterator(): int): int = c()
proc ePassed(k: int) =
  gHits = 0
  let c = impure
  let a = pullOne(c)
  let b = c()
  if a == 1 and b == 2 and k == 0: symexTarget("hit")

suite "W-40f (e): the locals persist; a global read declines by name":
  test "two locals persist": discard pinExact(eLocals, cv, domain = small)
  test "two locals persist, unreachable": discard pinExact(eLocalsNeg, cv, domain = small)
  test "a global written once (W-40g)":
    pinDecline(eImpure, cv, feGlobalRouteUnproved, needle = "gHits")
  test "two values interleaved (W-40g)":
    pinDecline(eTwo, cv, feGlobalRouteUnproved, needle = "gHits")
  test "the caller writes the global between calls (W-40g)":
    pinDecline(eCallerWrites, cv, feGlobalRouteUnproved, needle = "gHits")
  test "impure in a field (W-40g)":
    pinDecline(eField, cv, feGlobalRouteUnproved, needle = "gHits")
  test "impure passed on (W-40g)":
    pinDecline(ePassed, cv, feGlobalRouteUnproved, needle = "gHits")

# ---- declined by name (W-40g)
proc takeMach(m: Mach): int = 0
proc gBare(k: int) =
  var m = Mach(it: cnt3)
  discard takeMach(m)
  if m.it() == 1 and k == 0: symexTarget("hit")
proc gCapture(k: int) =
  let c = cnt3
  proc inner(): int = c()
  if inner() == 1 and k == 0: symexTarget("hit")
proc rec(c: iterator(): int, d: int): int =
  if d == 0: c() else: rec(c, d - 1)
proc recBinder(k: int, d: int): int =
  let c = cnt3
  if d > 0: discard recBinder(k, d - 1)
  rec(c, 1) + c()
proc gRecursive(k: int) =
  if recBinder(k, 1) == 3 and k == 0: symexTarget("hit")
proc gTry(k: int) =
  let c = withFinally
  if c() == 1 and k == 0: symexTarget("hit")
proc gNested(k: int) =
  let c = mk(k)
  if c() == 4 and k == 4: symexTarget("hit")

suite "W-40f: declined by name (W-40g)":
  test "the object passed on":
    pinDecline(gBare, cv, feUnsupportedStmtKind, needle = "copied, passed")
  test "captured by a closure":
    pinDecline(gCapture, cv, feUnsupportedOp)
  test "bound in a routine that can recurse":
    pinDecline(gRecursive, cv, feUnsupportedStmtKind, needle = "can recurse")
  test "a try around a yield":
    pinDecline(gTry, cv, feUnsupportedStmtKind, needle = "TryStmt")
  test "an iterator declared inside a routine":
    pinDecline(gNested, cv, feUnsupportedOp)

suite "W-40f: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 670
