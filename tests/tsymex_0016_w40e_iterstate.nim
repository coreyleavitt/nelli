## RFC-0016 W-40e: a closure iterator value in a field of a local object, one
## that takes arguments (the first call's are the iterator's, kept in cells),
## and one bound inside a callee (cells that cannot be re-entered). Every
## definite verdict is pinned against the compiled run on c and cpp
## (`pinExact`: a witness replayed natively, or an `sxUnsat` run over the
## generated domain), each with a reachable and an unreachable twin. A value
## captured and an object that escapes are exact since W-40h
## (`tsymex_0016_w40h_iterval`); a recursive binder stays declined by name
## (W-40i); a call with other arguments is exact since W-40f
## (`tsymex_0016_w40f_resumable`), and an impure iterator's global read since
## W-40g (the route proof routes a closure iterator type).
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
var gHits = 0
iterator impure(): int {.closure.} =
  inc gHits
  yield gHits
  yield gHits + 1

type
  Mach = object
    it: iterator(): int
  MachK = object
    it: iterator(): int
    k: int
  MachA = object
    it: iterator(n: int): int
  MachTwo = object
    a: iterator(): int
    b: iterator(): int

const
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1])

# ---- a field of a local object
proc fOne(k: int) =
  var m = Mach(it: cnt3)
  if m.it() == 1 and k == 0: symexTarget("hit")
proc fOneNeg(k: int) =
  var m = Mach(it: cnt3)
  if m.it() == 2 and k == 0: symexTarget("hit")
proc fTwo(k: int) =
  var m = Mach(it: cnt3)
  let a = m.it()
  let b = m.it()
  if a == 1 and b == 2 and k == 0: symexTarget("hit")
proc fTwoNeg(k: int) =
  var m = Mach(it: cnt3)
  let a = m.it()
  let b = m.it()
  if a == 1 and b == 1 and k == 0: symexTarget("hit")
proc fOther(k: int) =
  var m = MachK(it: cnt3, k: k)
  let v = m.it()
  if v + m.k == 4 and k == 3: symexTarget("hit")
proc fOtherNeg(k: int) =
  var m = MachK(it: cnt3, k: k)
  let v = m.it()
  if v + m.k == 4 and k == 2: symexTarget("hit")
proc fOtherWrite(k: int) =
  var m = MachK(it: cnt3, k: 0)
  m.k = k
  let a = m.it()
  let b = m.it()
  if a + b + m.k == 7 and k == 4: symexTarget("hit")
proc fOtherWriteNeg(k: int) =
  var m = MachK(it: cnt3, k: 0)
  m.k = k
  let a = m.it()
  let b = m.it()
  if a + b + m.k == 7 and k == 3: symexTarget("hit")
proc fDrain(k: int) =
  var m = Mach(it: cnt3)
  var s = 0
  while true:
    let v = m.it()
    if finished(m.it): break
    s += v
  if s == 6 and k == 0: symexTarget("hit")
proc fDrainNeg(k: int) =
  var m = Mach(it: cnt3)
  var s = 0
  while true:
    let v = m.it()
    if finished(m.it): break
    s += v
  if s == 5 and k == 0: symexTarget("hit")
proc fDefault(k: int) =
  var m = Mach(it: cnt3)
  for _ in 0 ..< 4: discard m.it()
  if finished(m.it) and m.it() == 0 and k == 0: symexTarget("hit")
proc fDefaultNeg(k: int) =
  var m = Mach(it: cnt3)
  for _ in 0 ..< 3: discard m.it()
  if finished(m.it) and k == 0: symexTarget("hit")
proc fBranch(k: int) =
  var m = Mach(it: cnt3)
  if k > 2: discard m.it()
  let v = m.it()
  if v == 2 and k == 4: symexTarget("hit")
proc fBranchNeg(k: int) =
  var m = Mach(it: cnt3)
  if k > 2: discard m.it()
  let v = m.it()
  if v == 2 and k == 1: symexTarget("hit")
proc fBranchNot(k: int) =
  var m = Mach(it: cnt3)
  if k > 2: discard m.it()
  let v = m.it()
  if v == 1 and k == 1: symexTarget("hit")
proc fBound(k: int) =
  ## the field holds the value `c` names: one state under two names
  let c = cnt3
  discard c()
  var m = Mach(it: c)
  if m.it() == 2 and c() == 3 and k == 0: symexTarget("hit")
proc fBoundNeg(k: int) =
  let c = cnt3
  discard c()
  var m = Mach(it: c)
  if m.it() == 2 and c() == 2 and k == 0: symexTarget("hit")
proc fTwoFields(k: int) =
  var m = MachTwo(a: cnt3, b: cnt3)
  discard m.a()
  discard m.a()
  if m.a() == 3 and m.b() == 1 and k == 0: symexTarget("hit")
proc fTwoFieldsNeg(k: int) =
  var m = MachTwo(a: cnt3, b: cnt3)
  discard m.a()
  discard m.a()
  if m.a() == 3 and m.b() == 3 and k == 0: symexTarget("hit")
proc fTwoObjects(k: int) =
  var m1 = Mach(it: cnt3)
  var m2 = Mach(it: cnt3)
  discard m1.it()
  discard m1.it()
  if m1.it() == 3 and m2.it() == 1 and k == 0: symexTarget("hit")
proc fTwoObjectsNeg(k: int) =
  var m1 = Mach(it: cnt3)
  var m2 = Mach(it: cnt3)
  discard m1.it()
  discard m1.it()
  if m1.it() == 3 and m2.it() == 3 and k == 0: symexTarget("hit")
proc fLoop(k: int) =
  ## a fresh object per trip: a fresh state
  var s = 0
  for _ in 0 ..< 3:
    var m = Mach(it: cnt3)
    discard m.it()
    s += m.it()
  if s == 6 and k == 0: symexTarget("hit")
proc fLoopNeg(k: int) =
  var s = 0
  for _ in 0 ..< 3:
    var m = Mach(it: cnt3)
    discard m.it()
    s += m.it()
  if s == 9 and k == 0: symexTarget("hit")
proc fSymArgs(k: int) =
  var m = MachA(it: pair)
  let k2 = k
  let a = m.it(k)
  let b = m.it(k2)
  if a == k and b == k + 1 and k == 3: symexTarget("hit")
proc fSymArgsNeg(k: int) =
  var m = MachA(it: pair)
  let k2 = k
  let a = m.it(k)
  let b = m.it(k2)
  if a == k and b == k + 2 and k == 3: symexTarget("hit")

proc fieldCallee(k: int): int =
  var m = Mach(it: cnt3)
  discard m.it()
  m.it() + k
proc fInCallee(k: int) =
  if fieldCallee(k) == 6 and k == 4: symexTarget("hit")
proc fInCalleeNeg(k: int) =
  if fieldCallee(k) == 6 and k == 3: symexTarget("hit")

suite "W-40e: a field of a local object":
  test "one call": discard pinExact(fOne, cv, domain = small)
  test "one call, unreachable": discard pinExact(fOneNeg, cv, domain = small)
  test "two calls in order": discard pinExact(fTwo, cv, domain = small)
  test "two calls, unreachable": discard pinExact(fTwoNeg, cv, domain = small)
  test "a plain field beside it": discard pinExact(fOther, cv, domain = small)
  test "a plain field, unreachable": discard pinExact(fOtherNeg, cv, domain = small)
  test "a plain field written": discard pinExact(fOtherWrite, cv, domain = small)
  test "a plain field written, unreachable": discard pinExact(fOtherWriteNeg, cv, domain = small)
  test "drained, finished": discard pinExact(fDrain, cv, domain = small)
  test "drained, unreachable": discard pinExact(fDrainNeg, cv, domain = small)
  test "defaults after the end": discard pinExact(fDefault, cv, domain = small)
  test "not finished one call early, unreachable": discard pinExact(fDefaultNeg, cv, domain = small)
  test "a call on a symbolic branch": discard pinExact(fBranch, cv, domain = small)
  test "the branch, unreachable": discard pinExact(fBranchNeg, cv, domain = small)
  test "the branch not taken": discard pinExact(fBranchNot, cv, domain = small)
  test "a field of a bound value shares its state": discard pinExact(fBound, cv, domain = small)
  test "shared state, unreachable": discard pinExact(fBoundNeg, cv, domain = small)
  test "two fields, two states": discard pinExact(fTwoFields, cv, domain = small)
  test "two fields, unreachable": discard pinExact(fTwoFieldsNeg, cv, domain = small)
  test "two objects, two states": discard pinExact(fTwoObjects, cv, domain = small)
  test "two objects, unreachable": discard pinExact(fTwoObjectsNeg, cv, domain = small)
  test "a fresh object per trip": discard pinExact(fLoop, cv, domain = small)
  test "a fresh object per trip, unreachable": discard pinExact(fLoopNeg, cv, domain = small)
  test "arguments in a field": discard pinExact(fSymArgs, cv, domain = small)
  test "arguments in a field, unreachable": discard pinExact(fSymArgsNeg, cv, domain = small)
  test "bound in a callee": discard pinExact(fInCallee, cv, domain = small)
  test "bound in a callee, unreachable": discard pinExact(fInCalleeNeg, cv, domain = small)

# ---- the first call's arguments are the iterator's
proc aSame(k: int) =
  ## the same values by different texts: exact
  let c = cntN
  let a = c(3)
  let b = c(1 + 2)
  let d = c(3)
  if a + b + d == 3 and finished(c) == false and k == 0: symexTarget("hit")
proc aSameNeg(k: int) =
  let c = cntN
  let a = c(3)
  let b = c(1 + 2)
  let d = c(3)
  if a + b + d == 4 and k == 0: symexTarget("hit")
proc aDiff(k: int) =
  let c = cntN
  let a = c(3)
  let b = c(4)
  if a == 0 and b == 1 and k == 0: symexTarget("hit")
proc aDiffSym(k: int) =
  ## differs only when `k != 3`: a hit on the equal path is exact
  let c = cntN
  let a = c(3)
  let b = c(k)
  if a == 0 and b == 1 and k == 3: symexTarget("hit")
proc aLocal(k: int) =
  if k < 0 or k > 100: return
  let c = pair
  let n = k
  let a = c(n)
  let b = c(k)
  if a == 3 and b == 4 and k == 3: symexTarget("hit")
proc aLocalNeg(k: int) =
  if k < 0 or k > 100: return
  let c = pair
  let n = k
  let a = c(n)
  let b = c(k)
  if a == 3 and b == 3 and k == 3: symexTarget("hit")
proc callArg(c: iterator(n: int): int): int = c(2)
proc callTwice(c: iterator(n: int): int, x: int): int = c(x) + c(x)
proc aPassed(k: int) =
  let c = cntN
  if callArg(c) == 0 and k == 0: symexTarget("hit")
proc aPassedAfter(k: int) =
  let c = cntN
  discard callArg(c)
  if c(2) == 1 and k == 0: symexTarget("hit")
proc aPassedAfterNeg(k: int) =
  let c = cntN
  discard callArg(c)
  if c(2) == 2 and k == 0: symexTarget("hit")
proc aPassedSym(k: int) =
  if k < 0 or k > 100: return
  let c = pair
  if callTwice(c, k) == 2 * k + 1 and k == 4: symexTarget("hit")
proc aPassedSymNeg(k: int) =
  if k < 0 or k > 100: return
  let c = pair
  if callTwice(c, k) == 2 * k + 2 and k == 4: symexTarget("hit")
proc aFresh(k: int) =
  if callArg(cntN) == 0 and k == 0: symexTarget("hit")
proc aFreshNeg(k: int) =
  if callArg(cntN) == 1 and k == 0: symexTarget("hit")

suite "W-40e: a closure iterator that takes arguments":
  test "the same values by other texts": discard pinExact(aSame, cv, domain = small)
  test "the same values, unreachable": discard pinExact(aSameNeg, cv, domain = small)
  test "different values (exact since W-40f: the body is resumable)":
    discard pinExact(aDiff, cv, domain = small)
  test "values that differ on another path only": discard pinExact(aDiffSym, cv, domain = small)
  test "a local as the first argument": discard pinExact(aLocal, cv, domain = small)
  test "a local, unreachable": discard pinExact(aLocalNeg, cv, domain = small)
  test "passed on, the callee gives the arguments": discard pinExact(aPassed, cv, domain = small)
  test "passed on, then called again": discard pinExact(aPassedAfter, cv, domain = small)
  test "passed on, called again, unreachable": discard pinExact(aPassedAfterNeg, cv, domain = small)
  test "passed on with a symbolic argument": discard pinExact(aPassedSym, cv, domain = small)
  test "symbolic, unreachable": discard pinExact(aPassedSymNeg, cv, domain = small)
  test "a fresh iterator passed on": discard pinExact(aFresh, cv, domain = small)
  test "a fresh iterator, unreachable": discard pinExact(aFreshNeg, cv, domain = small)

# ---- bound inside a callee and passed on
proc drain(c: iterator(): int): int =
  var s = 0
  while true:
    let v = c()
    if finished(c): break
    s += v
  s
proc pullTwo(c: iterator(): int) =
  discard c()
  discard c()
proc boundMid(k: int): int =
  let c = cnt3
  pullTwo(c)
  drain(c) + k
proc cBound(k: int) =
  if boundMid(k) == 5 and k == 2: symexTarget("hit")
proc cBoundNeg(k: int) =
  if boundMid(k) == 5 and k == 3: symexTarget("hit")
proc cTwice(k: int) =
  ## the callee is entered twice: a fresh state each time
  if boundMid(k) + boundMid(0) == 6 and k == 1: symexTarget("hit")
proc cTwiceNeg(k: int) =
  if boundMid(k) + boundMid(0) == 7 and k == 1: symexTarget("hit")
proc boundFresh(k: int): int = drain(cnt3) + k
proc cFresh(k: int) =
  if boundFresh(k) == 6 and k == 0: symexTarget("hit")
proc cFreshNeg(k: int) =
  if boundFresh(k) == 7 and k == 0: symexTarget("hit")

suite "W-40e: bound inside a callee":
  test "bound in a callee, passed on": discard pinExact(cBound, cv, domain = small)
  test "bound in a callee, unreachable": discard pinExact(cBoundNeg, cv, domain = small)
  test "the callee entered twice": discard pinExact(cTwice, cv, domain = small)
  test "entered twice, unreachable": discard pinExact(cTwiceNeg, cv, domain = small)
  test "a fresh value passed on inside a callee": discard pinExact(cFresh, cv, domain = small)
  test "a fresh value, unreachable": discard pinExact(cFreshNeg, cv, domain = small)

# ---- declined by name (W-40f)
proc takeMach(m: Mach): int = 0
proc dBare(k: int) =
  var m = Mach(it: cnt3)
  discard takeMach(m)
  if m.it() == 1 and k == 0: symexTarget("hit")
proc dCopy(k: int) =
  var m = Mach(it: cnt3)
  let m2 = m
  if m2.it() == 1 and k == 0: symexTarget("hit")
proc dAlias(k: int) =
  var m = Mach(it: cnt3)
  let d = m.it
  if d() == 1 and k == 0: symexTarget("hit")
proc dReassign(k: int) =
  var m = Mach(it: cnt3)
  m.it = cnt3
  if m.it() == 1 and k == 0: symexTarget("hit")
proc dCapture(k: int) =
  let c = cnt3
  proc inner(): int = c()
  if inner() == 1 and k == 0: symexTarget("hit")
proc rec(c: iterator(): int, d: int): int =
  if d == 0: c() else: rec(c, d - 1)
proc recBinder(k: int, d: int): int =
  let c = cnt3
  if d > 0: discard recBinder(k, d - 1)
  rec(c, 1) + c()
proc dRecursive(k: int) =
  if recBinder(k, 1) == 3 and k == 0: symexTarget("hit")
proc dImpure(k: int) =
  ## the caller seeds the global: a read of its entry value taints the path
  gHits = 100
  let c = impure
  let a = c()
  if a == 101 and gHits == 101 and k == 0: symexTarget("hit")
proc dImpureNeg(k: int) =
  gHits = 100
  let c = impure
  let a = c()
  if a == 102 and k == 0: symexTarget("hit")

suite "W-40e: declined by name (W-40f)":
  test "the object passed on (exact since W-40h)":
    discard pinExact(dBare, cv, domain = small)
  test "the object copied (exact since W-40h)":
    discard pinExact(dCopy, cv, domain = small)
  test "the field aliased (exact since W-40h)":
    discard pinExact(dAlias, cv, domain = small)
  test "the field reassigned (exact since W-40h)":
    discard pinExact(dReassign, cv, domain = small)
  test "captured (exact since W-40h)":
    discard pinExact(dCapture, cv, domain = small)
  test "bound in a routine that can recurse":
    pinDecline(dRecursive, cv, feUnsupportedStmtKind, needle = "can recurse")
  test "an impure iterator (exact since W-40g)":
    discard pinExact(dImpure, cv, domain = small)
  test "an impure iterator, unreachable":
    discard pinExact(dImpureNeg, cv, domain = small)

suite "W-40e: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 624
