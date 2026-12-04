## RFC-0016 W-40h: the closure iterator value shapes W-40g left declined.
## A yield under a `for` whose bound is computed resumes (the bound is a
## cell, copied once as native copies it); an object holding an iterator
## that is copied, passed by value or whose field is aliased shares the one
## state (a copy of a closure shares its environment); a field or a `var`
## reassigned a fresh iterator is a fresh state; a value captured by a
## nested proc is the one state; an iterator declared inside the routine
## that binds it reads the routine's own locals. Every definite verdict is
## pinned against the compiled run on c and cpp (`pinExact`), each with a
## reachable and an unreachable twin. What stays declined is named in row
## W-40j (was W-40i) and pinned at the end of this file by its kind.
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
var gHits = 0
iterator dbl(n: int): int {.closure.} =
  ## impure (so not replayable) with a computed bound
  inc gHits
  for i in 0 ..< n * 2:
    yield i
iterator span(n: int): int {.closure.} =
  ## a computed start and bound, inclusive
  inc gHits
  for i in n + 1 .. n + 2:
    yield i
  yield -5

type
  Mach = object
    it: iterator(): int
  MachK = object
    it: iterator(): int
    k: int

const
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1])

# ---- a computed `for` bound: one cell, copied once
proc bComp(k: int) =
  gHits = 100
  let c = dbl
  let a = c(1)
  let b = c(5)
  let d = c(5)
  if a == 0 and b == 1 and d == 0 and finished(c) and gHits == 101 and
     k == 0: symexTarget("hit")
proc bCompNeg(k: int) =
  ## the bound is not read again: a rebound formal does not extend it
  gHits = 100
  let c = dbl
  discard c(1)
  discard c(5)
  let d = c(5)
  if d == 2 and k == 0: symexTarget("hit")
proc bSym(k: int) =
  gHits = 100
  let c = dbl
  let a = c(k)
  let b = c(0)
  if a == 0 and b == 1 and not finished(c) and k == 3: symexTarget("hit")
proc bSymNeg(k: int) =
  gHits = 100
  let c = dbl
  discard c(k)
  discard c(9)
  discard c(9)
  if not finished(c) and k == 1: symexTarget("hit")
proc bSpan(k: int) =
  gHits = 100
  let c = span
  let a = c(k)
  let b = c(50)
  let d = c(50)
  if a == k + 1 and b == k + 2 and d == -5 and k == 2: symexTarget("hit")
proc bSpanNeg(k: int) =
  gHits = 100
  let c = span
  discard c(k)
  let b = c(50)
  if b == 52 and k == 2: symexTarget("hit")

suite "W-40h: a computed for bound":
  test "copied once": discard pinExact(bComp, cv, domain = small)
  test "copied once, unreachable": discard pinExact(bCompNeg, cv, domain = small)
  test "symbolic": discard pinExact(bSym, cv, domain = small)
  test "symbolic, unreachable": discard pinExact(bSymNeg, cv, domain = small)
  test "a computed start": discard pinExact(bSpan, cv, domain = small)
  test "a computed start, unreachable": discard pinExact(bSpanNeg, cv, domain = small)

# ---- an object holding an iterator, copied, passed or aliased
proc useMach(m: Mach): int = m.it()
proc useMachK(m: MachK): int = m.it() + m.k
proc oCopy(k: int) =
  var m = Mach(it: cnt3)
  let m2 = m
  discard m.it()
  if m2.it() == 2 and m.it() == 3 and k == 0: symexTarget("hit")
proc oCopyNeg(k: int) =
  var m = Mach(it: cnt3)
  let m2 = m
  discard m.it()
  if m2.it() == 1 and k == 0: symexTarget("hit")
proc oCopyVar(k: int) =
  var m = Mach(it: cnt3)
  var m2 = m
  discard m2.it()
  if m.it() == 2 and k == 0: symexTarget("hit")
proc oCopyVarNeg(k: int) =
  var m = Mach(it: cnt3)
  var m2 = m
  discard m2.it()
  if m.it() == 1 and k == 0: symexTarget("hit")
proc oAlias(k: int) =
  var m = Mach(it: cnt3)
  let d = m.it
  discard d()
  if m.it() == 2 and d() == 3 and k == 0: symexTarget("hit")
proc oAliasNeg(k: int) =
  var m = Mach(it: cnt3)
  let d = m.it
  discard d()
  if m.it() == 1 and k == 0: symexTarget("hit")
proc oPass(k: int) =
  var m = Mach(it: cnt3)
  let a = useMach(m)
  if a == 1 and m.it() == 2 and useMach(m) == 3 and k == 0: symexTarget("hit")
proc oPassNeg(k: int) =
  var m = Mach(it: cnt3)
  discard useMach(m)
  if m.it() == 1 and k == 0: symexTarget("hit")
proc oPassField(k: int) =
  var m = MachK(it: cnt3, k: k)
  discard m.it()
  if useMachK(m) == 7 and k == 5: symexTarget("hit")
proc oPassFieldNeg(k: int) =
  var m = MachK(it: cnt3, k: k)
  discard m.it()
  if useMachK(m) == k + 1: symexTarget("hit")

suite "W-40h: an object copied, passed or aliased":
  test "copied by a let": discard pinExact(oCopy, cv, domain = small)
  test "copied by a let, unreachable": discard pinExact(oCopyNeg, cv, domain = small)
  test "copied by a var": discard pinExact(oCopyVar, cv, domain = small)
  test "copied by a var, unreachable": discard pinExact(oCopyVarNeg, cv, domain = small)
  test "the field aliased": discard pinExact(oAlias, cv, domain = small)
  test "the field aliased, unreachable": discard pinExact(oAliasNeg, cv, domain = small)
  test "passed by value": discard pinExact(oPass, cv, domain = small)
  test "passed by value, unreachable": discard pinExact(oPassNeg, cv, domain = small)
  test "passed with a plain field": discard pinExact(oPassField, cv, domain = small)
  test "passed with a plain field, unreachable": discard pinExact(oPassFieldNeg, cv, domain = small)

# ---- reassigned: a fresh value is a fresh state
proc rField(k: int) =
  var m = Mach(it: cnt3)
  discard m.it()
  m.it = cnt3
  if m.it() == 1 and m.it() == 2 and k == 0: symexTarget("hit")
proc rFieldNeg(k: int) =
  var m = Mach(it: cnt3)
  discard m.it()
  m.it = cnt3
  if m.it() == 2 and k == 0: symexTarget("hit")
proc rAfterCopy(k: int) =
  var m = Mach(it: cnt3)
  discard m.it()
  let m2 = m
  m.it = cnt3
  if m.it() == 1 and m2.it() == 2 and k == 0: symexTarget("hit")
proc rAfterCopyNeg(k: int) =
  var m = Mach(it: cnt3)
  discard m.it()
  let m2 = m
  m.it = cnt3
  if m2.it() == 1 and k == 0: symexTarget("hit")
proc rVar(k: int) =
  var c = cnt3
  discard c()
  c = cnt3
  if c() == 1 and k == 0: symexTarget("hit")
proc rVarNeg(k: int) =
  var c = cnt3
  discard c()
  c = cnt3
  if c() == 2 and k == 0: symexTarget("hit")
proc rVarNoReassign(k: int) =
  var c = cnt3
  discard c()
  if c() == 2 and k == 0: symexTarget("hit")
proc rVarNoReassignNeg(k: int) =
  var c = cnt3
  discard c()
  if c() == 1 and k == 0: symexTarget("hit")
proc rObj(k: int) =
  var m = Mach(it: cnt3)
  discard m.it()
  var m2 = Mach(it: cnt3)
  m2 = m
  if m2.it() == 2 and m.it() == 3 and k == 0: symexTarget("hit")
proc rObjNeg(k: int) =
  var m = Mach(it: cnt3)
  discard m.it()
  var m2 = Mach(it: cnt3)
  m2 = m
  if m2.it() == 1 and k == 0: symexTarget("hit")

suite "W-40h: reassigned":
  test "a field reassigned": discard pinExact(rField, cv, domain = small)
  test "a field reassigned, unreachable": discard pinExact(rFieldNeg, cv, domain = small)
  test "reassigned after a copy": discard pinExact(rAfterCopy, cv, domain = small)
  test "reassigned after a copy, unreachable": discard pinExact(rAfterCopyNeg, cv, domain = small)
  test "a var reassigned": discard pinExact(rVar, cv, domain = small)
  test "a var reassigned, unreachable": discard pinExact(rVarNeg, cv, domain = small)
  test "a var never reassigned": discard pinExact(rVarNoReassign, cv, domain = small)
  test "a var never reassigned, unreachable": discard pinExact(rVarNoReassignNeg, cv, domain = small)
  test "an object assigned": discard pinExact(rObj, cv, domain = small)
  test "an object assigned, unreachable": discard pinExact(rObjNeg, cv, domain = small)

# ---- captured by a nested proc
proc cCap(k: int) =
  let c = cnt3
  proc inner(): int = c()
  discard c()
  if inner() == 2 and c() == 3 and k == 0: symexTarget("hit")
proc cCapNeg(k: int) =
  let c = cnt3
  proc inner(): int = c()
  discard c()
  if inner() == 1 and k == 0: symexTarget("hit")

suite "W-40h: captured by a nested proc":
  test "the one state": discard pinExact(cCap, cv, domain = small)
  test "the one state, unreachable": discard pinExact(cCapNeg, cv, domain = small)

# ---- an iterator declared inside the routine that binds it
proc nLocal(k: int) =
  var base = k
  iterator it(): int {.closure.} =
    yield base
    inc base
    yield base
  let c = it
  let a = c()
  base = 10
  let b = c()
  if a == k and b == 11 and base == 11 and k == 2: symexTarget("hit")
proc nLocalNeg(k: int) =
  var base = k
  iterator it(): int {.closure.} =
    yield base
    inc base
    yield base
  let c = it
  discard c()
  base = 10
  let b = c()
  if b == k + 1 and k == 2: symexTarget("hit")

suite "W-40h: an iterator declared inside the routine":
  test "reads the routine's locals": discard pinExact(nLocal, cv, domain = small)
  test "reads the routine's locals, unreachable": discard pinExact(nLocalNeg, cv, domain = small)

# ---- declined by name (W-40j; the var formal is exact since W-40i)
proc rec(c: iterator(): int, d: int): int =
  if d == 0: c() else: rec(c, d - 1)
proc recBinder(k: int, d: int): int =
  let c = cnt3
  if d > 0: discard recBinder(k, d - 1)
  rec(c, 1) + c()
proc pRec(k: int) =
  ## native: each frame has its own state, `recBinder(0, 1) == 3`
  if recBinder(k, 1) == 3 and k == 0: symexTarget("hit")
proc pBranch(k: int) =
  ## native: the reassignment on one path only (a fresh state there)
  var m = Mach(it: cnt3)
  discard m.it()
  if k == 0: m.it = cnt3
  if m.it() == 1 and k == 0: symexTarget("hit")
proc mk(k: int): iterator(): int =
  var base = k
  return iterator(): int {.closure.} =
    yield base
    inc base
    yield base
proc pFactory(k: int) =
  let c = mk(k)
  if c() == 4 and k == 4: symexTarget("hit")
proc drainOne(c: iterator(): int): int = c()
proc pLocalPassed(k: int) =
  var base = k
  iterator it(): int {.closure.} =
    yield base
  let c = it
  if drainOne(c) == 0 and k == 0: symexTarget("hit")
proc bump(m: var Mach): int = m.it()
proc pVarFormal(k: int) =
  var m = Mach(it: cnt3)
  if bump(m) == 1 and k == 0: symexTarget("hit")

suite "W-40h: an object passed to a var formal (exact since W-40i)":
  test "the callee advances the caller's state":
    ## the formal's `m` is passed by address (`nnkHiddenAddr`): the callee
    ## holds the caller's object (`tsymex_0016_w40i_iterval` pins the twins)
    discard pinExact(pVarFormal, cv, domain = small)

suite "W-40h: declined by name (W-40j)":
  test "bound in a routine that can recurse":
    pinDecline(pRec, cv, feUnsupportedStmtKind, needle = "can recurse")
  test "reassigned on one path":
    pinDecline(pBranch, cv, feUnsupportedStmtKind,
               needle = "other than by a statement of the list")
  test "returned by a factory routine":
    pinDecline(pFactory, cv, feUnsupportedOp)
  test "declared inside a routine, passed on":
    pinDecline(pLocalPassed, cv, feUnsupportedStmtKind,
               needle = "declared inside a routine")

suite "W-40h: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 685
