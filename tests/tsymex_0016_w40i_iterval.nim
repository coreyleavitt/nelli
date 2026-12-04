## RFC-0016 W-40i: two of the closure iterator shapes W-40h left declined.
## (1) An object holding an iterator, passed to a `var` formal: the callee
## holds the caller's object by address, so its `m.it()` advances the very
## state the caller reads next, and its writes to the object's other fields
## land on the caller's (the walker's `var` write-back). (2) A `yield` under
## a `for` over a seq, a string or an array, in a resumable body: the
## position and the length (read once, at the loop's entry) are cells kept
## between calls, the element is read from the live container at each step
## (a global the caller changes between calls is read as changed), and a
## length that changed ends the next step in `AssertionDefect`, as
## `system.items` / `pairs` do. Every definite verdict is pinned against the
## compiled run on c and cpp (`pinExact`), each with a reachable and an
## unreachable twin. What stays declined is named in row W-40j and pinned at
## the end of this file by its kind.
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

type
  Mach = object
    it: iterator(): int
  MachK = object
    it: iterator(): int
    k: int

const
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1])

# ---- (1) an object passed to a `var` formal
proc bump(m: var Mach): int = m.it()
proc bumpK(m: var MachK): int =
  inc m.k
  m.it()
proc bumpTwice(m: var Mach): int =
  ## the formal passed on to another `var` formal
  bump(m) + bump(m)

proc vA(k: int) =
  var m = Mach(it: cnt3)
  let a = bump(m)
  let b = bump(m)
  if a == 1 and b == 2 and m.it() == 3 and not finished(m.it) and k == 0:
    symexTarget("hit")
proc vANeg(k: int) =
  var m = Mach(it: cnt3)
  discard bump(m)
  if bump(m) == 1 and k == 0: symexTarget("hit")
proc vB(k: int) =
  ## the callee's write to a plain field lands on the caller's object
  var m = MachK(it: cnt3, k: k)
  discard bumpK(m)
  if bumpK(m) == 2 and m.k == 7 and k == 5: symexTarget("hit")
proc vBNeg(k: int) =
  var m = MachK(it: cnt3, k: k)
  discard bumpK(m)
  if bumpK(m) == 2 and m.k == k + 1: symexTarget("hit")
proc vC(k: int) =
  var m = Mach(it: cnt3)
  if bumpTwice(m) == 3 and m.it() == 3 and k == 1: symexTarget("hit")
proc vCNeg(k: int) =
  var m = Mach(it: cnt3)
  if bumpTwice(m) == 3 and m.it() == 1 and k == 1: symexTarget("hit")

suite "W-40i: an object passed to a var formal":
  test "the callee advances the caller's state":
    discard pinExact(vA, cv, domain = small)
  test "the callee advances the caller's state, unreachable":
    discard pinExact(vANeg, cv, domain = small)
  test "a plain field written back":
    discard pinExact(vB, cv, domain = small)
  test "a plain field written back, unreachable":
    discard pinExact(vBNeg, cv, domain = small)
  test "passed on to another var formal":
    discard pinExact(vC, cv, domain = small)
  test "passed on to another var formal, unreachable":
    discard pinExact(vCNeg, cv, domain = small)

# ---- (2) a yield under a `for` over a seq, a string or an array
var gHits = 0
var gS = @[10, 20, 30]
var gStr = "ab"
iterator overG(): int {.closure.} =
  ## impure: neither replayable nor resumable before W-40i
  inc gHits
  for x in gS: yield x
  yield -1
iterator overL(n: int): int {.closure.} =
  ## a local seq computed from the formal on the first call only
  inc gHits
  var s = @[n, n + 1]
  for x in s:
    yield x
    yield x * 2
iterator overP(): int {.closure.} =
  inc gHits
  for i, x in gS: yield i * 100 + x
iterator overStr(): int {.closure.} =
  inc gHits
  for ch in gStr: yield ord(ch)
iterator overA(): int {.closure.} =
  inc gHits
  let a = [7, 8]
  for x in a: yield x
iterator overCont(): int {.closure.} =
  ## a `continue` in the for-body steps to the next element
  inc gHits
  for x in gS:
    if x == 20: continue
    yield x

proc sG(k: int) =
  ## the element is read from the live seq at each step
  gHits = 0
  gS = @[10, 20, 30]
  let c = overG
  let a = c()
  gS[1] = k
  let b = c()
  let d = c()
  let e = c()
  discard c()
  if a == 10 and b == k and d == 30 and e == -1 and finished(c) and
     gHits == 1 and k == 4: symexTarget("hit")
proc sGNeg(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gS = @[10, 20, 30]
  let c = overG
  discard c()
  gS[1] = k
  if c() == 20 and k == 4: symexTarget("hit")
proc sL(k: int) =
  ## a later call's argument does not recompute the local seq
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  let c = overL
  let a = c(k)
  let b = c(0)
  let d = c(0)
  if a == k and b == 2 * k and d == k + 1 and k == 3: symexTarget("hit")
proc sLNeg(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  let c = overL
  discard c(k)
  discard c(0)
  if c(0) == 1 and k == 3: symexTarget("hit")
proc sLen(k: int) =
  ## a length changed between two calls: the next step's assert raises
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gS = @[10, 20, 30]
  let c = overG
  discard c()
  if k == 2: gS.add 40
  discard c()
proc sLenNeg(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gS = @[10, 20, 30]
  let c = overG
  discard c()
  if k == 2: gS[0] = 40
  discard c()
proc sP(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gS = @[10, k, 30]
  let c = overP
  discard c()
  if c() == 100 + k and k == 6: symexTarget("hit")
proc sPNeg(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gS = @[10, k, 30]
  let c = overP
  discard c()
  if c() == k and k == 6: symexTarget("hit")
proc sStr(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gStr = "ab"
  let c = overStr
  let a = c()
  if c() == 98 and a == 97 and k == 1: symexTarget("hit")
proc sStrNeg(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gStr = "ab"
  let c = overStr
  discard c()
  if c() == 97 and k == 1: symexTarget("hit")
proc sA(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  let c = overA
  let a = c()
  let b = c()
  discard c()
  if a == 7 and b == 8 and finished(c) and k == 2: symexTarget("hit")
proc sANeg(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  let c = overA
  discard c()
  discard c()
  if not finished(c) and c() == 0 and k == 2: symexTarget("hit")
proc sCont(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gS = @[10, 20, k]
  let c = overCont
  discard c()
  if c() == k and k == 3: symexTarget("hit")
proc sContNeg(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  gS = @[10, 20, k]
  let c = overCont
  discard c()
  if c() == 20 and k == 3: symexTarget("hit")

suite "W-40i: a yield under a for over a seq, a string or an array":
  test "a global seq read live": discard pinExact(sG, cv, domain = small)
  test "a global seq read live, unreachable": discard pinExact(sGNeg, cv, domain = small)
  test "a local seq kept": discard pinExact(sL, cv, domain = small)
  test "a local seq kept, unreachable": discard pinExact(sLNeg, cv, domain = small)
  test "a length changed between calls":
    discard pinExact(sLen, cv, target = tRaisedExn("AssertionDefect"),
                     domain = small)
  test "a length changed between calls, unreachable":
    discard pinExact(sLenNeg, cv, target = tRaisedExn("AssertionDefect"),
                     domain = small)
  test "pairs": discard pinExact(sP, cv, domain = small)
  test "pairs, unreachable": discard pinExact(sPNeg, cv, domain = small)
  test "a string": discard pinExact(sStr, cv, domain = small)
  test "a string, unreachable": discard pinExact(sStrNeg, cv, domain = small)
  test "an array": discard pinExact(sA, cv, domain = small)
  test "an array, unreachable": discard pinExact(sANeg, cv, domain = small)
  test "a continue": discard pinExact(sCont, cv, domain = small)
  test "a continue, unreachable": discard pinExact(sContNeg, cv, domain = small)

# ---- declined by name (W-40j)
proc reset(m: var Mach): int =
  m.it = cnt3
  m.it()
proc dReset(k: int) =
  ## native: the callee's fresh iterator is the caller's from then on
  var m = Mach(it: cnt3)
  discard m.it()
  if reset(m) == 1 and m.it() == 2 and k == 0: symexTarget("hit")
iterator inner2(): int =
  yield 1
  yield 2
iterator overUser(): int {.closure.} =
  inc gHits
  for x in inner2(): yield x
proc dUser(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  let c = overUser
  discard c()
  if c() == 2 and k == 0: symexTarget("hit")
proc mkSeq(): seq[int] = @[1, 2]
iterator overCall(): int {.closure.} =
  inc gHits
  for x in mkSeq(): yield x
proc dCall(k: int) =
  gHits = 0   # `inc gHits` at high(int) would raise: not this pin's path
  let c = overCall
  discard c()
  if c() == 2 and k == 0: symexTarget("hit")

suite "W-40i: declined by name (W-40j)":
  test "a var formal's iterator field reassigned by the callee":
    pinDecline(dReset, cv, feUnsupportedStmtKind,
               needle = "other than by a statement of the list")
  test "a for over a user iterator":
    pinDecline(dUser, cv, feUnsupportedStmtKind,
               needle = "a `for` over neither a counting range")
  test "a for over a computed seq":
    pinDecline(dCall, cv, feUnsupportedStmtKind,
               needle = "a `for` over neither a counting range")

suite "W-40i: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 735
