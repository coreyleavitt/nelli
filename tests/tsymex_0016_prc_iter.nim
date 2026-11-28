## RFC-0016 PRC-ITER (W-40, W-39): the shapes of an inlined iterator, each
## pinned against the native run.
##
## Nim inlines a non-closure iterator at each `for`: the for-body replaces each
## `yield`, `break` in it leaves the whole expansion (a `finally` around the
## `yield` runs), `continue` resumes after the `yield`. A `return` is allowed
## only in a closure iterator, and ends the loop. A closure iterator used by
## explicit calls is a state machine object: declined by name.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/admission
import nelli/smt/errorkind
import ./s8cu_helpers

iterator caseIt(n: int): int {.inline.} =
  case n
  of 0: yield 10
  of 1:
    yield 11
    yield 12
  else: yield 99

iterator nestFor(n: int): int {.inline.} =
  for i in 0 ..< n:
    for j in 0 ..< 2:
      yield i * 10 + j

iterator tryIt(n: int): int {.inline.} =
  try:
    yield n
    yield n + 1
  finally:
    discard

iterator tryFin(r: var int): int {.inline.} =
  try:
    yield 1
    yield 2
  finally:
    r += 100

iterator pairsMut(s: var seq[int]): (int, var int) =
  for i in 0 ..< s.len:
    yield (i, s[i])

iterator elems(s: var seq[int]): var int =
  for i in 0 ..< s.len:
    yield s[i]

iterator retIt(n: int): int {.closure.} =
  var i = 0
  while i < 4:
    if i >= n: return
    yield i
    inc i

iterator retNested(n: int): int {.closure.} =
  for i in 0 ..< 3:
    for j in 0 ..< 3:
      if i * 3 + j >= n: return
      yield i * 3 + j

iterator retFin(r: var int): int {.closure.} =
  try:
    yield 1
    return
  finally:
    r += 100

iterator retDefer(r: var int): int {.closure.} =
  defer: r += 100
  yield 1
  yield 2

iterator retFirst(n: int): int {.closure.} =
  if n == 0: return
  yield n

iterator cl(): int {.closure.} =
  yield 1
  yield 2

const
  ys = cellKey(axConstruct, "for/inlineIter/yieldShape")
  fin = cellKey(axConstruct, "for/inlineIter/finallyOnJump")
  vt = cellKey(axConstruct, "for/inlineIter/varTuple")
  ret = cellKey(axConstruct, "for/closureIter/return")
  cv = cellKey(axConstruct, "for/closureIter/valueCall")
  cf = cellKey(axConstruct, "for/closureIter/finally")
  dd = cellKey(axConstruct, "for/dotdot/boundOnce")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1, 30])

proc pCase(k: int) =
  var s = 0
  for x in caseIt(k): s = s * 100 + x
  if s == 1112 and k == 1: symexTarget("hit")
proc pCaseNeg(k: int) =
  var s = 0
  for x in caseIt(k): s = s * 100 + x
  if s == 1213: symexTarget("hit")
proc pCaseElse(k: int) =
  var s = 0
  for x in caseIt(k):
    if x == 99: break
    s += 1
  if s == 0 and k == 7: symexTarget("hit")
proc pNestFor(k: int) =
  if k < 0 or k > 4: return
  var s = 0
  for x in nestFor(k): s += x
  if s == 22 and k == 2: symexTarget("hit")
proc pNestForBrk(k: int) =
  if k < 0 or k > 4: return
  var s = 0
  for x in nestFor(k):
    if x == 11: break
    s += x
  if s == 11 and k == 3: symexTarget("hit")
proc pNestForCont(k: int) =
  if k < 0 or k > 4: return
  var s = 0
  for x in nestFor(k):
    if x mod 2 == 1: continue
    s += x
  if s == 30 and k == 3: symexTarget("hit")
proc pTry(k: int) =
  if k < 0 or k > 4: return
  var s = 0
  for x in tryIt(k): s += x
  if s == 2 * k + 1 and k == 2: symexTarget("hit")
proc pTryFinBreak(k: int) =
  var r = 0
  for x in tryFin(r):
    if x == 1: break
  if r == 100 and k == 0: symexTarget("hit")
proc pTryFinBreakNeg(k: int) =
  var r = 0
  for x in tryFin(r):
    if x == 1: break
  if r == 0: symexTarget("hit")
proc pTryFinFull(k: int) =
  var r = 0
  for x in tryFin(r): discard x
  if r == 100 and k == 0: symexTarget("hit")
proc pTryFinCont(k: int) =
  var r = 0
  var n = 0
  for x in tryFin(r):
    inc n
    continue
  if r == 100 and n == 2 and k == 0: symexTarget("hit")
proc pPairsMut(k: int) =
  if k < 0 or k > 9: return
  var s = @[1, 2, 3]
  for (i, v) in pairsMut(s): v = v + k
  if s[2] == 8 and k == 5: symexTarget("hit")
proc pPairsMutNeg(k: int) =
  if k < 0 or k > 9: return
  var s = @[1, 2, 3]
  for (i, v) in pairsMut(s): v = v + k
  if s[2] == 9 and k == 5: symexTarget("hit")
proc pPairsMutIdx(k: int) =
  if k < 0 or k > 9: return
  var s = @[1, 2, 3]
  for (i, v) in pairsMut(s):
    if i == 1: v = k
  if s[1] == 7 and s[0] == 1 and s[2] == 3 and k == 7: symexTarget("hit")
proc pVarYield(k: int) =
  if k < 0 or k > 9: return
  var s = @[1, 2, 3]
  for x in elems(s): x = x + k
  if s[2] == 8 and s[0] == 6 and k == 5: symexTarget("hit")
proc pVarYieldNeg(k: int) =
  if k < 0 or k > 9: return
  var s = @[1, 2, 3]
  for x in elems(s): x = x + k
  if s[2] == 8 and s[0] == 1: symexTarget("hit")
proc pPairsMutAll(k: int) =
  var s = @[1, 2, 3]
  for (i, v) in pairsMut(s): v = 9
  if s == @[9, 9, 9] and k == 5: symexTarget("hit")
proc pPairsMutOne(k: int) =
  var s = @[1, 2, 3]
  for (i, v) in pairsMut(s):
    if i == 1: v = v + 1
  if s == @[1, 3, 3] and k == 5: symexTarget("hit")
proc pPairsMutNegAll(k: int) =
  var s = @[1, 2, 3]
  for (i, v) in pairsMut(s): v = 9
  if s[0] == 1 and k == 5: symexTarget("hit")
proc pReturn(k: int) =
  if k < 0 or k > 3: return
  var s = 0
  for x in retIt(k): s += x
  if s == 3 and k == 3: symexTarget("hit")
proc pReturnNeg(k: int) =
  if k < 0 or k > 3: return
  var s = 0
  for x in retIt(k): s += x
  if s == 3 and k == 2: symexTarget("hit")
proc pReturnAfter(k: int) =
  ## the code after the loop runs, once
  var c = 0
  for x in retIt(k): inc c
  inc c
  if c == 4 and k == 3: symexTarget("hit")
proc pReturnNested(k: int) =
  var s = 0
  for x in retNested(k): s += 1
  if s == 7 and k == 7: symexTarget("hit")
proc pReturnNestedNeg(k: int) =
  var s = 0
  for x in retNested(k): s += 1
  if s == 7 and k == 6: symexTarget("hit")
proc pReturnFin(k: int) =
  var r = 0
  for x in retFin(r): discard x
  if r == 100 and k == 0: symexTarget("hit")
proc pReturnFinBreak(k: int) =
  var r = 0
  for x in retFin(r): break
  if r == 100 and k == 0: symexTarget("hit")
proc pDeferBreak(k: int) =
  var r = 0
  for x in retDefer(r): break
  if r == 100 and k == 0: symexTarget("hit")
proc pReturnFirst(k: int) =
  var c = 0
  for x in retFirst(k): c += x
  if c == 0 and k == 0: symexTarget("hit")
proc pReturnFirstNeg(k: int) =
  var c = 0
  for x in retFirst(k): c += x
  if c == 0 and k == 1: symexTarget("hit")
proc pReturnBody(k: int) =
  ## a `return` in the for-body is the proc's own
  var c = 0
  for x in retIt(3):
    if x == k: return
    inc c
  if c == 3 and k == 6: symexTarget("hit")
proc pReturnBodyNeg(k: int) =
  var c = 0
  for x in retIt(3):
    if x == k: return
    inc c
  if k == 2 and c == 2: symexTarget("hit")
proc pClFor(k: int) =
  var s = 0
  for x in cl(): s += x
  if s == 3 and k == 0: symexTarget("hit")
proc pClCall(k: int) =
  var s = 0
  let c = cl
  while true:
    let v = c()
    if finished(c): break
    s += v
  if s == 3 and k == 0: symexTarget("hit")

type Box = object
  n: int
  s: seq[int]
proc wSetLen(k: int) =
  if k < 0 or k > 4: return
  var s = @[1, 2, 3]
  var n = 0
  for i in 0 ..< s.len:
    s.setLen(1)
    inc n
  if n == 3 and k == 1: symexTarget("hit")
proc wSetLenNeg(k: int) =
  if k < 0 or k > 4: return
  var s = @[1, 2, 3]
  var n = 0
  for i in 0 ..< s.len:
    s.setLen(1)
    inc n
  if n == 1 and k == 1: symexTarget("hit")
proc wField(k: int) =
  ## a field bound is a direct mapping: re-read each iteration
  if k < 0 or k > 4: return
  var b = Box(n: 3)
  var c = 0
  for i in 0 ..< b.n:
    b.n -= 1
    inc c
  if c == 2 and k == 1: symexTarget("hit")
proc wFieldNeg(k: int) =
  if k < 0 or k > 4: return
  var b = Box(n: 3)
  var c = 0
  for i in 0 ..< b.n:
    b.n -= 1
    inc c
  if c == 3 and k == 1: symexTarget("hit")
proc wLoBound(k: int) =
  ## a written lower bound that is a symbol aliases: `a` moves with the body
  if k < 0 or k > 4: return
  var a = 0
  var s = @[1, 2, 3]
  var c = 0
  for i in a ..< s.len:
    inc a
    inc c
  if c == 3 and k == 1: symexTarget("hit")

suite "PRC-ITER: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 530

suite "PRC-ITER: yield under case, for, try":
  test "case": discard pinExact(pCase, ys, domain = small)
  test "case, unreachable": discard pinExact(pCaseNeg, ys, domain = small)
  test "case else, break": discard pinExact(pCaseElse, ys, domain = small)
  test "nested for": discard pinExact(pNestFor, ys, domain = small)
  test "nested for, break": discard pinExact(pNestForBrk, ys, domain = small)
  test "nested for, continue": discard pinExact(pNestForCont, ys, domain = small)
  test "try": discard pinExact(pTry, ys, domain = small)

suite "PRC-ITER: a finally around a yield":
  test "break runs it": discard pinExact(pTryFinBreak, fin, domain = small)
  test "break runs it, unreachable": discard pinExact(pTryFinBreakNeg, fin, domain = small)
  test "full run": discard pinExact(pTryFinFull, fin, domain = small)
  test "continue": discard pinExact(pTryFinCont, fin, domain = small)

suite "PRC-ITER: a tuple yield of a var":
  test "write through": discard pinExact(pPairsMut, vt, domain = small)
  test "write through, unreachable": discard pinExact(pPairsMutNeg, vt, domain = small)
  test "one index": discard pinExact(pPairsMutIdx, vt, domain = sampled([0, 1, 7, 9]))
  test "every element": discard pinExact(pPairsMutAll, vt, domain = small)
  test "every element, an untouched one is not": discard pinExact(pPairsMutNegAll, vt, domain = small)
  test "read and write one": discard pinExact(pPairsMutOne, vt, domain = small)
  test "a single var yield": discard pinExact(pVarYield, vt, domain = small)
  test "a single var yield, unreachable": discard pinExact(pVarYieldNeg, vt, domain = small)

suite "PRC-ITER: return in a closure iterator":
  test "ends the loop": discard pinExact(pReturn, ret, domain = small)
  test "ends the loop, unreachable": discard pinExact(pReturnNeg, ret, domain = small)
  test "code after the loop": discard pinExact(pReturnAfter, ret, domain = small)
  test "out of nested loops": discard pinExact(pReturnNested, ret, domain = sampled([0, 6, 7, 8, 30, 99]))
  test "out of nested loops, unreachable": discard pinExact(pReturnNestedNeg, ret, domain = sampled([0, 6, 7, 8, 30, 99]))
  test "before the first yield": discard pinExact(pReturnFirst, ret, domain = small)
  test "before the first yield, unreachable": discard pinExact(pReturnFirstNeg, ret, domain = small)
  test "in the for-body is the proc's": discard pinExact(pReturnBody, ret, domain = small)
  test "in the for-body, unreachable": discard pinExact(pReturnBodyNeg, ret, domain = small)
  test "a closure iterator in a for": discard pinExact(pClFor, ret, domain = small)

suite "PRC-ITER: a closure iterator called":
  test "declined by name":
    pinDecline(pClCall, cv, feUnsupportedStmtKind, needle = "iterator value binding")
  test "a closure iterator with a finally, in a for, declines":
    pinDecline(pReturnFin, cf, feUnsupportedStmtKind, needle = "has a `finally`")
  test "a break over it declines (native: the finally never runs)":
    pinDecline(pReturnFinBreak, cf, feUnsupportedStmtKind, needle = "has a `finally`")

  test "a defer in a closure iterator declines like a finally":
    pinDecline(pDeferBreak, cf, feUnsupportedStmtKind, needle = "has a `finally`")

suite "PRC-ITER: a written non-symbol bound (W-39)":
  test "..< s.len, setLen": discard pinExact(wSetLen, dd, domain = small)
  test "..< s.len, setLen, unreachable": discard pinExact(wSetLenNeg, dd, domain = small)
  test "..< b.n, body shrinks b.n": discard pinExact(wField, dd, domain = small)
  test "..< b.n, unreachable": discard pinExact(wFieldNeg, dd, domain = small)
  test "a symbol lower bound moves": discard pinExact(wLoBound, dd, domain = small)
