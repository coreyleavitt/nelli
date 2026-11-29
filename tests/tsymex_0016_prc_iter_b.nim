## RFC-0016 PRC-ITER-b (W-40c, W-40b): a closure iterator the compiled code
## calls rather than inlines.
##
## A `for` over a closure iterator calls it once per element: a for-body that
## leaves the loop (`break`, a routine `return`, a labelled `break`, a raise)
## abandons the iterator, and its `finally` never runs (probed on c and cpp:
## the same). It runs when the iterator ends (the loop's own end, the
## iterator's own `return` or raise). Each shape is pinned against the
## compiled run.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/admission
import nelli/smt/errorkind
import ./s8cu_helpers

iterator finIt(r: var int): int {.closure.} =
  try:
    yield 1
    yield 2
    yield 3
  finally:
    r += 100

iterator finN(n: int; r: var int): int {.closure.} =
  var i = 0
  try:
    while i < n:
      yield i
      inc i
  finally:
    r += 100

iterator finTwice(r: var int): int {.closure.} =
  try:
    try:
      yield 1
      yield 2
    finally:
      r += 10
  finally:
    r += 100

iterator finRaise(r: var int): int {.closure.} =
  try:
    yield 1
    raise newException(ValueError, "x")
  finally:
    r += 100

iterator finRet(r: var int): int {.closure.} =
  try:
    yield 1
    return
  finally:
    r += 100

const
  cf = cellKey(axConstruct, "for/closureIter/finally")
  small = sampled([0, 1, 2, 3, 4, 5, 6, -1, 30])

proc pFull(k: int) =
  var r = 0
  var s = 0
  for x in finIt(r): s += x
  if r == 100 and s == 6 and k == 0: symexTarget("hit")
proc pFullNeg(k: int) =
  var r = 0
  for x in finIt(r): discard x
  if r == 0 and k == 0: symexTarget("hit")
proc pBreak(k: int) =
  var r = 0
  var s = 0
  for x in finIt(r):
    if x == 2: break
    s += x
  if r == 0 and s == 1 and k == 0: symexTarget("hit")
proc pBreakNeg(k: int) =
  var r = 0
  for x in finIt(r):
    if x == 2: break
  if r == 100 and k == 0: symexTarget("hit")
proc pBreakSym(k: int) =
  var r = 0
  var s = 0
  for x in finIt(r):
    if x == k: break
    s += x
  if r == 0 and s == 3 and k == 3: symexTarget("hit")
proc pBreakSymFull(k: int) =
  var r = 0
  var s = 0
  for x in finIt(r):
    if x == k: break
    s += x
  if r == 100 and s == 6 and k == 5: symexTarget("hit")
proc pBreakSymMiss(k: int) =
  var r = 0
  for x in finIt(r):
    if x == k: break
  if r == 100 and k == 2: symexTarget("hit")
proc pContinue(k: int) =
  var r = 0
  var n = 0
  for x in finIt(r):
    inc n
    if x >= 1: continue
    inc n
  if r == 100 and n == 4 and k == 0: symexTarget("hit")
proc inner(k: int; r: var int): int =
  for x in finIt(r):
    if x == k: return x
  -1
proc pRoutineReturn(k: int) =
  var r = 0
  let v = inner(k, r)
  if r == 0 and v == 2 and k == 2: symexTarget("hit")
proc pRoutineReturnFull(k: int) =
  var r = 0
  let v = inner(k, r)
  if r == 100 and v == -1 and k == 7: symexTarget("hit")
proc pRoutineReturnNeg(k: int) =
  var r = 0
  let v = inner(k, r)
  if r == 100 and v == 2 and k == 2: symexTarget("hit")
proc pRaiseBody(k: int) =
  var r = 0
  try:
    for x in finIt(r):
      if x == k: raise newException(ValueError, "b")
  except ValueError: discard
  if r == 0 and k == 2: symexTarget("hit")
proc pRaiseBodyNeg(k: int) =
  var r = 0
  try:
    for x in finIt(r):
      if x == k: raise newException(ValueError, "b")
  except ValueError: discard
  if r == 100 and k == 2: symexTarget("hit")
proc pRaiseBodyMiss(k: int) =
  var r = 0
  try:
    for x in finIt(r):
      if x == k: raise newException(ValueError, "b")
  except ValueError: discard
  if r == 100 and k == 7: symexTarget("hit")
proc pRaiseIter(k: int) =
  var r = 0
  try:
    for x in finRaise(r): discard x
  except ValueError: discard
  if r == 100 and k == 0: symexTarget("hit")
proc pRaiseIterNeg(k: int) =
  var r = 0
  try:
    for x in finRaise(r): discard x
  except ValueError: discard
  if r == 0 and k == 0: symexTarget("hit")
proc pOwnReturn(k: int) =
  var r = 0
  for x in finRet(r): discard x
  if r == 100 and k == 0: symexTarget("hit")
proc pOwnReturnBreak(k: int) =
  var r = 0
  for x in finRet(r): break
  if r == 0 and k == 0: symexTarget("hit")
proc pTwice(k: int) =
  var r = 0
  for x in finTwice(r): discard x
  if r == 110 and k == 0: symexTarget("hit")
proc pTwiceBreak(k: int) =
  var r = 0
  for x in finTwice(r):
    if x == 1: break
  if r == 0 and k == 0: symexTarget("hit")
proc pSymN(k: int) =
  if k < 0 or k > 4: return
  var r = 0
  for x in finN(k, r):
    if x == 2: break
  if r == 0 and k == 4: symexTarget("hit")
proc pSymNShort(k: int) =
  if k < 0 or k > 4: return
  var r = 0
  for x in finN(k, r):
    if x == 2: break
  if r == 100 and k == 2: symexTarget("hit")
proc pSymNEmpty(k: int) =
  if k < 0 or k > 4: return
  var r = 0
  for x in finN(k, r): discard x
  if r == 100 and k == 0: symexTarget("hit")
proc pNested(k: int) =
  var r1 = 0
  var r2 = 0
  for x in finIt(r1):
    for y in finIt(r2):
      break
  if r1 == 100 and r2 == 0 and k == 0: symexTarget("hit")
proc pNestedOuterBreak(k: int) =
  var r1 = 0
  var r2 = 0
  for x in finIt(r1):
    for y in finIt(r2):
      if y == 2: break
    break
  if r1 == 0 and r2 == 0 and k == 0: symexTarget("hit")
proc pNestedBothAbandoned(k: int) =
  var r1 = 0
  var r2 = 0
  block b:
    for x in finIt(r1):
      for y in finIt(r2):
        break b
  if r1 == 0 and r2 == 0 and k == 0: symexTarget("hit")
proc pLabelled(k: int) =
  var r = 0
  block b:
    for x in finIt(r):
      if x == 2: break b
  if r == 0 and k == 0: symexTarget("hit")
proc pBodyFinally(k: int) =
  ## the for-body's own `finally` is the caller's: it runs on a break
  var r = 0
  var c = 0
  for x in finIt(r):
    try:
      if x == 2: break
    finally:
      inc c
  if r == 0 and c == 2 and k == 0: symexTarget("hit")
proc pAgain(k: int) =
  ## the same iterator again after an abandoned one: a fresh one
  var r = 0
  for x in finIt(r): break
  for x in finIt(r): discard x
  if r == 100 and k == 0: symexTarget("hit")
proc pAgainNeg(k: int) =
  var r = 0
  for x in finIt(r): break
  for x in finIt(r): discard x
  if r == 200 and k == 0: symexTarget("hit")

suite "PRC-ITER-b: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 550

suite "PRC-ITER-b: a closure iterator's finally, a for over it":
  test "full run": discard pinExact(pFull, cf, domain = small)
  test "full run, unreachable": discard pinExact(pFullNeg, cf, domain = small)
  test "break abandons it": discard pinExact(pBreak, cf, domain = small)
  test "break abandons it, unreachable": discard pinExact(pBreakNeg, cf, domain = small)
  test "break on a symbolic element": discard pinExact(pBreakSym, cf, domain = small)
  test "break never taken: runs": discard pinExact(pBreakSymFull, cf, domain = small)
  test "break never taken, unreachable": discard pinExact(pBreakSymMiss, cf, domain = small)
  test "continue: runs": discard pinExact(pContinue, cf, domain = small)
  test "routine return in the body": discard pinExact(pRoutineReturn, cf, domain = small)
  test "routine return, loop not left": discard pinExact(pRoutineReturnFull, cf, domain = sampled([2, 7]))
  test "routine return, unreachable": discard pinExact(pRoutineReturnNeg, cf, domain = small)
  test "raise in the body": discard pinExact(pRaiseBody, cf, domain = small)
  test "raise in the body, unreachable": discard pinExact(pRaiseBodyNeg, cf, domain = small)
  test "raise never taken: runs": discard pinExact(pRaiseBodyMiss, cf, domain = sampled([2, 7]))
  test "raise in the iterator runs it": discard pinExact(pRaiseIter, cf, domain = small)
  test "raise in the iterator, unreachable": discard pinExact(pRaiseIterNeg, cf, domain = small)
  test "the iterator's own return runs it": discard pinExact(pOwnReturn, cf, domain = small)
  test "own return, body break": discard pinExact(pOwnReturnBreak, cf, domain = small)
  test "two finallys, full": discard pinExact(pTwice, cf, domain = small)
  test "two finallys, break": discard pinExact(pTwiceBreak, cf, domain = small)
  test "symbolic count, break": discard pinExact(pSymN, cf, domain = small)
  test "symbolic count, ends first": discard pinExact(pSymNShort, cf, domain = small)
  test "symbolic count, empty": discard pinExact(pSymNEmpty, cf, domain = small)
  test "nested, inner break": discard pinExact(pNested, cf, domain = small)
  test "nested, both break": discard pinExact(pNestedOuterBreak, cf, domain = small)
  test "nested, labelled break out of both": discard pinExact(pNestedBothAbandoned, cf, domain = small)
  test "labelled break": discard pinExact(pLabelled, cf, domain = small)
  test "the for-body's own finally runs": discard pinExact(pBodyFinally, cf, domain = small)
  test "a fresh iterator after an abandoned one": discard pinExact(pAgain, cf, domain = small)
  test "a fresh iterator, unreachable": discard pinExact(pAgainNeg, cf, domain = small)
