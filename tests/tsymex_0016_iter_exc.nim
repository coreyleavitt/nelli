## RFC-0016 Wave 5 (PRC-ITER-c): a `try ... except` around a `yield`.
##
## Probed natively on c and cpp (the same): an INLINE iterator's `yield` sits
## inside its `try`, so a for-body's raise IS delivered to the iterator's
## `except` (typed or bare; a re-raise leaves the loop) and its `finally` runs
## on a for-body break or raise. A CLOSURE iterator is called, not inlined: a
## for-body's raise never reaches its `except` (the raise leaves the loop).
## Each shape is pinned against the compiled run.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/admission
import nelli/smt/errorkind
import ./s8cu_helpers

iterator inlE(f: var int): int =
  try:
    yield 1
    yield 2
  except ValueError:
    f = 1
iterator inlBare(f: var int): int =
  try:
    yield 1
    yield 2
  except:
    f = 1
iterator inlRe(f: var int): int =
  try:
    yield 1
    yield 2
  except ValueError:
    f = 1
    raise
iterator inlFin(f: var int): int =
  try:
    yield 1
    yield 2
  finally:
    f += 100
iterator clE(f: var int): int {.closure.} =
  try:
    yield 1
    yield 2
  except ValueError:
    f = 1
iterator clBare(f: var int): int {.closure.} =
  try:
    yield 1
    yield 2
  except:
    f = 1
iterator clRe(f: var int): int {.closure.} =
  try:
    yield 1
    yield 2
  except ValueError:
    f = 1
    raise
iterator clOwn(f: var int; k: int): int {.closure.} =
  try:
    yield 1
    if k == 7: raise newException(ValueError, "i")
    yield 2
  except ValueError:
    f = 1

const
  ci = cellKey(axConstruct, "for/inlineIter/exceptYield")
  cc = cellKey(axConstruct, "for/closureIter/exceptYield")
  dom = sampled([0, 1, 6, 7, 8, -1])

proc pInlEHandled(k: int) =
  var f = 0
  try:
    for x in inlE(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 1: symexTarget("hit")
proc pInlEEscaped(k: int) =
  var f = 0
  var esc = false
  try:
    for x in inlE(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and k == 7: symexTarget("hit")
proc pInlEEscapedNever(k: int) =
  var f = 0
  var esc = false
  try:
    for x in inlE(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and f == 1: symexTarget("hit")
proc pInlBareHandled(k: int) =
  var f = 0
  try:
    for x in inlBare(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 1: symexTarget("hit")
proc pInlBareEscaped(k: int) =
  var f = 0
  var esc = false
  try:
    for x in inlBare(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and k == 7: symexTarget("hit")
proc pInlBareEscapedNever(k: int) =
  var f = 0
  var esc = false
  try:
    for x in inlBare(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and f == 1: symexTarget("hit")
proc pInlReHandled(k: int) =
  var f = 0
  try:
    for x in inlRe(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 1: symexTarget("hit")
proc pInlReEscaped(k: int) =
  var f = 0
  var esc = false
  try:
    for x in inlRe(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and k == 7: symexTarget("hit")
proc pInlReEscapedNever(k: int) =
  var f = 0
  var esc = false
  try:
    for x in inlRe(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and f == 1: symexTarget("hit")
proc pClEHandled(k: int) =
  var f = 0
  try:
    for x in clE(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 1: symexTarget("hit")
proc pClEEscaped(k: int) =
  var f = 0
  var esc = false
  try:
    for x in clE(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and k == 7: symexTarget("hit")
proc pClEEscapedNever(k: int) =
  var f = 0
  var esc = false
  try:
    for x in clE(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and f == 1: symexTarget("hit")
proc pClBareHandled(k: int) =
  var f = 0
  try:
    for x in clBare(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 1: symexTarget("hit")
proc pClBareEscaped(k: int) =
  var f = 0
  var esc = false
  try:
    for x in clBare(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and k == 7: symexTarget("hit")
proc pClBareEscapedNever(k: int) =
  var f = 0
  var esc = false
  try:
    for x in clBare(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and f == 1: symexTarget("hit")
proc pClReHandled(k: int) =
  var f = 0
  try:
    for x in clRe(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 1: symexTarget("hit")
proc pClReEscaped(k: int) =
  var f = 0
  var esc = false
  try:
    for x in clRe(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and k == 7: symexTarget("hit")
proc pClReEscapedNever(k: int) =
  var f = 0
  var esc = false
  try:
    for x in clRe(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: esc = true
  if esc and f == 1: symexTarget("hit")

proc pOwnHandled(k: int) =
  var f = 0
  for x in clOwn(f, k): discard x
  if f == 1 and k == 7: symexTarget("hit")
proc pOwnNever(k: int) =
  var f = 0
  for x in clOwn(f, k): discard x
  if f == 1 and k != 7: symexTarget("hit")
proc pFinBreak(k: int) =
  var f = 0
  for x in inlFin(f):
    if x == 1 and k == 7: break
  if f == 100 and k == 7: symexTarget("hit")
proc pFinBreakNever(k: int) =
  var f = 0
  for x in inlFin(f):
    if x == 1 and k == 7: break
  if f == 0: symexTarget("hit")
proc pFinRaise(k: int) =
  var f = 0
  try:
    for x in inlFin(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 100 and k == 7: symexTarget("hit")
proc pFinRaiseNever(k: int) =
  var f = 0
  try:
    for x in inlFin(f):
      if x == 1 and k == 7: raise newException(ValueError, "b")
  except ValueError: discard
  if f == 0: symexTarget("hit")

suite "iterator except: the walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 566

suite "iterator except: inline":
  test "typed, handler ran": discard pinExact(pInlEHandled, ci, domain = dom)
  test "typed, raise escaped": discard pinExact(pInlEEscaped, ci, domain = dom)
  test "typed, escaped and not handled": discard pinExact(pInlEEscapedNever, ci, domain = dom)
  test "bare, handler ran": discard pinExact(pInlBareHandled, ci, domain = dom)
  test "bare, raise escaped": discard pinExact(pInlBareEscaped, ci, domain = dom)
  test "bare, escaped and not handled": discard pinExact(pInlBareEscapedNever, ci, domain = dom)
  test "re-raise, handler ran": discard pinExact(pInlReHandled, ci, domain = dom)
  test "re-raise, raise escaped": discard pinExact(pInlReEscaped, ci, domain = dom)
  test "re-raise, escaped and not handled": discard pinExact(pInlReEscapedNever, ci, domain = dom)
  test "finally on break": discard pinExact(pFinBreak, ci, domain = dom)
  test "finally on break, skipped": discard pinExact(pFinBreakNever, ci, domain = dom)
  test "finally on raise": discard pinExact(pFinRaise, ci, domain = dom)
  test "finally on raise, skipped": discard pinExact(pFinRaiseNever, ci, domain = dom)

suite "iterator except: closure":
  test "typed, handler ran": discard pinExact(pClEHandled, cc, domain = dom)
  test "typed, raise escaped": discard pinExact(pClEEscaped, cc, domain = dom)
  test "typed, escaped and not handled": discard pinExact(pClEEscapedNever, cc, domain = dom)
  test "bare, handler ran": discard pinExact(pClBareHandled, cc, domain = dom)
  test "bare, raise escaped": discard pinExact(pClBareEscaped, cc, domain = dom)
  test "bare, escaped and not handled": discard pinExact(pClBareEscapedNever, cc, domain = dom)
  test "re-raise, handler ran": discard pinExact(pClReHandled, cc, domain = dom)
  test "re-raise, raise escaped": discard pinExact(pClReEscaped, cc, domain = dom)
  test "re-raise, escaped and not handled": discard pinExact(pClReEscapedNever, cc, domain = dom)
  test "the iterator's own raise is handled": discard pinExact(pOwnHandled, cc, domain = dom)
  test "the iterator's own raise, not taken": discard pinExact(pOwnNever, cc, domain = dom)

proc pNestCatch(k: int) =
  ## an `except` inside the for-body still catches the body's own raise
  var f = 0
  var c = false
  for x in clE(f):
    try:
      if x == 1 and k == 7: raise newException(ValueError, "b")
    except ValueError: c = true
  if c and f == 0 and k == 7: symexTarget("hit")
proc pNestCatchNever(k: int) =
  var f = 0
  var c = false
  for x in clE(f):
    try:
      if x == 1 and k == 7: raise newException(ValueError, "b")
    except ValueError: c = true
  if (c and k != 7) or f == 1: symexTarget("hit")

suite "iterator except: nesting":
  test "the for-body's own except catches": discard pinExact(pNestCatch, cc, domain = dom)
  test "the for-body's own except, not otherwise": discard pinExact(pNestCatchNever, cc, domain = dom)
