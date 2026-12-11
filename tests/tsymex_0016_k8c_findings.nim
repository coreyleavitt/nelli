## RFC-0016 INT-115 (K8c): the findings of the storage-fidelity family, each
## pinned in this file by a shape from the generator (`s0016_k8c_storage`).
##
## An EXPECTED-RED test asserts that the pin FAILS, naming the reason: it is
## green while the walker is wrong and turns red the day the walker is fixed,
## which is the signal to replace it with the plain `pinExact` of the same
## shape. A soundness finding is never recorded as a decline.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

template failsWith(body: untyped; parts: varargs[string]): untyped =
  var msg = ""
  try: body
  except PinFailure as e: msg = e.msg
  check msg.len > 0
  for part in parts: check part in msg

proc ignore[T](x: T) = discard

proc bump(c: var char) = inc c

# INT-128 (soundness): the element of an owned string handed to a `var char`
# parameter is not written back, so the walker's `new` is unsat and its `old`
# is sat, and native reaches `new` (genStorage: any origin, op VarElem).
proc varElemOwned(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  let before = h[k]
  bump(h[k])
  if h[k] != before: symexTarget("new")
  if h[k] == before: symexTarget("old")

# the sibling that must stay exact: a seq element through a `var int`
proc bumpI(c: var int) = inc c
proc varElemSeq(k: int) =
  if k < 0 or k > 1: return
  var h = @[1, 2]
  let before = h[k]
  bumpI(h[k])
  if h[k] != before: symexTarget("new")
  if h[k] == before: symexTarget("old")

# a literal's element stepped in place: the native SIGSEGV; the walker declines
proc litInc(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  inc(h[k])
  symexTarget("new")

let cell = cellKey(faGeneric, "int115/storage")
let doms = sampled([-1, 0, 1, 2])

suite "INT-115 storage findings":
  test "EXPECTED-RED INT-128: a var char borrow of an owned string's element is not written back (false unsat)":
    failsWith(ignore(pinExact(varElemOwned, cell, tLabel("new"), doms)),
              "walker says sxUnsat", "hits it natively")

  test "EXPECTED-RED INT-128: the same shape's `old` is a false sat":
    failsWith(ignore(pinExact(varElemOwned, cell, tLabel("old"), doms)),
              "walker says sxSat", "does not hit natively")

  test "control: a var int borrow of a seq element is exact":
    check pinExact(varElemSeq, cell, tLabel("new"), doms).status == sxSat
    check pinExact(varElemSeq, cell, tLabel("old"), doms).status == sxUnsat

  test "control: stepping a literal's element declines, never a verdict":
    pinDecline(litInc, cell, feUnsupportedOp, tLabel("new"))
