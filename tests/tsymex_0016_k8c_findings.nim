## RFC-0016 INT-115 (K8c): the findings of the storage-fidelity family, each
## pinned in this file by a shape from the generator (`s0016_k8c_storage`).
##
## An EXPECTED-RED test asserts that the pin FAILS, naming the reason: it is
## green while the walker is wrong and turns red the day the walker is fixed,
## which is the signal to replace it with the plain `pinExact` of the same
## shape. A soundness finding is never recorded as a decline. (INT-128 was
## the first; fixed at walker 890, its pins are exact below.)
import std/unittest
import nelli
import nelli/symex
import ./s8cu_helpers

proc bump(c: var char) = inc c

# INT-128 (soundness, fixed at walker 890): the element of an owned string
# handed to a `var char` parameter is written back (genStorage: any origin,
# op VarElem). It was not, so `new` was unsat and `old` sat.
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
  test "INT-128: a var char borrow of an owned string's element is written back":
    check pinExact(varElemOwned, cell, tLabel("new"), doms).status == sxSat
    check pinExact(varElemOwned, cell, tLabel("old"), doms).status == sxUnsat

  test "control: a var int borrow of a seq element is exact":
    check pinExact(varElemSeq, cell, tLabel("new"), doms).status == sxSat
    check pinExact(varElemSeq, cell, tLabel("old"), doms).status == sxUnsat

  test "control: stepping a literal's element is the native crash (INT-116)":
    check pinExact(litInc, cell, tLabel("new"), doms).status == sxRaised
