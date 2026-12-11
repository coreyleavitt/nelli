## RFC-0016 INT-129 (performance): a string of known bytes stays a ground
## string. `newString(n)` (`setLen("", n)`, n <= 64) is the literal then NUL
## bytes, and a concat of two literals is one literal. Before, the first was
## a fresh leaf bound by two facts and the second a `str.++` term; every
## later byte read, store or `inc` carried them into Z3's sequence search
## (the K8c `orNew` and `orConcat` shapes: seconds a query).
##
## The verdicts are exact and confirmed against native by `pinExact`. The
## structural check is made on the concat arm through `lowerStrArm`, which
## is test-visible; `newString`'s fold sits in `walkSetLenArm`, which is not,
## so it is pinned through its verdicts (a byte of `newString(3)` is NUL, and
## it is the byte a following store or `inc` changes). Timings are readings,
## not bounds.
import std/unittest
import nelli
import nelli/symex
import z3
import nelli/smt/[types, symval, string_lower_support, runtime_strings]
import ./s8cu_helpers

let cell = cellKey(faGeneric, "int129/strground")
let doms = sampled([-1, 0, 1, 2, 3])

proc nsReadNul(k: int) =
  if k < 0 or k > 2: return
  var h = newString(3)
  if h[k] == '\0': symexTarget("new")
proc nsReadNonNul(k: int) =
  if k < 0 or k > 2: return
  var h = newString(3)
  if h[k] != '\0': symexTarget("old")
proc nsStoreNew(k: int) =
  if k < 0 or k > 2: return
  var h = newString(3)
  h[0] = 'a'
  if h[k] == 'a': symexTarget("new")
proc nsStoreOld(k: int) =
  if k < 0 or k > 2: return
  var h = newString(3)
  h[0] = 'a'
  if h[k] != 'a' and k == 0: symexTarget("old")
proc nsIncNew(k: int) =
  if k < 0 or k > 2: return
  var h = newString(3)
  h[0] = '\0'
  let before = h[k]
  inc h[k]
  if h[k] != before: symexTarget("new")
proc nsDecOld(k: int) =
  ## `dec` of a NUL byte is a RangeDefect natively, so the stepped byte is
  ## the stored one (`k == 0`).
  if k != 0: return
  var h = newString(3)
  h[0] = 'b'
  let before = h[k]
  dec h[k]
  if h[k] == before: symexTarget("old")
proc nsLen(k: int) =
  var h = newString(3)
  if h.len != 3: symexTarget("old")
proc ccRead(k: int) =
  if k < 0 or k > 1: return
  let t = "b"
  let h = "a" & t
  if h[k] == 'b': symexTarget("new")
proc ccReadOld(k: int) =
  if k < 0 or k > 1: return
  let t = "b"
  let h = "a" & t
  if h[k] == 'b' and k == 0: symexTarget("old")
proc ccStore(k: int) =
  if k < 0 or k > 1: return
  let t = "b"
  var h = "a" & t
  h[1] = 'z'
  if h[k] == 'z': symexTarget("new")

suite "INT-129 ground strings":
  test "newString: read":
    check pinExact(nsReadNul, cell, tLabel("new"), doms).status == sxSat
    check pinExact(nsReadNonNul, cell, tLabel("old"), doms).status == sxUnsat
  test "newString: byte store":
    check pinExact(nsStoreNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(nsStoreOld, cell, tLabel("old"), doms).status == sxUnsat
  test "newString: inc and dec":
    check pinExact(nsIncNew, cell, tLabel("new"), doms).status == sxSat
    check pinExact(nsDecOld, cell, tLabel("old"), doms).status == sxUnsat
  test "newString: length":
    check pinExact(nsLen, cell, tLabel("old"), doms).status == sxUnsat
  test "concat of two literals: byte read":
    check pinExact(ccRead, cell, tLabel("new"), doms).status == sxSat
    check pinExact(ccReadOld, cell, tLabel("old"), doms).status == sxUnsat
  test "concat of two literals: store then read":
    check pinExact(ccStore, cell, tLabel("new"), doms).status == sxSat
  test "the concat of two literals is one literal":
    let ctx = newContext()
    setCurrentContext(ctx)
    var env: Env
    let r = lowerStrArm(env, mkStrOp(iekStrConcat, "&",
      @[mkStrLit("ab"), mkStrLit("cde")])).str
    check literalLen(r) == 5
