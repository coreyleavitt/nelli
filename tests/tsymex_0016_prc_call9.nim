## RFC-0016 PRC-CALL part 9 (PRC-52e): a call through a proc-typed PARAMETER
## that returns `var T`.
##
## The walker registers the callee specialised to the top-level routine its
## call passes for such a parameter (`procActualBinds`, `substProcFormals`):
## the call through the formal is then the direct call to that routine, which
## the PRC-36 arm models. A parameter's proc type is always WRITTEN, so on
## the C++ backend (INT-95) it is never specialised: the call stays declined,
## naming INT-95. An actual that is no top-level routine (a lambda, a local
## proc value, a parameter of the caller) and the walk's own entry (whose
## parameter has no caller) decline by name.
##
## Every definite verdict is `pinFind`ed against the compiled run (c only).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  O = object
    x, y, z: int
  OFn = proc (o: var O): var int {.nimcall.}

proc fx(o: var O): var int = o.x
proc fy(o: var O): var int = o.y
proc fz(o: var O): var int = o.z
proc bump(x: var int) = inc x

proc viaParam(f: OFn; a: int) =
  var o = O()
  f(o) = a
  if o.y == 5: symexTarget("hit")
proc rootY(a: int) = viaParam(fy, a)
proc rootX(a: int) = viaParam(fx, a)          # writes x: o.y stays 0

proc via2(f: OFn; o: var O; a: int) = f(o) = a
proc two(a: int) =                            # one callee, two routines
  var o = O()
  via2(fx, o, 3)
  via2(fy, o, a)
  if o.x == 3 and o.y == 4: symexTarget("hit")
proc twoD(a: int) =
  var o = O()
  via2(fx, o, 3)
  via2(fy, o, a)
  if o.x == 4: symexTarget("hit")

proc viaBump(f: OFn; o: var O) = bump(f(o))
proc bumpRoot(a: int) =
  if a > 100 or a < -100: return
  var o = O(z: a)
  viaBump(fz, o)
  viaBump(fz, o)
  if o.z == 9: symexTarget("hit")
proc bumpRootD(a: int) =
  if a > 100 or a < -100: return
  var o = O(z: a)
  viaBump(fz, o)
  viaBump(fz, o)
  if o.z == a + 1: symexTarget("hit")

proc inner(f: OFn; o: var O; a: int) = f(o) = a
proc outer(f: OFn; a: int) =                  # the formal passed on
  var o = O()
  inner(f, o, a)
  if o.z == 8: symexTarget("hit")
proc outerRoot(a: int) = outer(fz, a)
proc outerRootD(a: int) = outer(fy, a)

proc viaLam(a: int) =                         # a lambda actual
  viaParam(proc (o: var O): var int = o.y, a)
proc viaLocal(a: int) =                       # a local proc value actual
  var f = fx
  if a > 0: f = fy
  viaParam(f, a)
proc viaCaller(f: OFn; a: int) = viaParam(f, a)   # the caller's own parameter

let varRetCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-52e":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 570

  when defined(cpp):
    test "cpp: a written proc type parameter declines naming INT-95":
      pinDecline(rootY, varRetCell, feUnsupportedOp, needle = "INT-95")
      pinDecline(two, varRetCell, feUnsupportedOp, needle = "INT-95")
      pinDecline(outerRoot, varRetCell, feUnsupportedOp, needle = "INT-95")
  else:
    test "a routine passed for the parameter":
      check pinFind(rootY, tLabel("hit")).status == sxSat
      check pinFind(rootX, tLabel("hit")).status == sxUnsat
    test "one callee, two routines":
      check pinFind(two, tLabel("hit")).status == sxSat
      check pinFind(twoD, tLabel("hit")).status == sxUnsat
    test "bump through the parameter":
      check pinFind(bumpRoot, tLabel("hit")).status == sxSat
      check pinFind(bumpRootD, tLabel("hit")).status == sxUnsat
    test "the formal passed on":
      check pinFind(outerRoot, tLabel("hit")).status == sxSat
      check pinFind(outerRootD, tLabel("hit")).status == sxUnsat
    test "declines by name":
      pinDecline(viaLam, varRetCell, feUnsupportedOp,
                 needle = "not a top-level routine")
      pinDecline(viaLocal, varRetCell, feUnsupportedOp,
                 needle = "not a top-level routine")
      pinDecline(viaCaller, varRetCell, feUnsupportedOp,
                 needle = "not a top-level routine")
      pinDecline(viaParam, varRetCell, feUnsupportedOp,
                 needle = "entry-point proc parameter has no target set")
