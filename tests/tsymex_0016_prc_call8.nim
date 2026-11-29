## RFC-0016 PRC-CALL part 8 (PRC-52d): a call through a proc value returning
## `var T`, the remainder of PRC-52c.
##
## Part 0, the C++ backend. A proc type WRITTEN with a `var` return
## (`var f: OF = fx`, a parameter `f: proc (o: var O): var int`) is declared
## by the C++ backend as returning a reference, while every routine and lambda
## returns a pointer: a closure-convention call through it does not compile
## (`'T10_' declared as reference but not initialized`), and a `nimcall` one
## compiles and DROPS the write (INT-95). A proc value whose type is the
## routine's own (`var f = fx`, no annotation) is exact on both backends, so
## those spellings are pinned on c and cpp; the annotated ones are pinned on c
## and, where they compile, declined on cpp.
##
## Every definite verdict is `pinFind`ed against the compiled run.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  O = object
    x, y, z: int
  OFn = proc (o: var O): var int {.nimcall.}   # written: INT-95 on cpp

proc fx(o: var O): var int = o.x
proc fy(o: var O): var int = o.y
proc fz(o: var O): var int = o.z
proc bump(x: var int) = inc x
proc bumpRead(x: var int; g: proc (): int): int =
  inc x
  g()

# --- no annotation: the proc type is the routine's own ------------------------
proc u1(a: int) =
  var f = fx
  if a > 0: f = fy
  var o = O()
  f(o) = 5
  if o.y == 5: symexTarget("hit")
proc u1d(a: int) =
  var f = fx
  if a > 0: f = fy
  var o = O()
  f(o) = 5
  if o.x == 5 and a > 0: symexTarget("hit")
proc u2(a: int) =
  var f = fx
  if a == 1: f = fy
  elif a == 2: f = fz
  var o = O()
  bump(f(o))
  if o.z == 1 and a == 2: symexTarget("hit")

# --- (3) a proc value holding several lambdas, or a lambda and a routine -----
proc l1(a: int) =
  var p = 0
  var q = 0
  var f = proc (): var int = p
  if a > 0: f = proc (): var int = q
  inc(f())
  if q == 1 and p == 0: symexTarget("hit")
proc l1d(a: int) =
  var p = 0
  var q = 0
  var f = proc (): var int = p
  if a > 0: f = proc (): var int = q
  inc(f())
  if q == 1 and p == 1: symexTarget("hit")
proc l2(a: int) =
  var f = proc (o: var O): var int = o.x
  if a > 0: f = fy
  var o = O()
  f(o) = 5
  if o.y == 5: symexTarget("hit")
proc l2d(a: int) =
  var f = proc (o: var O): var int = o.x
  if a > 0: f = fy
  var o = O()
  f(o) = 5
  if o.y == 5 and a <= 0: symexTarget("hit")
proc l3(a: int) =       # three lambdas, a field of a local
  var o = O()
  var f = proc (): var int = o.x
  if a == 1: f = proc (): var int = o.y
  elif a == 2: f = proc (): var int = o.z
  f() = 7
  if o.z == 7 and o.x == 0: symexTarget("hit")
proc l3d(a: int) =
  var o = O()
  var f = proc (): var int = o.x
  if a == 1: f = proc (): var int = o.y
  elif a == 2: f = proc (): var int = o.z
  f() = 7
  if o.z == 7 and a == 1: symexTarget("hit")
when not defined(cpp):    # a written type: INT-95 on cpp
  proc l4(a: int) =       # a lambda, then the nil it starts as
    var l = a
    var f: proc (): var int
    f = proc (): var int = l
    inc(f())
    if l == 4: symexTarget("hit")

# --- (2) bump(f()) over a captured local -------------------------------------
proc c3(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  bump(f())
  bump(f())
  if l == 5: symexTarget("hit")
proc c3d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  bump(f())
  bump(f())
  if l == a + 1: symexTarget("hit")
proc c4(a: int) =       # `f(o)` over a captured object, the formal's own local
  if a > 100 or a < -100: return
  var o = O(x: a)
  let f = proc (): var int = o.x
  bump(f())
  if o.x == a + 1 and o.y == 0: symexTarget("hit")
proc c5(a: int) =       # the callee runs the closure (the cell is its parameter)
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if bumpRead(f(), g) == a + 1: symexTarget("hit")
proc c6(a: int) =       # a local written through `l` and through the closure
  var l = a
  let f = proc (): var int = l
  l = l + 1
  bump(f())
  l = l + 1
  if l == a + 3: symexTarget("hit")

# --- written proc types: exact on c, declined on cpp --------------------------
proc w1(a: int) =
  var f: OFn = fx
  if a > 0: f = fy
  var o = O()
  f(o) = 5
  if o.y == 5: symexTarget("hit")

# --- (1) a proc value that is a parameter ------------------------------------
proc viaParam(f: OFn; a: int) =
  var o = O()
  f(o) = a
  if o.y == 5: symexTarget("hit")
proc viaParamRoot(a: int) = viaParam(fy, a)

let declKey = cellKey(faGeneric, "prc_call8")
let varRetCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-52d":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 568

  test "no annotation: exact on both backends":
    check pinFind(u1, tLabel("hit")).status == sxSat
    check pinFind(u1d, tLabel("hit")).status == sxUnsat
    check pinFind(u2, tLabel("hit")).status == sxSat

  test "a proc value holding several lambdas, or a lambda and a routine":
    check pinFind(l1, tLabel("hit")).status == sxSat
    check pinFind(l1d, tLabel("hit")).status == sxUnsat
    check pinFind(l2, tLabel("hit")).status == sxSat
    check pinFind(l2d, tLabel("hit")).status == sxUnsat
    check pinFind(l3, tLabel("hit")).status == sxSat
    check pinFind(l3d, tLabel("hit")).status == sxUnsat
    when not defined(cpp):
      check pinFind(l4, tLabel("hit")).status == sxSat

  test "bump(f()) over a captured local":
    check pinFind(c3, tLabel("hit")).status == sxSat
    check pinFind(c3d, tLabel("hit")).status == sxUnsat
    check pinFind(c4, tLabel("hit")).status == sxSat
    check pinFind(c6, tLabel("hit")).status == sxSat

  test "a callee that runs the closure still declines by name":
    pinDecline(c5, declKey, ceCaptureByRefUnmodelled, needle = "capture")

  test "a written proc type":
    when defined(cpp):
      pinDecline(w1, varRetCell, feUnsupportedOp, needle = "INT-95")
    else:
      check pinFind(w1, tLabel("hit")).status == sxSat

  test "a proc value parameter: exact on c (PRC-52e), INT-95 on cpp":
    when defined(cpp):
      pinDecline(viaParamRoot, varRetCell, feUnsupportedOp, needle = "INT-95")
    else:
      check pinFind(viaParamRoot, tLabel("hit")).status == sxSat
