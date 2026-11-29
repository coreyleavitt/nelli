## RFC-0016 PRC-52f: a proc-typed parameter returning `var T` whose actual is
## a lambda, a local proc value or the caller's own parameter.
##
## A capture-free lambda actual specialises the callee to it (`procActualBinds`,
## the call heads name the lambda); a local proc value passed for the formal
## splits the call statement by the routine it holds (`splitProcActualStmt`,
## `f == r`); the caller's own parameter is exact when the caller is itself
## specialised (PRC-52e) and declines at the walk's entry. A lambda that
## captures a local, or whose formal is used other than called, declines by
## name (PRC-52g). Every definite verdict is `pinFind`ed against the compiled
## run (c only: INT-95 declines the written proc type on cpp).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  O = object
    x, y, z: int
  OFn = proc (o: var O): var int {.nimcall.}
  OCl = proc (o: var O): var int          # a closure type

proc fx(o: var O): var int = o.x
proc fy(o: var O): var int = o.y
proc fz(o: var O): var int = o.z

proc viaParam(f: OFn; a: int) =
  var o = O()
  f(o) = a
  if o.y == 5: symexTarget("hit")
proc viaParamQ(f: OFn; a: int) =              # y is 5 only when a <= 0 is false
  var o = O()
  f(o) = a
  if o.y == 5 and a <= 0: symexTarget("hit")
proc viaCl(f: OCl; a: int) =
  var o = O()
  f(o) = a
  if o.y == 5: symexTarget("hit")
proc viaClBump(f: OCl; a: int) =              # a call head in an expression
  var o = O(y: 1)
  inc f(o), a
  if o.y == 5: symexTarget("hit")

# --- a lambda actual (capture-free) ---
proc lamY(a: int) = viaParam(proc (o: var O): var int = o.y, a)
proc lamX(a: int) = viaParam(proc (o: var O): var int = o.x, a)   # writes x
proc lamClY(a: int) = viaCl(proc (o: var O): var int = o.y, a)
proc lamClX(a: int) = viaCl(proc (o: var O): var int = o.x, a)
proc lamBumpY(a: int) =
  if a > 100 or a < -100: return
  viaClBump(proc (o: var O): var int = o.y, a)
proc lamBumpX(a: int) =
  if a > 100 or a < -100: return
  viaClBump(proc (o: var O): var int = o.x, a)

# --- a lambda that captures: no program to pin. Nim's C backend does not
# compile a call through a `var`-returning closure that carries an
# environment (INT-95, "incompatible type for argument"), so the shape has no
# native run and `procActualBinds` declines it (`lambdaCaptureFree`).
# a formal used other than called
proc viaClCmp(f: OCl; a: int) =
  var o = O()
  f(o) = a
  if f != nil and o.y == 5: symexTarget("hit")
proc lamCmp(a: int) = viaClCmp(proc (o: var O): var int = o.y, a)

# --- a local proc value actual ---
proc locFy(a: int) =                          # fy when a > 0, else fx
  var f = fx
  if a > 0: f = fy
  viaParam(f, a)
proc locFyQ(a: int) =                         # y == 5 needs fy, which a <= 0 never gives
  var f = fx
  if a > 0: f = fy
  viaParamQ(f, a)
proc locSingle(a: int) =
  var f = fx
  f = fy
  viaParam(f, a)
proc locSingleX(a: int) =
  var f = fx
  viaParam(f, a)
proc locNil(a: int) =                         # may be nil: the miss arm declines
  var f: OFn
  if a > 0: f = fy
  viaParam(f, a)
proc locNilQ(a: int) =                        # unsat only if the nil arm is never run
  var f: OFn
  if a > 0: f = fy
  viaParamQ(f, a)
proc locLam(a: int) =                         # may hold a lambda: declined
  var f: OCl = proc (o: var O): var int = o.y
  if a > 0: f = proc (o: var O): var int = o.x
  viaCl(f, a)

# --- the caller's own parameter passed on ---
proc viaCaller(f: OFn; a: int) = viaParam(f, a)
proc rootCY(a: int) = viaCaller(fy, a)
proc rootCX(a: int) = viaCaller(fx, a)
proc rootCLoc(a: int) =                       # a local split into a specialised caller
  var f = fx
  if a > 0: f = fy
  viaCaller(f, a)
proc rootCLam(a: int) = viaCaller(proc (o: var O): var int = o.y, a)

let varRetCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-52f":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 598

  when defined(cpp):
    test "cpp: a written proc type parameter declines naming INT-95":
      pinDecline(lamY, varRetCell, feUnsupportedOp, needle = "INT-95")
      pinDecline(locFy, varRetCell, feUnsupportedOp, needle = "INT-95")
      pinDecline(rootCY, varRetCell, feUnsupportedOp, needle = "INT-95")
  else:
    test "a capture-free lambda actual":
      check pinFind(lamY, tLabel("hit")).status == sxSat
      check pinFind(lamX, tLabel("hit")).status == sxUnsat
    test "a capture-free lambda for a closure type":
      check pinFind(lamClY, tLabel("hit")).status == sxSat
      check pinFind(lamClX, tLabel("hit")).status == sxUnsat
    test "a lambda read through an expression head":
      check pinFind(lamBumpY, tLabel("hit")).status == sxSat
      check pinFind(lamBumpX, tLabel("hit")).status == sxUnsat
    test "a formal used other than called declines":
      pinDecline(lamCmp, varRetCell, feUnsupportedOp,
                 needle = "not a top-level routine")
    test "a local proc value actual, split by the routine it holds":
      check pinFind(locFy, tLabel("hit")).status == sxSat
      check pinFind(locFyQ, tLabel("hit")).status == sxUnsat
      check pinFind(locSingle, tLabel("hit")).status == sxSat
      check pinFind(locSingleX, tLabel("hit")).status == sxUnsat
    test "a local proc value that may be nil: the hit path is a witness":
      check pinFind(locNil, tLabel("hit")).status == sxSat
      pinDecline(locNilQ, varRetCell, feUnsupportedOp)
    test "a local proc value that may hold a lambda declines":
      pinDecline(locLam, varRetCell, feUnsupportedOp,
                 needle = "not a top-level routine")
    test "the caller's own parameter passed on":
      check pinFind(rootCY, tLabel("hit")).status == sxSat
      check pinFind(rootCX, tLabel("hit")).status == sxUnsat
      check pinFind(rootCLoc, tLabel("hit")).status == sxSat
      pinDecline(viaCaller, varRetCell, feUnsupportedOp,
                 needle = "not a top-level routine")
      pinDecline(rootCLam, varRetCell, feUnsupportedOp,
                 needle = "not a top-level routine")
