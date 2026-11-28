## RFC-0016 NEGZERO (W-37b): the sign of a float zero across a routine call.
## A call's result is a fresh symbol bound to the callee's returned value
## (`retBindEq`); the float binding used IEEE `==`, under which `+0.0 == -0.0`,
## so the sign of a returned zero was left free (`1.0 / idf(0.0) < 0.0` was
## satisfiable). Each shape goes through `symexFind` and its verdict is
## pinned against the compiled program's own run (`pinFind`).
import std/[unittest, strutils, math]
import nelli
import nelli/symex
import ./s8cu_helpers

proc idf(x: float): float = x
proc idr(x: float): float = result = x
proc idret(x: float): float = return x
proc idf32(x: float32): float32 = x
proc litf(): float = 0.0
proc litNeg(): float = -0.0
proc litr(): float =
  result = 0.0
proc tup(x: float): (float, int) = (x, 1)
type O = object
  f: float
proc obj(x: float): O = O(f: x)
proc arrf(x: float): array[2, float] = [x, 1.0]
proc seqf(x: float): seq[float] = @[x, 1.0]
proc out1(x: float; o: var float) = o = x
proc cond(b: bool; x: float): float =
  if b: return x
  result = 1.0
proc nested(x: float): float = idf(idf(x))

proc retViaCall() =
  let m = idf(0.0)
  if 1.0 / m < 0.0: symexTarget("hit")
proc retViaCallNeg() =
  let m = idf(-0.0)
  if 1.0 / m < 0.0: symexTarget("hit")
proc retClassNeg() =
  let m = idf(0.0)
  if m.classify == fcNegZero: symexTarget("hit")
proc retClassPos() =
  let m = idf(0.0)
  if m.classify == fcZero: symexTarget("hit")
proc retClassNegNeg() =
  let m = idf(-0.0)
  if m.classify == fcNegZero: symexTarget("hit")
proc retLit() =
  if 1.0 / litf() < 0.0: symexTarget("hit")
proc retLitNeg() =
  if 1.0 / litNeg() < 0.0: symexTarget("hit")
proc retResult() =
  if 1.0 / litr() < 0.0: symexTarget("hit")
proc retResultAssign() =
  if 1.0 / idr(0.0) < 0.0: symexTarget("hit")
proc retReturn() =
  if 1.0 / idret(0.0) < 0.0: symexTarget("hit")
proc retReturnNeg() =
  if 1.0 / idret(-0.0) < 0.0: symexTarget("hit")
proc ret32() =
  if 1.0'f32 / idf32(0.0'f32) < 0.0'f32: symexTarget("hit")
proc ret32Neg() =
  if 1.0'f32 / idf32(-0.0'f32) < 0.0'f32: symexTarget("hit")
proc retTuple() =
  let (m, _) = tup(0.0)
  if 1.0 / m < 0.0: symexTarget("hit")
proc retTupleNeg() =
  let (m, _) = tup(-0.0)
  if 1.0 / m < 0.0: symexTarget("hit")
proc retObj() =
  let o = obj(0.0)
  if 1.0 / o.f < 0.0: symexTarget("hit")
proc retObjNeg() =
  let o = obj(-0.0)
  if 1.0 / o.f < 0.0: symexTarget("hit")
proc retArr() =
  let o = arrf(0.0)
  if 1.0 / o[0] < 0.0: symexTarget("hit")
proc retArrNeg() =
  let o = arrf(-0.0)
  if 1.0 / o[0] < 0.0: symexTarget("hit")
proc retSeq() =
  let o = seqf(0.0)
  if 1.0 / o[0] < 0.0: symexTarget("hit")
proc retSeqNeg() =
  let o = seqf(-0.0)
  if 1.0 / o[0] < 0.0: symexTarget("hit")
proc retVarParam() =
  var m = 5.0
  out1(0.0, m)
  if 1.0 / m < 0.0: symexTarget("hit")
proc retVarParamNeg() =
  var m = 5.0
  out1(-0.0, m)
  if 1.0 / m < 0.0: symexTarget("hit")
proc retCond() =
  if 1.0 / cond(true, 0.0) < 0.0: symexTarget("hit")
proc retCondNeg() =
  if 1.0 / cond(true, -0.0) < 0.0: symexTarget("hit")
proc retNested() =
  if 1.0 / nested(0.0) < 0.0: symexTarget("hit")
proc retNestedNeg() =
  if 1.0 / nested(-0.0) < 0.0: symexTarget("hit")
# a symbolic zero: the sign is the argument's, whichever it is
proc retSym(a: float) =
  if a == 0.0 and 1.0 / a >= 0.0 and 1.0 / idf(a) < 0.0: symexTarget("hit")
proc retSymNeg(a: float) =
  if a == 0.0 and 1.0 / a < 0.0 and 1.0 / idf(a) < 0.0: symexTarget("hit")
proc retSymFlip(a: float) =
  if a == 0.0 and 1.0 / idf(a) < 0.0 and 1.0 / a >= 0.0: symexTarget("hit")
# NaN and nonzero values still cross the call
proc retNan(a: float) =
  if a != a and idf(a) == idf(a): symexTarget("hit")
proc retNanOk(a: float) =
  if a != a and idf(a) != idf(a): symexTarget("hit")
proc retNonzero(a: float) =
  if a == 2.5 and idf(a) != 2.5: symexTarget("hit")
# max over a seq with a zero (the PRC-CTR shape)
proc maxFZero(a: float) =
  if a < 0.0 and 1.0 / max(@[a, 0.0]) < 0.0: symexTarget("hit")
proc maxFZeroPos(a: float) =
  if a < 0.0 and 1.0 / max(@[a, 0.0]) > 0.0: symexTarget("hit")
proc copySignCall() =
  if copySign(1.0, idf(-0.0)) < 0.0: symexTarget("hit")
proc copySignCallPos() =
  if copySign(1.0, idf(0.0)) < 0.0: symexTarget("hit")

suite "NEGZERO: a float zero keeps its sign across a call":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 525

  test "a returned zero (let, result, return, literal)":
    check pinFind(retViaCall, tLabel("hit")).status == sxUnsat
    check pinFind(retViaCallNeg, tLabel("hit")).status == sxSat
    check pinFind(retLit, tLabel("hit")).status == sxUnsat
    check pinFind(retLitNeg, tLabel("hit")).status == sxSat
    check pinFind(retResult, tLabel("hit")).status == sxUnsat
    check pinFind(retResultAssign, tLabel("hit")).status == sxUnsat
    check pinFind(retReturn, tLabel("hit")).status == sxUnsat
    check pinFind(retReturnNeg, tLabel("hit")).status == sxSat
    check pinFind(retCond, tLabel("hit")).status == sxUnsat
    check pinFind(retCondNeg, tLabel("hit")).status == sxSat
    check pinFind(retNested, tLabel("hit")).status == sxUnsat
    check pinFind(retNestedNeg, tLabel("hit")).status == sxSat

  test "classify, copySign of a returned zero":
    check pinFind(retClassNeg, tLabel("hit")).status == sxUnsat
    check pinFind(retClassPos, tLabel("hit")).status == sxSat
    check pinFind(retClassNegNeg, tLabel("hit")).status == sxSat
    check pinFind(copySignCall, tLabel("hit")).status == sxSat
    check pinFind(copySignCallPos, tLabel("hit")).status == sxUnsat

  test "a float32 return":
    check pinFind(ret32, tLabel("hit")).status == sxUnsat
    check pinFind(ret32Neg, tLabel("hit")).status == sxSat

  test "a zero inside a returned tuple, object, array, seq":
    check pinFind(retTuple, tLabel("hit")).status == sxUnsat
    check pinFind(retTupleNeg, tLabel("hit")).status == sxSat
    check pinFind(retObj, tLabel("hit")).status == sxUnsat
    check pinFind(retObjNeg, tLabel("hit")).status == sxSat
    check pinFind(retArr, tLabel("hit")).status == sxUnsat
    check pinFind(retArrNeg, tLabel("hit")).status == sxSat
    check pinFind(retSeq, tLabel("hit")).status == sxUnsat
    check pinFind(retSeqNeg, tLabel("hit")).status == sxSat

  test "a var out-parameter":
    check pinFind(retVarParam, tLabel("hit")).status == sxUnsat
    check pinFind(retVarParamNeg, tLabel("hit")).status == sxSat

  test "a symbolic zero keeps the argument's sign through the call":
    check pinFind(retSym, tLabel("hit")).status == sxUnsat
    check pinFind(retSymNeg, tLabel("hit")).status == sxSat
    check pinFind(retSymFlip, tLabel("hit")).status == sxUnsat

  test "NaN and a nonzero value still cross the call":
    check pinFind(retNan, tLabel("hit")).status == sxUnsat
    check pinFind(retNanOk, tLabel("hit")).status == sxSat
    check pinFind(retNonzero, tLabel("hit")).status == sxUnsat

  test "max over a seq holding a zero (W-37b, found by PRC-CTR)":
    check pinFind(maxFZero, tLabel("hit")).status == sxUnsat
    check pinFind(maxFZeroPos, tLabel("hit")).status == sxSat
