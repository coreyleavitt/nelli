## RFC-0016 PRC-STR-a2 (W-35 follow-up): Nim's system seq `==` answers true
## at once when both operands share one payload address. For an element
## whose `==` is not reflexive (a float's NaN, a user's `==`) that differs
## from the element loop. Every shape goes through `symexFind`, pinned
## against the compiled program's own run.
import std/[unittest, strutils, math]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Box = object
    f: seq[float]
  Nr = object
    v: int

proc `==`(x, y: Nr): bool = false

proc cmpF(x, y: seq[float]): bool = x == y
proc callBoundary(a: float) =
  let s = @[a]
  if not cmpF(s, s): symexTarget("hit")
proc letAlias(a: float) =
  let s = @[a]
  let t = s
  if not (t == s): symexTarget("hit")
proc varCopy(a: float) =
  let s = @[a]
  var t = s
  t.add 1.0
  t.setLen(s.len)
  if not (t == s): symexTarget("hit")
proc cmpV(x: var seq[float]; y: seq[float]): bool = x == y
proc varParam(a: float) =
  var t = @[a]
  if not cmpV(t, t): symexTarget("hit")
proc fieldLocal(a: float) =
  let b = Box(f: @[a])
  let l = b.f
  if not (b.f == l): symexTarget("hit")
proc fieldField(a: float) =
  let b = Box(f: @[a])
  if not (b.f == b.f): symexTarget("hit")
proc cmpSink(x: sink seq[float]; y: seq[float]): bool = x == y
proc sinkArg(a: float) =
  let s = @[a]
  if not cmpSink(s, s): symexTarget("hit")
proc getF(b: Box): lent seq[float] = b.f
proc lentArg(a: float) =
  let b = Box(f: @[a])
  if not (getF(b) == b.f): symexTarget("hit")
proc arrSelf(a: float) =
  let x = [a, 1.0]
  let y = x
  if not (x == y): symexTarget("hit")
proc tupSelf(a: float) =
  let s = @[a]
  if not ((s, 1) == (s, 1)): symexTarget("hit")
proc tupAlias(a: float) =
  let s = @[a]
  let u = (s, 1)
  let v = u
  if not (u == v): symexTarget("hit")
proc seqOfSeqSelf(a: float) =
  let s = @[a]
  if not (@[s] == @[s]): symexTarget("hit")
proc seqOfSeqAlias(a: float) =
  let s = @[@[a]]
  let t = s
  if not (s == t): symexTarget("hit")
proc userNr(a: int) =
  let s = @[Nr(v: a)]
  let t = s
  if not (t == s): symexTarget("hit")
proc freshFloat(a: float) =
  let s = @[a]
  let t = @[a]
  if not (t == s): symexTarget("hit")
proc freshVsLocal(a: float) =
  let s = @[a]
  if not (s == @[a]): symexTarget("hit")
proc intSelf(a: int) =
  let s = @[a]
  let t = s
  if not (t == s): symexTarget("hit")

let eqCell = cellKey(axStdlibBody, "system.==")
let fdom = sampled([NaN, 0.0, -0.0, 1.0])
let idom = sampled([0, 1, 4])

suite "PRC-STR-a2: payload aliasing under seq ==":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 517
  test "callBoundary declines":
    pinDecline(callBoundary, eqCell, feUnsupportedOp, needle = "payload")
  test "letAlias declines":
    pinDecline(letAlias, eqCell, feUnsupportedOp, needle = "payload")
  test "varCopy declines":
    pinDecline(varCopy, eqCell, feUnsupportedOp, needle = "payload")
  test "varParam declines":
    pinDecline(varParam, eqCell, feUnsupportedOp, needle = "payload")
  test "fieldLocal declines":
    pinDecline(fieldLocal, eqCell, feUnsupportedOp, needle = "payload")
  test "fieldField declines":
    pinDecline(fieldField, eqCell, feUnsupportedOp, needle = "payload")
  test "sinkArg declines":
    pinDecline(sinkArg, eqCell, feUnsupportedOp, needle = "payload")
  test "lentArg declines":
    pinDecline(lentArg, eqCell, feUnsupportedOp, needle = "payload")
  test "tupSelf declines":
    pinDecline(tupSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "tupAlias declines":
    pinDecline(tupAlias, eqCell, feUnsupportedOp, needle = "payload")
  test "seqOfSeqSelf declines":
    pinDecline(seqOfSeqSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "seqOfSeqAlias declines":
    pinDecline(seqOfSeqAlias, eqCell, feUnsupportedOp, needle = "payload")
  test "userNr declines":
    pinDecline(userNr, eqCell, feUnsupportedOp, needle = "payload")
  test "freshFloat declines":
    pinDecline(freshFloat, eqCell, feUnsupportedOp, needle = "payload")
  test "a fresh operand shares with nothing: exact":
    check pinExact(freshVsLocal, eqCell, domain = fdom).status == sxSat
  test "an array is a value: exact":
    check pinExact(arrSelf, eqCell, domain = fdom).status == sxSat
  test "a reflexive element: the shortcut changes nothing, exact":
    check pinExact(intSelf, eqCell, domain = idom).status == sxUnsat
