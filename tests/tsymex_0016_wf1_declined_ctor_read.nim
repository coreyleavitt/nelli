## RFC-0016 WF-1. A read taken straight off a declined constructor expression
## (`T(...).field`, not off a variable bound to it) declines with the
## constructor's own `feUnsupportedExprKind`. It ended in
## `weInternalWalkerFault` (`lowerLeafInExpr` met the declined constructor's
## `iekZeroValue` placeholder as the receiver of an `isVariantField`).
## The constructor declined here is a multi-case object with a symbolic
## discriminant (`itMultiVariant`, ADR-0029).
import std/[unittest, strutils, tables]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import ./s8cu_helpers

template ck(name: static string): CellKey = cellKey(axConstruct, "wf1/" & name)

type
  KindA = enum kaX, kaY
  KindB = enum kbP, kbQ
  TwoAxis = object
    arr: array[3, int]
    sq: seq[int]
    case axis1: KindA
    of kaX: a1: int
    of kaY: a2: int
    case axis2: KindB
    of kbP: b1: int
    of kbQ: b2: int

type Plain = object
  p: int
  tab: Table[(int, int), int]

proc plainRead(x: int) =
  if Plain(p: x).p == 7: symexTarget("hit")

proc plainTabRead(x: int) =
  if Plain(p: x).tab.len == 7: symexTarget("hit")

proc armRead(x: KindA) =
  if TwoAxis(axis1: x, axis2: kbP).a1 == 7: symexTarget("hit")

proc armReadSecondAxis(x: KindB) =
  if TwoAxis(axis1: kaX, axis2: x).b2 == 7: symexTarget("hit")

proc discRead(x: KindA) =
  if TwoAxis(axis1: x, axis2: kbP).axis1 == kaX: symexTarget("hit")

proc boundFirst(x: KindA) =
  let v = TwoAxis(axis1: x, axis2: kbP)
  if v.a1 == 7: symexTarget("hit")

proc arrayIndex(x: KindA) =
  if TwoAxis(axis1: x, axis2: kbP).arr[1] == 7: symexTarget("hit")

proc seqIndex(x: KindA) =
  if TwoAxis(axis1: x, axis2: kbP).sq[0] == 7: symexTarget("hit")

proc takes(t: TwoAxis): int = t.arr[0]

proc callArg(x: KindA) =
  if takes(TwoAxis(axis1: x, axis2: kbP)) == 7: symexTarget("hit")

proc takesArm(t: TwoAxis): int = t.a1

proc callArgArm(x: KindA) =
  if takesArm(TwoAxis(axis1: x, axis2: kbP)) == 7: symexTarget("hit")

suite "RFC-0016 WF-1: a read off a declined constructor":
  test "the arm-specific read declines":
    pinDecline(armRead, ck("armRead"), feUnsupportedExprKind)
  test "the second axis' arm-specific read declines":
    pinDecline(armReadSecondAxis, ck("armReadSecondAxis"), feUnsupportedExprKind)
  test "the discriminant read declines":
    pinDecline(discRead, ck("discRead"), feUnsupportedExprKind)
  test "the same read after a binding declines":
    pinDecline(boundFirst, ck("boundFirst"), feUnsupportedExprKind)
  test "an array index declines":
    pinDecline(arrayIndex, ck("arrayIndex"), feUnsupportedExprKind)
  test "a seq index declines":
    pinDecline(seqIndex, ck("seqIndex"), feUnsupportedExprKind)
  test "a call argument declines":
    pinDecline(callArg, ck("callArg"), feUnsupportedExprKind)
  test "an arm read in the callee of a call argument declines":
    pinDecline(callArgArm, ck("callArgArm"), feUnsupportedExprKind)
  test "a plain field of a declined plain constructor declines":
    pinDecline(plainRead, ck("plainRead"), seUnsupportedTableKeyType)
  test "the declined field of a declined plain constructor declines":
    pinDecline(plainTabRead, ck("plainTabRead"), seUnsupportedTableKeyType)
  test "version floor":
    check parseInt(symexWalkerVersion) >= 510
