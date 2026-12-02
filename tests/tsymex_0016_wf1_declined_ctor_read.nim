## RFC-0016 WF-1. A read taken straight off a declined constructor expression
## (`T(...).field`, not off a variable bound to it) declines with the
## constructor's own decline kind. It ended in
## `weInternalWalkerFault` (`lowerLeafInExpr` met the declined constructor's
## `iekZeroValue` placeholder as the receiver of an `isVariantField`).
## The constructor declined here was a multi-case object with a symbolic
## discriminant (`itMultiVariant`, ADR-0029). HRV-07b/07c made that carrier
## exact, so those eight shapes are pinned exact below (`TwoAxis`), with
## twins; the declined-read invariant is pinned on a carrier that still
## declines: a variant that also carries a table with an unsupported key type
## (`OneAxis`), so the constructor itself declines.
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

type
  OneAxis = object
    arr: array[3, int]
    sq: seq[int]
    tab: Table[(int, int), int]
    case kind: KindA
    of kaX: ax: int
    of kaY: ay: int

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

proc oneArm(x: KindA) =
  if OneAxis(kind: x).ax == 7: symexTarget("hit")

proc oneDisc(x: KindA) =
  if OneAxis(kind: x).kind == kaX: symexTarget("hit")

proc oneBound(x: KindA) =
  let v = OneAxis(kind: x)
  if v.ax == 7: symexTarget("hit")

proc oneArray(x: KindA) =
  if OneAxis(kind: x).arr[1] == 7: symexTarget("hit")

proc oneSeq(x: KindA) =
  if OneAxis(kind: x).sq[0] == 7: symexTarget("hit")

proc oneTakes(t: OneAxis): int = t.arr[0]

proc oneCallArg(x: KindA) =
  if oneTakes(OneAxis(kind: x)) == 7: symexTarget("hit")

proc oneTakesArm(t: OneAxis): int = t.ax

proc oneCallArgArm(x: KindA) =
  if oneTakesArm(OneAxis(kind: x)) == 7: symexTarget("hit")

# refuting / satisfying twins of the now-exact multi-case shapes
proc armReadSat(x: int) =
  if TwoAxis(axis1: kaX, axis2: kbP, a1: x).a1 == 7: symexTarget("hit")

proc armReadUnsat(x: KindA) =
  if TwoAxis(axis1: kaX, axis2: kbP, a1: 3).a1 == 7 and x == kaX:
    symexTarget("hit")

proc secondAxisSat(x: int) =
  if TwoAxis(axis1: kaX, axis2: kbQ, b2: x).b2 == 7: symexTarget("hit")

proc discReadUnsat(x: KindA) =
  if TwoAxis(axis1: x, axis2: kbP).axis1 != x: symexTarget("hit")

proc boundSat(x: int) =
  let v = TwoAxis(axis1: kaX, axis2: kbP, a1: x)
  if v.a1 == 7: symexTarget("hit")

proc arrayIndexSat(x: int) =
  if TwoAxis(axis1: kaX, axis2: kbP, arr: [0, x, 0]).arr[1] == 7:
    symexTarget("hit")

proc seqIndexSat(x: int) =
  if TwoAxis(axis1: kaX, axis2: kbP, sq: @[x]).sq[0] == 7: symexTarget("hit")

proc callArgSat(x: int) =
  if takes(TwoAxis(axis1: kaX, axis2: kbP, arr: [x, 0, 0])) == 7:
    symexTarget("hit")

proc callArgArmSat(x: int) =
  if takesArm(TwoAxis(axis1: kaX, axis2: kbP, a1: x)) == 7:
    symexTarget("hit")

suite "RFC-0016 WF-1: a read off a constructor expression":
  test "the arm-specific read is exact (FieldDefect when the arm is off)":
    check pinFind(armRead, tLabel("hit")).status == sxRaised
    check pinFind(armReadSat, tLabel("hit")).status == sxSat
    check pinFind(armReadUnsat, tLabel("hit")).status == sxUnsat
  test "the second axis' arm-specific read is exact":
    check pinFind(armReadSecondAxis, tLabel("hit")).status == sxRaised
    check pinFind(secondAxisSat, tLabel("hit")).status == sxSat
  test "the discriminant read is exact":
    check pinFind(discRead, tLabel("hit")).status == sxSat
    check pinFind(discReadUnsat, tLabel("hit")).status == sxUnsat
  test "the same read after a binding is exact":
    check pinFind(boundFirst, tLabel("hit")).status == sxRaised
    check pinFind(boundSat, tLabel("hit")).status == sxSat
  test "an array index is exact":
    check pinFind(arrayIndex, tLabel("hit")).status == sxUnsat
    check pinFind(arrayIndexSat, tLabel("hit")).status == sxSat
  test "a seq index is exact (IndexDefect on the empty seq)":
    check pinFind(seqIndex, tLabel("hit")).status == sxRaised
    check pinFind(seqIndexSat, tLabel("hit")).status == sxSat
  test "a call argument is exact":
    check pinFind(callArg, tLabel("hit")).status == sxUnsat
    check pinFind(callArgSat, tLabel("hit")).status == sxSat
  test "an arm read in the callee of a call argument is exact":
    check pinFind(callArgArm, tLabel("hit")).status == sxRaised
    check pinFind(callArgArmSat, tLabel("hit")).status == sxSat
  test "the arm-specific read declines (declined carrier)":
    pinDecline(oneArm, ck("oneArm"), seUnsupportedTableKeyType)
  test "the discriminant read declines (declined carrier)":
    pinDecline(oneDisc, ck("oneDisc"), seUnsupportedTableKeyType)
  test "the same read after a binding declines (declined carrier)":
    pinDecline(oneBound, ck("oneBound"), seUnsupportedTableKeyType)
  test "an array index declines (declined carrier)":
    pinDecline(oneArray, ck("oneArray"), seUnsupportedTableKeyType)
  test "a seq index declines (declined carrier)":
    pinDecline(oneSeq, ck("oneSeq"), seUnsupportedTableKeyType)
  test "a call argument declines (declined carrier)":
    pinDecline(oneCallArg, ck("oneCallArg"), seUnsupportedTableKeyType)
  test "an arm read in the callee of a call argument declines (declined carrier)":
    pinDecline(oneCallArgArm, ck("oneCallArgArm"), seUnsupportedTableKeyType)
  test "a plain field of a declined plain constructor declines":
    pinDecline(plainRead, ck("plainRead"), seUnsupportedTableKeyType)
  test "the declined field of a declined plain constructor declines":
    pinDecline(plainTabRead, ck("plainTabRead"), seUnsupportedTableKeyType)
  test "version floor":
    check parseInt(symexWalkerVersion) >= 510
