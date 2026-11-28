## RFC-0016 PRC-NESTVAR (W-71b). An object whose `case` part sits inside a
## branch of another `case` part. REC-OBJ made the type unsupported (every use
## declined by name); the nested part is now an axis of the multi-variant with
## a parent guard (`VariantAxis.parentTags`): a read or write of a field under
## it, or of its discriminator, is gated by the parent discriminator selecting
## the branch it is declared in, conjoined with its own arm membership
## (`axisGate`), so a wrong outer branch raises `FieldDefect` as Nim does.
## Every shape goes through `symexFind`, pinned against the compiled program.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  K = enum ka, kb
  J = enum ja, jb
  M = enum ma, mb
  Nested = object
    case k: K
    of ka:
      case j: J
      of ja: x: int
      of jb: y: int
    of kb: z: int
  Deep = object
    case k: K
    of ka:
      case j: J
      of ja:
        case m: M
        of ma: q: int
        of mb: r: int
      of jb: y: int
    of kb: z: int
  Holder = object
    tag: int
    n: Nested

# -- construction of each branch path and a read under it --
proc readX(a: int) =
  let v = Nested(k: ka, j: ja, x: a)
  if v.x == 3: symexTarget("hit")
proc readY(a: int) =
  let v = Nested(k: ka, j: jb, y: a)
  if v.y == 3: symexTarget("hit")
proc readZ(a: int) =
  let v = Nested(k: kb, z: a)
  if v.z == 3: symexTarget("hit")
# -- a read of the nested discriminator --
proc readJ(a: int) =
  let v = Nested(k: ka, j: ja, x: a)
  if v.j == ja and a == 3: symexTarget("hit")
proc readJDefault(a: int) =
  # the nested discriminator the constructor does not name is its default
  let v = Nested(k: ka)
  if v.j == ja and a == 3: symexTarget("hit")
# -- a read under the wrong outer branch, and the right outer, wrong inner --
proc wrongOuter(a: int) =
  let v = Nested(k: kb, z: a)
  if v.x == 3: symexTarget("hit")
proc wrongInner(a: int) =
  let v = Nested(k: ka, j: ja, x: a)
  if v.y == 3: symexTarget("hit")
proc wrongOuterDisc(a: int) =
  let v = Nested(k: kb, z: a)
  if v.j == ja: symexTarget("hit")
# -- a write to a nested field; a nested discriminator write --
proc writeX(a: int) =
  var v = Nested(k: ka, j: ja, x: 0)
  v.x = a
  if v.x == 3: symexTarget("hit")
proc writeXWrongInner(a: int) =
  var v = Nested(k: ka, j: jb, y: 0)
  v.x = a
  if v.x == 3: symexTarget("hit")
proc writeJSame(a: int) =
  var v = Nested(k: ka, j: ja, x: a)
  v.j = ja
  if v.x == 3: symexTarget("hit")
proc writeJChange(a: int) =
  var v = Nested(k: ka, j: ja, x: a)
  v.j = jb
  if v.y == 3: symexTarget("hit")
proc writeJWrongOuter(a: int) =
  var v = Nested(k: kb, z: a)
  v.j = jb
  if v.z == 3: symexTarget("hit")
# -- the object as a parameter, both discriminators symbolic --
proc paramCase(v: Nested) =
  case v.k
  of ka:
    case v.j
    of ja:
      if v.x == 3: symexTarget("hit")
    of jb: discard
  of kb: discard
proc paramCaseInner(v: Nested) =
  case v.k
  of ka:
    case v.j
    of ja: discard
    of jb:
      if v.y == 3: symexTarget("hit")
  of kb: discard
proc paramWrongInner(v: Nested) =
  if v.k == ka and v.j == ja and v.y == 3: symexTarget("hit")
# -- inside a seq element and an object field --
proc inSeq(a: int) =
  let s = @[Nested(k: ka, j: ja, x: a), Nested(k: kb, z: 1)]
  if s[0].x == 3: symexTarget("hit")
proc inSeqWrong(a: int) =
  let s = @[Nested(k: ka, j: ja, x: a), Nested(k: kb, z: 1)]
  if s[1].x == 3: symexTarget("hit")
proc inField(a: int) =
  let h = Holder(tag: 1, n: Nested(k: ka, j: jb, y: a))
  if h.n.y == 3: symexTarget("hit")
proc inFieldWrong(a: int) =
  let h = Holder(tag: 1, n: Nested(k: ka, j: jb, y: a))
  if h.n.x == 3: symexTarget("hit")
# -- three levels deep --
proc deepRead(a: int) =
  let v = Deep(k: ka, j: ja, m: mb, r: a)
  if v.r == 3: symexTarget("hit")
proc deepWrongMid(a: int) =
  let v = Deep(k: ka, j: jb, y: a)
  if v.q == 3: symexTarget("hit")
proc deepWrongOuter(a: int) =
  let v = Deep(k: kb, z: a)
  if v.m == ma: symexTarget("hit")
proc deepParam(v: Deep) =
  case v.k
  of ka:
    case v.j
    of ja:
      case v.m
      of ma:
        if v.q == 3: symexTarget("hit")
      of mb: discard
    of jb: discard
  of kb: discard
# -- control: a one-level variant --
type Flat = object
  case k: K
  of ka: x: int
  of kb: z: int
proc flatRead(a: int) =
  let v = Flat(k: ka, x: a)
  if v.x == 3: symexTarget("hit")

let objCell = cellKey(axTypeClass, "object")
let idom = sampled([0, 1, 3, 4])

suite "PRC-NESTVAR: a case part inside a branch of another":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 531
  test "construction of each branch path and a read under it":
    check pinExact(readX, objCell, domain = idom).status == sxSat
    check pinExact(readY, objCell, domain = idom).status == sxSat
    check pinExact(readZ, objCell, domain = idom).status == sxSat
  test "a read of the nested discriminator":
    check pinExact(readJ, objCell, domain = idom).status == sxSat
    check pinExact(readJDefault, objCell, domain = idom).status == sxSat
  test "a read under the wrong outer branch raises FieldDefect":
    check pinExact(wrongOuter, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(wrongOuterDisc, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a read under the right outer, wrong inner branch raises FieldDefect":
    check pinExact(wrongInner, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a write to a nested field":
    check pinExact(writeX, objCell, domain = idom).status == sxSat
    check pinExact(writeXWrongInner, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a nested discriminator write declines by name (W-71c)":
    # The write path never reaches `discReassignStmt`'s gated nested-axis
    # arm; it declines upstream. Never a wrong verdict; the exact model is
    # the open remainder W-71c.
    pinDecline(writeJSame, objCell, feUnsupportedStmtKind)
    pinDecline(writeJChange, objCell, feUnsupportedStmtKind)
    pinDecline(writeJWrongOuter, objCell, feUnsupportedStmtKind)
  test "the object as a parameter with symbolic discriminators":
    check pinExact(paramCase, objCell, domain = boundaryOf(Nested)).status == sxSat
    check pinExact(paramCaseInner, objCell, domain = boundaryOf(Nested)).status == sxSat
    check pinExact(paramWrongInner, objCell, target = tRaisedExn("FieldDefect"),
                   domain = boundaryOf(Nested)).status == sxRaised
  test "inside a seq element":
    check pinExact(inSeq, objCell, domain = idom).status == sxSat
    check pinExact(inSeqWrong, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "inside an object field":
    check pinExact(inField, objCell, domain = idom).status == sxSat
    check pinExact(inFieldWrong, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "three levels deep":
    check pinExact(deepRead, objCell, domain = idom).status == sxSat
    check pinExact(deepWrongMid, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(deepWrongOuter, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(deepParam, objCell, domain = boundaryOf(Deep)).status == sxSat
  test "a one-level variant is still exact (control)":
    check pinExact(flatRead, objCell, domain = idom).status == sxSat
