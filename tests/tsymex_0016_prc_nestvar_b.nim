## RFC-0016 PRC-NESTVAR part b (W-71c). The writes of a `case` object whose
## `case` part sits inside a branch of another: a write to the nested
## discriminator (`v.j = jb`) and to the parent's (`v.k = kb`), and the field of
## a nested axis through a `ref`. Every shape goes through `symexFind`, pinned
## against the compiled program (`pinExact`/`pinDecline`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  K = enum ka, kb
  J = enum ja, jb
  J3 = enum j1, j2, j3
  Nested = object
    case k: K
    of ka:
      case j: J
      of ja: x: int
      of jb: y: int
    of kb: z: int
  Shared = object              ## two values of the nested discriminator share a branch
    case k: K
    of ka:
      case j: J3
      of j1, j2: x: int
      of j3: y: int
    of kb: z: int
  Both = object                ## the nested part sits under two values of the parent
    case k: J3
    of j1, j2:
      case j: J
      of ja: x: int
      of jb: y: int
    of j3: z: int
  Holder = object
    tag: int
    n: Nested
  NRef = ref Nested

let objCell = cellKey(axTypeClass, "object")
let idom = sampled([0, 1, 3, 4])

# -- a write of the nested discriminator, by value --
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
# a shared branch: the write changes the value, not the branch; x survives
proc sharedChange(a: int) =
  var v = Shared(k: ka, j: j1, x: a)
  v.j = j2
  if v.x == 3 and v.j == j2: symexTarget("hit")
proc sharedBranchChange(a: int) =
  var v = Shared(k: ka, j: j1, x: a)
  v.j = j3
  if v.y == 3: symexTarget("hit")
# a symbolic right-hand side
proc writeJSym(a: int) =
  var v = Nested(k: ka, j: ja, x: 3)
  v.j = (if a > 2: ja else: jb)
  if v.x == 3: symexTarget("hit")
# the parent's discriminator
proc parentSame(a: int) =
  var v = Nested(k: ka, j: jb, y: a)
  v.k = ka
  if v.y == 3: symexTarget("hit")
proc parentChange(a: int) =
  var v = Nested(k: ka, j: jb, y: a)
  v.k = kb
  if v.z == 3: symexTarget("hit")
proc parentShared(a: int) =
  var v = Both(k: j1, j: jb, y: a)
  v.k = j2
  if v.y == 3 and v.j == jb: symexTarget("hit")
proc parentSharedOut(a: int) =
  var v = Both(k: j1, j: jb, y: a)
  v.k = j3
  if v.z == 3: symexTarget("hit")
# both discriminators symbolic, through a parameter
proc paramJ(v: Nested) =
  var w = v
  if w.k == ka:
    w.j = jb
    if w.y == 3: symexTarget("hit")
proc paramK(v: Nested) =
  var w = v
  w.k = ka
  if w.k == ka and w.j == jb and w.y == 3: symexTarget("hit")
# inside a seq element and an object field
proc seqElemJ(a: int) =
  var s = @[Nested(k: ka, j: ja, x: a), Nested(k: kb, z: 1)]
  s[0].j = ja
  if s[0].x == 3: symexTarget("hit")
proc seqElemJChange(a: int) =
  var s = @[Nested(k: ka, j: ja, x: a), Nested(k: kb, z: 1)]
  s[0].j = jb
  if s[0].y == 3: symexTarget("hit")
proc fieldJ(a: int) =
  var h = Holder(tag: 1, n: Nested(k: ka, j: ja, x: a))
  h.n.j = ja
  if h.n.x == 3: symexTarget("hit")
proc fieldJWrongOuter(a: int) =
  var h = Holder(tag: 1, n: Nested(k: kb, z: a))
  h.n.j = ja
  if h.tag == 1: symexTarget("hit")
# through a ref
proc refRead(a: int) =
  let r = NRef(k: ka, j: ja, x: a)
  if r.x == 3: symexTarget("hit")
proc refWrite(a: int) =
  let r = NRef(k: ka, j: ja, x: 0)
  r.x = a
  if r.x == 3: symexTarget("hit")
proc refWrongInner(a: int) =
  let r = NRef(k: ka, j: ja, x: a)
  if r.y == 3: symexTarget("hit")
proc refWrongOuter(a: int) =
  let r = NRef(k: kb, z: a)
  if r.x == 3: symexTarget("hit")
proc refJWrite(a: int) =
  let r = NRef(k: ka, j: ja, x: a)
  r.j = ja
  if r.x == 3: symexTarget("hit")
proc refJChange(a: int) =
  let r = NRef(k: ka, j: ja, x: a)
  r.j = jb
  if r.y == 3: symexTarget("hit")
proc refParam(r: NRef) =
  if r != nil and r.k == ka and r.j == ja and r.x == 3: symexTarget("hit")
# unchecked
proc uncheckedJ(a: int) =
  var v = Nested(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.j = jb
  if v.y == 3: symexTarget("hit")
proc uncheckedJN(a: int) =
  var v = Nested(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.j = jb
  if v.y == 3 and a != 3: symexTarget("hit")
proc uncheckedK(a: int) =
  var v = Nested(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.z == 3: symexTarget("hit")

suite "PRC-NESTVAR-b: writes of a nested case object":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 554
  test "the nested discriminator, same value":
    check pinExact(writeJSame, objCell, domain = idom).status == sxSat
  test "the nested discriminator, another branch":
    check pinExact(writeJChange, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "the nested discriminator under the wrong outer branch":
    check pinExact(writeJWrongOuter, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a shared branch":
    check pinExact(sharedChange, objCell, domain = idom).status == sxSat
    check pinExact(sharedBranchChange, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a symbolic right-hand side":
    check pinExact(writeJSym, objCell, domain = idom).status == sxSat
    check pinExact(writeJSym, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "the parent discriminator":
    check pinExact(parentSame, objCell, domain = idom).status == sxSat
    check pinExact(parentChange, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(parentShared, objCell, domain = idom).status == sxSat
    check pinExact(parentSharedOut, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "both discriminators symbolic":
    check pinExact(paramJ, objCell, domain = boundaryOf(Nested)).status == sxSat
    check pinExact(paramJ, objCell, target = tRaisedExn("FieldDefect"), domain = boundaryOf(Nested)).status == sxRaised
    check pinExact(paramK, objCell, domain = boundaryOf(Nested)).status == sxSat
  test "inside a seq element and an object field":
    check pinExact(seqElemJ, objCell, domain = idom).status == sxSat
    check pinExact(seqElemJChange, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(fieldJ, objCell, domain = idom).status == sxSat
    check pinExact(fieldJWrongOuter, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a nested axis through a ref":
    check pinExact(refRead, objCell, domain = idom).status == sxSat
    check pinExact(refWrite, objCell, domain = idom).status == sxSat
    check pinExact(refWrongInner, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(refWrongOuter, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "the nested discriminator through a ref":
    check pinExact(refJWrite, objCell, domain = idom).status == sxSat
    check pinExact(refJChange, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a ref parameter":
    check pinExact(refParam, objCell, domain = boundaryOf(NRef)).status == sxSat
  test "an unchecked write":
    # W-71f (slice B): `v.j = jb` over the nested union is exact on c (y reads
    # x's bytes); pinned against the compiled object. cpp keeps no image;
    # since PRC-53f the nested part's member stays `ja`'s, so `y` is read
    # through a member that is not live: undefined.
    when defined(cpp):
      pinDecline(uncheckedJ, objCell, ubInactiveVariantField)
      # k9d-witness: tUndefined target: an inactive-variant-member read is undefined behaviour, which pinFind does not judge and no native run can observe
      check symexFind(uncheckedJ, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat
    else:
      check pinFind(uncheckedJ, tLabel("hit")).status == sxSat
      check pinFind(uncheckedJN, tLabel("hit")).status == sxUnsat
    # W-71d (PRC-NESTVAR-c): the parent's write is modelled, a fresh new arm
    # (read since W-71f slice B from the bytes: `z` is 8 bytes at the offset of
    # `j`, whose padding no write reached, so the read is untrusted)
    # c: `feGlobalHavoc` (W-71f slice E, 6fb9053f, moved it from the dwmHavoc
    # `feUncheckedDiscBytes`). cpp keeps no byte image, so `z` is never read
    # from `j`'s padding there: the new arm stays the dwmHavoc fresh value
    # (`feUncheckedDiscBytes`), still an untrusted decline on that backend.
    # PRC-53f: the parent's member stays `ka`'s, so `z` is read through a
    # member that is not live: undefined.
    when defined(cpp):
      pinDecline(uncheckedK, objCell, ubInactiveVariantField)
      # k9d-witness: tUndefined target: an inactive-variant-member read is undefined behaviour, which pinFind does not judge and no native run can observe
      check symexFind(uncheckedK, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat
    else:
      pinDecline(uncheckedK, objCell, feGlobalHavoc)
