## RFC-0016 PRC-NESTVAR part d (W-71e, first slice). The C layout of a nested
## `case` object, derived from the type and set against the compiled object.
##
## Nim emits a `case` part inside a branch of another as one more member of
## that branch's struct: the branch's fields, the inner discriminator, then the
## inner anonymous union at the next multiple of its largest alignment; the
## outer union starts after the outer discriminator at the next multiple of the
## largest alignment of the outer arms. `multiVariantLayout` derives every
## offset from the field types by those C ABI rules, with no per-shape number.
## This file builds with `--fieldChecks:off` (its `.nim.cfg`), where `addr v.f`
## of any field, in or out of the active branch, is a plain `&v.f`, so the
## derived offset of EVERY field (each discriminator and each arm field) and the
## object's size are checked against the compiled object, on c and on cpp. The
## two backends agree on every shape here.
##
## The overlay is the bytes: a field of another branch at the same place and
## size reads what was written there (checked below for a `uncheckedAssign`
## write of the outer tag, `v.k = kb`, which stores byte 0 and nothing else).
##
## W-71f slice A (the last suite): the walker carries those bytes
## (`SymVal.mvImage`) of a value multi-variant on c, built by construction, a
## free parameter and a zeroed local and kept by an in-arm field write, and an
## out-of-arm READ is the image's bytes. No discriminator write is involved;
## the axis write, the heap cell and the out-of-arm write are the remainder.
## PRC-53f: a `{.packed.}` object's layout is derived too (every member at
## alignment 1), set against the compiled object; on cpp a read through a
## member that is not live (the nested part's own, or its parent's) is
## `ubInactiveVariantField`.
import std/[unittest, macros, strutils, options]
import nelli
import nelli/symex
import nelli/smt/dsl_typebridge
import nelli/smt/variant_layout
import nelli/smt/types
import nelli/smt/buildprofile
import ./s8cu_helpers

type
  K = enum ka, kb
  J = enum ja, jb
  J3 = enum j1, j2, j3
  Kw = enum kwa, kwb, kwc
  Wd = object                  ## the shape the earlier slices pinned
    case k: K
    of ka:
      case j: J
      of ja: x: int
      of jb: y: int
    of kb:
      z: uint8
      w: int64
  Sm = object                  ## int32 / int8 under the inner part, float after int8
    case k: K
    of ka:
      case j: J
      of ja: x: int32
      of jb: y: int8
    of kb:
      z: int8
      f: float
  Pf = object                  ## a plain field first; an arm with its own fields and a part
    pre: int8
    case k: K
    of ka:
      a: int16
      case j: J
      of ja:
        p: int32
        q: int8
      of jb: y: int64
    of kb: z: int32
  Sh = object                  ## two tags share the nested part's branch
    case k: J3
    of j1, j2:
      case j: J
      of ja: x: int
      of jb: y: int
    of j3: z: int
  Dp = object                  ## three deep, a float32 and an int16 at the bottom
    case k: K
    of ka:
      case j: J
      of ja:
        case m: J
        of ja: p: int8
        of jb: q: float32
      of jb: y: int16
    of kb: z: int64
  PkW {.packed.} = object      ## PRC-53f: `Wd` packed, every member at 1
    case k: K
    of ka:
      case j: J
      of ja: x: int
      of jb: y: int
    of kb:
      z: uint8
      w: int64
  PkT {.packed.} = object      ## PRC-53f: two top parts and a nested one, packed
    pre: int16
    case k: K
    of ka:
      a: int8
      case j: J
      of ja: x: int32
      of jb: y: int16
    of kb: z: int64
    case m: J
    of ja: p: int8
    of jb: q: int64
  Two = object                 ## a part in each branch of the outer one
    case k: K
    of ka:
      case j: J
      of ja: x: int8
      of jb: y: int32
    of kb:
      w: int8
      case m: J
      of ja: p: int64
      of jb: r: int16
  Bl = object                  ## a bool discriminator inside, small arms
    case k: K
    of ka:
      case b: bool
      of true: u: int16
      of false: v: float32
    of kb: z: int8
  Nu = object                  ## the inner part is the branch's only member and empty in one arm
    case k: K
    of ka:
      case j: J
      of ja: discard
      of jb: y: int8
    of kb: z: int32
  Nf = object                  ## a field of a type the layout does not derive
    case k: K
    of ka:
      case j: J
      of ja: x: string
      of jb: y: int
    of kb: z: int

proc innerTypeSym(T: NimNode): NimNode =
  let inst = T.getTypeInst
  if inst.kind == nnkBracketExpr and inst.len == 2 and
     inst[0].kind in {nnkSym, nnkIdent} and inst[0].strVal == "typeDesc":
    inst[1]
  else:
    inst

macro mlPins(T: typedesc; v: untyped): untyped =
  ## (the walker's layout dump, the compiled object's), as `layoutPins`.
  let ty = classifyType(innerTypeSym(T)).ty
  let lay = multiVariantLayout(ty)
  var nat = newCall(ident"&", newLit("size="),
                    newCall(ident"$", newCall(ident"sizeof", T)))
  for p in multiLayoutPlaces(lay):
    # `addr` of a discriminator is refused by the compiler: `offsetOf` there
    var isDisc = false
    for d in lay.discs:
      if d.name == p.name: isDisc = true
    let off =
      if isDisc: newCall(ident"offsetOf", T, ident p.name)
      else:
        newCall(ident"-",
          newTree(nnkCast, ident"int", newCall(ident"addr", newDotExpr(v, ident p.name))),
          newTree(nnkCast, ident"int", newCall(ident"addr", v)))
    nat = newCall(ident"&", nat, newCall(ident"&", newLit(";" & p.name & "@"),
                                         newCall(ident"$", off)))
  result = newTree(nnkTupleConstr, newLit(multiLayoutDump(lay)), nat)

macro mlDeclined(T: typedesc): untyped =
  let lay = multiVariantLayout(classifyType(innerTypeSym(T)).ty)
  newLit(if lay.ok: "" else: lay.why)

macro mlRejectsOthers(T: typedesc): untyped =
  let ty = classifyType(innerTypeSym(T)).ty
  newLit(multiVariantLayout(ty, cpuAmd64, enLittle, 64).ok and
         not multiVariantLayout(ty, cpuAmd64, enLittle, 64, "union").ok and
         not multiVariantLayout(ty, cpuAmd64, enBig, 64).ok and
         not multiVariantLayout(ty, cpuI386, enLittle, 32).ok)

macro mlPlace(T: typedesc; name: static string): untyped =
  ## (offset, size) of the field `name` in the derived layout.
  let lay = multiVariantLayout(classifyType(innerTypeSym(T)).ty)
  for p in multiLayoutPlaces(lay):
    if p.name == name: return newTree(nnkTupleConstr, newLit(p.off), newLit(p.size))
  error("no field " & name)

# -- W-71f slice A: the byte image of a nested layout, read out of the arm --
# Construction alone fixes these bytes: `Wd(k: ka, j: ja, x: a)` writes `j`
# (1 byte at 8) and `x` (8 bytes at 16), and `z` (uint8 at 8) and `w` (int64
# at 16) read those same bytes, with no discriminator write.
let objCell = cellKey(axTypeClass, "object")
proc rW(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  if v.w == 3: symexTarget("hit")
proc rWNot(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  if v.w == 3 and a != 3: symexTarget("hit")
proc rZa(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  if v.z == 0: symexTarget("hit")
proc rZaNot(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  if v.z != 0: symexTarget("hit")
proc rZb(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  if v.z == 1: symexTarget("hit")
proc rZbNot(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  if v.z != 1: symexTarget("hit")
proc rXofW(a: int) =
  var v = Wd(k: kb, z: 1, w: a)
  if v.x == 3: symexTarget("hit")
proc rXofWNot(a: int) =
  var v = Wd(k: kb, z: 1, w: a)
  if v.x == 3 and a != 3: symexTarget("hit")
proc rYofW(a: int) =
  var v = Wd(k: kb, z: 1, w: a)
  if v.y == 3: symexTarget("hit")
proc rWrite(a: int) =
  # an in-arm write lands in the bytes the other branch's field reads
  var v = Wd(k: ka, j: ja, x: 0)
  v.x = a
  if v.w == 3: symexTarget("hit")
proc rWriteNot(a: int) =
  var v = Wd(k: ka, j: ja, x: 0)
  v.x = a
  if v.w == 3 and a != 3: symexTarget("hit")
proc rPad(a: int) =
  # bytes 9..15 are padding no write reached: not a value to pin
  var v = Wd(k: ka, j: ja, x: a)
  if v.k == ka and v.x == a and v.w == a: symexTarget("hit")
proc rParam(v: Wd) =
  if v.k == ka and v.j == ja and v.w == 3 and v.x != 3: symexTarget("hit")
proc rParamOk(v: Wd) =
  if v.k == ka and v.j == ja and v.w == 3 and v.x == 3: symexTarget("hit")
proc rParamZ(v: Wd) =
  if v.k == ka and v.j == jb and v.z != 1: symexTarget("hit")

# -- W-71f slice B: a discriminator write moves the bytes, not the fields --
# `v.k = kb` stores byte 0 and nothing else; the nested discriminator and the
# new arm's fields are then the bytes in the image. Natively (checked by the
# `pinFind` replay): `z` reads `j`'s byte, `w` reads `x`'s, `v.k = ka` back
# reads `j` from `z`'s byte, and `v.j = jb` over `ja` reads `y` as `x`'s.
proc wJ(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.j = jb
  if v.y == 3: symexTarget("hit")
proc wJNot(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.j = jb
  if v.y == 3 and a != 3: symexTarget("hit")
proc wKbW(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.w == 3: symexTarget("hit")
proc wKbWNot(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.w == 3 and a != 3: symexTarget("hit")
proc wKbZ(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.z == 1: symexTarget("hit")
proc wKbZWrong(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.z == 0: symexTarget("hit")
proc wBack(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
    v.k = ka
  if v.j == jb and v.y == 3: symexTarget("hit")
proc wBackNot(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
    v.k = ka
  if v.y == 3 and a != 3: symexTarget("hit")
proc wBackJ(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
    v.k = ka
  if v.j == ja: symexTarget("hit")
proc wFromKb(a: int) =
  # `z` is 1: `j` is `jb`, and `y` is `w`'s bytes
  var v = Wd(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.j == jb and v.y == 3: symexTarget("hit")
proc wFromKbNot(a: int) =
  var v = Wd(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.y == 3 and a != 3: symexTarget("hit")
proc wFromKbBad(a: int) =
  # `z` is 5: no tag of `J`, and `j`'s value all the same (W-71g)
  var v = Wd(k: kb, z: 5, w: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.j == ja: symexTarget("hit")
proc wFromKbBadT(a: int) =
  var v = Wd(k: kb, z: 5, w: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if ord(v.j) == 5 and v.j != jb: symexTarget("hit")
proc wSh(a: int) =
  # `Sh`'s nested part under two tags: moving between them leaves the bytes
  var v = Sh(k: j1, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = j2
    v.j = ja
  if v.x == 3: symexTarget("hit")
proc wShNot(a: int) =
  var v = Sh(k: j1, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = j2
    v.j = ja
  if v.x == 3 and a != 3: symexTarget("hit")
template ubOnly(fn: untyped) =
  ## cpp (PRC-53f): a read through a member that is not live (the nested
  ## part's own, or its parent's) is decided undefined, nothing declined
  let r = symexFind(fn, tLabel("hit"))
  checkpoint astToStr(fn) & ": " & $r.status & " " & show(r.errors)
  check r.status != sxSat
  check not (r.status == sxUnsat and r.trusted)
  check not r.errors.named(feUncheckedDiscBytes)
  # k9d-witness: tUndefined target: an inactive-variant-member read is undefined behaviour, which pinFind does not judge and no native run can observe
  check symexFind(fn, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat

suite "PRC-NESTVAR-d: the layout of a nested case object":
  test "every field's offset and the size, set against the compiled object":
    var a = Wd(k: ka, j: ja, x: 1)
    let pa = mlPins(Wd, a)
    checkpoint "Wd walker " & pa[0] & " native " & pa[1]
    check pa[0] == pa[1]
    check pa[0] == "size=24;k@0;z@8;w@16;j@8;x@16;y@16"
    var b = Sm(k: ka, j: ja, x: 1)
    let pb = mlPins(Sm, b)
    checkpoint "Sm walker " & pb[0] & " native " & pb[1]
    check pb[0] == pb[1]
    check pb[0] == "size=24;k@0;z@8;f@16;j@8;x@12;y@12"
    var c = Pf(k: ka, pre: 1, a: 2, j: ja, p: 3, q: 4)
    let pc = mlPins(Pf, c)
    checkpoint "Pf walker " & pc[0] & " native " & pc[1]
    check pc[0] == pc[1]
    var d = Sh(k: j1, j: ja, x: 1)
    let pd = mlPins(Sh, d)
    checkpoint "Sh walker " & pd[0] & " native " & pd[1]
    check pd[0] == pd[1]
    check pd[0] == "size=24;k@0;z@8;j@8;x@16;y@16"
    var e = Dp(k: ka, j: ja, m: ja, p: 1)
    let pe = mlPins(Dp, e)
    checkpoint "Dp walker " & pe[0] & " native " & pe[1]
    check pe[0] == pe[1]
    var f = Two(k: ka, j: ja, x: 1)
    let pf = mlPins(Two, f)
    checkpoint "Two walker " & pf[0] & " native " & pf[1]
    check pf[0] == pf[1]
    var g = Bl(k: ka, b: true, u: 1)
    let pg = mlPins(Bl, g)
    checkpoint "Bl walker " & pg[0] & " native " & pg[1]
    check pg[0] == pg[1]
    var h = Nu(k: ka, j: jb, y: 1)
    let ph = mlPins(Nu, h)
    checkpoint "Nu walker " & ph[0] & " native " & ph[1]
    check ph[0] == ph[1]
  test "a packed object: every member at alignment 1 (PRC-53f)":
    var a = PkW(k: ka, j: ja, x: 1)
    let pa = mlPins(PkW, a)
    checkpoint "PkW walker " & pa[0] & " native " & pa[1]
    check pa[0] == pa[1]
    check pa[0] == "size=10;k@0;z@1;w@2;j@1;x@2;y@2"
    var b = PkT(pre: 1, k: ka, a: 2, j: ja, x: 3, m: ja, p: 4)
    let pb = mlPins(PkT, b)
    checkpoint "PkT walker " & pb[0] & " native " & pb[1]
    check pb[0] == pb[1]

  test "a shape whose fields are not scalars is not derived":
    check mlDeclined(Nf).len > 0
    check mlDeclined(Wd).len == 0

  test "the overlay: another branch's field at the same place reads the written bytes":
    # `x` (int at 16) under `ka`; `w` (int64 at 16) under `kb`; `v.k = kb` stores
    # byte 0 only. The places come from the derived layout, not a number.
    check mlPlace(Wd, "x") == mlPlace(Wd, "w")
    check mlPlace(Wd, "x") == mlPlace(Wd, "y")
    check mlPlace(Wd, "j")[0] == mlPlace(Wd, "z")[0]
    var v = Wd(k: ka, j: jb, y: 0x1122334455667788'i64)
    {.cast(uncheckedAssign).}:
      v.k = kb
    check v.w == 0x1122334455667788'i64
    check v.z == uint8(ord(jb))
    {.cast(uncheckedAssign).}:
      v.k = ka
    check v.j == jb and v.y == 0x1122334455667788'i64
    # the nested discriminator's own write: `y` reads `x`'s bytes
    var u = Wd(k: ka, j: ja, x: 77)
    {.cast(uncheckedAssign).}:
      u.j = jb
    check u.y == 77
    check mlPlace(Sm, "x") == (12, 4)
    check mlPlace(Sm, "y") == (12, 1)

  test "the layout is declined, never guessed, for a layout the walker holds no pragma for":
    check mlRejectsOthers(Wd)

  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 573

  # c: the bytes of the union (C11 6.5.2.3 note 95). cpp reads a union member
  # other than the last written as undefined, which no byte image defines
  # (`ubInactiveVariantField`).
  test "an out-of-arm field of a constructed object reads the bytes construction wrote":
    when defined(cpp):
      pinDecline(rW, objCell, ubInactiveVariantField)
      pinDecline(rZa, objCell, ubInactiveVariantField)
      pinDecline(rZb, objCell, ubInactiveVariantField)
      pinDecline(rXofW, objCell, ubInactiveVariantField)
      pinDecline(rYofW, objCell, ubInactiveVariantField)
      pinDecline(rPad, objCell, ubInactiveVariantField)
    else:
      check pinFind(rW, tLabel("hit")).status == sxSat
      check pinFind(rWNot, tLabel("hit")).status == sxUnsat
      check pinFind(rZa, tLabel("hit")).status == sxSat
      check pinFind(rZaNot, tLabel("hit")).status == sxUnsat
      check pinFind(rZb, tLabel("hit")).status == sxSat
      check pinFind(rZbNot, tLabel("hit")).status == sxUnsat
      check pinFind(rXofW, tLabel("hit")).status == sxSat
      check pinFind(rXofWNot, tLabel("hit")).status == sxUnsat
      check pinFind(rYofW, tLabel("hit")).status == sxSat
      check pinFind(rPad, tLabel("hit")).status == sxSat

  test "an in-arm write is in the bytes another branch's field reads":
    when defined(cpp):
      pinDecline(rWrite, objCell, ubInactiveVariantField)
    else:
      check pinFind(rWrite, tLabel("hit")).status == sxSat
      check pinFind(rWriteNot, tLabel("hit")).status == sxUnsat

  test "a free object's out-of-arm field is its bytes":
    when defined(cpp):
      pinDecline(rParam, objCell, ubInactiveVariantField)
    else:
      check pinExact(rParam, objCell, domain = boundaryOf(Wd)).status == sxUnsat
      check pinExact(rParamOk, objCell, domain = boundaryOf(Wd)).status == sxSat
      check pinExact(rParamZ, objCell, domain = boundaryOf(Wd)).status == sxUnsat

  test "a discriminator write moves the bytes: the new arm's fields are the image's":
    when defined(cpp):
      # PRC-53f: the member last written goes with each axis, the nested
      # one's too; a read through another is undefined
      ubOnly(wJ)
      ubOnly(wKbW)
      ubOnly(wKbZ)
      # the parent's member never moved: the nested part reads its value
      check pinFind(wBack, tLabel("hit")).status == sxSat
      # natively unsat; under `--fieldChecks:off` the read keeps an undefined
      # side the model does not refute (no wrong verdict: untrusted, named)
      for (n, r) in [("wBackNot", symexFind(wBackNot, tLabel("hit"))),
                     ("wBackJ", symexFind(wBackJ, tLabel("hit")))]:
        checkpoint n & ": " & $r.status & " " & show(r.errors)
        check r.status == sxUnsat or
              (r.status == sxUnknown and not r.trusted and
               r.errors.named(ubInactiveVariantField))
    else:
      check pinFind(wJ, tLabel("hit")).status == sxSat
      check pinFind(wJNot, tLabel("hit")).status == sxUnsat
      check pinFind(wKbW, tLabel("hit")).status == sxSat
      check pinFind(wKbWNot, tLabel("hit")).status == sxUnsat
      check pinFind(wKbZ, tLabel("hit")).status == sxSat
      check pinFind(wKbZWrong, tLabel("hit")).status == sxUnsat
      check pinFind(wBack, tLabel("hit")).status == sxSat
      check pinFind(wBackNot, tLabel("hit")).status == sxUnsat
      check pinFind(wBackJ, tLabel("hit")).status == sxUnsat

  test "a move to the branch that holds the nested part reads it from the bytes":
    when defined(cpp):
      ubOnly(wFromKb)   # PRC-53f: the parent's member is `kb`'s
    else:
      check pinFind(wFromKb, tLabel("hit")).status == sxSat
      check pinFind(wFromKbNot, tLabel("hit")).status == sxUnsat
      # `z` is no tag of the nested discriminator's enum: its value all the
      # same (W-71g)
      check pinFind(wFromKbBad, tLabel("hit")).status == sxUnsat
      check pinFind(wFromKbBadT, tLabel("hit")).status == sxSat

  test "two tags sharing the nested part, a move between them":
    when defined(cpp):
      ubOnly(wSh)   # PRC-53f: the nested member is still `jb`'s
    else:
      check pinFind(wSh, tLabel("hit")).status == sxSat
      check pinFind(wShNot, tLabel("hit")).status == sxUnsat
