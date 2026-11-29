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
## Not consumed by the walker yet: the byte image of a nested layout, the
## image on the multi-variant value and its heap cell, and its upkeep are the
## remainder of W-71e (see the handoff).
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
         not multiVariantLayout(ty, cpuAmd64, enLittle, 64, "packed").ok and
         not multiVariantLayout(ty, cpuAmd64, enBig, 64).ok and
         not multiVariantLayout(ty, cpuI386, enLittle, 32).ok)

macro mlPlace(T: typedesc; name: static string): untyped =
  ## (offset, size) of the field `name` in the derived layout.
  let lay = multiVariantLayout(classifyType(innerTypeSym(T)).ty)
  for p in multiLayoutPlaces(lay):
    if p.name == name: return newTree(nnkTupleConstr, newLit(p.off), newLit(p.size))
  error("no field " & name)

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
