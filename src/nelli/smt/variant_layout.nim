## RFC-0016 PRC-07 (slice A). The C layout of a Nim `case` object.
##
## Nim emits a variant as
##
##     struct { <fields before the case>; <disc>;
##              union { <single-field arm: the field itself>;
##                      <multi-field arm: struct { fields } _k_N>; ... }; }
##
## (read from the generated C of the pinned toolchain, c backend; a shared
## field before the case sits ahead of the discriminator, and the union is
## anonymous). The C ABI then fixes every offset: a member sits at the next
## multiple of its alignment, the union at the next multiple of the largest
## alignment among its members and spans the largest member rounded up to
## that alignment, and the struct's size is rounded to its own alignment.
##
## The walker keeps one `SymVal` slot per arm field. This module says where
## each arm field's bytes are, so a field outside the active arm can be read
## from, or written into, the bytes of the active arm's fields (C11 6.5.2.3
## note 95). It is pure: `ok` is false, with the reason, for a target whose
## layout is not derived here (the caller declines, as before).
##
## Derived for amd64 and arm64, little-endian, 64-bit pointers: there
## `alignof(T) == sizeof(T)` for every scalar below, on Linux, macOS and
## Windows (MSVC and mingw). i386 aligns an 8-byte scalar differently per
## OS, and big-endian reverses the byte order: both decline.
import std/[tables, options, strutils]
import ./types
import ./buildprofile

type
  PlaceKind* = enum
    pkInt         ## an integer or char: every bit pattern is a value
    pkRestricted  ## a `range`: readable as bytes, but arbitrary bytes may
                  ## leave its values
    pkEnum        ## an enum: its C width and raw value (slice B; an
                  ## out-of-range one is a plain value, as under
                  ## `--rangeChecks:off`)
    pkEnumWide    ## an enum whose C storage is wider than its ordinal
                  ## width (a negative first ordinal makes it 4 bytes):
                  ## foreign bytes may be no value of its width, so it reads
                  ## only bytes its own write stored, as a `range` does
    pkBool        ## a bool: the byte is 0 or 1
    pkOpaque      ## a float: its IEEE bits (slice B reinterprets them)

  Place* = object
    name*: string
    off*, size*: int      ## byte offset from the start of the object, and size
    kind*: PlaceKind
    ty*: IRType

  VariantLayout* = object
    ok*: bool
    why*: string          ## why not, when not `ok`
    size*, align*: int
    unionOff*: int
    plain*: seq[Place]
    arms*: OrderedTable[int, seq[Place]]   ## tag ordinal -> the arm's fields

  Piece* = object
    ## `len` bytes: from byte `fieldByte` of the arm field `field` (an index
    ## into its arm's places) to byte `targetByte` of the accessed field.
    field*, fieldByte*, targetByte*, len*: int

const fieldSizeMismatch* = "sizeof:"
  ## `IRType.vLayoutPragma`'s prefix for a field (named after it) whose C
  ## size the compiler gives differently from `scalarSize`
  ## (`dsl_typebridge.layoutPragmaOf`): the layout declines.

func alignUp(n, a: int): int = (n + a - 1) div a * a

func enumCSize*(lo, hi: int64): int =
  ## The C size Nim gives an enum whose ordinals span `[lo, hi]` and that
  ## carries no `{.size.}` (`sizealignoffsetimpl.nim`, `tyEnum`): a negative
  ## first ordinal makes it a 4-byte `int32`; otherwise the smallest of 1, 2,
  ## 4 and 8 bytes whose unsigned window holds the last ordinal. Its
  ## alignment is its size on every target derived here.
  if lo < 0: 4
  elif hi < (1'i64 shl 8): 1
  elif hi < (1'i64 shl 16): 2
  elif hi < (1'i64 shl 32): 4
  else: 8

func scalar(t: IRType): tuple[size: int, kind: PlaceKind] =
  ## The size (0: not derived) and kind of a leaf field of type `t`.
  if t == nil: return (0, pkOpaque)
  case t.kind
  of itInt:
    if t.width notin [8, 16, 32, 64]: return (0, pkOpaque)
    if t.enumName.len > 0:
      # RFC-0016 0.10.0 review H6. An enum's ordinal range is not a `range`,
      # and its C size is Nim's rule, not its ordinal width: `enM = -1, en0,
      # en1` is 8 bits wide and 4 bytes in memory.
      if not t.hasRange: return (0, pkOpaque)
      let sz = enumCSize(t.rangeLo, t.rangeHi)
      if sz * 8 == t.width: return (sz, pkEnum)
      if sz * 8 > t.width: return (sz, pkEnumWide)
      return (0, pkOpaque)
    (t.width div 8, if t.hasRange: pkRestricted else: pkInt)
  of itBool: (1, pkBool)
  of itFloat32: (4, pkOpaque)
  of itFloat64: (8, pkOpaque)
  else: (0, pkOpaque)

func scalarSize*(t: IRType): int =
  ## The C size the layout gives a leaf field of type `t` (0: not derived).
  ## `dsl_typebridge.layoutPragmaOf` sets it against the compiler's own
  ## (`macros.getSize`) and declines the layout where they differ.
  scalar(t).size

func place(packed: bool; at: var int; al: var int; name: string;
           t: IRType; dst: var seq[Place]; base: int): bool =
  ## Lay one leaf field at `at`. A routine of its own, not a closure over
  ## `packed`: `variantLayout` runs in the compiler's VM (the layout probes of
  ## `dsl_typebridge` and the tests' macros), which cannot evaluate a closure's
  ## environment (`cannot evaluate at compile time: :env`).
  let (sz, kind) = scalar(t)
  if sz == 0: return false
  let a = if packed: 1 else: sz
  at = alignUp(at, a)
  dst.add Place(name: name, off: base + at, size: sz, kind: kind, ty: t)
  at += sz
  al = max(al, a)
  true

func variantLayout*(ty: IRType; cpu: Cpu; endian: Endian;
                    ptrBits: int): VariantLayout =
  func no(why: string): VariantLayout = VariantLayout(ok: false, why: why)
  if ty == nil or ty.kind != itVariant: return no("not a single-axis variant")
  if endian != enLittle: return no("a big-endian target")
  if cpu notin {cpuAmd64, cpuArm64} or ptrBits != 64:
    return no("a target whose C layout is not derived (only 64-bit amd64 " &
              "and arm64)")
  if ty.vInheritChain.len > 0 or ty.vIsAxisView:
    return no("a variant of an inheritance hierarchy")
  # RFC-0016 PRC-07 slice B (0a). `{.packed.}` is `#pragma pack(push, 1)`
  # around the whole struct (gcc also `__attribute__((__packed__))`): every
  # member of it, of the anonymous union and of each arm struct sits at
  # alignment 1 (pinned natively, `Wk` in `tsymex_0016_fieldoff`). Any other
  # layout pragma (`union`, `align`, `bitsize`, an imported struct) is a
  # layout the walker has not derived: declined, never exact-and-wrong.
  let packed = ty.vLayoutPragma == "packed"
  if ty.vLayoutPragma.startsWith(fieldSizeMismatch):
    return no("field `" & ty.vLayoutPragma[fieldSizeMismatch.len .. ^1] &
              "` has a C size (the compiler's `sizeof`) other than the one " &
              "the layout derives for its type (a `{.size.}` enum, a `char` " &
              "range)")
  if ty.vLayoutPragma.len > 0 and not packed:
    return no("a `{." & ty.vLayoutPragma & ".}` object whose C layout is " &
              "not derived")
  var off = 0
  var align = 1
  var res = VariantLayout(ok: true)
  for i, n in ty.vPlainFieldNames:
    if not place(packed, off, align, n, ty.vPlainFieldTypes[i], res.plain, 0):
      return no("plain field `" & n & "` of a type whose size is not derived")
  let (dsz, _) = scalar(ty.vDiscTy)
  if dsz == 0: return no("a discriminator whose size is not derived")
  let dal = if packed: 1 else: dsz
  off = alignUp(off, dal) + dsz
  align = max(align, dal)
  var unionAlign, unionSize = 1
  var armRel: OrderedTable[int, seq[Place]]
  for arm in ty.vArms:
    var at = 0
    var al = 1
    var ps: seq[Place]
    for j, n in arm.fieldNames:
      if not place(packed, at, al, n, arm.fieldTypes[j], ps, 0):
        return no("field `" & n & "` of a type whose size is not derived")
    unionAlign = max(unionAlign, al)
    unionSize = max(unionSize, alignUp(at, al))
    armRel[arm.tagOrdinal] = ps
  res.unionOff = alignUp(off, unionAlign)
  align = max(align, unionAlign)
  res.align = align
  res.size = alignUp(res.unionOff + alignUp(unionSize, unionAlign), align)
  for tag, ps in armRel:
    var abs = ps
    for p in abs.mitems: p.off += res.unionOff
    res.arms[tag] = abs
  res

func variantLayout*(ty: IRType): VariantLayout =
  ## The layout for the target this build compiles for.
  variantLayout(ty, buildSemantics.cpu, buildSemantics.endian,
                buildSemantics.ptrBits)

func layoutFieldNames*(lay: VariantLayout): seq[string] =
  ## Every arm field's name once, in declaration order.
  if not lay.ok: return
  for _, ps in lay.arms:
    for p in ps:
      if p.name notin result: result.add p.name

func layoutDump*(lay: VariantLayout): string =
  ## `size=8;x@4;a@4;b@6`: the object's size, then each arm field's offset.
  if not lay.ok: return "declined: " & lay.why
  result = "size=" & $lay.size
  for n in layoutFieldNames(lay):
    block found:
      for _, ps in lay.arms:
        for p in ps:
          if p.name == n:
            result.add ";" & n & "@" & $p.off
            break found

func accessPlace*(lay: VariantLayout; tags: openArray[int];
                  name: string): Option[Place] =
  ## The place of arm field `name` in the first of `tags` that declares it.
  if not lay.ok: return
  for t in tags:
    if lay.arms.hasKey(t):
      for p in lay.arms[t]:
        if p.name == name: return some(p)

# ---- RFC-0016 PRC-NESTVAR-e (W-71e): the layout of a nested `case` object ----
#
# A `case` part declared inside a branch of another is emitted by Nim as one
# more member of that branch's struct:
#
#     struct { <plain>; <outer disc>;
#              union { <outer arm A>: struct { <fields>; <inner disc>;
#                                              union { <inner arms> } };
#                      <outer arm B>: struct { <fields> } } }
#
# so the inner discriminator and its union sit after the branch's own fields,
# the union at the next multiple of ITS largest alignment, and an outer
# arm's size covers both. The same C ABI rules as `variantLayout` give every
# offset; nothing here is hard-coded per shape. Probed on c and cpp alike
# (`tests/tsymex_0016_prc_nestvar_d.nim`, the walker's offsets set against
# `addr` of every field of the compiled object). The walker's byte image of a
# nested layout (`SymVal.mvImage`, W-71f) is read at these places.

type
  MultiLayout* = object
    ok*: bool
    why*: string
    size*, align*: int
    unionOff*: int          ## where the one top-level union starts
    plain*: seq[Place]
    discs*: seq[Place]      ## per axis, the discriminator's place
    arms*: seq[OrderedTable[int, seq[Place]]]
      ## per axis: tag ordinal -> the places of that arm's own fields (not of
      ## an axis nested under it)

func layoutAxis(ty: IRType; ax, base: int; record: bool;
                res: var MultiLayout; why: var string;
                packed: bool): tuple[size, align: int] =
  ## The union of axis `ax` placed at absolute byte `base`: its size (rounded
  ## to its alignment) and alignment; with `record`, also its places into
  ## `res`. A routine of its own with no closure, as `place` (VM-evaluable).
  ## `size` is -1, with `why`, for a shape not derived. `packed`: every
  ## member at alignment 1 (`{.packed.}`, PRC-53f).
  var uAlign, uSize = 1
  for arm in ty.mvAxes[ax].arms:
    var at = 0
    var al = 1
    var ps: seq[Place]
    for j, n in arm.fieldNames:
      if not place(packed, at, al, n, arm.fieldTypes[j], ps, base):
        why = "field `" & n & "` of a type whose size is not derived"
        return (-1, 1)
    var nested = -1
    for nj in 0 ..< ty.mvAxes.len:
      if nj == ax or ty.mvAxes[nj].parentTags.len == 0 or
         ty.mvAxes[nj].parentAxis != ax or
         arm.tagOrdinal notin ty.mvAxes[nj].parentTags:
        continue
      if nested >= 0:
        why = "two `case` parts in one branch"
        return (-1, 1)
      nested = nj
    if nested >= 0:
      let (dsz, _) = scalar(ty.mvAxes[nested].discTy)
      if dsz == 0:
        why = "a nested discriminator whose size is not derived"
        return (-1, 1)
      var dps: seq[Place]
      if not place(packed, at, al, ty.mvAxes[nested].discName,
                   ty.mvAxes[nested].discTy, dps, base):
        why = "a nested discriminator whose size is not derived"
        return (-1, 1)
      if record: res.discs[nested] = dps[0]
      let (nsz, nal) = layoutAxis(ty, nested, 0, false, res, why, packed)
      if nsz < 0: return (-1, 1)
      at = alignUp(at, nal)
      if record:
        let (rsz, _) = layoutAxis(ty, nested, base + at, true, res, why,
                                  packed)
        if rsz < 0: return (-1, 1)
      at += nsz
      al = max(al, nal)
    uAlign = max(uAlign, al)
    uSize = max(uSize, alignUp(at, al))
    if record: res.arms[ax][arm.tagOrdinal] = ps
  (alignUp(uSize, uAlign), uAlign)

func multiVariantLayout*(ty: IRType; cpu: Cpu; endian: Endian;
                         ptrBits: int; layoutPragma = ""): MultiLayout =
  ## The C layout of an `itMultiVariant` that has top-level `case` parts (a union
  ## each) and any nesting of others under their branches, every field a scalar. `ok` is false,
  ## with the reason, for any other shape (two in one branch, an inheritance hierarchy, a layout pragma, a target whose C
  ## layout is not derived): the caller keeps its fresh values.
  func no(why: string): MultiLayout = MultiLayout(ok: false, why: why)
  if ty == nil or ty.kind != itMultiVariant:
    return no("not a multi-axis variant")
  if endian != enLittle: return no("a big-endian target")
  if cpu notin {cpuAmd64, cpuArm64} or ptrBits != 64:
    return no("a target whose C layout is not derived (only 64-bit amd64 " &
              "and arm64)")
  # RFC-0016 PRC-53f. `{.packed.}` is `#pragma pack(push, 1)` around the
  # whole struct, as `variantLayout`'s: every member, of each anonymous union
  # and of each arm struct, nested or not, at alignment 1 (pinned natively,
  # `tests/tsymex_0016_prc_nestvar_d.nim`). Any other pragma declines.
  let packed = layoutPragma == "packed"
  if layoutPragma.len > 0 and not packed:
    return no("a `{." & layoutPragma & ".}` object whose C layout is not " &
              "derived")
  var tops: seq[int]
  for i, ax in ty.mvAxes:
    if ax.parentTags.len == 0: tops.add i
  if tops.len == 0: return no("no top-level `case` part")
  var res = MultiLayout(ok: true)
  res.discs = newSeq[Place](ty.mvAxes.len)
  res.arms = newSeq[OrderedTable[int, seq[Place]]](ty.mvAxes.len)
  var off = 0
  var align = 1
  for i, n in ty.mvPlainFieldNames:
    if not place(packed, off, align, n, ty.mvPlainFieldTypes[i], res.plain, 0):
      return no("plain field `" & n & "` of a type whose size is not derived")
  # RFC-0016 PRC-53c. Each top-level `case` part is its own member run: its
  # discriminator, then its union, at the next multiple of the union's
  # alignment (probed natively, c and cpp: `Two` of two `case` parts is
  # `k`, a union, `j`, a union). The byte image spans from the first union to
  # the end of the object; the gaps (a later discriminator, padding) are bytes
  # no place reads.
  var why = ""
  for ti, top in tops:
    let (dsz, _) = scalar(ty.mvAxes[top].discTy)
    if dsz == 0: return no("a discriminator whose size is not derived")
    let dal = if packed: 1 else: dsz
    off = alignUp(off, dal)
    res.discs[top] = Place(name: ty.mvAxes[top].discName, off: off, size: dsz,
                           kind: scalar(ty.mvAxes[top].discTy).kind,
                           ty: ty.mvAxes[top].discTy)
    off += dsz
    align = max(align, dal)
    let (usz, ual) = layoutAxis(ty, top, 0, false, res, why, packed)
    if usz < 0: return no(why)
    let uoff = alignUp(off, ual)
    let (rsz, _) = layoutAxis(ty, top, uoff, true, res, why, packed)
    if rsz < 0: return no(why)
    if ti == 0: res.unionOff = uoff
    off = uoff + usz
    align = max(align, ual)
  res.align = align
  res.size = alignUp(off, align)
  res

func multiVariantLayout*(ty: IRType): MultiLayout =
  ## The layout for the target this build compiles for, under the pragma the
  ## type carries (`IRType.mvLayoutPragma`: `packed` is derived, any other
  ## non-empty one declines).
  multiVariantLayout(ty, buildSemantics.cpu, buildSemantics.endian,
                     buildSemantics.ptrBits,
                     (if ty != nil and ty.kind == itMultiVariant:
                        ty.mvLayoutPragma else: ""))

func multiAccessPlace*(lay: MultiLayout; axis: int; tags: openArray[int];
                       name: string): Option[Place] =
  ## The place of arm field `name` of axis `axis`, in the first of `tags` that
  ## declares it.
  if not lay.ok or axis < 0 or axis >= lay.arms.len: return
  for t in tags:
    if lay.arms[axis].hasKey(t):
      for p in lay.arms[axis][t]:
        if p.name == name: return some(p)

func multiCellCount*(lay: MultiLayout): int =
  ## The 64-bit cells of the top union's byte image (`SymVal.mvImage` holds
  ## this many data cells, then this many mask cells).
  (lay.size - lay.unionOff + 7) div 8

func multiLayoutPlaces*(lay: MultiLayout): seq[Place] =
  ## Every field once (by name), in the order the layout reports them: the
  ## plain fields, then each axis's discriminator and its arms' fields.
  if not lay.ok: return
  var seen: seq[string]
  for p in lay.plain:
    if p.name notin seen:
      seen.add p.name
      result.add p
  for ax in 0 ..< lay.discs.len:
    if lay.discs[ax].name notin seen:
      seen.add lay.discs[ax].name
      result.add lay.discs[ax]
    for _, ps in lay.arms[ax]:
      for p in ps:
        if p.name notin seen:
          seen.add p.name
          result.add p

func multiLayoutDump*(lay: MultiLayout): string =
  ## `size=24;k@0;j@8;x@16`: the object's size, then each field's offset.
  if not lay.ok: return "declined: " & lay.why
  result = "size=" & $lay.size
  for p in multiLayoutPlaces(lay):
    result.add ";" & p.name & "@" & $p.off
