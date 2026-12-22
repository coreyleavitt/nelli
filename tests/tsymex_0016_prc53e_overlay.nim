## RFC-0016 PRC-53e. The unchecked discriminator write
## (`{.cast(uncheckedAssign).}: o.k = k2`) on cpp for the part shapes PRC-53d
## left declined, and on a `{.packed.}` variant.
## cpp keeps the union member last written (`VariantAxisSym.active`): a read
## through another member is `ubInactiveVariantField`, a write makes its member
## active. Newly carried: a part with an `else` arm (its member is a value no
## explicit tag names), a nested part (a nested arm field under a parent whose
## member moved declines `feUncheckedDiscBytes`; the parent's own arms and the
## write of its tag are exact), a hooked multi-variant of scalars (the write
## zeroes the part written, the other part is untouched), and a `{.packed.}`
## object of one `case` part (no longer declined at the K3c type row; the
## layout is the derived packed one and the overlay reads whole fields).
## PRC-53f: the member in a ref cell and a callee's result go with the value
## (a read through the new arm is `ubInactiveVariantField`). PRC-53f: a plain
## packed object and a packed object of two `case` parts are admitted too (the
## packed layout is the compiler's offsets, and `multiVariantLayout`'s at
## alignment 1), pinned against the compiled run.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli
import nelli/symex
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  K2 = enum m1, m2
  PlainE = object             ## a part whose `kC` is a named arm, no `else`
    case a: K
    of kA, kB: ax: int
    of kC: ay: int
    else: discard
    case b: K2
    of m1: bx: int
    of m2: by: int
  ElseE = object              ## `kC` falls to the `else` arm
    case a: K
    of kA: ax: int
    of kB: bb: int
    else: ee: int
    case b: K2
    of m1: bx: int
    of m2: by: int
  Nest = object
    case k: K2
    of m1:
      case j: K2
      of m1: x: int
      of m2: y: int
    of m2:
      z: uint8
      w: int64
  Two = object
    case k: K
    of kA: i: uint32
    of kB: b: uint8
    of kC: discard
    case j: K
    of kA: p: uint32
    of kB: q: uint8
    of kC: discard
  Hk = object                 ## `=copy` as `{.error.}`: a destructor
    case k: K
    of kA: i: uint32
    of kB: b: uint8
    of kC: discard
    case j: K
    of kA: p: uint32
    of kB: q: uint8
    of kC: discard
  Pk {.packed.} = object
    case k: K
    of kA: i: uint32
    of kB:
      b: uint8
      c: uint32
    of kC: discard
  Pk2 {.packed.} = object     ## two `case` parts (PRC-53f: admitted)
    case k: K
    of kA: i: uint32
    of kB, kC: b: uint8
    case j: K
    of kA: p: uint32
    of kB, kC: q: uint8
  Pk3 {.packed.} = object     ## two parts, an arm of two fields: `c` at 1
    case k: K
    of kA:
      i: uint32
      h: uint8
    of kB:
      b: uint8
      c: uint32
    of kC: discard
    case j: K
    of kA:
      p: uint32
      ph: uint8
    of kB:
      q: uint8
      r: uint32
    of kC: discard
  PlainPk {.packed.} = object
    a: int8
    b: int32
  Pk3A = Pk3                  ## an alias: its own declaration carries no pragma

proc `=copy`(a: var Hk; b: Hk) {.error.}

const uk = cellKey(axConstruct, "uncheckedAssign/diff")
const pk = cellKey(axPragma, "type/packed")

# ---- a part with an `else` arm ----------------------------------------------
proc eRead(v: int) =               ## a member other than `kC`'s is active
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  if o.ee != v: symexTarget("hit")

proc eReadSat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  if o.ee == v and v == 9: symexTarget("hit")

proc eWrite(v: int) =              ## a write to the new arm makes it active
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  o.ee = 5
  if o.ee != 5 or o.bx != v: symexTarget("hit")

proc eWriteSat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  o.ee = 5
  if o.ee == 5 and o.bx == v and v == 9: symexTarget("hit")

proc eBack(v: int) =               ## the member written is `ee`; back to `kA` reads `ax`
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  o.ee = 5
  {.cast(uncheckedAssign).}:
    o.a = kA
  if o.ee != 5: symexTarget("hit")  # `ee` is still the member: defined

proc eBackSat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  o.ee = 5
  {.cast(uncheckedAssign).}:
    o.a = kA
  if o.ee == 5 and v == 9: symexTarget("hit")

proc eFromElse(v: int) =           ## the member before the write is the `else` arm
  var o = ElseE(a: kC, ee: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kA
  if o.ee != v: symexTarget("hit")

proc eFromElseSat(v: int) =
  var o = ElseE(a: kC, ee: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kA
  if o.ee == v and v == 9: symexTarget("hit")

proc eReadAx(v: int) =             ## `ax` after the member `ee` is active
  var o = ElseE(a: kC, ee: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kA
  if o.ax == v: symexTarget("hit")

proc pRead(v: int) =               ## `PlainE`: `kC` is its own arm
  var o = PlainE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  if o.ay != v: symexTarget("hit")

proc pOther(v: int) =              ## the other part is where it was
  var o = PlainE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  if o.bx != v: symexTarget("hit")

proc pOtherSat(v: int) =
  var o = PlainE(a: kA, ax: v, b: m1, bx: v)
  {.cast(uncheckedAssign).}:
    o.a = kC
  if o.bx == v and v == 9: symexTarget("hit")

# ---- a hooked multi-variant ---------------------------------------------------
proc hZero(v: uint32) =            ## the write zeroes the part written
  var o = Hk(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b != 0: symexTarget("hit")

proc hZeroSat(v: uint32) =
  var o = Hk(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0 and v == 9: symexTarget("hit")

proc hOther(v: uint32) =           ## the other part is untouched
  var o = Hk(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.p != 7: symexTarget("hit")

proc hOtherSat(v: uint32) =
  var o = Hk(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.p == 7 and v == 9: symexTarget("hit")

proc hJ(v: uint32) =
  var o = Hk(k: kA, i: 5, j: kA, p: v)
  {.cast(uncheckedAssign).}:
    o.j = kB
  if o.q != 0 or o.i != 5: symexTarget("hit")

proc hJSat(v: uint32) =
  var o = Hk(k: kA, i: 5, j: kA, p: v)
  {.cast(uncheckedAssign).}:
    o.j = kB
  if o.q == 0 and o.i == 5 and v == 9: symexTarget("hit")

# ---- a packed object of one `case` part ---------------------------------------
proc pkB(v: uint32) =              ## `b` at 0, `c` at 1: `b` is `v`'s low byte
  var o = Pk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc pkBSat(v: uint32) =
  var o = Pk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc pkParam(o: Pk) =              ## a formal of the type is admitted too
  if o.k == kA and o.i == 7: symexTarget("hit")

proc pkParamWrong(o: Pk) =
  if o.k == kA and o.i == 7 and o.k == kB: symexTarget("hit")

proc pkTwo(v: uint32) =
  var o = Pk2(k: kA, i: v, j: kA, p: 1)
  if o.p == 1: symexTarget("hit")

proc pkPlain(k: int) =
  var p: PlainPk
  p.b = int32(k)
  if p.b == 5: symexTarget("hit")

proc pkPlainWrong(k: int) =
  var p: PlainPk
  p.a = 1
  p.b = int32(k and 0xFFFF)
  if p.b == 5 and (k and 0xFFFF) != 5: symexTarget("hit")

proc pkTwoWrong(v: uint32) =
  var o = Pk2(k: kA, i: v, j: kA, p: 1)
  if o.p != 1 or o.i != v: symexTarget("hit")

# PRC-53f: the overlay of a packed object of two parts. `c` is at 1 in its
# arm (at 4 unpacked): its bytes are `i`'s high three and `h`, every one
# written (a byte no write reached is indeterminate). The second part is
# laid out the same way after the first (`r` over `p`'s high bytes and `ph`).
proc pk3C(v: uint32) =
  var o = Pk3(k: kA, i: v, h: 0x5A, j: kA, p: 0, ph: 0)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.c != ((v shr 8) or 0x5A00_0000'u32): symexTarget("hit")

proc pk3CA(v: uint32) =        ## `pk3C` through the alias
  var o = Pk3A(k: kA, i: v, h: 0x5A, j: kA, p: 0, ph: 0)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.c != ((v shr 8) or 0x5A00_0000'u32): symexTarget("hit")

proc pk3CSat(v: uint32) =
  var o = Pk3(k: kA, i: v, h: 0x5A, j: kA, p: 0, ph: 0)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.c == 0x5AAA_BBCC'u32: symexTarget("hit")

proc pk3R(v: uint32) =
  var o = Pk3(k: kA, i: 0, h: 0, j: kA, p: v, ph: 0x33)
  {.cast(uncheckedAssign).}:
    o.j = kB
  if o.q != uint8(v and 0xFF'u32) or
     o.r != ((v shr 8) or 0x3300_0000'u32): symexTarget("hit")

# ---- a path join of two members ------------------------------------------------
proc joinA(v: int) =               ## two paths, two members, one read each
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v > 100:
    if o.ee != 5: symexTarget("hit")

proc joinASat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v > 100:
    if o.ee == 5 and v == 101: symexTarget("hit")

proc joinB(v: int) =               ## the member after the `if` is `kA`'s on one path
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v <= 100:
    if o.ax != v: symexTarget("hit")

proc joinBSat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v <= 100:
    if o.ax == v and v == 9: symexTarget("hit")

proc joinLoop(v: int) =            ## a loop joins the paths of both members
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  for n in 0 ..< 2:
    if n == 1:
      {.cast(uncheckedAssign).}:
        o.a = kC
      o.ee = 5
  if o.ee != 5: symexTarget("hit")

proc joinLoopSat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  for n in 0 ..< 2:
    if n == 1:
      {.cast(uncheckedAssign).}:
        o.a = kC
      o.ee = 5
  if o.ee == 5 and v == 9: symexTarget("hit")

proc joinTwo(v: uint32) =          ## two members, then the one is read
  var o = Two(k: kA, i: v, j: kA, p: 7)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.k = kB
  else:
    {.cast(uncheckedAssign).}:
      o.k = kC
  if o.i != v: symexTarget("hit")

# ---- a callee's result and a ref cell (PRC-53f) ---------------------------------------------------
proc mkTwo(v: uint32): Two =
  result = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    result.k = kB

proc sRet(v: uint32) =             ## a callee's result keeps its member (PRC-53f)
  let o = mkTwo(v)
  if o.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc sCell(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  if r.b != uint8(v and 0xFF'u32): symexTarget("hit")

template neverUnsat(fn: untyped) =
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check not (r.status == sxUnsat and r.trusted)

template notSat(fn: untyped) =
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat

template ubOnly(fn: untyped) =
  ## the read through a member that is not active is decided undefined,
  ## nothing declined
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat
  check not (r.status == sxUnsat and r.trusted)
  check not r.errors.named(feUncheckedDiscBytes)
  # k9d-witness: a tUndefined witness is undefined behaviour, which no native run can confirm (K10 pins UB cells with pinUndefined, never by replay)
  check symexFind(fn, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat

const di = sampled([9, 0, 1, 5, 101, 200])
const du = sampled([0xAABBCCDD'u32, 0, 1, 0xDD, 0x1DD, 9, 7, 101, 200])
const du2 = sampled([9'u32, 0, 1, 5, 101, 200])

when defined(cpp):
  suite "RFC-0016 PRC-53e: a part with an `else` arm (cpp)":
    test "a read through another member is undefined":
      ubOnly(eRead)
      ubOnly(eReadAx)
      ubOnly(pRead)
    test "a write to the new arm makes it active":
      discard pinExact(eWrite, uk, domain = di)
      discard pinExact(eWriteSat, uk, domain = di)
    test "the member written stays through a tag move back":
      discard pinExact(eBack, uk, domain = di)
      discard pinExact(eBackSat, uk, domain = di)
    test "from the `else` arm":
      discard pinExact(eFromElse, uk, domain = di)
      discard pinExact(eFromElseSat, uk, domain = di)
    test "the other part is untouched":
      discard pinExact(pOther, uk, domain = di)
      discard pinExact(pOtherSat, uk, domain = di)
  suite "RFC-0016 PRC-53e: a hooked multi-variant (cpp)":
    test "the write zeroes the part written":
      discard pinExact(hZero, uk, domain = du2)
      discard pinExact(hZeroSat, uk, domain = du2)
      discard pinExact(hJ, uk, domain = du2)
      discard pinExact(hJSat, uk, domain = du2)
    test "the other part is untouched":
      discard pinExact(hOther, uk, domain = du2)
      discard pinExact(hOtherSat, uk, domain = du2)
  suite "RFC-0016 PRC-53e: a path join of two members (cpp)":
    test "one path writes, the other keeps the discriminator's":
      # the merged value's member is per path, a read of either is possibly
      # through the other's: sound, not exact (`ubInactiveVariantField`)
      notSat(joinA)
      notSat(joinB)
      neverUnsat(joinASat)
      neverUnsat(joinBSat)
    test "a loop of one write: exact":
      discard pinExact(joinLoop, uk, domain = di)
      discard pinExact(joinLoopSat, uk, domain = di)
    test "two multi-variants with different members: nothing trusted wrong":
      neverUnsat(joinTwo)
  suite "RFC-0016 PRC-53e: a callee's result and a ref cell (cpp, PRC-53f)":
    test "a callee's result keeps its member":
      ubOnly(sRet)
    test "the member in a ref cell":
      ubOnly(sCell)

suite "RFC-0016 PRC-53e: a hooked multi-variant (c)":
  test "the write zeroes the part written (c and cpp agree natively)":
    when not defined(cpp):
      discard pinExact(hZero, uk, domain = du2)
      discard pinExact(hZeroSat, uk, domain = du2)
      discard pinExact(hOther, uk, domain = du2)

# `onlyPacked` admits an object whose ONE pragma is `packed`: a packed object
# that carries another pragma stays the pragma row's decline.
type
  PkMix {.packed, final.} = object
    a: int8
    b: int32

proc pkMixHit(x: int) =
  let r = PkMix(a: 1, b: 2)
  if r.b == 2 and x == 5: symexTarget("hit")

suite "RFC-0016 PRC-53e: a packed object":
  test "a packed object with another pragma declines by the pragma row":
    pinDecline(pkMixHit, pk, feUnsupportedOp, needle = "pragma:type/packed")
  test "one `case` part: the overlay is the derived packed layout":
    when defined(cpp):
      ubOnly(pkB)
      ubOnly(pkBSat)
    else:
      discard pinExact(pkB, uk, domain = du)
      discard pinExact(pkBSat, uk, domain = du)
  test "a packed formal of one `case` part is admitted":
    let r = symexFind(pkParam, tLabel("hit"))
    # k9d-witness: the parameter is a {.packed.} case object; the toolchain sizes it 6 in Nim but 9 in C, so any native seq of it overflows the heap and no native replay of it can run (pinned by tsymex_0016_pkdom_packed_variant_domain until the patched toolchain ships)
    check r.status == sxSat
    check symexFind(pkParamWrong, tLabel("hit")).status == sxUnsat
  test "a plain packed object is admitted (PRC-53f)":
    check pinFind(pkPlain, tLabel("hit")).status == sxSat
    check pinFind(pkPlainWrong, tLabel("hit")).status == sxUnsat
  test "an object of two `case` parts is admitted (PRC-53f)":
    check pinFind(pkTwo, tLabel("hit")).status == sxSat
    check pinFind(pkTwoWrong, tLabel("hit")).status == sxUnsat
  test "two `case` parts: the overlay is the packed layout (PRC-53f)":
    when defined(cpp):
      ubOnly(pk3C)
      ubOnly(pk3CSat)
      ubOnly(pk3R)
    else:
      discard pinExact(pk3C, uk, domain = du)
      discard pinExact(pk3CSat, uk, domain = du)
      discard pinExact(pk3R, uk, domain = du)
  test "an alias of a packed object is its packed layout (PRC-53f)":
    # The layout pragma sits on `Pk3`'s declaration, not on the alias's:
    # read through the alias, the overlay is still the packed one.
    when defined(cpp):
      ubOnly(pk3CA)
    else:
      discard pinExact(pk3CA, uk, domain = du)

suite "RFC-0016 PRC-53e: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 626
    check parseInt(symexWalkerVersion) >= 766   # PRC-53f
