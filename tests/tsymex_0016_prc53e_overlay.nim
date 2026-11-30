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
## Still declined by name (PRC-53f): the member in a ref cell (`r[] = o` is
## `seUnsupportedCompoundSortLeaf`, a ref-path tag write on cpp has no image), a
## callee's result and a part set apart (`divergedActive`), a plain packed
## object, a packed object of two `case` parts.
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
  Pk2 {.packed.} = object     ## two `case` parts: the row's decline stays
    case k: K
    of kA: i: uint32
    of kB, kC: b: uint8
    case j: K
    of kA: p: uint32
    of kB, kC: q: uint8
  PlainPk {.packed.} = object
    a: int8
    b: int32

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

# ---- a nested part -----------------------------------------------------------
proc nZ(a: int) =                  ## `z` is over the member `x` is in
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m2
  if v.z == 0: symexTarget("hit")

proc nZSat(a: int) =
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m2
  if v.z == 1 and a == 9: symexTarget("hit")

proc nWrite(a: int) =              ## a write to `z` makes it the member
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m2
  v.z = 3
  if v.z != 3 or v.w != 0: symexTarget("hit")

proc nWriteSat(a: int) =
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m2
  v.z = 3
  if v.z == 3 and a == 9: symexTarget("hit")

proc nSame(a: int) =               ## the same branch: nothing moved
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m1
  if v.x != a: symexTarget("hit")

proc nSameSat(a: int) =
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m1
  if v.x == a and a == 9: symexTarget("hit")

proc nNestedRead(a: int) =         ## the nested part under a moved parent
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m2
  if v.x == a: symexTarget("hit")

proc nNestedWrite(a: int) =
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m2
  v.x = 5
  if v.k == m2: symexTarget("hit")

proc nNestedDisc(a: int) =         ## a write of the nested tag under a moved parent
  var v = Nest(k: m1, j: m1, x: a)
  {.cast(uncheckedAssign).}:
    v.k = m2
  {.cast(uncheckedAssign).}:
    v.j = m2
  if a == 9: symexTarget("hit")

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

proc pkC(v: uint32) =              ## `c` starts at byte 1: no padding
  var o = Pk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.c != (v shr 8) and (v shr 8) < 0x1000000'u32: symexTarget("hit")

proc pkCSat(v: uint32) =
  var o = Pk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.c == 0xAABBCC'u32 and v == 0xAABBCCDD'u32: symexTarget("hit")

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

# ---- a path join of two members ------------------------------------------------
proc joinA(v: int) =               ## two paths, two members, one read each
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v > 100 and o.ee != 5: symexTarget("hit")

proc joinASat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v > 100 and o.ee == 5 and v == 101: symexTarget("hit")

proc joinB(v: int) =               ## the member after the `if` is `kA`'s on one path
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v <= 100 and o.ax != v: symexTarget("hit")

proc joinBSat(v: int) =
  var o = ElseE(a: kA, ax: v, b: m1, bx: v)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.a = kC
    o.ee = 5
  if v <= 100 and o.ax == v and v == 9: symexTarget("hit")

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

# ---- still declined, by name ---------------------------------------------------
proc mkTwo(v: uint32): Two =
  result = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    result.k = kB

proc sRet(v: uint32) =             ## a callee's result keeps no member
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

template ubOnly(fn: untyped) =
  ## the read through a member that is not active is decided undefined,
  ## nothing declined
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat
  check not (r.status == sxUnsat and r.trusted)
  check not r.errors.named(feUncheckedDiscBytes)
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
  suite "RFC-0016 PRC-53e: a nested part (cpp)":
    test "a read of the parent's arm over the old member is undefined":
      ubOnly(nZ)
    test "a write to the parent's arm makes it active":
      discard pinExact(nWrite, uk, domain = di)
      discard pinExact(nWriteSat, uk, domain = di)
    test "the same branch moves nothing":
      discard pinExact(nSame, uk, domain = di)
      discard pinExact(nSameSat, uk, domain = di)
    test "the nested part under a moved parent declines by name":
      pinDecline(nNestedRead, uk, feUncheckedDiscBytes, needle = "nested")
      pinDecline(nNestedWrite, uk, feUncheckedDiscBytes, needle = "nested")
      pinDecline(nNestedDisc, uk, feUncheckedDiscBytes, needle = "nested")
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
      discard pinExact(joinA, uk, domain = di)
      discard pinExact(joinASat, uk, domain = di)
      discard pinExact(joinB, uk, domain = di)
      discard pinExact(joinBSat, uk, domain = di)
    test "a loop joins them: never a trusted unsat for a native hit":
      neverUnsat(joinLoopSat)
      neverUnsat(joinLoop)
    test "two multi-variants with different members: nothing trusted wrong":
      neverUnsat(joinTwo)
  suite "RFC-0016 PRC-53e: still declined (cpp)":
    test "a callee's result keeps no member":
      pinDecline(sRet, uk, feUncheckedDiscBytes)
    test "the member in a ref cell":
      let r = symexFind(sCell, tLabel("hit"))
      check not (r.status == sxUnsat and r.trusted)
      check r.status != sxSat

suite "RFC-0016 PRC-53e: a hooked multi-variant (c)":
  test "the write zeroes the part written (c and cpp agree natively)":
    when not defined(cpp):
      discard pinExact(hZero, uk, domain = du2)
      discard pinExact(hZeroSat, uk, domain = du2)
      discard pinExact(hOther, uk, domain = du2)

suite "RFC-0016 PRC-53e: a packed object":
  test "one `case` part: the overlay is the derived packed layout":
    discard pinExact(pkB, uk, domain = du)
    discard pinExact(pkBSat, uk, domain = du)
    discard pinExact(pkC, uk, domain = du)
    discard pinExact(pkCSat, uk, domain = du)
  test "a packed formal of one `case` part is admitted":
    let r = symexFind(pkParam, tLabel("hit"))
    check r.status == sxSat
    check symexFind(pkParamWrong, tLabel("hit")).status == sxUnsat
  test "a plain packed object stays declined at the K3c row":
    pinDecline(pkPlain, pk, feUnsupportedOp, needle = "packed")
  test "an object of two `case` parts stays declined":
    pinDecline(pkTwo, pk, feUnsupportedOp, needle = "packed")

suite "RFC-0016 PRC-53e: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 640
