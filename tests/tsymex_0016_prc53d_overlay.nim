## RFC-0016 PRC-53d. The unchecked discriminator write
## (`{.cast(uncheckedAssign).}: o.k = k2`) on an object of two `case` parts,
## on cpp, and on a `{.packed.}` variant.
## cpp leaves a union member other than the last written undefined, so the
## model keeps no bytes: each axis carries the member last written
## (`VariantAxisSym.active`, nil: the discriminator's own arm), an unchecked
## write to the tag leaves it where it was, a write to a field makes that
## field's arm the active one, and a read of a member that is not the active
## one is `ubInactiveVariantField`. The two parts are two unions: writing `k`
## moves nothing of `j`'s. A ref cell and a callee's result keep the member
## (PRC-53f).
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli
import nelli/symex
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  Two = object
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

const uk = cellKey(axConstruct, "uncheckedAssign/diff")

proc sTwoK(v: uint32) =            ## the new arm of `k` (c: `v`'s low byte)
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sTwoKLow(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc sTwoJ(v: uint32) =
  var o = Two(k: kA, i: 7, j: kA, p: v)
  {.cast(uncheckedAssign).}:
    o.j = kB
  if o.q == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sTwoJLow(v: uint32) =
  var o = Two(k: kA, i: 7, j: kA, p: v)
  {.cast(uncheckedAssign).}:
    o.j = kB
  if o.q != uint8(v and 0xFF'u32): symexTarget("hit")

proc sTwoKOther(v: uint32) =       ## the other part is where it was
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.p != 7: symexTarget("hit")

proc sTwoKOtherSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.p == 7 and v == 9: symexTarget("hit")

proc sTwoWrite(v: uint32) =        ## a write to the new arm makes it active
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  if o.b != 5 or o.p != 7: symexTarget("hit")

proc sTwoWriteSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  if o.b == 5 and o.p == 7 and v == 9: symexTarget("hit")

proc sTwoBack(v: uint32) =         ## back to the member written: defined
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  {.cast(uncheckedAssign).}:
    o.k = kA
  if o.i != v: symexTarget("hit")

proc sTwoBackSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  {.cast(uncheckedAssign).}:
    o.k = kA
  if o.i == v and v == 9: symexTarget("hit")

proc sTwoMix(v, w: uint32) =       ## each part keeps its own member
  var o = Two(k: kA, i: v, j: kA, p: w)
  {.cast(uncheckedAssign).}:
    o.k = kB
    o.j = kB
  o.b = 5
  o.q = 6
  if o.b + o.q != 11: symexTarget("hit")

proc sTwoMixSat(v, w: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: w)
  {.cast(uncheckedAssign).}:
    o.k = kB
    o.j = kB
  o.b = 5
  o.q = 6
  if o.b + o.q == 11 and v == 9: symexTarget("hit")

proc sTwoMixRead(v, w: uint32) =   ## `k`'s member written, `j`'s is not
  var o = Two(k: kA, i: v, j: kA, p: w)
  {.cast(uncheckedAssign).}:
    o.k = kB
    o.j = kB
  o.b = 5
  if o.q == 0xDD'u8 and w == 0xAABBCCDD'u32: symexTarget("hit")

proc sTwoBranch(v: uint32) =       ## the tag written on one path only
  var o = Two(k: kA, i: v, j: kA, p: 7)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.k = kB
    o.b = 5
  if v > 100 and o.b != 5: symexTarget("hit")

proc sTwoBranchSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  if v > 100:
    {.cast(uncheckedAssign).}:
      o.k = kB
    o.b = 5
  if v > 100 and o.b == 5 and v == 101: symexTarget("hit")

proc mkTwo(v: uint32): Two =
  result = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    result.k = kB

proc sRet(v: uint32) =             ## a result keeps its active member (PRC-53f)
  let o = mkTwo(v)
  if o.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc flipK(o: var Two) =
  {.cast(uncheckedAssign).}:
    o.k = kB

proc sVarParam(v: uint32) =        ## a callee's write through a `var` formal
  var o = Two(k: kA, i: v, j: kA, p: 7)
  flipK(o)
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sVarParamLow(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  flipK(o)
  if o.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc sCell(v: uint32) =            ## a ref cell keeps it (PRC-53f)
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  if r.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc sPacked(v: uint32) =
  var o = Pk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sPackedParam(o: Pk) =          ## the wall is not the overlay's alone
  if o.k == kA: symexTarget("hit")

template neverUnsat(fn: untyped) =
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check not (r.status == sxUnsat and r.trusted)

template ubOnly(fn: untyped) =
  ## cpp: the read through a member that is not active is decided undefined,
  ## nothing declined
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat
  check not (r.status == sxUnsat and r.trusted)
  check not r.errors.named(feUncheckedDiscBytes)
  # k9d-witness: a tUndefined witness is undefined behaviour, which no native run can confirm (K10 pins UB cells with pinUndefined, never by replay)
  check symexFind(fn, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat

const dom = sampled([0xAABBCCDD'u32, 0, 1, 0xDD, 0x1DD, 9, 7, 101, 200])
const dom2 = sampled([9'u32, 0, 1, 5, 101, 200])

when not defined(cpp):
  suite "RFC-0016 PRC-53d: two `case` parts (c, unchanged by PRC-53c)":
    test "the bytes of the part written":
      discard pinExact(sTwoKLow, uk, domain = dom)
      discard pinExact(sTwoK, uk, domain = dom)
      discard pinExact(sTwoJLow, uk, domain = dom)
      discard pinExact(sTwoJ, uk, domain = dom)
else:
  suite "RFC-0016 PRC-53d: two `case` parts (cpp)":
    test "a read through the new arm of `k` is undefined":
      ubOnly(sTwoK)
      ubOnly(sTwoKLow)
    test "a read through the new arm of `j` is undefined":
      ubOnly(sTwoJ)
      ubOnly(sTwoJLow)
    test "the other part is untouched":
      discard pinExact(sTwoKOther, uk, domain = dom)
      discard pinExact(sTwoKOtherSat, uk, domain = dom)
    test "a write to the new arm makes it active":
      discard pinExact(sTwoWrite, uk, domain = dom2)
      discard pinExact(sTwoWriteSat, uk, domain = dom2)
    test "a move back to the member written is defined":
      discard pinExact(sTwoBack, uk, domain = dom2)
      discard pinExact(sTwoBackSat, uk, domain = dom2)
    test "each part keeps its own member":
      discard pinExact(sTwoMix, uk, domain = dom2)
      discard pinExact(sTwoMixSat, uk, domain = dom2)
      ubOnly(sTwoMixRead)
    test "the tag written on one path only":
      discard pinExact(sTwoBranch, uk, domain = dom2)
      discard pinExact(sTwoBranchSat, uk, domain = dom2)
    test "a callee's result keeps its member (PRC-53f)":
      ubOnly(sRet)
    test "a callee's write through a `var` formal reaches the caller's value":
      ubOnly(sVarParam)
      ubOnly(sVarParamLow)
    test "a ref cell keeps its member (PRC-53f)":
      ubOnly(sCell)
    test "never a trusted unsat for a native hit":
      neverUnsat(sTwoWriteSat)
      neverUnsat(sTwoMixSat)

suite "RFC-0016 PRC-53d: a packed variant of one `case` part (PRC-53e)":
  test "the local: the K3c wall is lifted (c exact, cpp decides the read undefined)":
    when defined(cpp):
      ubOnly(sPacked)
    else:
      discard pinExact(sPacked, uk, domain = sampled([0xAABBCCDD'u32, 0, 1, 0xDD, 9]))
  test "a formal is admitted too":
    let r = symexFind(sPackedParam, tLabel("hit"))
    # k9d-witness: the parameter is a {.packed.} case object; the toolchain sizes it 6 in Nim but 9 in C, so any native seq of it overflows the heap and no native replay of it can run (pinned by tsymex_0016_pkdom_packed_variant_domain until the patched toolchain ships)
    check r.status == sxSat

suite "RFC-0016 PRC-53d: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 611
    check parseInt(symexWalkerVersion) >= 766   # PRC-53f
