## RFC-0016 PRC-53c. The unchecked discriminator write
## (`{.cast(uncheckedAssign).}: o.k = k2`) on an object of two `case` parts,
## and on a `{.packed.}` variant.
## Natively (c and cpp print the same bytes, probed with the generated code
## of the pinned toolchain), `Two` (size 16) is `k`, a union of 4 bytes, `j`,
## a second union: each `case` part is a union of its own, so a write to `k`
## re-images only the first union (`b` reads the low byte of `i`) and
## moves nothing in the second (`p`, `q`), and the same for `j`.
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

  Pk {.packed.} = object           ## `b` at 0, `c` at 1, size 6
    case k: K
    of kA: i: uint32
    of kB:
      b: uint8
      c: uint32
    of kC: discard

const uk = cellKey(axConstruct, "uncheckedAssign/diff")

proc sTwoK(v: uint32) =            ## `k` moves only its own union
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sTwoKLow(v: uint32) =         ## natively never: `b` is `v`'s low byte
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

proc sTwoKOther(v: uint32) =       ## the other union is where it was
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.p != 7: symexTarget("hit")

proc sTwoKOtherSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.p == 7 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sTwoJOther(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.j = kB
  if o.i != v: symexTarget("hit")

proc sTwoBoth(v, w: uint32) =      ## each write reads its own union
  var o = Two(k: kA, i: v, j: kA, p: w)
  {.cast(uncheckedAssign).}:
    o.k = kB
    o.j = kB
  if o.b != uint8(v and 0xFF'u32) or o.q != uint8(w and 0xFF'u32):
    symexTarget("hit")

proc sTwoBothSat(v, w: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: w)
  {.cast(uncheckedAssign).}:
    o.k = kB
    o.j = kB
  if o.b == 1 and o.q == 2 and v == 0xAA01'u32 and w == 0xBB02'u32:
    symexTarget("hit")

proc sTwoCross(v: uint32) =        ## a `q` is not `b`
  var o = Two(k: kA, i: v, j: kA, p: 0x100)
  {.cast(uncheckedAssign).}:
    o.k = kB
    o.j = kB
  if o.q != 0 or o.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc sTwoWrite(v: uint32) =        ## a write to the new arm, then the other
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  if o.b != 5 or o.p != 7: symexTarget("hit")

proc sPacked(v: uint32) =
  var o = Pk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sPackedParam(o: Pk) =          ## the wall is not the overlay's alone
  if o.k == kA: symexTarget("hit")

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs:
    if e.severity != sevHint: parts.add $e.kind & ": " & e.msg
  "[" & parts.join(", ") & "]"

template neverUnsat(fn: untyped) =
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check not (r.status == sxUnsat and r.trusted)

template ubOnly(fn: untyped) =
  ## cpp: the read through the new arm is decided undefined, nothing declined
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat
  check not (r.status == sxUnsat and r.trusted)
  check not r.errors.named(feUncheckedDiscBytes)
  # k9d-witness: a tUndefined witness is undefined behaviour, which no native run can confirm (K10 pins UB cells with pinUndefined, never by replay)
  check symexFind(fn, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat

const dom = sampled([0xAABBCCDD'u32, 0, 1, 0xDD, 0x1DD, 0xAA01'u32, 0xBB02'u32,
                     7, 0x100])

when not defined(cpp):
  suite "RFC-0016 PRC-53c: two `case` parts (c)":
    test "k moves only its own union":
      discard pinExact(sTwoKLow, uk, domain = dom)
      discard pinExact(sTwoK, uk, domain = dom)
      discard pinExact(sTwoKOther, uk, domain = dom)
      discard pinExact(sTwoKOtherSat, uk, domain = dom)
    test "j moves only its own union":
      discard pinExact(sTwoJLow, uk, domain = dom)
      discard pinExact(sTwoJ, uk, domain = dom)
      discard pinExact(sTwoJOther, uk, domain = dom)
    test "both written":
      discard pinExact(sTwoBoth, uk, domain = dom)
      discard pinExact(sTwoBothSat, uk, domain = dom)
      discard pinExact(sTwoCross, uk, domain = dom)
    test "a write to the new arm leaves the other union":
      discard pinExact(sTwoWrite, uk, domain = dom)
    test "never a trusted unsat for a native hit":
      neverUnsat(sTwoK)
      neverUnsat(sTwoJ)
      neverUnsat(sTwoBothSat)

else:
  suite "RFC-0016 PRC-53c: two `case` parts (cpp)":
    # cpp keeps no byte image (a union member other than the last written is
    # undefined). PRC-53d: each axis carries its active member, so the read
    # through the new arm is `ubInactiveVariantField`.
    test "the new arm is undefined":
      ubOnly(sTwoKLow)
      ubOnly(sTwoK)
    test "and the second part's":
      ubOnly(sTwoJLow)
      ubOnly(sTwoJ)
    test "the other union is untouched: exact on cpp too":
      # the second part's fields are where they were
      discard pinExact(sTwoKOther, uk, domain = dom)
      discard pinExact(sTwoKOtherSat, uk, domain = dom)
    test "never a trusted unsat for a native hit":
      neverUnsat(sTwoBothSat)

suite "RFC-0016 PRC-53c: a packed variant of one `case` part (PRC-53e)":
  test "the local: the K3c wall is lifted (c exact, cpp decides the read undefined)":
    when defined(cpp):
      ubOnly(sPacked)
    else:
      discard pinExact(sPacked, uk, domain = sampled([0xAABBCCDD'u32, 0, 1, 0xDD, 9]))
  test "a formal is admitted too":
    let r = symexFind(sPackedParam, tLabel("hit"))
    # k9d-witness: the parameter is a {.packed.} case object; the toolchain sizes it 6 in Nim but 9 in C, so any native seq of it overflows the heap and no native replay of it can run (pinned by tsymex_0016_pkdom_packed_variant_domain until the patched toolchain ships)
    check r.status == sxSat

suite "RFC-0016 PRC-53c: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 599
