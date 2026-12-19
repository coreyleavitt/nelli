## RFC-0016 PRC-53b. The byte overlay of an unchecked discriminator write
## (`{.cast(uncheckedAssign).}: o.k = k2`) on the shapes PRC-53 declined.
## Natively (c and cpp print the same bytes, probed with the generated code
## of the pinned toolchain):
##   * a plain scalar variant: the new arm holds the old arm's bytes;
##   * a type with a lifetime hook (`=copy` as `{.error.}`, `=sink`; a
##     user `=destroy` is a compile error under a discriminator write): the
##     write zeroes the case (`dwmZeroing`), the new arm reads 0;
##   * a `ref` or `ptr` to the variant: the same bytes as the value;
##   * a `{.packed.}` variant: the arm fields at alignment 1 (`b` at 0, `c`
##     at 1), and two `case` parts: a union each (`k` moves only its own).
## cpp reads a union member other than the last written, which C++ leaves
## undefined, and the model (`activeMemberTracked`) reports it as
## `ubInactiveVariantField` where `fieldChecks` is off; the same here.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli
import nelli/symex
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  Pl = object                      ## plain bits: the bytes stay
    case k: K
    of kA: i: uint32
    of kB: b: uint8
    of kC: discard
  Hk = object                      ## a hook: the write zeroes
    case k: K
    of kA: i: uint32
    of kB: b: uint8
    of kC: discard
  RPl = ref object
    case k: K
    of kA: i: uint32
    of kB: b: uint8
    of kC: discard
  PPl = object
    case k: K
    of kA: i: uint32
    of kB: b: uint8
    of kC: discard

  Pk {.packed.} = object           ## the arm fields at alignment 1
    case k: K
    of kA: i: uint32
    of kB:
      b: uint8
      c: uint32
    of kC: discard
  Two = object                     ## two `case` parts: a union each
    case k: K
    of kA: i: uint32
    of kB: b: uint8
    of kC: discard
    case j: K
    of kA: p: uint32
    of kB: q: uint8
    of kC: discard

proc `=copy`(a: var Hk; b: Hk) {.error.}

const uk = cellKey(axConstruct, "uncheckedAssign/diff")

proc sPl(v: uint32) =
  var o = Pl(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sPlNot(v: uint32) =           ## the low byte of `v` is the new arm's
  var o = Pl(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and (v and 0xFF'u32) != 0xDD'u32: symexTarget("hit")

proc sHk(v: uint32) =
  var o = Hk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0'u8: symexTarget("hit")

proc sHkNonzero(v: uint32) =       ## the write zeroed the case: no byte of `v`
  var o = Hk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b != 0'u8: symexTarget("hit")

proc sRef(v: uint32) =
  var o = RPl(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sRefNot(v: uint32) =
  var o = RPl(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and (v and 0xFF'u32) != 0xDD'u32: symexTarget("hit")

proc sPtr(v: uint32) =
  var o = cast[ptr PPl](alloc0(sizeof(PPl)))
  o[] = PPl(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  let hit = o.b == 0xDD'u8 and v == 0xAABBCCDD'u32
  dealloc(o)
  if hit: symexTarget("hit")

proc sPacked(v: uint32) =
  var o = Pk(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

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

proc sTwoJLow(v: uint32) =
  var o = Two(k: kA, i: 7, j: kA, p: v)
  {.cast(uncheckedAssign).}:
    o.j = kB
  if o.q != uint8(v and 0xFF'u32): symexTarget("hit")

proc sPlWrite(v: uint32) =         ## a write makes the new arm the active member
  var o = Pl(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  if o.b == 5 and v == 9: symexTarget("hit")

proc sPlBack(v: uint32) =          ## back to the member written: defined
  var o = Pl(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  {.cast(uncheckedAssign).}:
    o.k = kA
  if o.i == v and v == 9: symexTarget("hit")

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

const dom = sampled([0xAABBCCDD'u32, 0, 1, 0xDD, 0x1DD, 0xAABBCC00'u32])

when not defined(cpp):
  suite "RFC-0016 PRC-53b: the byte overlay beyond a c value variant (c)":
    test "a hooked type zeroes the new arm":
      discard pinExact(sHk, uk, domain = dom)
      discard pinExact(sHkNonzero, uk, domain = dom)
    test "a plain variant keeps the bytes (twin of the hooked)":
      discard pinExact(sPl, uk, domain = dom)
      discard pinExact(sPlNot, uk, domain = dom)
    test "a ref variant":
      discard pinExact(sRef, uk, domain = dom)
      discard pinExact(sRefNot, uk, domain = dom)
    test "a ptr variant":
      discard pinExact(sPtr, uk, domain = dom)
    test "a write to the new arm, and a move back":
      discard pinExact(sPlWrite, uk, domain = sampled([9'u32, 0, 1, 5]))
      discard pinExact(sPlBack, uk, domain = sampled([9'u32, 0, 1, 5]))
else:
  suite "RFC-0016 PRC-53b: the byte overlay beyond a c value variant (cpp)":
    test "a hooked type zeroes the new arm":
      discard pinExact(sHk, uk, domain = dom)
      discard pinExact(sHkNonzero, uk, domain = dom)
    test "the old member stays active: a read through the new arm is undefined":
      ubOnly(sPl)
      ubOnly(sRef)
    test "a write to the new arm, and a move back, are defined":
      discard pinExact(sPlWrite, uk, domain = sampled([9'u32, 0, 1, 5]))
      discard pinExact(sPlBack, uk, domain = sampled([9'u32, 0, 1, 5]))

suite "RFC-0016 PRC-53b: the shapes still declined by name":
  test "a packed variant of one `case` part: the wall is lifted (PRC-53e; c exact, cpp undefined)":
    when defined(cpp):
      ubOnly(sPacked)
    else:
      discard pinExact(sPacked, uk, domain = sampled([0xAABBCCDD'u32, 0, 1, 0xDD, 9]))
  test "a variant of two `case` parts: no layout of two top axes":
    # a hit is replayed natively, so the sat side is confirmed; the unsat side
    # (natively never a hit) is the declined one
    # (c: exact since PRC-53c, `tsymex_0016_prc53c_overlay`; cpp: below)
    when not defined(cpp):
      check pinFind(sTwoK, tLabel("hit")).status == sxSat
    # (cpp: PRC-53d, the active member of each part: the read through the new
    # arm is `ubInactiveVariantField`)
    when defined(cpp):
      ubOnly(sTwoKLow)
      ubOnly(sTwoJLow)

suite "RFC-0016 PRC-53b: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 597
