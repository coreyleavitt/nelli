## RFC-0016 PRC-53. The byte overlay of an unchecked discriminator write
## (`{.cast(uncheckedAssign).}: o.k = k2`), past what PRC-37 (`prc_call3`)
## decides. A bool or a checked `range` field of the new arm reads the old
## arm's bytes as a value only where they are one: that side is exact (the
## byte is 0 or 1; the integer lies in the range's bounds), and the rest keeps
## the havoc, a hit through it replayed. Natively a bool over another byte is C
## `bool` (undefined) and a range over one is the base integer; neither is
## modelled. Every definite verdict is pinned against the compiled run.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli
import nelli/symex
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  Bo = object                      ## a bool over the bytes of a uint8
    case k: K
    of kA: i: uint8
    of kB: b: bool
    of kC: discard
  Ru = object                      ## an unsigned range over a uint8
    case k: K
    of kA: i: uint8
    of kB: r: range[0'u8 .. 3'u8]
    of kC: discard
  Rs = object                      ## a signed range over an int8
    case k: K
    of kA: i: int8
    of kB: r: range[-2'i8 .. 5'i8]
    of kC: discard
  Rw = object                      ## a range, a plain field beside it
    case k: K
    of kA: i: uint16
    of kB:
      r: range[1'u8 .. 9'u8]
      c: uint8
    of kC: discard
  H = object                       ## a hooked type resets
    case k: K
    of kA: i: uint8
    of kB: b: bool
    of kC: discard

proc `=copy`(a: var H; b: H) {.error.}

const uk = cellKey(axConstruct, "uncheckedAssign/diff")

proc sBool(v: uint8) =
  var o = Bo(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b: symexTarget("hit")

proc sBoolEq(v: uint8) =
  var o = Bo(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == true and v == 1: symexTarget("hit")

proc sBoolNot(v: uint8) =
  var o = Bo(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if not o.b and v == 0: symexTarget("hit")

proc sBoolOut(v: uint8) =           ## only a byte that is no bool reaches it
  var o = Bo(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if v == 7: symexTarget("hit")

proc sRu(v: uint8) =
  var o = Ru(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.r == 2: symexTarget("hit")

proc sRuOut(v: uint8) =             ## the range cannot hold 200: the bytes can
  var o = Ru(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.r == 200: symexTarget("hit")

proc sRs(v: int8) =
  var o = Rs(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.r == -2: symexTarget("hit")

proc sRsPos(v: int8) =
  var o = Rs(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.r == 5 and v == 5: symexTarget("hit")

proc sRw(v: uint16) =
  var o = Rw(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.r == 3 and o.c == 1: symexTarget("hit")

proc sRwNot(v: uint16) =
  var o = Rw(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.r == 3 and o.c == 1 and v != 0x0103'u16: symexTarget("hit")

proc sHooked(v: uint8) =
  var o = H(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b: symexTarget("hit")

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs:
    if e.severity != sevHint: parts.add $e.kind & ": " & e.msg
  "[" & parts.join(", ") & "]"

template neverWrong(fn: untyped; wantUnsat: bool) =
  ## no trusted unsat: the side the bytes are no value of is replayed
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

when not defined(cpp):
  suite "RFC-0016 PRC-53: a bool or range arm over the old arm's bytes (c)":
    test "a bool: the bytes of 0 and 1 are exact":
      discard pinExact(sBool, uk, domain = sampled([0'u8, 1, 2, 7, 255]))
      discard pinExact(sBoolEq, uk, domain = sampled([0'u8, 1, 2, 7, 255]))
      discard pinExact(sBoolNot, uk, domain = sampled([0'u8, 1, 2, 7, 255]))
    test "a bool over another byte is never a trusted unsat":
      neverWrong(sBoolOut, true)
    test "an unsigned range: the bytes in its bounds are exact":
      discard pinExact(sRu, uk, domain = sampled([0'u8, 1, 2, 3, 4, 200]))
    test "a range over a byte it cannot hold is never a trusted unsat":
      neverWrong(sRuOut, true)
    test "a signed range":
      discard pinExact(sRs, uk, domain = sampled([-2'i8, -3, 0, 5, 6, -1]))
      discard pinExact(sRsPos, uk, domain = sampled([-2'i8, -3, 0, 5, 6, -1]))
    test "a range beside a plain field of the same arm":
      discard pinExact(sRw, uk, domain = sampled([0x0103'u16, 0x0003, 0x0100, 0x0203, 0]))
      neverWrong(sRwNot, true)    # unsat on the bytes that are a value; the rest replays
    test "a hooked type zeroes the new arm (PRC-53b)":
      discard pinExact(sHooked, uk, domain = sampled([0'u8, 1, 2, 7, 255]))
else:
  suite "RFC-0016 PRC-53: a bool or range arm over the old arm's bytes (cpp)":
    test "no byte image on cpp: the old member stays active (PRC-53b)":
      # a read through the new arm is `ubInactiveVariantField`, decided at the
      # read; the old declines are gone
      ubOnly(sBool)
      ubOnly(sRu)
      discard pinExact(sHooked, uk, domain = sampled([0'u8, 1, 2, 7, 255]))

suite "RFC-0016 PRC-53: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 583
