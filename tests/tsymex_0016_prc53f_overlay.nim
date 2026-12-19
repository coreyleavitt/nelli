## RFC-0016 PRC-53f. The unchecked discriminator write
## (`{.cast(uncheckedAssign).}: o.k = k2`) of an object of two `case` parts
## where the value goes on: stored whole to a `ref` cell (`r[] = o`) and
## returned by a callee. Each axis keeps its member in a heap of its own
## (`cAxisKey`: the axis views shared one before).
## c: the byte overlay (PRC-53c) goes with the value. cpp: the union member
## last written (`VariantAxisSym.active`) goes with it, so a read through
## another member stays `ubInactiveVariantField` and a write keeps its member.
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

const uk = cellKey(axConstruct, "uncheckedAssign/diff")

# ---- stored whole to a ref cell ----------------------------------------------
proc cPlain(v: uint32) =           ## no unchecked write: the store itself
  var o = Two(k: kA, i: v, j: kA, p: 7)
  var r = new(Two)
  r[] = o
  if r.i != v or r.p != 7 or r.k != kA: symexTarget("hit")

proc cPlainSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  var r = new(Two)
  r[] = o
  if r.i == v and r.p == 7 and v == 9: symexTarget("hit")

proc cLow(v: uint32) =             ## c: `b` is `v`'s low byte; cpp: undefined
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  if r.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc cLowSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  if r.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc cWrite(v: uint32) =           ## a write to the new arm before the store
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  var r = new(Two)
  r[] = o
  if r.b != 5 or r.p != 7: symexTarget("hit")

proc cWriteSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  var r = new(Two)
  r[] = o
  if r.b == 5 and r.p == 7 and v == 9: symexTarget("hit")

proc cOther(v: uint32) =           ## the other part goes untouched
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  if r.p != 7 or r.k != kB: symexTarget("hit")

proc cOtherSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  if r.p == 7 and r.k == kB and v == 9: symexTarget("hit")

proc cLoad(v: uint32) =            ## loaded back to a local: the member with it
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  let o2 = r[]
  if o2.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc cLoadWrite(v: uint32) =       ## a write through the cell keeps its member
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  r.b = 6
  if r.b != 6 or r.p != 7: symexTarget("hit")

proc cLoadWriteSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new(Two)
  r[] = o
  r.b = 6
  if r.b == 6 and r.p == 7 and v == 9: symexTarget("hit")

proc cAxisKey(v: uint32) =         ## `j`'s member through the ref is not `k`'s
  var r = new(Two)
  r[] = Two(k: kB, b: 1, j: kA, p: v)
  {.cast(uncheckedAssign).}:
    r.j = kB
  if r.b != 1: symexTarget("hit")

proc cAxisKeySat(v: uint32) =
  var r = new(Two)
  r[] = Two(k: kB, b: 1, j: kA, p: v)
  {.cast(uncheckedAssign).}:
    r.j = kB
  if r.b == 1 and v == 9: symexTarget("hit")

# ---- a callee's result ----------------------------------------------------------
proc mkTwo(v: uint32): Two =
  result = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    result.k = kB

proc mkTwoW(v: uint32): Two =
  result = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    result.k = kB
  result.b = 5

proc mkTwoIf(v: uint32): Two =     ## the member differs per path
  result = Two(k: kA, i: v, j: kA, p: 7)
  if v > 100:
    {.cast(uncheckedAssign).}:
      result.k = kB
    result.b = 5

proc sRet(v: uint32) =
  let o = mkTwo(v)
  if o.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc sRetSat(v: uint32) =
  let o = mkTwo(v)
  if o.b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc sRetOther(v: uint32) =
  let o = mkTwo(v)
  if o.p != 7 or o.k != kB: symexTarget("hit")

proc sRetOtherSat(v: uint32) =
  let o = mkTwo(v)
  if o.p == 7 and o.k == kB and v == 9: symexTarget("hit")

proc sRetW(v: uint32) =
  let o = mkTwoW(v)
  if o.b != 5 or o.p != 7: symexTarget("hit")

proc sRetWSat(v: uint32) =
  let o = mkTwoW(v)
  if o.b == 5 and o.p == 7 and v == 9: symexTarget("hit")

proc sRetIf(v: uint32) =           ## each path's member
  let o = mkTwoIf(v)
  if v > 100:
    if o.b != 5: symexTarget("hit")
  else:
    if o.i != v: symexTarget("hit")

proc sRetIfSat(v: uint32) =
  let o = mkTwoIf(v)
  if v > 100:
    if o.b == 5 and v == 101: symexTarget("hit")

# ---- stored as leaves: a seq element, a tuple part of a ref cell ---------------
proc qLow(v: uint32) =             ## c: `b` is `v`'s low byte; cpp: undefined
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var s: seq[Two]
  s.add o
  if s[0].b != uint8(v and 0xFF'u32): symexTarget("hit")

proc qLowSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var s: seq[Two]
  s.add o
  if s[0].b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc qOther(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var s: seq[Two]
  s.add o
  if s[0].p != 7 or s[0].k != kB: symexTarget("hit")

proc qOtherSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var s: seq[Two]
  s.add o
  if s[0].p == 7 and s[0].k == kB and v == 9: symexTarget("hit")

proc qWrite(v: uint32) =           ## the new arm written before the store
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  var s: seq[Two]
  s.add o
  if s[0].b != 5 or s[0].p != 7: symexTarget("hit")

proc qWriteSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  o.b = 5
  var s: seq[Two]
  s.add o
  if s[0].b == 5 and s[0].p == 7 and v == 9: symexTarget("hit")

proc qElemWrite(v: uint32) =       ## a write through the element keeps its member
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var s: seq[Two]
  s.add o
  s[0].b = 6
  if s[0].b != 6 or s[0].p != 7: symexTarget("hit")

proc qElemWriteSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var s: seq[Two]
  s.add o
  s[0].b = 6
  if s[0].b == 6 and s[0].p == 7 and v == 9: symexTarget("hit")

proc qLoad(v: uint32) =            ## the element loaded back to a local
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var s: seq[Two]
  s.add o
  let e = s[0]
  if e.b != uint8(v and 0xFF'u32): symexTarget("hit")

proc qInPlace(v: uint32) =         ## the unchecked write on the element itself
  var s: seq[Two]
  s.add Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    s[0].k = kB
  if s[0].b != uint8(v and 0xFF'u32): symexTarget("hit")

proc qInPlaceSat(v: uint32) =
  var s: seq[Two]
  s.add Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    s[0].k = kB
  if s[0].b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc tLow(v: uint32) =             ## a tuple part of a ref cell
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new((Two, int))
  r[] = (o, 1)
  if r[][0].b != uint8(v and 0xFF'u32): symexTarget("hit")

proc tLowSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new((Two, int))
  r[] = (o, 1)
  if r[][0].b == 0xDD'u8 and v == 0xAABBCCDD'u32: symexTarget("hit")

proc tOther(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new((Two, int))
  r[] = (o, 1)
  if r[][0].p != 7 or r[][0].k != kB or r[][1] != 1: symexTarget("hit")

proc tOtherSat(v: uint32) =
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  var r = new((Two, int))
  r[] = (o, 1)
  if r[][0].p == 7 and r[][0].k == kB and v == 9: symexTarget("hit")

proc qParam(s: seq[Two]) =        ## an input element holds its discriminator's member
  if s.len > 0 and s[0].k == kA and s[0].i == 3 and
     s[0].j == kA and s[0].p == 4: symexTarget("hit")

proc qParamU(s: seq[Two]; v: uint32) =
  ## the same with an unchecked write in the region: the ghost leaves are on
  var o = Two(k: kA, i: v, j: kA, p: 7)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if s.len > 0 and s[0].k == kA and s[0].i == 3 and
     s[0].j == kA and s[0].p == 4 and o.k == kB: symexTarget("hit")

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

suite "RFC-0016 PRC-53f: a multi-variant stored whole to a ref cell":
  test "the store itself (was seUnsupportedCompoundSortLeaf)":
    discard pinExact(cPlain, uk, domain = dom2)
    discard pinExact(cPlainSat, uk, domain = dom2)
  test "after an unchecked write: the new arm's read":
    when defined(cpp):
      ubOnly(cLow)
      ubOnly(cLowSat)
      ubOnly(cLoad)
    else:
      discard pinExact(cLow, uk, domain = dom)
      discard pinExact(cLowSat, uk, domain = dom)
      discard pinExact(cLoad, uk, domain = dom)
  test "a write to the new arm before the store":
    discard pinExact(cWrite, uk, domain = dom2)
    discard pinExact(cWriteSat, uk, domain = dom2)
  test "the other part":
    discard pinExact(cOther, uk, domain = dom2)
    discard pinExact(cOtherSat, uk, domain = dom2)
  test "a write through the cell":
    discard pinExact(cLoadWrite, uk, domain = dom2)
    discard pinExact(cLoadWriteSat, uk, domain = dom2)
  test "each axis keeps its own member in the cell":
    discard pinExact(cAxisKey, uk, domain = dom2)
    discard pinExact(cAxisKeySat, uk, domain = dom2)

suite "RFC-0016 PRC-53f: a callee's result":
  test "the new arm's read":
    when defined(cpp):
      ubOnly(sRet)
      ubOnly(sRetSat)
    else:
      discard pinExact(sRet, uk, domain = dom)
      discard pinExact(sRetSat, uk, domain = dom)
  test "the other part":
    discard pinExact(sRetOther, uk, domain = dom2)
    discard pinExact(sRetOtherSat, uk, domain = dom2)
  test "a write in the callee":
    discard pinExact(sRetW, uk, domain = dom2)
    discard pinExact(sRetWSat, uk, domain = dom2)
  test "the member per path":
    discard pinExact(sRetIf, uk, domain = dom2)
    discard pinExact(sRetIfSat, uk, domain = dom2)

suite "RFC-0016 PRC-53f: a multi-variant stored as leaves":
  test "a seq element: the new arm's read":
    when defined(cpp):
      ubOnly(qLow)
      ubOnly(qLowSat)
      ubOnly(qLoad)
      ubOnly(qInPlace)
      ubOnly(qInPlaceSat)
    else:
      discard pinExact(qLow, uk, domain = dom)
      discard pinExact(qLowSat, uk, domain = dom)
      discard pinExact(qLoad, uk, domain = dom)
      discard pinExact(qInPlace, uk, domain = dom)
      discard pinExact(qInPlaceSat, uk, domain = dom)
  test "a seq element: the other part":
    discard pinExact(qOther, uk, domain = dom2)
    discard pinExact(qOtherSat, uk, domain = dom2)
  test "a seq element: the new arm written before the store":
    discard pinExact(qWrite, uk, domain = dom2)
    discard pinExact(qWriteSat, uk, domain = dom2)
  test "a seq element: a write through the element":
    discard pinExact(qElemWrite, uk, domain = dom2)
    discard pinExact(qElemWriteSat, uk, domain = dom2)
  test "an input seq element: no member moved":
    check pinFind(qParam, tLabel("hit")).status == sxSat
    check symexFind(qParam,
      tUndefined({UbKind(ubInactiveVariantField)})).status == sxUnsat
    check pinFind(qParamU, tLabel("hit")).status == sxSat
    check symexFind(qParamU,
      tUndefined({UbKind(ubInactiveVariantField)})).status == sxUnsat
  test "a tuple part of a ref cell":
    when defined(cpp):
      ubOnly(tLow)
      ubOnly(tLowSat)
    else:
      discard pinExact(tLow, uk, domain = dom)
      discard pinExact(tLowSat, uk, domain = dom)
    discard pinExact(tOther, uk, domain = dom2)
    discard pinExact(tOtherSat, uk, domain = dom2)

suite "RFC-0016 PRC-53f: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 766
