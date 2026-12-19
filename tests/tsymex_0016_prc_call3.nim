## RFC-0016 PRC-CALL part 3 (PRC-37; SND-07's shape). `{.cast(uncheckedAssign).}:
## o.k = k2` stores the discriminator and leaves the bytes of the arm that was
## live, so a field of the new arm reads what the old arm left at its offset.
## Before this slice every such read declined (`feUncheckedDiscBytes`: the new
## arm's fields were havoc, a hit replayed). On the c backend the variant now
## carries its byte image through the unchecked write (`unionImageGate`), so the
## new arm's field is read at its offset, width and encoding from the layout the
## compiler gave it, exactly. A type with a lifetime hook (it zeroes, `vNoCopyMem`)
## and the cpp backend (a union member read other than the last written is
## undefined there) keep the decline. Every definite verdict is pinned against
## the compiled program's own run.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli
import nelli/symex
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  V = object                       ## both arms an int at the same offset
    case k: K
    of kA, kB: x: int
    of kC: y: int
  W = object                       ## an int32 over two int16s
    case k: K
    of kA: x: int32
    of kB:
      wa: int16
      wb: int16
    of kC: discard
  P = object                       ## a plain field before the case
    pre: int8
    case k: K
    of kA: x: int64
    of kB:
      a: int8
      b: int16
      c: int32
    of kC: discard
  F = object                       ## an int64 and its float
    case k: K
    of kA: i: int64
    of kB: f: float64
    of kC: discard
  N = object                       ## a short arm under a longer one
    case k: K
    of kA: s: int16
    of kB: l: int32
    of kC: discard
  B = object                       ## a bool is no value of arbitrary bytes
    case k: K
    of kA: i: uint8
    of kB: b: bool
    of kC: discard
  H = object                       ## a copy hook (even `.error`) is a hook: the write resets
    case k: K
    of kA, kB: x: int
    of kC: y: int
  Pk {.packed.} = object
    pre: int8
    case k: K
    of kA: x: int64
    of kB:
      a: int8
      b: int32
    of kC: discard

proc `=copy`(a: var H; b: H) {.error.}

const uk = cellKey(axConstruct, "uncheckedAssign/diff")

# --- the other arm's bytes: same width -----------------------------------------
proc sSame(v: int) =
  var o = V(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kC
  if o.y != v: symexTarget("hit")

proc sSameEq(v: int) =
  var o = V(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kC
  if o.y == v and v == 7: symexTarget("hit")

# --- another width: a half of the old arm's bytes ------------------------------
proc sWideHi(v: int32) =
  var o = W(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.wb == 0x1122'i16: symexTarget("hit")

proc sWideLo(v: int32) =
  var o = W(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.wa == -2'i16: symexTarget("hit")

# --- the layout: a plain field before the case, mixed widths -------------------
proc sPlainBefore(v: int64) =
  var o = P(pre: 5, k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.pre == 5 and o.b == 0x3344'i16 and o.c == 0x11223344'i32 and o.a == 0:
    symexTarget("hit")

proc sPlainBeforeB(v: int64) =
  var o = P(pre: 5, k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0x3344'i16: symexTarget("hit")

# --- written before read: exact whatever the old bytes were --------------------
proc sWriteFirst(v: int) =
  var o = V(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kC
  o.y = 9
  if o.y == 9 and v == 3: symexTarget("hit")

proc sBack(v: int) =
  var o = V(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kC
    o.k = kA
  if o.x != v: symexTarget("hit")

# --- a float over an int -------------------------------------------------------
proc sFloat(v: int64) =
  var o = F(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.f == 1.0: symexTarget("hit")

# --- a new arm wider than what was written: the rest is unwritten --------------
proc sNarrowToWide(v: int16) =
  var o = N(k: kA, s: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.l == 5: symexTarget("hit")

# --- a field no bytes are a value of ------------------------------------------
proc sBool(v: uint8) =
  var o = B(k: kA, i: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b: symexTarget("hit")

# --- through a `var` parameter and a global ------------------------------------
proc flip(o: var V) =
  {.cast(uncheckedAssign).}:
    o.k = kC

proc sVarFormal(v: int) =
  var o = V(k: kA, x: v)
  flip(o)
  if o.y != v: symexTarget("hit")

var gV = V(k: kA, x: 5)
proc sGlobal(v: int) =
  gV = V(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    gV.k = kC
  if gV.y != v: symexTarget("hit")

# --- a type with a hook resets rather than reinterprets ------------------------
proc sHooked(v: int) =
  var o = H(k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kC
  if o.y != v: symexTarget("hit")

proc sPackedNever(v: int64) =
  var o = Pk(pre: 1, k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0x11223344'i32 and v == 0: symexTarget("hit")

# --- packed --------------------------------------------------------------------
proc sPacked(v: int64) =
  var o = Pk(pre: 1, k: kA, x: v)
  {.cast(uncheckedAssign).}:
    o.k = kB
  if o.b == 0x11223344'i32: symexTarget("hit")

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs:
    if e.severity != sevHint: parts.add $e.kind & ": " & e.msg
  "[" & parts.join(", ") & "]"

when not defined(cpp):
  suite "RFC-0016 PRC-37: the other arm's bytes after an unchecked discriminator write (c)":
    test "same width: the new arm is the old arm's value":
      discard pinExact(sSame, uk)
      discard pinExact(sSameEq, uk)
    test "a half of the old arm's bytes":
      discard pinExact(sWideHi, uk, domain = sampled([0x11220000'i32, 0x11223344'i32, 0'i32, -1'i32, 7'i32]))
      discard pinExact(sWideLo, uk, domain = sampled([0x0000FFFE'i32, 0x11223344'i32, 0'i32, -1'i32, 7'i32]))
    test "the layout: a plain field before the case, mixed widths":
      discard pinExact(sPlainBefore, uk, domain = sampled([0x1122334400000000'i64, 0'i64, -1'i64, 7'i64]))
      discard pinExact(sPlainBeforeB, uk, domain = sampled([0x1122334400000000'i64, 0'i64, -1'i64, 7'i64]))
    test "written first, or written back: exact":
      discard pinExact(sWriteFirst, uk)
      discard pinExact(sBack, uk)
    test "a float over an int":
      discard pinExact(sFloat, uk, domain = sampled([0x3FF0000000000000'i64, 0'i64, -1'i64, 7'i64]))
    test "through a var formal and a global":
      discard pinExact(sVarFormal, uk)
      discard pinExact(sGlobal, uk)
    test "a new arm wider than the bytes written is never a trusted verdict":
      let r = symexFind(sNarrowToWide, tLabel("hit"))
      checkpoint $r.status & " " & show(r.errors)
      check r.status != sxUnsat
      check not r.trusted
    test "a bool over the bytes: exact where they are 0 or 1 (PRC-53)":
      discard pinExact(sBool, uk, domain = sampled([0'u8, 1, 2, 255]))
    test "a type with a hook resets: the new arm is zero (PRC-53b, exact)":
      discard pinExact(sHooked, uk)
    test "a packed object of one `case` part is the derived layout (PRC-53e)":
      let dom = sampled([0x1122334400'i64, 0x11223344FF'i64, 0, 1, -1, 0x44])
      discard pinExact(sPacked, uk, domain = dom)
      discard pinExact(sPackedNever, uk, domain = dom)
else:
  suite "RFC-0016 PRC-37: the other arm's bytes after an unchecked discriminator write (cpp)":
    test "cpp: a read through the new arm is undefined, a hooked type zeroes it (PRC-53b)":
      # C++ leaves a union member other than the last written undefined, so
      # the read is decided `ubInactiveVariantField`, never a trusted unsat.
      let r = symexFind(sSame, tLabel("hit"))
      checkpoint $r.status & " " & show(r.errors)
      check r.status != sxSat
      check not (r.status == sxUnsat and r.trusted)
      # k9d-witness: a tUndefined witness is undefined behaviour, which no native run can confirm (K10 pins UB cells with pinUndefined, never by replay)
      check symexFind(sSame, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat
      discard pinExact(sHooked, uk)

suite "RFC-0016 PRC-37: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 545
