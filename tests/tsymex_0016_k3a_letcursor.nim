## RFC-0016 K3a -- the type x memory-op axis, end to end: `let c = g` over a
## case object that holds a seq arm.
##
## `holdsSharedMemory` had no `itVariant` arm, so `letCursorDecline` never
## fired for a variant: the walker decided `let c = gV; gV.s[0] = 9; c.s[0]`
## where the plain-object twin (same seq field) declines. Natively the `let`
## shares the memory under refc and copies under orc/arc (B-04, ran), so a
## verdict for one build would be wrong for the other. The axis row
## `typeop:letCursor/variant` now answers "holds shared memory" through its
## arms, and the shape declines like its twin; a variant of scalars is still a
## value and is still decided.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  V = object
    case k: bool
    of true: s: seq[int]
    of false: n: int
  VScalar = object
    case k: bool
    of true: a: int
    of false: n: int
  Plain = object
    s: seq[int]

var
  gV: V
  gVS: VScalar
  gP: Plain
  gSq: seq[int]
  gSt: string

proc vcVariantSeq(x: int) =
  gV = V(k: true, s: @[x, 1])
  let c = gV
  gV.s[0] = 9
  if c.s[0] == 9: symexTarget("shared")

proc vcPlainSeq(x: int) =
  gP = Plain(s: @[x, 1])
  let c = gP
  gP.s[0] = 9
  if c.s[0] == 9: symexTarget("shared")

proc vcSeq(x: int) =
  gSq = @[x, 1]
  let c = gSq
  gSq[0] = 9
  if c[0] == 9: symexTarget("shared")

# The same three with the copy's own value ruled out: `x == 9` makes the
# copy read 9 without any write reaching it (native orc and arc reach
# "shared" at x == 9 and nowhere else in -1000..1000 or at the int bounds).
proc vgVariantSeq(x: int) =
  gV = V(k: true, s: @[x, 1])
  let c = gV
  gV.s[0] = 9
  if x != 9 and c.s[0] == 9: symexTarget("shared")

proc vgPlainSeq(x: int) =
  gP = Plain(s: @[x, 1])
  let c = gP
  gP.s[0] = 9
  if x != 9 and c.s[0] == 9: symexTarget("shared")

proc vgSeq(x: int) =
  gSq = @[x, 1]
  let c = gSq
  gSq[0] = 9
  if x != 9 and c[0] == 9: symexTarget("shared")

proc vcString(x: int) =
  gSt = "ab"
  let c = gSt
  gSt[0] = 'z'
  if c[0] == 'z' and x == 1: symexTarget("shared")

proc vcVariantScalar(x: int) =
  gVS = VScalar(k: true, a: x)
  let c = gVS
  gVS.a = 9
  if x != 9 and c.a == 9: symexTarget("copied")

suite "RFC-0016 K3a: let-cursor x type":
  test "version floor: K3a bumped the walker to 291":
    check parseInt(symexWalkerVersion) >= 291

  # RFC-0016 PRC-05b (walker 768): under orc and arc a `let` over a global
  # is never a cursor (cursor inference does not borrow from a global), so it
  # is a copy at the `let` and the write is not read through it, the variant
  # like its plain-object twin. Before, each declined. The copy reads 9 only
  # when `x` is 9, so the unguarded label is sat with exactly that witness
  # (native orc and arc agree), and with `x == 9` ruled out it is unsat.
  test "a variant holding a seq arm is a copy like its plain-object twin":
    check parseInt(symexWalkerVersion) >= 738
    for r in [symexFind(vcPlainSeq, tLabel("shared"), pinSettingsConst),
              symexFind(vcVariantSeq, tLabel("shared"), pinSettingsConst)]:
      check r.status == sxSat
      check r.witness[0] == 9
    check symexFind(vgPlainSeq, tLabel("shared"), pinSettingsConst).status == sxUnsat
    check symexFind(vgVariantSeq, tLabel("shared"), pinSettingsConst).status == sxUnsat

  test "a seq and a string are a copy":
    let r = symexFind(vcSeq, tLabel("shared"), pinSettingsConst)
    check r.status == sxSat
    check r.witness[0] == 9
    check symexFind(vgSeq, tLabel("shared"), pinSettingsConst).status == sxUnsat
    check symexFind(vcString, tLabel("shared"), pinSettingsConst).status == sxUnsat

  test "a variant of scalars is a value: still decided":
    let r = symexFind(vcVariantScalar, tLabel("copied"), pinSettingsConst)
    check r.status == sxUnsat

# E2 (W3-z): the share-detection rows are modelled, and the other side of the
# decline is the exact one. The same `let c = g` over the same types, with no
# write to `g` while `c` is read, is a value whether the memory manager shares
# or copies, so the walker decides it and the native run agrees.
proc ncVariantSeq(x: int) =
  gV = V(k: true, s: @[x, 1])
  let c = gV
  if c.s[0] == 7: symexTarget("hit")

proc ncPlainSeq(x: int) =
  gP = Plain(s: @[x, 1])
  let c = gP
  if c.s[0] == 7: symexTarget("hit")

proc ncSeq(x: int) =
  gSq = @[x, 1]
  let c = gSq
  if c[0] == 7: symexTarget("hit")

proc ncString(x: int) =
  gSt = "ab"
  let c = gSt
  if c[0] == 'a' and x == 1: symexTarget("hit")

suite "RFC-0016 W3-z E2: let-cursor rows, the exact side":
  test "a let that nothing writes under is decided, and agrees with the C":
    check pinExact(ncPlainSeq, cellKey(axTypeOp, "letCursor/tuple")).status == sxSat
    check pinExact(ncVariantSeq, cellKey(axTypeOp, "letCursor/variant")).status == sxSat
    check pinExact(ncSeq, cellKey(axTypeOp, "letCursor/seq")).status == sxSat
    check pinExact(ncString, cellKey(axTypeOp, "letCursor/string")).status == sxSat

# The value kinds copy on every memory manager, so a `let` over them is a
# value even with a write while it is read: decided, and exact against native.
var
  gInt: int
  gBool: bool
  gF64: float64

proc ncInt(x: int) =
  gInt = x
  let c = gInt
  gInt = 9
  if c == 7: symexTarget("hit")

proc ncBool(x: int) =
  gBool = x > 3
  let c = gBool
  gBool = false
  if c: symexTarget("hit")

proc ncF64(x: int) =
  gF64 = float64(x)
  let c = gF64
  gF64 = 0.0
  if c > 1.5: symexTarget("hit")

suite "RFC-0016 W3-z E2: let-cursor rows of the value kinds":
  test "a let over a number is a copy: decided and exact":
    check pinExact(ncInt, cellKey(axTypeOp, "letCursor/int"),
                   domain = sampled([7, 0])).status == sxSat
    check pinExact(ncBool, cellKey(axTypeOp, "letCursor/bool"),
                   domain = sampled([5, 0])).status == sxSat
    check pinExact(ncF64, cellKey(axTypeOp, "letCursor/float64"),
                   domain = sampled([5, 0])).status == sxSat
