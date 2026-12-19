## RFC-0016 PRC-NESTVAR part e (W-71f slice C). The byte image of a nested
## `case` layout (`SymVal.mvImage`, c, `--fieldChecks:off`): the three accesses
## the earlier slices declined.
##
##  - a WRITE to a field outside the active arm: the bytes go into the image
##    and every field of the active chain they cover takes its value from it
##    (`v.w = a` over `ka`'s `x`);
##  - a READ of a nested discriminator outside its branch: its bytes in the
##    image, a value of its enum when they are one of its tags;
##  - a bool nested discriminator (`Bl`) in the discriminator write: a byte of
##    0 or 1 is the bool, any other is no value of it (the fresh side).
##
## Each is pinned on c by `pinFind`/`pinExact` against the compiled object (a
## sat is replayed, an unsat is checked over the native domain). cpp has no
## image (a union read of an inactive member is `ubInactiveVariantField`), so
## its verdicts stay the declines the earlier slices pinned, or, where a
## parent's member is not the nested part's branch (PRC-53f), the read
## through that inactive member (`ubInactiveVariantField`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

type
  K = enum ka, kb
  J = enum ja, jb
  Wd = object
    case k: K
    of ka:
      case j: J
      of ja: x: int
      of jb: y: int
    of kb:
      z: uint8
      w: int64
  Bl = object                  ## a bool discriminator inside, small arms
    case k: K
    of ka:
      case b: bool
      of true: u: int16
      of false: v: float32
    of kb: z: int8

let objCell = cellKey(axTypeClass, "object")

# -- an out-of-arm write of a value --
proc owA(a: int) =
  var v = Wd(k: ka, j: ja, x: 0)
  v.w = a
  if v.x == 3: symexTarget("hit")
proc owANot(a: int) =
  var v = Wd(k: ka, j: ja, x: 0)
  v.w = a
  if v.x == 3 and a != 3: symexTarget("hit")
proc owB(a: int) =
  var v = Wd(k: kb, z: 1, w: 0)
  v.x = a
  if v.w == 3: symexTarget("hit")
proc owBNot(a: int) =
  var v = Wd(k: kb, z: 1, w: 0)
  v.x = a
  if v.w == 3 and a != 3: symexTarget("hit")
proc owD(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  v.w = 9
  if v.y == 9: symexTarget("hit")
proc owDNot(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  v.w = 9
  if v.y != 9: symexTarget("hit")
proc owKeep(a: int) =
  # the write reaches bytes 16..23 only: `j` (byte 8) keeps its value
  var v = Wd(k: ka, j: jb, y: a)
  v.w = 9
  if v.j == ja: symexTarget("hit")
proc owP(v0: Wd) =
  var v = v0
  if v.k == ka and v.j == ja:
    v.w = 9
    if v.x != 9: symexTarget("hit")
proc owPOk(v0: Wd) =
  var v = v0
  if v.k == ka and v.j == ja:
    v.w = 9
    if v.x == 9: symexTarget("hit")
proc owZ(a: int) =
  # `z` is byte 8, `j`'s: an active nested discriminator the write covers
  var v = Wd(k: ka, j: ja, x: a)
  v.z = 1
  if v.j == jb: symexTarget("hit")

# -- a nested discriminator read outside its branch --
proc rdA(a: int) =
  var v = Wd(k: kb, z: 1, w: a)
  if v.j == jb: symexTarget("hit")
proc rdANot(a: int) =
  var v = Wd(k: kb, z: 1, w: a)
  if v.j == ja: symexTarget("hit")
proc rdB(a: int) =
  var v = Wd(k: kb, z: 0, w: a)
  if v.j == ja: symexTarget("hit")
proc rdBNot(a: int) =
  var v = Wd(k: kb, z: 0, w: a)
  if v.j == jb: symexTarget("hit")
proc rdBad(a: int) =
  # `z` is 5: no tag of `J`, and `j`'s value all the same (W-71g)
  var v = Wd(k: kb, z: 5, w: a)
  if v.j == ja: symexTarget("hit")
proc rdBadT(a: int) =
  var v = Wd(k: kb, z: 5, w: a)
  if ord(v.j) == 5 and v.j != jb: symexTarget("hit")
proc rdP(v: Wd) =
  if v.k == kb and v.z == 1 and v.j == jb: symexTarget("hit")
proc rdPNot(v: Wd) =
  if v.k == kb and v.z == 1 and v.j == ja: symexTarget("hit")

# -- a bool nested discriminator in the discriminator write --
proc bA(a: int16) =
  var v = Bl(k: ka, b: true, u: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.z == 1: symexTarget("hit")
proc bANot(a: int16) =
  var v = Bl(k: ka, b: true, u: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.z == 0: symexTarget("hit")
proc bB(a: int16) =
  var v = Bl(k: kb, z: 1)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.b == true: symexTarget("hit")
proc bBNot(a: int16) =
  var v = Bl(k: kb, z: 1)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.b == false: symexTarget("hit")
proc bC(a: int16) =
  var v = Bl(k: kb, z: 0)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.b == false: symexTarget("hit")
proc bBad(a: int16) =
  # `z` is 2: no value of a bool
  var v = Bl(k: kb, z: 2)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.b == true: symexTarget("hit")
proc bW(a: int16) =
  # the discriminator's own write, then the move: byte 8 is 0
  var v = Bl(k: ka, b: true, u: a)
  {.cast(uncheckedAssign).}:
    v.b = false
    v.k = kb
  if v.z == 0: symexTarget("hit")
proc bWNot(a: int16) =
  var v = Bl(k: ka, b: true, u: a)
  {.cast(uncheckedAssign).}:
    v.b = false
    v.k = kb
  if v.z == 1: symexTarget("hit")

suite "PRC-NESTVAR-e: the image of a nested case layout, writes and discriminators":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 575

  test "an out-of-arm write is in the bytes the active arm's fields read":
    when defined(cpp):
      pinDecline(owA, objCell, feUnsupportedOp)
    else:
      check pinFind(owA, tLabel("hit")).status == sxSat
      check pinFind(owANot, tLabel("hit")).status == sxUnsat
      check pinFind(owB, tLabel("hit")).status == sxSat
      check pinFind(owBNot, tLabel("hit")).status == sxUnsat
      check pinFind(owD, tLabel("hit")).status == sxSat
      check pinFind(owDNot, tLabel("hit")).status == sxUnsat
      check pinFind(owKeep, tLabel("hit")).status == sxUnsat

  test "an out-of-arm write of a free object":
    when defined(cpp):
      pinDecline(owP, objCell, feUnsupportedOp)
    else:
      check pinExact(owP, objCell, domain = boundaryOf(Wd)).status == sxUnsat
      check pinExact(owPOk, objCell, domain = boundaryOf(Wd)).status == sxSat

  test "an out-of-arm write over an active nested discriminator is its bytes":
    # W-71f item 5 (tsymex_0016_prc_nestvar_i): `j` is the written byte, 1
    when not defined(cpp):
      check pinFind(owZ, tLabel("hit")).status == sxSat

  test "a nested discriminator read outside its branch is its bytes":
    when defined(cpp):
      pinDecline(rdA, objCell, ubInactiveVariantField)
    else:
      check pinFind(rdA, tLabel("hit")).status == sxSat
      check pinFind(rdANot, tLabel("hit")).status == sxUnsat
      check pinFind(rdB, tLabel("hit")).status == sxSat
      check pinFind(rdBNot, tLabel("hit")).status == sxUnsat
      check pinExact(rdP, objCell, domain = boundaryOf(Wd)).status == sxSat
      check pinExact(rdPNot, objCell, domain = boundaryOf(Wd)).status == sxUnsat
      check pinFind(rdBad, tLabel("hit")).status == sxUnsat
      check pinFind(rdBadT, tLabel("hit")).status == sxSat

  test "a bool nested discriminator in the discriminator write":
    when defined(cpp):
      # PRC-53f: the parent's member stays `kb`'s, so `b` is read through a
      # member that is not live (it was a fresh `b`, `bB` sat, before):
      # undefined, never a verdict on its value.
      pinDecline(bB, objCell, ubInactiveVariantField)
      # k9d-witness: tUndefined target: an inactive-variant-member read is undefined behaviour, which pinFind does not judge and no native run can observe
      check symexFind(bB, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat
      pinDecline(bBNot, objCell, ubInactiveVariantField)
      # k9d-witness: tUndefined target: an inactive-variant-member read is undefined behaviour, which pinFind does not judge and no native run can observe
      check symexFind(bBNot, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat
    else:
      check pinFind(bA, tLabel("hit")).status == sxSat
      check pinFind(bANot, tLabel("hit")).status == sxUnsat
      check pinFind(bB, tLabel("hit")).status == sxSat
      check pinFind(bBNot, tLabel("hit")).status == sxUnsat
      check pinFind(bC, tLabel("hit")).status == sxSat
      check pinFind(bW, tLabel("hit")).status == sxSat
      check pinFind(bWNot, tLabel("hit")).status == sxUnsat
      let r = symexFind(bBad, tLabel("hit"), pinSettingsConst)
      check not r.trusted
