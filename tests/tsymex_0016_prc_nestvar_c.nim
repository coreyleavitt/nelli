## RFC-0016 PRC-NESTVAR part c (W-71d). The unchecked writes of a `case` object
## whose `case` part sits inside a branch of another, and a nested axis read or
## written through a `ref` with `fieldChecks` off.
##
## Native, c and cpp alike (probed with `--fieldChecks:off`, 24-byte object):
## the tag is the first byte; the nested part is laid out as one anonymous
## union over the parent's branches, at offset 8 (`j` at 8, `x`/`y` at 16;
## the other branch's `z` at 8, a field after it at 16). A
## `{.cast(uncheckedAssign).}` write of a discriminator stores that one byte
## and nothing else, so the same value changes nothing, a value of the same
## branch leaves every field, and another branch leaves the nested part's bytes
## in place for the new branch's fields to overlay. Which bytes a field reads is
## the overlay (`z` over `j`, a second field over `x`/`y`); the padding between
## and every byte no write reached are whatever the stack held (different on
## c and cpp, and between runs), so a wider field than the bytes written is not
## a value to pin. A `new` cell is zeroed, a constructor does not clear the
## arms it does not name.
##
## What this file pins: a write of a parent discriminator no longer declines
## (`feUnsupportedStmtKind`): the same value and a shared branch are exact; another
## branch is a fresh value of the new arm and of the nested part under it (the
## model has no byte image of a nested layout, W-71e), `feUncheckedDiscBytes`.
## A nested axis read or written through a `ref` under `fieldChecks:off` is
## exact under the parent's branch; outside it the bytes are the other branch's
## and the side declines `feUnsupportedOp`. Every definite verdict is pinned
## against the compiled run.
## PRC-53f (cpp): the nested part carries its own member and is reached
## through its parent's: a read where the parent's member (the one last
## written) is another branch is `ubInactiveVariantField` (natively the
## overlay's bytes, which C++ does not define), a checked write there
## declines `feUncheckedDiscBytes`, and a nested field write makes the
## parent's member its branch. c keeps the byte image: those reads are
## the bytes, pinned against the compiled run.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers
from ./s8ct_platform import replayReexecs

type
  K = enum ka, kb
  J = enum ja, jb
  J3 = enum j1, j2, j3
  Wd = object                  ## a field of `kb` over the nested part's bytes
    case k: K
    of ka:
      case j: J
      of ja: x: int
      of jb: y: int
    of kb:
      z: uint8
      w: int64
  Both = object               ## the nested part sits under two values of the parent
    case k: J3
    of j1, j2:
      case j: J
      of ja: x: int
      of jb: y: int
    of j3: z: int
  WRef = ref Wd

  KN = enum na, nb
  Inn = object
    a: int
  HookedN = object              ## a hook the model cannot read, and a nominal plain field
    n: Inn
    case k: KN
    of na: x: int
    of nb: y: int

proc `=copy`(a: var HookedN; b: HookedN) {.error.}

let objCell = cellKey(axTypeClass, "object")

# INT-137: a write of the discriminator of an object that has a hook and a
# nominal field holds no byte image (`vNoCopyMem`) and is no destructor-only
# object (a macro cannot read the nominal field's hooks), so the new arm is the
# havoc model, on c as on cpp.
proc dHook(a: int) =
  var v = HookedN(n: Inn(a: a), k: na, x: a)
  {.cast(uncheckedAssign).}:
    v.k = nb
  if v.y == 3: symexTarget("hit")
# -- a write of the parent's discriminator, unchecked --
proc pSame(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.x == 3: symexTarget("hit")
proc pSameJ(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.j == jb and v.y == 3: symexTarget("hit")
proc pShared(a: int) =
  var v = Both(k: j1, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = j2
  if v.y == 3 and v.j == jb and v.k == j2: symexTarget("hit")
proc pSharedWrong(a: int) =
  var v = Both(k: j1, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = j2
  if v.j == ja: symexTarget("hit")
proc pMoveTag(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.k == kb and a == 3: symexTarget("hit")
proc pMoveZ(a: int) =
  # `z` is one byte over `j`'s: deterministic natively
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.z == 1: symexTarget("hit")
proc pMoveZWrong(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.z == 0: symexTarget("hit")
proc pMoveW(a: int) =
  # `w` is over `x`: natively `a`
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.w == 3: symexTarget("hit")
proc pBack(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
    v.k = ka
  if v.j == jb and v.y == 3: symexTarget("hit")
proc pWrongBranch(a: int) =
  # the nested part is no field of `kb`
  var v = Wd(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  if v.j == ja: symexTarget("hit")
# -- a write of the nested discriminator itself, unchecked --
proc nSame(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.j = ja
  if v.x == 3: symexTarget("hit")
proc nMove(a: int) =
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.j = jb
  if v.y == 3: symexTarget("hit")
proc nOuter(a: int) =
  var v = Wd(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.j = jb
  if a == 3: symexTarget("hit")

# -- PRC-53f (cpp): a nested part is reached through its parent's member --
proc pZBack(a: int) =
  # `z` written: the parent's member is `kb`'s; back to `ka` by the tag
  # alone, the nested part is no live member (cpp); c: `j` is `z`'s byte
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  v.z = 1
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.j == jb: symexTarget("hit")
proc pZBackY(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  v.z = 1
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.y == a: symexTarget("hit")
proc pZBackW(a: int) =
  # a checked write to the nested part: its check reads `j` through `kb`'s
  # member (cpp declines); natively `j` is 1 (`jb`), so `x` raises
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  v.z = 1
  {.cast(uncheckedAssign).}:
    v.k = ka
  v.x = 5
  if a == 3: symexTarget("hit")
proc pBackRead(a: int) =
  # the parent's member never moved: the nested part reads its value
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
    v.k = ka
  if v.j == jb and v.y == 3 and a == 3: symexTarget("hit")
proc pBackReadWrong(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
    v.k = ka
  if v.y != a: symexTarget("hit")
proc qNest(a: int) =
  # a seq element: the nested axis's member (`ja`) goes with it
  var v = Wd(k: ka, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.j = jb
  var s: seq[Wd]
  s.add v
  if s[0].y == a: symexTarget("hit")
proc qNestParent(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kb
  var s: seq[Wd]
  s.add v
  if s[0].z == 1: symexTarget("hit")
proc qNestKeep(a: int) =
  var v = Wd(k: ka, j: jb, y: a)
  var s: seq[Wd]
  s.add v
  if s[0].j == jb and s[0].y == 3: symexTarget("hit")

# -- a nested axis through a ref, `fieldChecks` off --
{.push fieldChecks: off.}
proc oRead(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  if r.x == 3: symexTarget("hit")
proc oWrite(a: int) =
  let r = WRef(k: ka, j: ja, x: 0)
  r.x = a
  if r.x == 3: symexTarget("hit")
proc oDisc(a: int) =
  let r = WRef(k: ka, j: jb, y: a)
  if r.j == jb and r.y == 3: symexTarget("hit")
proc oParam(r: WRef) =
  if r != nil and r.k == ka and r.j == ja and r.x == 3: symexTarget("hit")
proc oOuterBranch(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  if r.x == 3: symexTarget("hit")
proc oOuterBranchWrite(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.x = 5
  if a == 3: symexTarget("hit")
proc oInner(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  if r.y == 3: symexTarget("hit")
{.pop.}

template ubOnly(fn: untyped) =
  ## cpp: the read through a member that is not live is decided undefined,
  ## nothing declined (PRC-53f)
  let r = symexFind(fn, tLabel("hit"))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat
  check not (r.status == sxUnsat and r.trusted)
  check not r.errors.named(feUncheckedDiscBytes)
  # k9d-witness: tUndefined target: an inactive-variant-member read is undefined behaviour, which pinFind does not judge and no native run can observe
  check symexFind(fn, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat

suite "PRC-NESTVAR-c: unchecked writes of a nested case object":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 567
  test "the parent discriminator, the same value":
    check pinFind(pSame, tLabel("hit")).status == sxSat
    check pinFind(pSameJ, tLabel("hit")).status == sxSat
  test "the parent discriminator, a value of the same branch":
    check pinFind(pShared, tLabel("hit")).status == sxSat
    check pinFind(pSharedWrong, tLabel("hit")).status == sxUnsat
  test "the parent discriminator, another branch":
    check pinFind(pMoveTag, tLabel("hit")).status == sxSat
    # natively unsat: `z` is `j`'s byte. c holds the byte image (W-71f slice B,
    # walker 573); cpp (PRC-53f): the member is still `ka`'s, so `z` is read
    # through a member that is not live
    when defined(cpp):
      ubOnly(pMoveZ)
      ubOnly(pMoveZWrong)
    else:
      check pinFind(pMoveZ, tLabel("hit")).status == sxSat
      check pinFind(pMoveZWrong, tLabel("hit")).status == sxUnsat
  test "the nested part after another branch is a fresh value":
    when defined(cpp):
      ubOnly(pMoveW)
      check pinFind(pBack, tLabel("hit")).status == sxSat
    else:
      check pinFind(pMoveW, tLabel("hit")).status == sxSat
      check pinFind(pBack, tLabel("hit")).status == sxSat
  test "the nested discriminator itself":
    check pinFind(nSame, tLabel("hit")).status == sxSat
    when defined(cpp):
      ubOnly(nMove)
    else:
      check pinFind(nMove, tLabel("hit")).status == sxSat
  test "the nested discriminator under the wrong outer branch":
    check pinFind(nOuter, tLabel("hit")).status == sxRaised
  test "PRC-53f: a nested part through its parent's member":
    check pinFind(pBackRead, tLabel("hit")).status == sxSat
    check pinFind(pBackReadWrong, tLabel("hit")).status == sxUnsat
    when defined(cpp):
      ubOnly(pZBack)
      ubOnly(pZBackY)
      pinDecline(pZBackW, objCell, feUncheckedDiscBytes,
                 needle = "parent's member")
    else:
      check pinFind(pZBack, tLabel("hit")).status == sxSat
  test "PRC-53f: a nested part stored as a seq element":
    check pinFind(qNestKeep, tLabel("hit")).status == sxSat
    when defined(cpp):
      ubOnly(qNest)
      ubOnly(qNestParent)
    else:
      check pinFind(qNest, tLabel("hit")).status == sxSat
      check pinFind(qNestParent, tLabel("hit")).status == sxSat
  test "PRC-53f: the walker version":
    check parseInt(symexWalkerVersion) >= 766
  test "a nested axis through a ref, fieldChecks off":
    check pinFind(oRead, tLabel("hit")).status == sxSat
    check pinFind(oWrite, tLabel("hit")).status == sxSat
    check pinFind(oDisc, tLabel("hit")).status == sxSat
    when replayReexecs:
      # A ref parameter of a case object does not cross to a re-executed child
      # (Windows; Linux under `-d:nelliReplayReexec`), so the hit is a sat the
      # replay never confirmed: untrusted, never refuted.
      let r = pinFind(oParam, tLabel("hit"))
      check r.status == sxSat
      check not r.trusted
    else:
      check pinExact(oParam, objCell, domain = boundaryOf(WRef)).status == sxSat
  test "outside the parent's branch the bytes are the other branch's":
    # W-71f slices D and E: a ref's out-of-arm read and write are exact on c
    # (the bytes of the cell); cpp keeps no image
    when defined(cpp):
      pinDecline(oOuterBranch, objCell, feUnsupportedOp,
                 needle = "parent discriminator selects another branch")
      pinDecline(oOuterBranchWrite, objCell, feUnsupportedOp,
                 needle = "parent discriminator selects another branch")
    else:
      check pinFind(oOuterBranch, tLabel("hit")).status == sxSat
      check pinFind(oOuterBranchWrite, tLabel("hit")).status == sxSat
  test "the inner discriminator's other arm":
    # cpp reads a union member other than the last written as undefined
    when defined(cpp):
      pinDecline(oInner, objCell, ubInactiveVariantField)
    else:
      # W-71f slice D: a ref's inner arm read is the cell's bytes (`y` is
      # `x`'s): exact on c
      check pinFind(oInner, tLabel("hit")).status == sxSat
  test "INT-137: a hooked object with a nominal field takes the havoc model on c":
    pinDecline(dHook, objCell, feUncheckedDiscBytes,
               needle = "holds the old bytes or zero")
