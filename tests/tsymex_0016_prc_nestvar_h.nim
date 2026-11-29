## RFC-0016 PRC-NESTVAR part h (W-71f slice F). An `else` arm in the byte image
## of a multi-variant (c, `--fieldChecks:off`), and a same-branch write of a
## nested discriminator through a ref, pinned against the compiled object.
##
## The `else` arm is an arm of the image like any other: its fields have their
## places (`multiVariantLayout` keys it -1), it is selected exactly when no
## explicit tag of its axis is (`armMembership`), and a nested discriminator
## read from bytes is in range where it is any tag of its enum, not only one an
## arm names. cpp has no image: never the wrong side.
##
## The same-branch write (`r.j = jc` under `of ja, jc`) was probed at head: no
## wrong verdict. The cell's image is rebuilt on every read with the active
## chain's discriminators laid over the stored bytes (`multiVariantCellValue`),
## so the tag in `j`'s heap is the byte, whatever the stored image holds. The
## shapes are pinned here so a change to that overlay cannot go stale.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

type
  K3 = enum ka, kb, kc
  K2 = enum la, lb
  J2 = enum ja, jb
  J3 = enum j1, j2, j3
  Ee = object                  ## the top `case` has an `else` arm
    case k: K3
    of ka:
      case j: J2
      of ja: x: int
      of jb: y: int
    else:
      z: uint8
      w: int64
  ERef = ref Ee
  Ne = object                  ## the nested `case` has an `else` arm
    case k: K2
    of la:
      case j: J3
      of j1: x: int
      else: y: int
    of lb:
      z: uint8
      w: int64
  NRef = ref Ne
  Sb = object                  ## a branch of two tags: a same-branch write
    case k: K2
    of la:
      case j: J3
      of j1, j3: x: int
      of j2: y: int
    of lb:
      z: uint8
      w: int64
  SRef = ref Sb

# -- top `else`: reads of an inactive arm -----------------------------------
proc eRdJ(a: int) =
  let v = Ee(k: kb, z: 1, w: a)
  if v.j == jb: symexTarget("hit")
proc eRdJn(a: int) =
  let v = Ee(k: kb, z: 1, w: a)
  if v.j == ja: symexTarget("hit")
proc eRdX(a: int) =
  let v = Ee(k: kc, z: 1, w: a)
  if v.x == a: symexTarget("hit")
proc eRdXn(a: int) =
  let v = Ee(k: kc, z: 1, w: a)
  if v.x != a: symexTarget("hit")
proc eRdW(a: int) =
  let v = Ee(k: ka, j: ja, x: a)
  if v.w == a: symexTarget("hit")
proc eRdWn(a: int) =
  let v = Ee(k: ka, j: ja, x: a)
  if v.w != a: symexTarget("hit")
# -- top `else`: a moved discriminator ---------------------------------------
proc eMvJ(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.j == jb and v.y == a: symexTarget("hit")
proc eMvJn(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.k = ka
  if v.j == ja or v.y != a: symexTarget("hit")
proc eMvW(a: int) =
  var v = Ee(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kc
  if v.z == 1 and v.w == a: symexTarget("hit")
proc eMvWn(a: int) =
  var v = Ee(k: ka, j: jb, y: a)
  {.cast(uncheckedAssign).}:
    v.k = kc
  if v.z != 1 or v.w != a: symexTarget("hit")
proc eMvElse(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.k = kc
  if v.z == 1 and v.w == a: symexTarget("hit")
proc eMvElseN(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  {.cast(uncheckedAssign).}:
    v.k = kc
  if v.z != 1 or v.w != a: symexTarget("hit")
proc eMvSym(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  let nk = if a > 0: ka else: kc
  {.cast(uncheckedAssign).}:
    v.k = nk
  if a <= 0 and v.w == a: symexTarget("hit")
proc eMvSymN(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  let nk = if a > 0: ka else: kc
  {.cast(uncheckedAssign).}:
    v.k = nk
  if a <= 0 and v.w != a: symexTarget("hit")
proc eMvSymX(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  let nk = if a > 0: ka else: kc
  {.cast(uncheckedAssign).}:
    v.k = nk
  if a > 0 and v.j == jb and v.x == a: symexTarget("hit")
proc eMvSymXn(a: int) =
  var v = Ee(k: kb, z: 1, w: a)
  let nk = if a > 0: ka else: kc
  {.cast(uncheckedAssign).}:
    v.k = nk
  if a > 0 and (v.j != jb or v.x != a): symexTarget("hit")
# -- top `else`, through a ref ------------------------------------------------
proc erMvJ(a: int) =
  let r = ERef(k: kb, z: 1, w: a)
  r.k = ka
  if r.j == jb and r.x == a: symexTarget("hit")
proc erMvJn(a: int) =
  let r = ERef(k: kb, z: 1, w: a)
  r.k = ka
  if r.j == ja or r.x != a: symexTarget("hit")
proc erMvW(a: int) =
  let r = ERef(k: ka, j: jb, y: a)
  r.k = kc
  if r.z == 1 and r.w == a: symexTarget("hit")
proc erMvWn(a: int) =
  let r = ERef(k: ka, j: jb, y: a)
  r.k = kc
  if r.z != 1 or r.w != a: symexTarget("hit")
proc erWrW(a: int) =
  let r = ERef(k: ka, j: ja, x: a)
  r.w = 7
  if r.x == 7: symexTarget("hit")
proc erWrWn(a: int) =
  let r = ERef(k: ka, j: ja, x: a)
  r.w = 7
  if r.x != 7: symexTarget("hit")
proc erWrX(a: int) =
  let r = ERef(k: kb, z: 1, w: a)
  r.x = 5
  if r.w == 5: symexTarget("hit")
proc erWrXn(a: int) =
  let r = ERef(k: kb, z: 1, w: a)
  r.x = 5
  if r.w != 5: symexTarget("hit")
proc erRdJ(a: int) =
  let r = ERef(k: kc, z: 1, w: a)
  if r.j == jb: symexTarget("hit")
proc erRdJn(a: int) =
  let r = ERef(k: kc, z: 1, w: a)
  if r.j == ja: symexTarget("hit")
# -- nested `else`: reads ------------------------------------------------------
proc nRdJ(a: int) =
  let v = Ne(k: lb, z: 2, w: a)
  if v.j == j3: symexTarget("hit")
proc nRdJn(a: int) =
  let v = Ne(k: lb, z: 2, w: a)
  if v.j != j3: symexTarget("hit")
proc nRdY(a: int) =
  let v = Ne(k: la, j: j2, y: a)
  if v.w == a and v.x == a: symexTarget("hit")
proc nRdYn(a: int) =
  let v = Ne(k: la, j: j2, y: a)
  if v.w != a or v.x != a: symexTarget("hit")
# -- nested `else`: a moved discriminator ---------------------------------------
proc nMvY(a: int) =
  var v = Ne(k: la, j: j1, x: a)
  {.cast(uncheckedAssign).}:
    v.j = j3
  if v.y == a and v.j == j3: symexTarget("hit")
proc nMvYn(a: int) =
  var v = Ne(k: la, j: j1, x: a)
  {.cast(uncheckedAssign).}:
    v.j = j3
  if v.y != a or v.j != j3: symexTarget("hit")
proc nMvElse(a: int) =
  var v = Ne(k: la, j: j2, y: a)
  {.cast(uncheckedAssign).}:
    v.j = j3
  if v.y == a and v.j == j3: symexTarget("hit")
proc nMvElseN(a: int) =
  var v = Ne(k: la, j: j2, y: a)
  {.cast(uncheckedAssign).}:
    v.j = j3
  if v.y != a or v.j != j3: symexTarget("hit")
proc nMvX(a: int) =
  var v = Ne(k: la, j: j3, y: a)
  {.cast(uncheckedAssign).}:
    v.j = j1
  if v.x == a: symexTarget("hit")
proc nMvXn(a: int) =
  var v = Ne(k: la, j: j3, y: a)
  {.cast(uncheckedAssign).}:
    v.j = j1
  if v.x != a: symexTarget("hit")
proc nMvK(a: int) =
  var v = Ne(k: lb, z: 2, w: a)
  {.cast(uncheckedAssign).}:
    v.k = la
  if v.j == j3 and v.y == a: symexTarget("hit")
proc nMvKn(a: int) =
  var v = Ne(k: lb, z: 2, w: a)
  {.cast(uncheckedAssign).}:
    v.k = la
  if v.j != j3 or v.y != a: symexTarget("hit")
# -- nested `else`, through a ref ------------------------------------------------
proc nrMvK(a: int) =
  let r = NRef(k: lb, z: 2, w: a)
  r.k = la
  if r.j == j3 and r.y == a: symexTarget("hit")
proc nrMvKn(a: int) =
  let r = NRef(k: lb, z: 2, w: a)
  r.k = la
  if r.j != j3 or r.y != a: symexTarget("hit")
proc nrMvJ(a: int) =
  let r = NRef(k: la, j: j1, x: a)
  r.j = j3
  if r.y == a: symexTarget("hit")
proc nrMvJn(a: int) =
  let r = NRef(k: la, j: j1, x: a)
  r.j = j3
  if r.y != a: symexTarget("hit")
proc nrRdY(a: int) =
  let r = NRef(k: lb, z: 2, w: a)
  if r.y == a: symexTarget("hit")
proc nrRdYn(a: int) =
  let r = NRef(k: lb, z: 2, w: a)
  if r.y != a: symexTarget("hit")
proc nrSame(a: int) =
  let r = NRef(k: la, j: j2, y: a)
  r.j = j3
  r.k = lb
  if r.z == 2 and r.w == a: symexTarget("hit")
proc nrSameN(a: int) =
  let r = NRef(k: la, j: j2, y: a)
  r.j = j3
  r.k = lb
  if r.z != 2 or r.w != a: symexTarget("hit")
# -- a same-branch write of a nested discriminator through a ref ---------------
proc sSame(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  r.k = lb
  if r.z == 2: symexTarget("hit")
proc sSameN(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  r.k = lb
  if r.z != 2: symexTarget("hit")
proc sOut(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  if r.z == 2: symexTarget("hit")
proc sOutN(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  if r.z != 2: symexTarget("hit")
proc sCond(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  if a > 0: r.j = j3
  r.k = lb
  if r.z == 2 and a <= 0: symexTarget("hit")
proc sCondOk(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  if a > 0: r.j = j3
  r.k = lb
  if r.z == 2 and a > 0: symexTarget("hit")
proc sBack(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  r.k = lb
  r.k = la
  if r.j == j3 and r.x == a: symexTarget("hit")
proc sBackN(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  r.k = lb
  r.k = la
  if r.j != j3: symexTarget("hit")
proc sParam(r: SRef) =
  if r != nil and r.k == la:
    r.j = j3
    r.k = lb
    if r.z == 2: symexTarget("hit")
proc sParamN(r: SRef) =
  if r != nil and r.k == la:
    r.j = j3
    r.k = lb
    if r.z != 2: symexTarget("hit")
# -- a parent discriminator moved there and back through a ref ---------------
# Each hung on c before walker 589 (killed at 300 s to 900 s): the `int` field
# `x` went to the image as `int2bv(bv2int(bytes))` and Z3 did not return.
proc rtX(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.k = lb
  r.k = la
  if r.x == a: symexTarget("hit")
proc rtXn(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.k = lb
  r.k = la
  if r.x != a: symexTarget("hit")
proc rtSameX(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  r.k = lb
  r.k = la
  if r.x == a: symexTarget("hit")
proc rtSameXn(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.j = j3
  r.k = lb
  r.k = la
  if r.x != a: symexTarget("hit")
proc rtW(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.k = lb
  r.k = la
  r.k = lb
  if r.w == a: symexTarget("hit")
proc rtWn(a: int) =
  let r = SRef(k: la, j: j1, x: a)
  r.k = lb
  r.k = la
  r.k = lb
  if r.w != a: symexTarget("hit")

# -- an `int` field of a FREE ref read into the image ------------------------
# Each hung on c before walker 590 (killed at 240 s and 300 s): the field's
# heap is Int-sorted and no write reached it, so the image held
# `int2bv(select(x heap, r))` against the guard's `bv2int(a)`.
proc fpW(r: SRef; a: int) =
  if r != nil and r.k == la and r.j == j1 and r.x == a:
    r.k = lb
    if r.w == a: symexTarget("hit")
proc fpWn(r: SRef; a: int) =
  if r != nil and r.k == la and r.j == j1 and r.x == a:
    r.k = lb
    if r.w != a: symexTarget("hit")
proc fpRtX(r: SRef; a: int) =
  if r != nil and r.k == la and r.j == j1 and r.x == a:
    r.k = lb
    r.k = la
    if r.x == a: symexTarget("hit")
proc fpRtXn(r: SRef; a: int) =
  if r != nil and r.k == la and r.j == j1 and r.x == a:
    r.k = lb
    r.k = la
    if r.x != a: symexTarget("hit")

template want(f: untyped; st: SymexStatusKind) =
  ## c: the verdict the compiled object gives (`pinFind` replays a sat and
  ## checks an unsat over the native domain). cpp has no image: never the
  ## wrong side.
  when defined(cpp):
    if st == sxSat: check pinFind(f, tLabel("hit")).status != sxUnsat
    else: check pinFind(f, tLabel("hit")).status != sxSat
  else:
    check pinFind(f, tLabel("hit")).status == st

suite "PRC-NESTVAR-h: an else arm in the image":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 586
  test "top else: an inactive arm's bytes":
    want(eRdJ, sxSat)
    want(eRdJn, sxUnsat)
    want(eRdX, sxSat)
    want(eRdXn, sxUnsat)
    want(eRdW, sxSat)
    want(eRdWn, sxUnsat)
  test "top else: a discriminator moved to and from the else arm":
    want(eMvJ, sxSat)
    want(eMvJn, sxUnsat)
    want(eMvW, sxSat)
    want(eMvWn, sxUnsat)
    want(eMvElse, sxSat)
    want(eMvElseN, sxUnsat)
  test "top else: a symbolic new discriminator":
    want(eMvSym, sxSat)
    want(eMvSymN, sxUnsat)
    want(eMvSymX, sxSat)
    want(eMvSymXn, sxUnsat)
  test "top else through a ref":
    want(erMvJ, sxSat)
    want(erMvJn, sxUnsat)
    want(erMvW, sxSat)
    want(erMvWn, sxUnsat)
    want(erWrW, sxSat)
    want(erWrWn, sxUnsat)
    want(erWrX, sxSat)
    want(erWrXn, sxUnsat)
    want(erRdJ, sxSat)
    want(erRdJn, sxUnsat)
  test "nested else: reads":
    want(nRdJ, sxSat)
    want(nRdJn, sxUnsat)
    want(nRdY, sxSat)
    want(nRdYn, sxUnsat)
  test "nested else: a discriminator moved to and from the else arm":
    want(nMvY, sxSat)
    want(nMvYn, sxUnsat)
    want(nMvElse, sxSat)
    want(nMvElseN, sxUnsat)
    want(nMvX, sxSat)
    want(nMvXn, sxUnsat)
    want(nMvK, sxSat)
    want(nMvKn, sxUnsat)
  test "nested else through a ref":
    want(nrMvK, sxSat)
    want(nrMvKn, sxUnsat)
    want(nrMvJ, sxSat)
    want(nrMvJn, sxUnsat)
    want(nrRdY, sxSat)
    want(nrRdYn, sxUnsat)
    want(nrSame, sxSat)
    want(nrSameN, sxUnsat)

suite "PRC-NESTVAR-h: a same-branch write of a nested discriminator":
  test "the stored tag is the byte a later move reads":
    want(sSame, sxSat)
    want(sSameN, sxUnsat)
    want(sOut, sxSat)
    want(sOutN, sxUnsat)
    want(sCond, sxUnsat)
    want(sCondOk, sxSat)
    want(sBack, sxSat)
    want(sBackN, sxUnsat)
  test "a parameter ref":
    # a free ref: the sat side is never the wrong side; the unsat twin is
    # exact (probed at walker 589: the byte of `j` crosses no Int)
    when not defined(cpp):
      check pinFind(sParam, tLabel("hit")).status != sxUnsat
      want(sParamN, sxUnsat)

suite "PRC-NESTVAR-h: a parent discriminator moved there and back through a ref":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 589
  test "the int field reads its own bytes back":
    want(rtX, sxSat)
    want(rtXn, sxUnsat)
    want(rtSameX, sxSat)
    want(rtSameXn, sxUnsat)
    want(rtW, sxSat)
    want(rtWn, sxUnsat)

suite "PRC-NESTVAR-h: an int field of a free ref in the image":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 590
  test "the free cell's bytes are its own bit-vector":
    # exact on c both ways (the sat side replays natively)
    want(fpW, sxSat)
    want(fpWn, sxUnsat)
    want(fpRtX, sxSat)
    want(fpRtXn, sxUnsat)
