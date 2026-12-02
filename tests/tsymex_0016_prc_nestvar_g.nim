## RFC-0016 PRC-NESTVAR part g (W-71f slice E). Writes through a ref to a
## nested `case` (c, `--fieldChecks:off`), pinned against the compiled object.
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
  WRef = ref Wd

let objCell = cellKey(axTypeClass, "object")

proc rXNot(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  if r.w == 3 and a != 3: symexTarget("hit")
proc rJKa(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  if r.j == jb: symexTarget("hit")
proc rXKa(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  if r.x != a: symexTarget("hit")
# item 2
proc wOut(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  r.w = 7
  if r.x == 7: symexTarget("hit")
proc wOutNot(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  r.w = 7
  if r.x != 7: symexTarget("hit")
proc wOutP(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.x = 5
  if r.w == 5: symexTarget("hit")
proc wOutPNot(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.x = 5
  if r.w != 5: symexTarget("hit")
proc wOutKeep(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.x = 5
  if r.z == 1 and a == 3: symexTarget("hit")
proc wDiscJb(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  r.z = 1
  if r.j == jb: symexTarget("hit")
proc wDiscJa(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  r.z = 1
  if r.j == ja: symexTarget("hit")
# item 3
proc axK(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.k = ka
  if r.x == 3: symexTarget("hit")
proc axKNot(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.k = ka
  if r.x == 3 and a != 3: symexTarget("hit")
proc axKJ(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.k = ka
  if r.j == jb: symexTarget("hit")
proc axKJNot(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  r.k = ka
  if r.j == ja: symexTarget("hit")
proc axJ(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  r.j = jb
  if r.y == 3: symexTarget("hit")
proc axJNot(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  r.j = jb
  if r.y == 3 and a != 3: symexTarget("hit")

template want(f: untyped; st: SymexStatusKind) =
  ## c: the verdict the compiled object gives (`pinFind` replays a sat and
  ## checks an unsat over the native domain). cpp has no image: never the
  ## wrong side.
  when defined(cpp):
    if st == sxSat: check pinFind(f, tLabel("hit")).status != sxUnsat
    else: check pinFind(f, tLabel("hit")).status != sxSat
  else:
    check pinFind(f, tLabel("hit")).status == st

suite "PRC-NESTVAR-g: writes through a ref to a nested case":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 579
  test "a ref constructor's out-of-arm read folds on the ka chain":
    want(rXNot, sxUnsat)
    want(rJKa, sxUnsat)
    want(rXKa, sxUnsat)
  test "an out-of-arm field store through a ref":
    want(wOut, sxSat)
    want(wOutNot, sxUnsat)
    want(wOutP, sxSat)
    want(wOutPNot, sxUnsat)
    want(wOutKeep, sxSat)
  test "a store over an active nested discriminator is its bytes":
    # the bytes of `z` are `j`'s: `j` is `jb` natively (W-71f item 5,
    # tsymex_0016_prc_nestvar_i)
    want(wDiscJb, sxSat)
    want(wDiscJa, sxUnsat)
    when defined(cpp):
      # W-71g: no image; declined (it was sxUnsat, a wrong side)
      pinDecline(wDiscJb, objCell, feUnsupportedOp, needle = "member tracking")
  test "a branch-changing discriminator write through a ref":
    want(axK, sxSat)
    want(axKNot, sxUnsat)
    want(axKJ, sxSat)
    want(axKJNot, sxUnsat)
    want(axJ, sxSat)
    want(axJNot, sxUnsat)
