## RFC-0016 PRC-NESTVAR part f (W-71f slice D). The byte image of a nested
## `case` layout on a ref's heap cell, and the constructors that decide its
## bytes (c, `--fieldChecks:off`):
##
##  - `WRef(...)` naming every field of its active chain is `nimNewObjUninit`
##    (the bytes no field covers are indeterminate), a partial one `nimNewObj`
##    (zero): the cell's image starts so;
##  - a read through a ref of a field outside the active arm, or of a nested
##    discriminator outside its branch, is the field's bytes of the cell;
##  - a value constructor omitting a field of its active chain zeroes the
##    object (`mvlZeroFilled`).
##
## Each is pinned on c by `pinFind`/`pinExact` against the compiled object (a
## sat is replayed, an unsat is checked over the native domain). cpp has no
## image, so its verdicts stay the declines the earlier slices pinned.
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

# -- a ref constructor: the cell's bytes --
proc rW(a: int) =
  # `kb`: `w` is bytes 16..23, `x` the same bytes, `j` is byte 8: `z`'s
  let r = WRef(k: kb, z: 1, w: a)
  if r.x == 3: symexTarget("hit")
proc rWNot(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  if r.x == 3 and a != 3 : symexTarget("hit")
proc rJ(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  if r.j == jb: symexTarget("hit")
proc rJNot(a: int) =
  let r = WRef(k: kb, z: 1, w: a)
  if r.j == ja: symexTarget("hit")
proc rX(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  if r.w == 3: symexTarget("hit")
proc rXNot(a: int) =
  let r = WRef(k: ka, j: ja, x: a)
  if r.w == 3 and a != 3: symexTarget("hit")
proc rZ(a: int) =
  # `z` named, `w` omitted: the cell is zeroed, so `x` (`w`'s bytes) is 0
  let r = WRef(k: kb, z: 1)
  if r.x == 0: symexTarget("hit")
proc rZNot(a: int) =
  let r = WRef(k: kb, z: 1)
  if r.x != 0: symexTarget("hit")
proc rFree(r: WRef) =
  if r != nil and r.k == kb and r.z == 1 and r.j == jb: symexTarget("hit")
proc rFreeNot(r: WRef) =
  if r != nil and r.k == kb and r.z == 1 and r.j == ja: symexTarget("hit")
# -- a value constructor omitting a field zeroes the object --
proc vZ(a: int) =
  let v = Wd(k: kb, w: a)
  if v.j == ja: symexTarget("hit")
proc vZNot(a: int) =
  let v = Wd(k: kb, w: a)
  if v.j == jb: symexTarget("hit")
proc vFull(a: int) =
  let v = Wd(k: kb, z: 1, w: a)
  if v.j == jb: symexTarget("hit")

suite "PRC-NESTVAR-f: the cell image of a nested case layout":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 583

  test "a ref constructor names the cell's bytes":
    when defined(cpp):
      pinDecline(rW, objCell, feUnsupportedOp)
    else:
      check pinFind(rW, tLabel("hit")).status == sxSat
      check pinFind(rWNot, tLabel("hit")).status == sxUnsat
      check pinFind(rJ, tLabel("hit")).status == sxSat
      check pinFind(rJNot, tLabel("hit")).status == sxUnsat
      check pinFind(rX, tLabel("hit")).status == sxSat
      # not yet decided (an unfolded part of the image taints the path): never
      # a wrong sat; the ordered remainder in the handoff
      check pinFind(rXNot, tLabel("hit")).status != sxSat

  test "a partial ref constructor zeroes the cell":
    when not defined(cpp):
      check pinFind(rZ, tLabel("hit")).status == sxSat
      check pinFind(rZNot, tLabel("hit")).status == sxUnsat

  test "a free ref's nested discriminator outside its branch":
    when not defined(cpp):
      check pinExact(rFree, objCell, domain = boundaryOf(WRef)).status == sxSat
      check pinExact(rFreeNot, objCell, domain = boundaryOf(WRef)).status == sxUnsat

  test "a value constructor omitting a field zeroes the object":
    when not defined(cpp):
      check pinFind(vZ, tLabel("hit")).status == sxSat
      check pinFind(vZNot, tLabel("hit")).status == sxUnsat
      check pinFind(vFull, tLabel("hit")).status == sxSat
