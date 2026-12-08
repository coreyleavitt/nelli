## RFC-0016 INT-06d, under `--fieldChecks:off` (this file's `.cfg`): an array
## of object variants read at a symbolic index merges the per-value state a
## variant carries there too. On c that is the union's byte image (PRC-07
## slice B): an unchecked read through another arm is the active arm's bytes,
## at whatever position the index names. On cpp it is the active member
## (PRC-53b): a read through the arm last written is defined, a read through
## another is `ubInactiveVariantField`, at whatever position. Narrow
## (`array[4, Pl]`, the ite chain) and wide (`array[300, Pl]`, the flat read).
##
## Every exact verdict goes through `pinFind` (native replay) and has a
## refuting twin that is exactly `sxUnsat`.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli
import nelli/symex
import nelli/smt/errorkind
import ./s8cu_helpers

type
  K = enum kA, kB
  Pl = object
    case k: K
    of kA: i: uint32
    of kB: b: uint8

# --- the byte image (c) / an inactive member (cpp) -------------------------
proc nImg(k: int) =
  var pad: array[4, Pl]
  pad[2] = Pl(k: kA, i: 0xAABBCCDD'u32)
  if k >= 0 and k < 4:
    if pad[k].b == 0xDD'u8: symexTarget("t")
proc nImgNo(k: int) =
  var pad: array[4, Pl]
  pad[2] = Pl(k: kA, i: 0xAABBCCDD'u32)
  if k >= 0 and k < 4:
    if pad[k].b == 0xDD'u8 and k != 2: symexTarget("t")
proc wImg(k: int) =
  var pad: array[300, Pl]
  pad[290] = Pl(k: kA, i: 0xAABBCCDD'u32)
  if k >= 0 and k < 300:
    if pad[k].b == 0xDD'u8: symexTarget("t")
proc wImgNo(k: int) =
  var pad: array[300, Pl]
  pad[290] = Pl(k: kA, i: 0xAABBCCDD'u32)
  if k >= 0 and k < 300:
    if pad[k].b == 0xDD'u8 and k != 290: symexTarget("t")

# --- the active member: a read through it is defined -----------------------
proc nAct(k: int) =
  var pad: array[4, Pl]
  pad[2] = Pl(k: kB, b: 7)
  if k >= 0 and k < 4:
    if pad[k].k == kB and pad[k].b == 7: symexTarget("t")
proc nActNo(k: int) =
  var pad: array[4, Pl]
  pad[2] = Pl(k: kB, b: 7)
  if k >= 0 and k < 4:
    if pad[k].k == kB and pad[k].b == 7 and k != 2: symexTarget("t")
proc wAct(k: int) =
  var pad: array[300, Pl]
  pad[290] = Pl(k: kB, b: 7)
  if k >= 0 and k < 300:
    if pad[k].k == kB and pad[k].b == 7: symexTarget("t")
proc wActNo(k: int) =
  var pad: array[300, Pl]
  pad[290] = Pl(k: kB, b: 7)
  if k >= 0 and k < 300:
    if pad[k].k == kB and pad[k].b == 7 and k != 290: symexTarget("t")

template exact(call: untyped; want: SymexStatusKind) =
  let r = call
  checkpoint $r.status & " " & show(r.errors)
  check r.status == want
  check r.errors.len == 0

template wideImg(call: untyped; want: SymexStatusKind) =
  let r = call
  checkpoint $r.status & " " & show(r.errors)
  check r.status == want
  for e in r.errors:
    check e.kind == feGlobalHavoc
    check "union bytes" in e.msg

template ubOnly(fn: untyped) =
  ## cpp: the read through the inactive member is decided undefined
  let r = symexFind(fn, tLabel("t"))
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxSat
  check not (r.status == sxUnsat and r.trusted)
  check symexFind(fn, tUndefined({UbKind(ubInactiveVariantField)})).status == sxSat

suite "INT-06d: a variant element's unchecked state at a symbolic index":
  when not defined(cpp):
    test "c: the byte image, narrow and wide":
      exact(pinFind(nImg, tLabel("t")), sxSat)
      exact(pinFind(nImgNo, tLabel("t")), sxUnsat)
      # wide: the verdict is native's, but the flat image's mask cells are
      # fresh, so `imgReadDef` cannot fold them to zero and records the
      # read as one of unwritten bytes (`feGlobalHavoc`, a hit replayed);
      # the narrow chain folds them (INT-06e)
      wideImg(pinFind(wImg, tLabel("t")), sxSat)
      wideImg(pinFind(wImgNo, tLabel("t")), sxUnsat)
  else:
    test "cpp: a read through an inactive member is undefined, narrow and wide":
      ubOnly(nImg)
      ubOnly(wImg)
  test "a read through the active member, narrow and wide":
    exact(pinFind(nAct, tLabel("t")), sxSat)
    exact(pinFind(nActNo, tLabel("t")), sxUnsat)
    exact(pinFind(wAct, tLabel("t")), sxSat)
    exact(pinFind(wActNo, tLabel("t")), sxUnsat)

suite "INT-06d (fieldoff): the walker's version floor":
  test "floor":
    check parseInt(symexWalkerVersion) >= 793
