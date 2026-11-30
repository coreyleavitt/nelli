## RFC-0016 INT-06: an array access whose index type names more positions than
## a term walk takes (`termWalkMaxDepth`, 256) but whose PATH confines the
## index is exact over the positions the path proves, not declined. The proof
## is a bounded solver query over the array's first and its last 256
## positions (`provenIndexWindow`).
##
## Every exact verdict goes through `pinFind` (native replay on c and cpp: a
## witness replayed, or an `sxUnsat` run over the generated domain) and has a
## refuting twin that is exactly `sxUnsat`. What the proof cannot place stays
## declined, named, and never `sxUnsat` (INT-06b).
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/errorkind
import ./s8cu_helpers


# --- reads -----------------------------------------------------------------
proc rdMask(k: int) =
  var pad: array[1024, int]
  pad[5] = 9
  if pad[k and 7] == 9: symexTarget("t")
proc rdMaskNo(k: int) =
  var pad: array[1024, int]
  pad[5] = 9
  if pad[k and 7] == 10: symexTarget("t")
proc rdMaskOut(k: int) =    # position 8 is outside `k and 7`
  var pad: array[1024, int]
  pad[8] = 9
  if pad[k and 7] == 9: symexTarget("t")

proc rdMod(k: int) =
  var pad: array[1024, int]
  pad[6] = 9
  if k >= 0 and pad[k mod 8] == 9: symexTarget("t")
proc rdModNo(k: int) =
  var pad: array[1024, int]
  pad[6] = 9
  if k >= 0 and pad[k mod 8] == 10: symexTarget("t")

proc rdGuard(k: int) =
  var pad: array[1024, int]
  pad[7] = 9
  if k >= 0 and k < 8:
    if pad[k] == 9: symexTarget("t")
proc rdGuardNo(k: int) =
  var pad: array[1024, int]
  pad[8] = 9
  if k >= 0 and k < 8:
    if pad[k] == 9: symexTarget("t")

proc rdLow(k: int) =        # the guard's edge: position 255, the last of the first window
  var pad: array[1024, int]
  pad[255] = 9
  if k >= 0 and k < 256:
    if pad[k] == 9: symexTarget("t")
proc rdLowNo(k: int) =
  var pad: array[1024, int]
  pad[256] = 9
  if k >= 0 and k < 256:
    if pad[k] == 9: symexTarget("t")

proc rdHigh(k: int) =       # confined to the array's end
  var pad: array[1024, int]
  pad[1020] = 9
  if pad[1023 - (k and 7)] == 9: symexTarget("t")
proc rdHighNo(k: int) =
  var pad: array[1024, int]
  pad[1015] = 9
  if pad[1023 - (k and 7)] == 9: symexTarget("t")

proc rdSmall8(k: uint8) =   # an unsigned BV index
  var pad: array[1024, int]
  pad[3] = 9
  if pad[k and 7] == 9: symexTarget("t")
proc rdSmall8No(k: uint8) =
  var pad: array[1024, int]
  pad[8] = 9
  if pad[k and 7] == 9: symexTarget("t")

# --- writes ----------------------------------------------------------------
proc wrMask(k: int) =
  var pad: array[1024, int]
  pad[k and 7] = 1
  if pad[3] == 1 and k == 11: symexTarget("t")   # k and 7 == 3
proc wrMaskNo(k: int) =
  var pad: array[1024, int]
  pad[k and 7] = 1
  if pad[9] == 1: symexTarget("t")               # never written
proc wrMaskKeeps(k: int) =
  var pad: array[1024, int]
  pad[900] = 4
  pad[k and 7] = 1
  if pad[900] == 4 and k == 2: symexTarget("t")  # an untouched cell keeps its value
proc wrMaskKeepsNo(k: int) =
  var pad: array[1024, int]
  pad[900] = 4
  pad[k and 7] = 1
  if pad[900] == 1: symexTarget("t")

# --- stay declined (INT-06b) ------------------------------------------------
proc stMid(k: int) =        # a window in the middle of the array
  var pad: array[1024, int]
  pad[515] = 9
  if pad[512 + (k and 7)] == 9: symexTarget("t")
proc stGuard300(k: int) =   # a window wider than the limit
  var pad: array[1024, int]
  pad[290] = 9
  if k >= 0 and k < 300:
    if pad[k] == 9: symexTarget("t")
proc stFree(k: int) =       # nothing confines it but the bounds
  var pad: array[1024, int]
  pad[700] = 9
  if pad[k] == 9: symexTarget("t")
proc stWriteMid(k: int) =
  var pad: array[1024, int]
  pad[512 + (k and 7)] = 1
  if k == 3: symexTarget("t")
proc stWrite300(k: int) =
  var pad: array[1024, int]
  if k >= 0 and k < 300:
    pad[k] = 1
  if k == 3: symexTarget("t")

template exact(call: untyped; want: SymexStatusKind) =
  let r = call
  for e in r.errors: checkpoint $e.kind & ": " & e.msg
  check r.status == want
  for e in r.errors: check "termWalkMaxDepth" notin e.msg

template stillDeclined(call: untyped) =
  let r = call
  check r.status != sxUnsat
  var named = false
  for e in r.errors:
    if "termWalkMaxDepth" in e.msg: named = true
  check named

suite "INT-06: a confined index is exact":
  test "a mask":
    exact(pinFind(rdMask, tLabel("t")), sxSat)
    exact(pinFind(rdMaskNo, tLabel("t")), sxUnsat)
    exact(pinFind(rdMaskOut, tLabel("t")), sxUnsat)
  test "mod of a non-negative value":
    exact(pinFind(rdMod, tLabel("t")), sxSat)
    exact(pinFind(rdModNo, tLabel("t")), sxUnsat)
  test "a guard":
    exact(pinFind(rdGuard, tLabel("t")), sxSat)
    exact(pinFind(rdGuardNo, tLabel("t")), sxUnsat)
  test "a guard at the window's edge":
    exact(pinFind(rdLow, tLabel("t")), sxSat)
    exact(pinFind(rdLowNo, tLabel("t")), sxUnsat)
  test "a mask at the array's end":
    exact(pinFind(rdHigh, tLabel("t")), sxSat)
    exact(pinFind(rdHighNo, tLabel("t")), sxUnsat)
  test "an unsigned byte index":
    exact(pinFind(rdSmall8, tLabel("t")), sxSat)
    exact(pinFind(rdSmall8No, tLabel("t")), sxUnsat)
  test "a write":
    exact(pinFind(wrMask, tLabel("t")), sxSat)
    exact(pinFind(wrMaskNo, tLabel("t")), sxUnsat)
    exact(pinFind(wrMaskKeeps, tLabel("t")), sxSat)
    exact(pinFind(wrMaskKeepsNo, tLabel("t")), sxUnsat)

suite "INT-06b: what the proof cannot place stays declined":
  test "a window in the middle of the array":
    stillDeclined(pinFind(stMid, tLabel("t")))
  test "a window wider than the limit":
    stillDeclined(pinFind(stGuard300, tLabel("t")))
  test "nothing but the bounds":
    stillDeclined(pinFind(stFree, tLabel("t")))
  test "a write at a mid window, or a wide one, is dropped, never unsat":
    stillDeclined(pinFind(stWriteMid, tLabel("t")))
    stillDeclined(pinFind(stWrite300, tLabel("t")))

suite "INT-06: the walker's version floor":
  test "floor":
    check parseInt(symexWalkerVersion) >= 646
