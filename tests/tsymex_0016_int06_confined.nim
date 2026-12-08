## RFC-0016 INT-06: an array access whose index type names more positions than
## a term walk takes (`termWalkMaxDepth`, 256) but whose PATH confines the
## index is exact over the positions the path proves, not declined. INT-06b:
## the window's least and greatest positions are found by bisection, one
## bounded solver query a step (`provenIndexWindow`), so it may sit anywhere.
##
## Every exact verdict goes through `pinFind` (native replay on c and cpp: a
## witness replayed, or an `sxUnsat` run over the generated domain) and has a
## refuting twin that is exactly `sxUnsat` (or the IndexDefect native Nim
## raises). A window wider than 256 positions, or an index nothing confines,
## is exact too: a read is a fresh value defined by one flat conjunct
## (`flatArraySelect`), a write the per-position ite. An element whose narrow
## merge declines (a variant) stays declined, naming why, and never `sxUnsat`
## (INT-06b; INT-06c made strings, seqs and refs exact).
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

# --- a window anywhere (INT-06b) ------------------------------------------
proc rdMid(k: int) =        # a window in the middle of the array
  var pad: array[1024, int]
  pad[515] = 9
  if pad[512 + (k and 7)] == 9: symexTarget("t")
proc rdMidNo(k: int) =
  var pad: array[1024, int]
  pad[520] = 9
  if pad[512 + (k and 7)] == 9: symexTarget("t")
proc rdFar(k: int) =        # the array's bounds close the window at its end
  var pad: array[1024, int]
  pad[1023] = 9
  if k >= 1000:
    if pad[k] == 9: symexTarget("t")
proc rdFarNo(k: int) =      # never the target; `k >= 1024` raises IndexDefect
  var pad: array[1024, int]
  pad[999] = 9
  if k >= 1000:
    if pad[k] == 9: symexTarget("t")
proc rdCap(k: int) =        # exactly termWalkMaxDepth positions, mid-array
  var pad: array[1024, int]
  pad[655] = 9
  if k >= 400 and k < 656:
    if pad[k] == 9: symexTarget("t")
proc rdCapNo(k: int) =
  var pad: array[1024, int]
  pad[656] = 9
  pad[399] = 9
  if k >= 400 and k < 656:
    if pad[k] == 9: symexTarget("t")
proc rdTwoGuards(k: int) =  # confined by two separate guards
  var pad: array[1024, int]
  pad[603] = 9
  if k > 600:
    if k <= 605:
      if pad[k] == 9: symexTarget("t")
proc rdTwoGuardsNo(k: int) =
  var pad: array[1024, int]
  pad[606] = 9
  pad[600] = 9
  if k > 600:
    if k <= 605:
      if pad[k] == 9: symexTarget("t")
proc wrMid(k: int) =
  var pad: array[1024, int]
  pad[512 + (k and 7)] = 1
  if pad[515] == 1 and k == 11: symexTarget("t")
proc wrMidNo(k: int) =
  var pad: array[1024, int]
  pad[512 + (k and 7)] = 1
  if pad[520] == 1 or pad[511] == 1: symexTarget("t")

# --- wider than the limit: a flat read, a per-position write (INT-06b) -----
proc rdCap1(k: int) =       # termWalkMaxDepth + 1 positions
  var pad: array[1024, int]
  pad[656] = 9
  if k >= 400 and k < 657:
    if pad[k] == 9: symexTarget("t")
proc rdCap1No(k: int) =
  var pad: array[1024, int]
  pad[657] = 9
  pad[399] = 9
  if k >= 400 and k < 657:
    if pad[k] == 9: symexTarget("t")
proc rd300(k: int) =
  var pad: array[1024, int]
  pad[290] = 9
  if k >= 0 and k < 300:
    if pad[k] == 9: symexTarget("t")
proc rd300No(k: int) =
  var pad: array[1024, int]
  pad[300] = 9
  if k >= 0 and k < 300:
    if pad[k] == 9: symexTarget("t")
proc rdFree(k: int) =       # nothing confines it but the bounds
  var pad: array[1024, int]
  pad[700] = 9
  if k >= 0 and k < 1024 and pad[k] == 9: symexTarget("t")
proc rdFreeNo(k: int) =
  var pad: array[1024, int]
  pad[700] = 9
  if k >= 0 and k < 1024 and pad[k] == 10: symexTarget("t")
proc rdFreeTuple(k: int) =  # an element of scalars, compared leaf by leaf
  var pad: array[1024, tuple[a, b: int]]
  pad[700] = (a: 1, b: 2)
  if k >= 0 and k < 1024:
    let e = pad[k]
    if e.b == 2: symexTarget("t")
proc rdFreeTupleNo(k: int) =
  var pad: array[1024, tuple[a, b: int]]
  pad[700] = (a: 1, b: 2)
  if k >= 0 and k < 1024:
    let e = pad[k]
    if e.b == 3: symexTarget("t")
proc wr300(k: int) =
  var pad: array[1024, int]
  if k >= 0 and k < 300:
    pad[k] = 1
  if pad[3] == 1 and k == 3: symexTarget("t")
proc wr300No(k: int) =
  var pad: array[1024, int]
  if k >= 0 and k < 300:
    pad[k] = 1
  if pad[3] == 1 and k != 3: symexTarget("t")
proc wrFree(k: int) =
  var pad: array[1024, int]
  if k >= 0 and k < 1024:
    pad[k] = 1
  if pad[700] == 1 and k == 700: symexTarget("t")
proc wrFreeNo(k: int) =
  var pad: array[1024, int]
  if k >= 0 and k < 1024:
    pad[k] = 1
  if pad[700] == 1 and k != 700: symexTarget("t")

# --- stays declined, by its own name: a variant element --------------------
# INT-06c made string, seq and ref elements exact
# (`tsymex_0016_int06c_wide_kinds`); a variant's narrow merge itself
# declines, so its wide access does too.
type
  StK = enum stA, stB
  StV = object
    case kind: StK
    of stA: a: int
    of stB: b: string
proc stVar(k: int) =
  var pad: array[300, StV]
  pad[290] = StV(kind: stB, b: "x")
  if k >= 0 and k < 300:
    if pad[k].kind == stB: symexTarget("t")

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

template stillDeclinedAs(call: untyped; window: string) =
  let r = call
  check r.status != sxUnsat
  var named = false
  for e in r.errors:
    if "termWalkMaxDepth" in e.msg and window in e.msg: named = true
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

suite "INT-06b: a window anywhere in the array is exact":
  test "a window in the middle of the array":
    exact(pinFind(rdMid, tLabel("t")), sxSat)
    exact(pinFind(rdMidNo, tLabel("t")), sxUnsat)
  test "a window the array's end closes":
    exact(pinFind(rdFar, tLabel("t")), sxSat)
    exact(pinFind(rdFarNo, tLabel("t")), sxRaised)
  test "a window of exactly termWalkMaxDepth positions":
    exact(pinFind(rdCap, tLabel("t")), sxSat)
    exact(pinFind(rdCapNo, tLabel("t")), sxUnsat)
  test "a window two guards make":
    exact(pinFind(rdTwoGuards, tLabel("t")), sxSat)
    exact(pinFind(rdTwoGuardsNo, tLabel("t")), sxUnsat)
  test "a write through a mid window":
    exact(pinFind(wrMid, tLabel("t")), sxSat)
    exact(pinFind(wrMidNo, tLabel("t")), sxUnsat)

suite "INT-06b: wider than the limit, a flat read and a per-position write":
  test "termWalkMaxDepth + 1 positions":
    exact(pinFind(rdCap1, tLabel("t")), sxSat)
    exact(pinFind(rdCap1No, tLabel("t")), sxUnsat)
  test "a window of 300":
    exact(pinFind(rd300, tLabel("t")), sxSat)
    exact(pinFind(rd300No, tLabel("t")), sxUnsat)
  test "nothing but the bounds":
    exact(pinFind(rdFree, tLabel("t")), sxSat)
    exact(pinFind(rdFreeNo, tLabel("t")), sxUnsat)
  test "a tuple element, leaf by leaf":
    exact(pinFind(rdFreeTuple, tLabel("t")), sxSat)
    exact(pinFind(rdFreeTupleNo, tLabel("t")), sxUnsat)
  test "a write through a window of 300":
    exact(pinFind(wr300, tLabel("t")), sxSat)
    exact(pinFind(wr300No, tLabel("t")), sxUnsat)
  test "a write nothing but the bounds confines":
    exact(pinFind(wrFree, tLabel("t")), sxSat)
    exact(pinFind(wrFreeNo, tLabel("t")), sxUnsat)

suite "INT-06b: an element the narrow merge declines stays declined, by name":
  test "a variant element":
    stillDeclinedAs(pinFind(stVar, tLabel("t")), "a variant value")

suite "INT-06: the walker's version floor":
  test "floor":
    check parseInt(symexWalkerVersion) >= 625
  test "INT-06b floor":
    check parseInt(symexWalkerVersion) >= 784
