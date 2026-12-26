## RFC-0016 WIN-I4. A `ptr` global crosses to a re-executed replay child by
## value, so a pointer that aliases memory the program also names (another
## global, a field of an object global, a cell a `ref` global holds) must not
## cross as a private copy: the child would write through the pointer and read
## the aliased object (or the reverse) and see a state native execution never
## has, and a replay that confirms there would make a sat TRUSTED that native
## execution does not reach. Every case here is checked against what native
## execution decides (the condition is written so that the answer is known by reading it): a
## confirmed replay must be reached natively, a refuted one must not be, and
## RFC-0016 WIN-I5: a re-executed child points the ptr at its own copy of the
## object it overlaps, at the same offset, so every case here confirms or
## refutes as native execution does (as a forked child does). Only a pointee
## that straddles the edge of what the child is handed still declines, by name
## (`straddle`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
from nelli/smt/canonicalize import symexWalkerVersion
import nelli/smt/replayproc
import ./s8cu_helpers except show
from ./s8ct_platform import replayReexecs

type
  Obj = object
    a: int
    b: int
  Cell = object
    n: int
  Cell2 = object
    x: int
    y: int

# (a) a ptr to another global; write through it, branch on the global.
var gA2 = 1
var gAp: ptr int = nil
proc aWritePT(k: int) =
  gAp[] = 7
  if k == 3 and gA2 != 7: symexTarget("t")
proc aWritePEq(k: int) =
  gAp[] = 7
  if k == 3 and gA2 == 7: symexTarget("t")

# (b) the reverse: write the global, read through the pointer.
var gB2 = 1
var gBp: ptr int = nil
proc bWriteG(k: int) =
  gB2 = 5
  if k == 3 and gBp[] != 5: symexTarget("t")
proc bWriteGEq(k: int) =
  gB2 = 5
  if k == 3 and gBp[] == 5: symexTarget("t")

# (c) the pointee is a heap cell a ref global also holds.
var gCr: ref Cell
var gCp: ptr Cell = nil
proc cWriteP(k: int) =
  gCp[].n = 9
  if k == 3 and gCr.n != 9: symexTarget("t")
proc cWritePEq(k: int) =
  gCp[].n = 9
  if k == 3 and gCr.n == 9: symexTarget("t")
proc cWriteR(k: int) =
  gCr.n = 4
  if k == 3 and gCp[].n != 4: symexTarget("t")

# (d) the pointee is a field of an object global.
var gDo = Obj(a: 1, b: 2)
var gDp: ptr int = nil
proc dWriteP(k: int) =
  gDp[] = 7
  if k == 3 and gDo.b != 7: symexTarget("t")
proc dWritePEq(k: int) =
  gDp[] = 7
  if k == 3 and gDo.b == 7: symexTarget("t")
proc dWriteO(k: int) =
  gDo.b = 6
  if k == 3 and gDp[] != 6: symexTarget("t")

# (e) the pointee is the second field of a ref global's cell; each order the
# two globals are first named in.
var gEr: ref Cell2
var gEp: ptr int = nil
proc eWriteP(k: int) =
  gEp[] = 7
  if k == 3 and gEr.y != 7: symexTarget("t")
proc eWritePEq(k: int) =
  gEp[] = 7
  if k == 3 and gEr.y == 7: symexTarget("t")
proc eWriteR(k: int) =
  gEr.y = 6
  if k == 3 and gEp[] != 6: symexTarget("t")
proc eWriteREq(k: int) =
  gEr.y = 6
  if k == 3 and gEp[] == 6: symexTarget("t")
proc eKeepsX(k: int) =
  # a write through the pointer reaches y only, never x
  gEp[] = 7
  if k == 3 and gEr.x == 7: symexTarget("t")

# (f) a pointee that straddles the edge of the object it starts in: a child
# cannot be told where the rest of it is.
var gSo = Obj(a: 1, b: 2)
var gSp: ptr array[4, int] = nil
proc sRead(k: int) =
  if k == 3 and gSo.a == 1 and gSp[][0] != 1: symexTarget("t")
proc sReadEq(k: int) =
  if k == 3 and gSo.a == 1 and gSp[][0] == 1: symexTarget("t")

proc agree(r: ReplayResult; nativeReaches: bool) =
  checkpoint r.detail
  case r.outcome
  of roConfirmed: check nativeReaches
  of roRefuted: check not nativeReaches
  else: check false

proc straddle(r: ReplayResult; nativeReaches: bool) =
  checkpoint r.detail
  if replayReexecs:
    check r.outcome == roDeclined
    check "replay not marshallable" in r.detail
    check "across the edge" in r.detail
  else:
    agree(r, nativeReaches)

template run(p: untyped; reaches: bool) =
  agree(replayWitness(p, (3,), tLabel("t"), {}), reaches)

suite "WIN-I4: a ptr that aliases memory the program names":
  test "the walker is at the WIN-I5 floor":
    check parseInt(symexWalkerVersion) >= 1006
  test "(a) write through the ptr, branch on the global":
    gAp = addr gA2
    run(aWritePT, false)       # native: gA2 is 7, so not reached
    run(aWritePEq, true)
  test "(b) write the global, read through the ptr":
    gBp = addr gB2
    run(bWriteG, false)
    run(bWriteGEq, true)
  test "(c) the pointee is a heap cell a ref global holds":
    gCr = new Cell
    gCp = cast[ptr Cell](gCr)
    run(cWriteP, false)
    run(cWritePEq, true)
    run(cWriteR, false)
  test "(d) the pointee is a field of an object global":
    gDp = addr gDo.b
    run(dWriteP, false)
    run(dWritePEq, true)
    run(dWriteO, false)
  test "(e) the pointee is the second field of a ref global's cell":
    gEr = new Cell2
    gEr.x = 1
    gEp = addr gEr.y
    run(eWriteP, false)
    run(eWritePEq, true)
    run(eWriteR, false)
    run(eWriteREq, true)
    run(eKeepsX, false)
  test "(f) a pointee across the edge of its object declines by name":
    gSp = cast[ptr array[4, int]](addr gSo)
    straddle(replayWitness(sRead, (3,), tLabel("t"), {}), false)
    straddle(replayWitness(sReadEq, (3,), tLabel("t"), {}), true)

proc pWriteRead(k: int) =
  gAp[] = 7
  if k == 3 and gAp[] != 7: symexTarget("t")

proc hasKind(errs: seq[SymexErrorInfo]; k: SymexErrorKind): bool =
  ## `named` filters to run-tainting errors; hePtrFamily is a sevHint.
  for e in errs:
    if e.kind == k: return true

proc showErrs(errs: seq[SymexErrorInfo]): string =
  for e in errs: result.add $e.kind & ": " & e.msg[0 ..< min(e.msg.len, 80)] & " | "

suite "WIN-I5: the search verdict through a ptr global that aliases (recorded)":
  test "a write through the ptr global, read back through it":
    # The search chooses the ptr global's entry value, so it is free to alias
    # `gA2` or not; the sat is trusted only because the replay (which hands the
    # ptr over as an alias of `gA2` now) confirms it. The contradiction is
    # never a sat: the ptr family leaves it an untrusted unknown.
    gAp = addr gA2
    let hit = pinFind(aWritePEq, tLabel("t"), pinSettingsConst)
    checkpoint $hit.status & " " & showErrs(hit.errors)
    check hit.status == sxSat
    check hit.trusted
    let miss = pinFind(pWriteRead, tLabel("t"), pinSettingsConst)
    checkpoint $miss.status & " " & showErrs(miss.errors)
    check miss.status == sxUnknown
    check not miss.trusted
    check miss.errors.hasKind(hePtrFamily)
