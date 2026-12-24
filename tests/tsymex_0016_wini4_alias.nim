## RFC-0016 WIN-I4. A `ptr` global crosses to a re-executed replay child by
## value, so a pointer that aliases memory the program also names (another
## global, a field of an object global, a cell a `ref` global holds) must not
## cross as a private copy: the child would write through the pointer and read
## the aliased object (or the reverse) and see a state native execution never
## has, and a replay that confirms there would make a sat TRUSTED that native
## execution does not reach. Every case here is checked against what native
## execution decides (the condition is written so that the answer is known by reading it): a
## confirmed replay must be reached natively, a refuted one must not be, and
## where the child is re-executed the case may instead decline by name.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/replayproc
import ./s8cu_helpers except show
from ./s8ct_platform import replayReexecs

type
  Obj = object
    a: int
    b: int
  Cell = object
    n: int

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

proc agree(r: ReplayResult; nativeReaches: bool) =
  checkpoint r.detail
  case r.outcome
  of roConfirmed: check nativeReaches
  of roRefuted: check not nativeReaches
  of roDeclined:
    check replayReexecs
    check "replay not marshallable" in r.detail
    # Named by the aliasing it sees, whichever of the two is written first.
    check "into memory another" in r.detail or
          "at the address of a" in r.detail
  else: check false

template run(p: untyped; reaches: bool) =
  agree(replayWitness(p, (3,), tLabel("t"), {}), reaches)

suite "WIN-I4: a ptr that aliases memory the program names":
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
