## RFC-0016 WIN-I4. A re-executed replay child (Windows; Linux under
## `-d:nelliReplayReexec`, this file's `.nim.cfg`) is handed a non-nil `ptr`
## by value: the pointee crosses like a `ref`'s, with identity (two pointers to
## one cell are one cell in the child), and the child allocates a cell of its
## own that holds the value. The decline is kept, by name, only for a pointee
## that is not data a copy can stand for: an untyped pointer (a handle) and an
## unchecked array (a buffer of no known length). A pointee that lies inside
## another variable the replay is handed (WIN-I5) is no longer declined: the
## child re-points it at its own copy of that variable, at the same offset (see
## tsymex_0016_wini4_alias, which also pins the pointee that straddles the edge).
##
## Every confirmation is the one a forked child gives (it is the host's own
## process); the declines are named only where the child is re-executed.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/replayproc
import nelli/smt/canonicalize
import ./s8cu_helpers except show
from ./s8ct_platform import replayReexecs

type
  P = object
    a: int
    s: string
  Lk = object
    v: int
    next: ptr Lk

var gP: ptr P = create(P)
var gQ: ptr P = nil
var gChain: ptr Lk = nil
var gNil: ptr P = nil

proc scalar(k: int) =
  if k == 3 and gP[].a == 9 and gP[].s == "host":
    symexTarget("t")

proc shared(k: int) =
  gP[].a = 5
  if k == 3 and gQ[].a == 5:
    symexTarget("t")

proc chain(k: int) =
  if k == 3 and gChain != nil and gChain.next != nil and
     gChain.next.v == 22 and gChain.next.next == nil:
    symexTarget("t")

proc nilGlobal(k: int) =
  if k == 3 and gNil == nil and gP != nil:
    symexTarget("t")

# What stays declined, by name.
var gBase = 5
var gAlias: ptr int = addr gBase
proc intoGlobal(k: int) =
  if k == 3 and gAlias[] == gBase:
    symexTarget("t")

proc intoGlobalNe(k: int) =
  if k == 3 and gAlias[] != gBase:
    symexTarget("t")

var gBuf: ptr UncheckedArray[int] = nil
proc buffer(k: int) =
  if k == 3 and gBuf != nil and gBuf[0] == 7:
    symexTarget("t")

var gHandleCell: pointer = nil
var gHandle: ptr pointer = nil
proc handle(k: int) =
  if k == 3 and gHandle != nil and gHandle[] == nil:
    symexTarget("t")

# A hook declared for one type of this module. The footprint of a routine that
# names only other types is not opened by it; one that names this type is.
type Hk = object
  n: int
proc `=destroy`(x: var Hk) =
  discard
var gHk = Hk(n: 3)
proc hooked(k: int) =
  if k == 3 and gHk.n == 3:
    symexTarget("t")

proc declined(r: ReplayResult; why: string) =
  checkpoint r.detail
  when replayReexecs:
    check r.outcome == roDeclined
    check "replay not marshallable" in r.detail
    check why in r.detail
  else:
    check r.outcome == roConfirmed

suite "WIN-I4: a non-nil ptr crosses by value":
  test "the pointee's value is the host's, not the child's start-up value":
    gP[].a = 9
    gP[].s = "host"
    let hit = replayWitness(scalar, (3,), tLabel("t"), {})
    checkpoint hit.detail
    check hit.outcome == roConfirmed
    gP[].a = 8
    let miss = replayWitness(scalar, (3,), tLabel("t"), {})
    checkpoint miss.detail
    check miss.outcome == roRefuted

  test "two pointers to one cell are one cell in the child":
    gQ = gP
    let hit = replayWitness(shared, (3,), tLabel("t"), {})
    checkpoint hit.detail
    check hit.outcome == roConfirmed
    gQ = create(P)
    let miss = replayWitness(shared, (3,), tLabel("t"), {})
    checkpoint miss.detail
    check miss.outcome == roRefuted

  test "a chain of cells, ended by nil":
    gChain = create(Lk)
    gChain.v = 1
    gChain.next = create(Lk)
    gChain.next.v = 22
    let hit = replayWitness(chain, (3,), tLabel("t"), {})
    checkpoint hit.detail
    check hit.outcome == roConfirmed
    gChain.next.next = gChain        # a cycle closes
    let miss = replayWitness(chain, (3,), tLabel("t"), {})
    checkpoint miss.detail
    check miss.outcome == roRefuted

  test "a nil ptr global is still nil":
    let hit = replayWitness(nilGlobal, (3,), tLabel("t"), {})
    checkpoint hit.detail
    check hit.outcome == roConfirmed

suite "WIN-I4: the ptr declines that remain are by name":
  test "a pointer into another variable the replay is handed":
    # RFC-0016 WIN-I5: no longer a decline. The child points it at its own
    # copy of `gBase` (native: the pointer is `gBase`, so the target is hit).
    let hit = replayWitness(intoGlobal, (3,), tLabel("t"), {})
    checkpoint hit.detail
    check hit.outcome == roConfirmed
    let miss = replayWitness(intoGlobalNe, (3,), tLabel("t"), {})
    checkpoint miss.detail
    check miss.outcome == roRefuted

  test "a pointer to an unchecked array":
    gBuf = cast[ptr UncheckedArray[int]](alloc0(8 * sizeof(int)))
    gBuf[0] = 7
    declined(replayWitness(buffer, (3,), tLabel("t"), {}),
             "unchecked array")

  test "a pointer to a handle":
    gHandle = addr gHandleCell
    declined(replayWitness(handle, (3,), tLabel("t"), {}),
             "untyped pointer")

suite "WIN-I4: a hook declared for one type opens only what names that type":
  test "a routine that names other types replays":
    # `scalar` reads `gP`, a `ptr P`; this module also declares `=destroy`
    # for `Hk`, which the replay never reaches.
    gP[].a = 9
    gP[].s = "host"
    let hit = replayWitness(scalar, (3,), tLabel("t"), {})
    checkpoint hit.detail
    check hit.outcome == roConfirmed

  test "a routine that names the hooked type is declined by name":
    declined(replayWitness(hooked, (3,), tLabel("t"), {}), "declares a hook")

suite "WIN-I4":
  test "the walker's version floor":
    check parseInt(symexWalkerVersion) >= 1005
