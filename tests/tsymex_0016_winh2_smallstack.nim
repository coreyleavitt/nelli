## RFC-0016 WIN-H2 -- the engine owns its stack on every platform.
##
## The walk used to run on the caller's stack on POSIX (a 16 MB fiber only on
## Windows), so a consumer running symex on a thread with a small stack ran
## off it: `bindLayout` and `lowerExpr` frames are 80-150 KB each without
## stack-slot sharing (MSVC /Od), and a call level costs more again. Here a
## pthread with a 1 MB stack, set with `pthread_attr_setstacksize` (a Nim
## `createThread` cannot choose), runs walks that need more than the stack
## it was given. They must decide exactly, not decline for stack
## (`rdNativeStack`) and not overflow.
##
## Both verdicts of every shape are pinned, a reaching one (`sxSat`, native
## replay) and a refuting one (`sxUnsat`).
import std/unittest
import nelli
import nelli/symex
import nelli/concolic
import nelli/choice
import nelli/engine/types as engineTypes
import nelli/smt/types
import nelli/smt/canonicalize
import nelli/smt/buildprofile
import ./s8cu_helpers

proc h2Sum(n: int): int =
  ## A bounded recursion: 14 inlined levels, far past the 3 a 1 MB stack's
  ## reserve admits (`levelNeed`), none of them branching.
  if n <= 0: 0 else: h2Sum(n - 1) + 1

proc h2Reach(x: int) =
  if h2Sum(14) == 14 and x == 3:
    symexTarget("h2_reach")

proc h2Refute(x: int) =
  if h2Sum(14) == 15 and x == 3:
    symexTarget("h2_refute")

proc h2Gate(x: int) =
  ## WIN-H4: the concolic entries' shape, a parameter drawn from the choice
  ## sequence and the same chain before a branch on it.
  if h2Sum(14) == 14 and x == 3:
    symexTarget("h2_gate")

let h2Bind = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
let h2Trace = @[integerChoice(3, 0, 100, 0)]

type Out = object
  reachStatus, refuteStatus: SymexStatusKind
  reachCut, refuteCut: bool
  findAllStatus: SymexFindingStatus
  findAllCut: bool
  collectErrors, collectBranches: int
  flipDegraded: int

var outs: Out

proc walkThere() {.noinline.} =
  let a = pinFind(h2Reach, tLabel("h2_reach"))
  let b = pinFind(h2Refute, tLabel("h2_refute"))
  outs = Out(reachStatus: a.status, refuteStatus: b.status,
             reachCut: rdNativeStack in a.soundness.runDependence,
             refuteCut: rdNativeStack in b.soundness.runDependence)
  # WIN-H4: every other public entry kind walks on the same thread. The
  # `symexForAll` driver is `symexFindAllWitnesses`; the concolic pair are the
  # entries `fuzz` drives.
  let fs = symexFindAllWitnesses(h2Reach, inMemoryDatabase())
  outs.findAllStatus = fs[0].status
  outs.findAllCut = rdNativeStack in fs[0].soundness.runDependence
  let c = concolicCollect(h2Gate, h2Trace, h2Bind)
  outs.collectErrors = c.errors.len
  outs.collectBranches = c.branchTrace.len
  let f = concolicFlip(h2Gate, h2Trace, h2Bind, 0)
  outs.flipDegraded = f.collectCounters.walkDegradeCount

when buildSemantics.os != osWindows:
  import std/posix

  proc entry(arg: pointer): pointer {.noconv.} =
    # A raw pthread is foreign to Nim's allocator: set it up first.
    setupForeignThreadGc()
    {.cast(gcsafe).}:
      walkThere()
    nil

  proc runOnSmallStack(bytes: int) =
    var attr: Pthread_attr
    doAssert pthread_attr_init(addr attr) == 0
    doAssert pthread_attr_setstacksize(addr attr, bytes) == 0
    var t: Pthread
    doAssert pthread_create(addr t, addr attr, entry, nil) == 0
    doAssert pthread_join(t, nil) == 0
    discard pthread_attr_destroy(addr attr)
else:
  proc runOnSmallStack(bytes: int) = walkThere()

suite "WIN-H2: a walk on a 1 MB thread":
  test "a deep inlined chain decides on a 1 MB thread":
    runOnSmallStack(1024 * 1024)
    # k9d-witness: outs holds the status of pinFind calls made on the thread (walkThere), each replayed natively there
    check outs.reachStatus == sxSat
    check not outs.reachCut
    check outs.refuteStatus == sxUnsat
    check not outs.refuteCut

  test "every other entry kind decides on the 1 MB thread too":
    # find-all (the `symexForAll` driver) reaches the target, none cut for stack
    check outs.findAllStatus == sfSat
    check not outs.findAllCut
    # the concolic pair collect and flip the chain's branch with no error
    check outs.collectErrors == 0
    check outs.collectBranches >= 1
    check outs.flipDegraded == 0
