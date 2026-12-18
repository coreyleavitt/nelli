## RFC-0016 INT-27b under `--panics:on` (`.nim.cfg`). INT-27 classifies a
## replay's Defect at its raise through `unhandledExceptionHook`
## (`replayPanicHook`). A SUT that writes that hook while it runs displaced
## the replay's, so its Defect ended the child with no hit written and the
## claim stayed `rsUnconfirmed`.
##
## Nim's panic path (`raiseExceptionAux`, excpt.nim 2.2.10) calls
## `reportUnhandledError`: `unhandledExceptionHook(e)` and then, whatever that
## hook was, `onUnhandledException(report)` with the report ending in
## `" [" & e.name & "]\n"`, then `rawQuit(1)`. The replay now observes both:
## the second (`replayPanicReport`) classifies the Defect by the name the
## report ends with when the first was displaced. A Defect that is not the
## target, a report that does not end in a name, and a SUT that displaces
## both observers confirm nothing (the sound side).
from ./s8cu_helpers import crashForms, crashForm, pinCrashSelf, cellKey,
  faGeneric, ceDefect
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/replay_footprint
import nelli/smt/replayproc

type
  HsDist = object
    x: int
    ys: seq[(int, int)]   # no heap cell holds this: the witness is lossy
  HsBox = object
    n: int
    s: HsDist

proc hsOwnHook(e: ref Exception) {.nimcall, tags: [], gcsafe, raises: [].} =
  discard

proc hsNilHook(p: ref HsBox) =
  ## The hook cleared, then the target Defect.
  if p != nil and p.n == high(int):
    unhandledExceptionHook = nil
    discard p.n + 1

proc hsOwnHookOverflow(p: ref HsBox) =
  ## The SUT's own hook installed, then the target Defect: Nim runs the
  ## SUT's hook, then the report.
  if p != nil and p.n == high(int):
    unhandledExceptionHook = hsOwnHook
    discard p.n + 1

proc hsAssert(p: ref HsBox) =
  ## An assertion target after the hook is cleared.
  if p != nil and p.n == 5:
    unhandledExceptionHook = nil
    assert p.n != 5

proc hsLabelThenPanic(p: ref HsBox) =
  ## A label reached after the hook is cleared, then a Defect: the label's
  ## hit is written as it is hit (`hitSink`), before the panic.
  if p != nil and p.n == 7:
    unhandledExceptionHook = nil
    symexTarget("hs")
    var s: seq[int]
    discard s[p.n]

type
  HsStub = object
    ## Renders as `default(HsStub)` (`rendersAsDefaultObject`, as
    ## `R1Stub` in `tsymex_rfc0005_r1_findingapi`): `a` is 0 on replay.
    kind: int
    a: int
    b: int

proc hsOtherDefectFirst(v: HsStub; x: int) =
  ## Twin. The walker claims the overflow with `v.a == 5`; the replayed
  ## witness renders `a` as 0, so the child takes the other branch and an
  ## `IndexDefect` ends it before the overflow, with the hook already
  ## cleared. Its message carries a bracket naming the target; the report's
  ## name is still `IndexDefect`. (A Defect the model can reach before the
  ## target is the walker's own finding, not a twin: under panics it is the
  ## claim, and its replay confirms it.)
  unhandledExceptionHook = nil
  if v.a == 5:
    if x == high(int):
      discard x + 1
  else:
    raise newException(IndexDefect, "not the target [OverflowDefect]")

proc hsBothDisplaced(p: ref HsBox) =
  ## INT-27c (open): both observers displaced, so nothing in the child sees
  ## the Defect before `rawQuit(1)`.
  if p != nil and p.n == high(int):
    unhandledExceptionHook = nil
    onUnhandledException = nil
    discard p.n + 1

crashForms:
  case crashForm()
  of "hsNilHook": hsNilHook((ref HsBox)(n: high(int)))
  of "hsOwnHookOverflow": hsOwnHookOverflow((ref HsBox)(n: high(int)))
  of "hsAssert": hsAssert((ref HsBox)(n: 5))
  else: discard

suite "INT-27b: a SUT that replaces unhandledExceptionHook while it runs":
  test "the build is a panics build, at walker 640 or later":
    check defined(nimPanics)
    check parseInt(symexWalkerVersion) >= 640

  test "the hook cleared, then the target Defect: confirmed":
    let r = symexFind(hsNilHook, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    check r.soundness.replay == rsConfirmed
    check r.trusted()
    check r.soundness.witnessUnsafe
    check not hostRunnable(r.soundness)
    pinCrashSelf(cellKey(faGeneric, "k9d/tsymex_0016_int27b_hookswap/hsNilHook/tRaisedExn(\"OverflowDefect\")"),
                 "hsNilHook", ceDefect)

  test "the SUT's own hook installed, then the target Defect: confirmed":
    let r = symexFind(hsOwnHookOverflow, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    check r.soundness.replay == rsConfirmed
    check r.soundness.witnessUnsafe
    pinCrashSelf(cellKey(faGeneric, "k9d/tsymex_0016_int27b_hookswap/hsOwnHookOverflow/tRaisedExn(\"OverflowDefect\")"),
                 "hsOwnHookOverflow", ceDefect)

  test "an assertion target after the hook is cleared: confirmed":
    let r = symexFind(hsAssert, tAssertionViolation())
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    check r.soundness.replay == rsConfirmed
    check r.soundness.witnessUnsafe
    pinCrashSelf(cellKey(faGeneric, "k9d/tsymex_0016_int27b_hookswap/hsAssert/tAssertionViolation()"),
                 "hsAssert", ceDefect)

  test "a label hit after the hook is cleared, then a panic: confirmed":
    let r = symexFind(hsLabelThenPanic, tLabel("hs"))
    checkpoint $r.status & " " & $r.soundness
    # k9d-witness: the SUT panics with the hook cleared right after the label, so an in-process native run would end this process; the engine's child replay is asserted below (rsConfirmed)
    check r.status in {sxSat, sxRaised}
    check r.soundness.replay == rsConfirmed

suite "INT-27b twins: no hit unless the target Defect is reported":
  test "another Defect before the target, hook cleared: not confirmed":
    let before = replayExecutions()
    let r = symexFind(hsOtherDefectFirst, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    check r.raisedTypeId == "OverflowDefect"
    check replayExecutions() > before   # the child ran, and panicked
    check r.soundness.replay != rsConfirmed
    check not r.trusted()

  test "both observers displaced (INT-27c, open): not confirmed":
    let r = symexFind(hsBothDisplaced, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.soundness.replay != rsConfirmed
    check not r.trusted()

  test "the report's name is its last bracket; anything else names nothing":
    check unhandledReportName(
      "t.nim(3) f\nError: unhandled exception: x [IndexDefect]\n") ==
      "IndexDefect"
    # A message that carries a bracket of its own: the name is the last one.
    check unhandledReportName(
      "Error: unhandled exception: m [OverflowDefect] [AssertionDefect]\n") ==
      "AssertionDefect"
    # Truncated (the no-stack-trace buffer drops the tail): no name.
    check unhandledReportName("Error: unhandled exception: m [Overfl") == ""
    check unhandledReportName("") == ""
    check unhandledReportName("Error: unhandled exception: m []\n") == ""

  test "a name reaches only the target it names, never a subtype by guess":
    check replayReachedByName(tRaisedExn("OverflowDefect"), "OverflowDefect")
    check not replayReachedByName(tRaisedExn("OverflowDefect"), "IndexDefect")
    check replayReachedByName(tRaisedExn(""), "ValueError")
    check not replayReachedByName(tRaisedExn(""), "")
    check replayReachedByName(tAssertionViolation(), "AssertionDefect")
    check replayReachedByName(tIndexError(), "IndexDefect")
    check replayReachedByName(tFieldDefect(), "FieldDefect")
    check not replayReachedByName(tIndexError(), "MyIndexDefect")
    check not replayReachedByName(tLabel("hs"), "AssertionDefect")
    check not replayReachedByName(tNilAccess(), "NilAccessDefect")
