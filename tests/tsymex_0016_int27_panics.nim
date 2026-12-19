## RFC-0016 INT-27 under `--panics:on` (`.nim.cfg`). A Defect there is not
## catchable: Nim ends the process at its raise. Replay used to decline every
## target in such a build (`replayInScope`), a rule from RFC-0005 S10, when the
## replay ran in the host. Since S8ct it runs in a child, whose ending is the
## child's own, so the rule only cost precision: every lossy clean winner was
## `rsUnconfirmed` and never `trusted()`. Now the child runs, a label is
## reported as it is hit, and a Defect that ends the child is classified at its
## raise (`replayPanicHook`, Nim's `unhandledExceptionHook`), before the
## process ends.
from ./s8cu_helpers import crashForms, crashForm, pinCrashSelf, pinFind,
  cellKey, faGeneric, ceDefect
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/replayproc
import nelli/smt/replayresult

type
  I27Dist = object
    x: int
    ys: seq[(int, int)]   # no heap cell holds this: the witness is lossy
  I27Box = object
    n: int
    s: I27Dist

proc lossyLabel(p: ref I27Box) =
  ## A clean path to a label, with a witness that renders lossily.
  if p != nil and p.n == 7:
    symexTarget("hit")

proc lossyOverflow(p: ref I27Box) =
  ## A clean crash claim (a Defect ends the process under panics), lossy.
  if p != nil and p.n == high(int):
    discard p.n + 1

proc lossyAssert(p: ref I27Box) =
  if p != nil and p.n == 5:
    assert p.n != 5

proc lossyNil(p: ref I27Box): int =
  ## A nil dereference: natively a SIGSEGV, not a Defect, so its replay is
  ## out of scope in every build (RFC-0005 S8k). The twin that stays
  ## unconfirmed.
  if p == nil:
    result = p.n

proc lossyOwnHook(p: ref I27Box) =
  ## INT-27b: the SUT replaces `unhandledExceptionHook` while it runs, so the
  ## replay's is gone when the Defect is raised; the report still reaches it.
  if p != nil and p.n == high(int):
    unhandledExceptionHook = nil
    discard p.n + 1

var i27FreshGlobal = false
proc i27FreshFalse(a: bool): bool {.inline.} = i27FreshGlobal and (a or not a)

proc candidateOverflow(a: bool; x: int) =
  ## `i27FreshFalse` is a fresh symbol to the walker: the overflow is a crash
  ## claim on an `scSpurious` path, a candidate the replay settles.
  let o = i27FreshFalse(a)
  if not o and x == high(int):
    discard x + 1

crashForms:
  case crashForm()
  of "lossyOverflow": lossyOverflow((ref I27Box)(n: high(int)))
  of "lossyAssert": lossyAssert((ref I27Box)(n: 5))
  of "candidateOverflow": candidateOverflow(false, high(int))
  else: discard

suite "INT-27: replay runs under --panics:on":
  test "the build is a panics build, at walker 629 or later":
    check defined(nimPanics)
    check parseInt(symexWalkerVersion) >= 629

  test "every Defect target is in replay scope; a nil dereference is not":
    check replayInScope(tLabel("hit"))
    check replayInScope(tAssertionViolation())
    check replayInScope(tRaisedExn("OverflowDefect"))
    check not replayInScope(tRaisedExn("NilAccessDefect"))
    check not replayInScope(tNilAccess())

  test "a lossy clean label winner is confirmed and trusted":
    let before = replayExecutions()
    # `pinFind`: the claim is also run natively on its witness (a label, so
    # in this process; nothing on its path raises).
    let r = pinFind(lossyLabel, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.trusted()
    check not r.soundness.witnessUnsafe
    check hostRunnable(r.soundness)
    check replayExecutions() > before

  test "a lossy Defect claim is confirmed at its raise, and stays unsafe":
    let r = symexFind(lossyOverflow, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    check r.soundness.replay == rsConfirmed
    check r.trusted()
    # The child the replay ran ended at the raise: no host may run it.
    check r.soundness.witnessUnsafe
    check not hostRunnable(r.soundness)
    pinCrashSelf(cellKey(faGeneric, "k9d/tsymex_0016_int27_panics/lossyOverflow/tRaisedExn(\"OverflowDefect\")"),
                 "lossyOverflow", ceDefect)

  test "an auto-discovered lossy assertion claim is confirmed, cold and warm":
    let db = inMemoryDatabase()
    let cold = symexFindAllWitnesses(lossyAssert, db)
    check cold.len == 1
    checkpoint $cold[0].status & " " & $cold[0].soundness
    check cold[0].status == sfRaised
    check cold[0].soundness.replay == rsConfirmed
    check cold[0].soundness.witnessUnsafe
    check not hostRunnable(cold[0].soundness)
    let warm = symexFindAllWitnesses(lossyAssert, db)
    check warm.len == 1
    check warm[0].fromCache
    check warm[0].soundness.replay == rsConfirmed
    check warm[0].soundness.witnessUnsafe
    pinCrashSelf(cellKey(faGeneric, "k9d/tsymex_0016_int27_panics/lossyAssert/tAssertionViolation()"),
                 "lossyAssert", ceDefect)

  test "an scSpurious crash candidate is settled into an unsafe claim":
    let r = symexFind(candidateOverflow, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    # K9d-gN: the path reads `i27FreshGlobal`'s entry value, so the confirmation
    # is ambient, not trusted.
    check r.soundness.replay == rsAmbient
    check not r.trusted()
    check scSpurious in r.soundness.pathTaint
    check r.soundness.witnessUnsafe
    check not hostRunnable(r.soundness)
    pinCrashSelf(cellKey(faGeneric, "k9d/tsymex_0016_int27_panics/candidateOverflow/tRaisedExn(\"OverflowDefect\")"),
                 "candidateOverflow", ceDefect)

suite "INT-27 twins: a replay that cannot observe the target stays unconfirmed":
  test "a lossy nil-dereference claim is not replayed, so not trusted":
    let before = replayExecutions()
    let r = symexFind(lossyNil, tRaisedExn("NilAccessDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    check r.soundness.replay == rsUnconfirmed
    check not r.trusted()
    check replayExecutions() == before

  test "a child that ends before reaching the target confirms nothing":
    # What a panic before the target looks like to the host: the child
    # exited (`rawQuit(1)`) with no hit written.
    let crashed = replayResultOf(ReplayChild(ending: reExited, code: 1,
                                             bound: true), lossy = true)
    check crashed.outcome == roCrashed
    check crashed.replayStatus != rsConfirmed
    # The same ending after the hook wrote the hit: reached is reached.
    let reached = replayResultOf(ReplayChild(ending: reExited, code: 1,
                                             reached: true, bound: true),
                                 lossy = true)
    check reached.outcome == roConfirmed
    check reached.endsChild

suite "INT-27b: a SUT that replaces the hook while it runs":
  test "its Defect claim is confirmed from the report, and stays unsafe":
    # The replay's `unhandledExceptionHook` is gone at the raise; Nim then
    # hands the report to `onUnhandledException` (`replayPanicReport`), which
    # classifies the Defect by its name (`tsymex_0016_int27b_hookswap`).
    let r = symexFind(lossyOwnHook, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & $r.soundness
    check r.status == sxRaised
    check r.soundness.replay == rsConfirmed
    check r.soundness.witnessUnsafe
    check r.trusted()
