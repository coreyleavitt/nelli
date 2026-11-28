## RFC-0016 INT-15. `setControlCHook` is a runtime hook the host can set, and
## a re-executed replay child starts without it. `putHostHooks` declined for
## six hooks and not this one, so the replay ran the SUT under a Ctrl-C
## disposition the host's own run does not have.
##
## The re-exec path (Windows; Linux under `-d:nelliReplayReexec`, this file's
## `_reexec` twin) declines, naming the hook, while the host's handler is not
## the one the runtime installed. A fork child copies the host's handler, so
## the fork path replays and confirms. `unsetControlCHook` restores the
## runtime's own handler, after which nothing is set and the replay runs.
import std/[unittest, strutils, options]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/errorkind
import nelli/smt/replayproc
import nelli/smt/canonicalize
from nelli/smt/runtime import hostAdmission
import ./s8cu_helpers except show

var gG: int         # never written: a path past its read is a replay candidate

proc ctrlC() {.noconv.} = discard

proc sutCtrlC(v: int) =
  symexAssume(v == 3)
  if gG == 0: symexTarget("hit")

suite "INT-15: a Ctrl-C handler the host set":
  test "no handler set: the replay runs":
    if hostAdmission().isSome:
      skipUnadmitted()
    else:
      let r = replayWitness(sutCtrlC, (3,), tLabel("hit"), {})
      checkpoint r.detail
      check r.outcome == roConfirmed

  test "a handler set declines a re-executed replay, naming the hook":
    if hostAdmission().isSome:
      skipUnadmitted()
    else:
      setControlCHook(ctrlC)
      let r = replayWitness(sutCtrlC, (3,), tLabel("hit"), {})
      let found = symexFind(sutCtrlC, tLabel("hit"))
      when replayReexecs:
        pinDecline(sutCtrlC, cellKey(axBuild, "replay/hostHook/setControlCHook"),
                   feGlobalHavoc, tLabel("hit"))
      unsetControlCHook()
      checkpoint r.detail
      when replayReexecs:
        check r.outcome == roDeclined
        check "`setControlCHook`, a runtime hook the host set" in r.detail
        check not found.trusted
      else:
        check r.outcome == roConfirmed
        check found.trusted

  test "the handler unset: the replay runs again":
    if hostAdmission().isSome:
      skipUnadmitted()
    else:
      setControlCHook(ctrlC)
      unsetControlCHook()
      let r = replayWitness(sutCtrlC, (3,), tLabel("hit"), {})
      checkpoint r.detail
      check r.outcome == roConfirmed

suite "INT-15: the walker's version floor":
  test "REPLAY-3 is at walker 509 or later":
    check parseInt(symexWalkerVersion) >= 509
