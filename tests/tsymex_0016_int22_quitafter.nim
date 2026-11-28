## RFC-0016 INT-22 -- `assertCoveredBy` runs the winner's witness in a child.
##
## A clean, faithful winner is never replayed (D-0016-2), so nothing learns
## that its witness ends the process after the target. `assertCoveredBy` used
## to splat it into the host, where `quit(0)` ended the test process with rc 0
## and every later test silently did not run. The splat now runs in the replay
## child (fork on POSIX, re-exec on Windows and under `-d:nelliReplayReexec`,
## which `tsymex_0016_int22_quitafter_reexec` builds this same file under).
## A witness that ends the child, or runs past the replay bound, fails the
## call with a named `SymexCoverageDefect`; the verdict itself is unchanged.
import std/[unittest, strutils, os]
import nelli/symex

proc quitAfter(k: int) =
  if k == 5:
    symexTarget("hit")
    quit(0)

proc hangAfter(k: int) =
  if k == 5:
    symexTarget("hit")
    sleep(120_000)

proc returnsAfter(k: int) =
  if k == 5:
    symexTarget("hit")

const hangSettings = block:
  var s = defaultSymexSettings()
  s.replayTimeoutMs = 1500
  s

var survivors = 0

suite "INT-22: the splat runs in a child":

  test "a witness that quits after the target fails the call, not the host":
    var msg = ""
    try:
      discard assertCoveredBy(quitAfter, tLabel("hit"))
    except SymexCoverageDefect as e:
      msg = e.msg
    check "ends the process" in msg
    check "after reaching the target" in msg
    check "exit" in msg
    inc survivors   # this line runs: the host was not ended

  test "a witness that runs past the replay bound fails naming the timeout":
    var msg = ""
    try:
      discard assertCoveredBy(hangAfter, tLabel("hit"), nil, hangSettings)
    except SymexCoverageDefect as e:
      msg = e.msg
    check "timed out" in msg
    check "replayTimeoutMs" in msg
    inc survivors

  test "control: a witness that returns normally still covers the target":
    let f = assertCoveredBy(returnsAfter, tLabel("hit"))
    check f.covered
    inc survivors

  test "the suite ran every test above":
    check survivors == 3
