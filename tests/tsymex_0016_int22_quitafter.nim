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
import std/[unittest, strutils, os, options, sequtils, sets, exitprocs]
import nelli/symex
import nelli/smt/types
import nelli/smt/errorkind
from nelli/smt/runtime import hostAdmission
import ./s8cu_helpers except show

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

type NilBox = object
  n: int

proc nilAfter(p: ref NilBox) =
  if p.n == 7:
    symexTarget("hit")

## A child of this binary (`pinCrashSelf`'s forms) runs one call whose witness
## ends the process, so the test that observes how it ends is not itself ended.
const childIsFresh = defined(windows) or defined(nelliReplayReexec)
const nativePrefix = "NATIVE_HITS:"

proc scenario(name: string) =
  try:
    case name
    of "lambda":
      discard assertCoveredBy(quitAfter, tLabel("hit"),
                              proc (k: int) = quitAfter(k))
    of "nilaccess":
      discard assertCoveredBy(nilAfter, tNilAccess(),
                              proc (p: ref NilBox) = quit(0))
    else: discard
  except SymexCoverageDefect as e:
    echo "DEFECT: ", e.msg
    quit(3)
  echo "SURVIVED"
  quit(0)

crashForms:
  let f = crashForm()
  if f.startsWith("quitAfter:"):
    # the native run of the witness: `quitAfter` ends this child, so the
    # markers it reached are written as it ends
    addExitProc(proc () {.noconv.} =
      echo nativePrefix & toSeq(symexCaptureEnd()).join(","))
    symexCaptureBegin()
    quitAfter(parseInt(f["quitAfter:".len .. ^1]))
  else:
    scenario(f)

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

  test "a lambda testFn whose body quits after the target":
    when childIsFresh:
      # No fork: a re-exec child cannot run an unnamed routine, so the splat
      # is the host's, under the exit guard.
      let r = runCrashForm("lambda")
      check r.rc != 0
      check r.rc != 3
      check "SURVIVED" notin r.output
      check "ended the process that ran it in this process" in r.output
      check "witness" in r.output
      check "tsymex_0016_int22_quitafter" in r.output  # the call site
    else:
      var msg = ""
      try:
        discard assertCoveredBy(quitAfter, tLabel("hit"),
                                proc (k: int) = quitAfter(k))
      except SymexCoverageDefect as e:
        msg = e.msg
      check "ends the process" in msg
      check "exit" in msg
    inc survivors

  test "a target no child runs (tNilAccess) is refused before any splat":
    # A nil-access witness is `witnessUnsafe`, so `assertCoveredBy` never
    # runs it, in a child or here: a `testFn` that would quit never runs.
    let r = runCrashForm("nilaccess")
    check r.rc == 3
    check "SURVIVED" notin r.output
    check "not run in this process" in r.output
    inc survivors

  test "the verdict the quitAfter pins rely on is recorded":
    if hostAdmission().isSome:
      skipUnadmitted()
    else:
      # `pinExact` runs the witness in this process, which `quit` would end:
      # the same judgement, with the native run in a child of this binary.
      let res = symexFind(quitAfter, tLabel("hit"))
      # k9d-witness: replayed natively by pinJudge(res, ...) below, in a child (runCrashForm); pinFind refuses a SUT that quits, which would end this process
      check res.status == sxSat
      check res.trusted
      proc runW(w: typeof(res.witness)): NativeRun =
        let r = runCrashForm("quitAfter:" & $w[0])
        for l in r.output.splitLines():
          if l.startsWith(nativePrefix):
            for h in l[nativePrefix.len .. ^1].split(','):
              if h.len > 0: result.hits.incl h
      proc runD(vals: seq[int]; hit: proc (n: NativeRun): bool): string = ""
      discard pinJudge(res, cellKey(faGeneric,
                 "k9d/tsymex_0016_int22_quitafter/quitAfter/tLabel(\"hit\")"),
        tLabel("hit"), Domain[int](values: @[], exhaustive: false),
        instantiationInfo().filename, runW, runD)
    inc survivors

  test "the suite ran every test above":
    check survivors == 6
