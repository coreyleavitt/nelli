## RFC-0016 WIN-F3a (step b). The `O<n>\n<payload>` record of a replay
## child's report, end to end: the observer behind `{.symexOpaque.}` records
## the opaque calls the SUT makes in the child (and only there), the child
## writes whole samples under what is left of `replayReportCap`, and the host
## reads them back from `ReplayChild.observations` and decodes them.
## `tsymex_0016_win_f3a_wire_reexec` runs it on the re-execution path.
import std/[unittest, strutils]
import nelli/symex
import nelli/engine/opaque_observe
import nelli/smt/replayproc
from nelli/smt/canonicalize import symexWalkerVersion

type Box = ref object
  v: int

proc ext(b: Box) {.symexOpaque.} =
  b.v = 7
proc bump(b: Box; k: int) {.symexOpaque.} =
  if k < 0: raise newException(ValueError, "neg")
  b.v += k

proc runMode(mode: string): ReplayReport =
  let b = Box(v: 0)
  case mode
  of "one": ext(b)
  of "raise":
    try: bump(b, -1)
    except ValueError: discard
  of "flood":
    for i in 0 ..< 5000: bump(b, 1)
  else: discard
  ReplayReport(bound: true)

when replayReexecs:
  proc childRun(payload: string): ReplayReport {.nimcall.} =
    runMode(if payload.len > 8: payload[8 .. ^1] else: "")
  let registered {.used.} = replayChildEntry("f3a-wire-site", childRun)

proc runChild(mode: string): ReplayChild =
  when replayForks:
    let m = mode
    runReplayForked(proc (): ReplayReport {.closure, gcsafe.} =
      {.cast(gcsafe).}:
        runMode(m), 30_000)
  else:
    runReplayReexec("f3a-wire-site", newString(8) & mode, 30_000)

suite "WIN-F3a wire":
  test "the host observes nothing":
    ext(Box(v: 0))
    check opaqueSamples.len == 0

  test "the report budget is what the cap leaves":
    check replayObservationBudget < replayReportCap
    check replayObservationBudget == replayReportCap - 1 - 1 - 2 - 6

  test "an opaque call in the child is reported, decoded on the host":
    let c = runChild("one")
    check c.ending == reFinished
    let ss = opaqueDecode(c.observations)
    check ss.len == 1
    if ss.len == 1:
      check ss[0].callee == "ext"
      check ss[0].raised == ""
      check (arg: 0, field: "v", val: 0'i64) in ss[0].ins
      check (arg: 0, field: "v", val: 7'i64) in ss[0].outs

  test "a raising call is reported with its type and no outs":
    let c = runChild("raise")
    check c.ending == reFinished
    let ss = opaqueDecode(c.observations)
    check ss.len == 1
    if ss.len == 1:
      check ss[0].callee == "bump"
      check ss[0].raised == "ValueError"
      check ss[0].outs.len == 0
      check (arg: 1, field: "", val: -1'i64) in ss[0].ins

  test "no opaque call, no record":
    let c = runChild("none")
    check c.ending == reFinished
    check c.observations == ""

  test "a flood keeps whole samples under the cap and the report stands":
    let c = runChild("flood")
    check c.ending == reFinished
    check c.observations.len > 0
    check c.observations.len <= replayObservationBudget
    check c.observations.endsWith("\n")
    let ss = opaqueDecode(c.observations)
    check ss.len == c.observations.count('\n')
    check ss.len < 5000

  test "decode drops a line that does not parse, never the rest":
    let ss = opaqueDecode("a\t\t0:v=1\t0:v=2\nbad line\nb\tE\t\t\n")
    check ss.len == 2
    check ss[0].callee == "a"
    check ss[1].raised == "E"

  test "walker floor":
    check parseInt(symexWalkerVersion) >= 1000
