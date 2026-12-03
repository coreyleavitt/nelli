## RFC-0016 HRV-13c: concolic G1b symbolicates `ckFloat` draws and
## ASCII-alphabet `ckString` draws, and maps a solver model back into the
## `ChoiceNode` the engine replays (the flip model). Every check runs
## through the public `fuzz` entry point with `concolicAssist`: a branch
## only a solver can find is reached (`coverageHits`, `pvConcolic`), and its
## infeasible twin is never claimed (`intendedCovered == 0`).

import std/[unittest, tables]
import nelli
import nelli/concolic
import nelli/choice

proc floatGate(x: float) {.cover.} =
  if x == 1.5e300:
    discard "gate"
  else:
    discard "miss"

proc strGate(s: string) {.cover.} =
  if s == "kq7Z":
    discard "gate"
  else:
    discard "miss"

proc wideStrGate(s: string) {.cover.} =
  if s == "kq7Z":
    discard "gate"
  else:
    discard "miss"

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] == 77777 and p[1] == 33333:
    discard "gate"
  else:
    discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

suite "RFC-0016 HRV-13c parts 1 and 5: a float draw is symbolic and flips":

  test "a solver-only float gate is reached through fuzz":
    let r = run(floats(-1e308, 1e308, allowNan = false), floatGate)
    check r.coverageHits == 2
    check r.stats.provenanceCounts[pvConcolic] > 0
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.drawsSymbolicated > 0

  test "the infeasible twin (the domain excludes the value) claims nothing":
    let r = run(floats(0.0, 10.0, allowNan = false), floatGate)
    check r.coverageHits == 1
    check r.stats.provenanceCounts[pvConcolic] == 0
    check r.stats.concolicYield.intendedCovered == 0

suite "RFC-0016 HRV-13c parts 2 and 5: an ASCII string draw is symbolic and flips":

  test "a solver-only string gate is reached through fuzz":
    let r = run(strings(4, 4), strGate)
    check r.coverageHits == 2
    check r.stats.provenanceCounts[pvConcolic] > 0
    check r.stats.concolicYield.intendedCovered > 0

  test "the infeasible twin (lowercase alphabet, the target has a digit) claims nothing":
    let r = run(strings(intervals([(0x61'i32, 0x7a'i32)]), 4, 4), strGate)
    check r.coverageHits == 1
    check r.stats.provenanceCounts[pvConcolic] == 0
    check r.stats.concolicYield.intendedCovered == 0

  test "a non-ASCII alphabet is not symbolicated (it concretizes, no claim)":
    let r = run(strings(intervals([(0x30'i32, 0x7a'i32), (0x3b1'i32, 0x3c9'i32)]), 4, 4),
                wideStrGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.unsupportedDrawKinds > 0
    check r.stats.concolicYield.intendedCovered == 0

suite "RFC-0016 HRV-13d (open, pinned by name): a compound param is not bound from its draws":

  test "a tuple param concretizes and no flip over it is claimed":
    let r = run(map(integers(0, 100000), integers(0, 100000)), pairGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.paramsConcretized > 0
    check r.stats.concolicYield.intendedCovered == 0
