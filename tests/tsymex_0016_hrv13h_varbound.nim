## RFC-0016 HRV-13h: a `var`-bound strategy binds from its initializer, and the
## claim is confirmed against the value the native run received. A `var` may be
## reassigned between its initializer and the run, so the layout read from the
## initializer is a hypothesis: the binding states the value it bound for the
## materialized seed (the same draw walk that builds the symbolic value), the
## native run of that seed carries the value the property got, and an intended
## claim survives only when the two are equal. A missing native value is no
## confirmation.

import std/[unittest, strutils, options]
import nelli
import nelli/concolic
import nelli/fuzz
import nelli/choice
import nelli/symex

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

# Never reassigned.
var varPair = map(integers(0, 100000), integers(0, 100000))
let letPair = map(integers(0, 100000), integers(0, 100000))

# (i) Reassigned to the same product with its components swapped by a map: the
# draws are the same, the value is not.
var swapPair = map(integers(0, 100000), integers(0, 100000))
swapPair = map(integers(0, 100000), integers(0, 100000)).map(
  proc(p: (int, int)): (int, int) = (p[1], p[0]))

# (ii) Reassigned to a narrower product.
var narrowPair = map(integers(0, 100000), integers(0, 100000))
narrowPair = map(integers(0, 10), integers(0, 10))

# (iii) Reassigned to the same product behind an opaque filter (a closure the
# walker cannot read) that rejects every gate value: the native replay rejects
# the solved seed, and the claim must still be nothing.
proc diffNeOf(k: int): proc(p: (int, int)): bool =
  (proc(p: (int, int)): bool = p[0] - p[1] != k)
let opaqueDiffNe = diffNeOf(77777)
var filtPair = map(integers(0, 100000), integers(0, 100000))
filtPair = map(integers(0, 100000), integers(0, 100000)).filter(opaqueDiffNe)

suite "HRV-13h var-bound: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "HRV-13h var-bound: a var is bound and its claim confirmed":
  test "a var never reassigned binds from its initializer, as its let twin":
    let a = run(varPair, pairGate)
    check a.coverageHits == 2
    check a.stats.concolicYield.intendedCovered > 0
    check a.stats.concolicYield.paramsConcretized == 0
    let b = run(letPair, pairGate)
    check b.coverageHits == 2
    check b.stats.concolicYield.intendedCovered > 0

  test "a var reassigned to the same draws with a swapped value claims nothing":
    let r = run(swapPair, pairGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

  test "a var reassigned to a narrower product claims nothing":
    let r = run(narrowPair, pairGate)
    check r.stats.concolicYield.intendedCovered == 0

  test "a var reassigned behind a filter that rejects the solved value claims nothing":
    let r = run(filtPair, pairGate)
    check r.stats.concolicYield.intendedCovered == 0

# The confirmation rule on the bridge itself. An in-process run always carries
# a native value, so the "no native value" arm is driven through a worker that
# reports none, which is what a process worker does (its value lives in the
# child). Mutation A (a missing native value counts as confirmed) turns the
# first test red; the second is the positive control for the same stub.
proc stubOrch(frontier: var CoverageFrontier; native: Option[seq[ConcolicScalar]];
              bound: seq[ConcolicScalar]; known: bool): Orchestrator[int] =
  let worker = newWorker(proc(input: ChoiceSeq): Observation[int] =
    Observation[int](verdict: vOk, coverage: Coverage(counters: @[1'u8, 1'u8]),
                     nativeValue: native))
  let bridge = proc(trace: ChoiceSeq; targetBranchIndex: int): ConcolicBridgeResult =
    var f = oneShotFlip(cfoSolvedExact, ccoIntendedCovered,
                        materialized = @[integerChoice(1, 0, 10, 0)])
    f.confirmNative = true
    f.boundKnown = known
    f.boundValue = bound
    ConcolicBridgeResult(flip: f)
  result = newOrchestrator(worker, frontier,
                           orchestratorPolicy(stallRounds = 1),
                           concolicBridge = bridge)

suite "HRV-13h var-bound: the native-confirmation rule":
  test "a var claim with no native value is demoted":
    var frontier = newCoverageFrontier()
    let o = stubOrch(frontier, none(seq[ConcolicScalar]), @[cscInt(1)], true)
    discard admit(o, @[], o.run(@[integerChoice(0, 0, 10, 0)]))
    discard admit(o, @[], o.run(@[integerChoice(0, 0, 10, 0)]))   # no gain: stalled
    check frontier.stalled(1)
    discard tryConcolicBridge(o, @[integerChoice(0, 0, 10, 0)])
    check concolicYield(o).intendedCovered == 0
    check concolicYield(o).unrelatedCoverage > 0

  test "control: the same claim with an equal native value stands":
    var frontier = newCoverageFrontier()
    let o = stubOrch(frontier, some(@[cscInt(1)]), @[cscInt(1)], true)
    discard admit(o, @[], o.run(@[integerChoice(0, 0, 10, 0)]))
    discard admit(o, @[], o.run(@[integerChoice(0, 0, 10, 0)]))   # no gain: stalled
    check frontier.stalled(1)
    discard tryConcolicBridge(o, @[integerChoice(0, 0, 10, 0)])
    check concolicYield(o).intendedCovered == 1

  test "control: an unequal native value demotes":
    var frontier = newCoverageFrontier()
    let o = stubOrch(frontier, some(@[cscInt(2)]), @[cscInt(1)], true)
    discard admit(o, @[], o.run(@[integerChoice(0, 0, 10, 0)]))
    discard admit(o, @[], o.run(@[integerChoice(0, 0, 10, 0)]))   # no gain: stalled
    check frontier.stalled(1)
    discard tryConcolicBridge(o, @[integerChoice(0, 0, 10, 0)])
    check concolicYield(o).intendedCovered == 0
