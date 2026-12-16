## RFC-0016 HRV-13e item 4: a flip that satisfies a solver-only decision is
## kept as a seed, so a chain of such decisions is reached. `p[0] == 77777 and
## p[1] == 33333` flips its first decision to a trace that adds no coverage (the
## gate is the second decision); without retention that trace is dropped and
## the second decision is never offered a trace that passes the first. The
## criterion (a solver-verified flip whose replay path no retained flip took)
## and its bound (`concolicRetainedSeedCap`) are pinned here; the refuting
## twins are a chain whose second decision is infeasible and a flip whose
## target is not the decision that was reached.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/fuzz
import nelli/choice

proc chain2(p: (int, int)) {.cover.} =
  if p[0] == 77777 and p[1] == 33333:
    discard "gate"
  else:
    discard "miss"

proc chain2No(p: (int, int)) {.cover.} =
  if p[0] == 77777 and p[1] == 150000:     # outside the draw's domain
    discard "gate"
  else:
    discard "miss"

proc chain3(p: (int, int)) {.cover.} =
  if p[0] == 77777 and p[1] == 33333 and p[0] + p[1] == 111110:
    discard "gate"
  else:
    discard "miss"

template run(strat, prop: untyped; iters = 60): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: iters), assist = assist)

suite "RFC-0016 HRV-13e item 4: seed retention":
  test "the bound":
    check concolicRetainedSeedCap == 16

  test "two solver-only decisions in a chain are reached":
    let r = run(map(integers(0, 100000), integers(0, 100000)), chain2)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.provenanceCounts[pvConcolic] > 0
    check r.stats.provenanceCounts[pvConcolic] <= concolicRetainedSeedCap + 2

  test "a retained flip is counted under pvConcolicRetained, not pvConcolic":
    ## `pvConcolic` is coverage the solver earned; a retained seed earned
    ## none, so it is attributed apart.
    let r = run(map(integers(0, 100000), integers(0, 100000)), chain2)
    let retained = r.stats.concolicYield.admitOutcomes[caoRetained]
    check retained > 0
    check r.stats.provenanceCounts[pvConcolicRetained] == retained
    check r.stats.provenanceCounts[pvConcolic] ==
      r.stats.concolicYield.admitOutcomes[caoAdmitted]

  test "three decisions deep":
    let r = run(map(integers(0, 100000), integers(0, 100000)), chain3)
    check r.coverageHits == 2

  test "twin: an infeasible second decision claims nothing":
    let r = run(map(integers(0, 100000), integers(0, 100000)), chain2No)
    check r.coverageHits == 1
    check r.stats.provenanceCounts[pvConcolic] <= concolicRetainedSeedCap + 2

suite "RFC-0016 HRV-13e item 4: retention is its own outcome":
  ## Retention neither changes the admission verdict nor bypasses re-verify.
  proc gate(): Target[int] =
    Target[int](run: proc(x: int): Observation[int] =
      Observation[int](verdict: vOk, coverage: Coverage(counters: @[1'u8, 0'u8])))

  template stalledOrch(o: untyped; reVerifyOn: bool; fresh: untyped) =
    ## A template, not a proc: the orchestrator holds the frontier by
    ## address, so it must live in the test's own frame.
    let bridge = proc(trace: ChoiceSeq; i: int): ConcolicBridgeResult =
      if i == 0:
        ConcolicBridgeResult(flip: oneShotFlip(cfoSolvedExact, ccoIntendedCovered,
                             materialized = @[integerChoice(7, 0, 10, 0)],
                             bound = @[cscInt(7)]))
      else:
        ConcolicBridgeResult(flip: oneShotFlip(cfoUnmodelable, ccoNotApplicable))
    var frontier = newCoverageFrontier()
    let o = newOrchestrator(integers(0, 10), gate(), frontier, concolicBridge = bridge,
                            spawnFreshWorker = fresh,
                            policy = orchestratorPolicy(reVerify = reVerifyOn, stallRounds = 2))
    # Stall the shared frontier directly: under re-verify an uninteresting
    # candidate never reaches the frontier fold, so it would not age it.
    for i in 0 ..< 4:
      discard frontier.admit(Coverage(counters: @[1'u8, 0'u8]))

  test "retained: admission verdict and R28 reason unchanged, own outcome counted":
    stalledOrch(o, false, nil)
    let r = tryConcolicBridge(o, @[integerChoice(0, 0, 10, 0)])
    # The bridge fired and solved a flip; otherwise nothing below means anything.
    check concolicYield(o).flip.byOutcome[cfoSolvedExact] > 0
    check not r.ar.admitted
    check r.retained
    check concolicSeedsRetained(o) == 1
    check concolicYield(o).admitOutcomes[caoSupersededByRace] == 1
    check concolicYield(o).admitOutcomes[caoRetained] == 1
    check concolicYield(o).admitOutcomes[caoAdmitted] == 0

  test "re-verify rejecting the seed means it is not retained":
    let pristine = proc(): Worker[int] =
      newWorker(proc(input: ChoiceSeq): Observation[int] =
        Observation[int](verdict: vOk, coverage: Coverage(counters: @[])))
    stalledOrch(o, true, pristine)
    let r = tryConcolicBridge(o, @[integerChoice(0, 0, 10, 0)])
    # The bridge fired and solved a flip; otherwise nothing below means anything.
    check concolicYield(o).flip.byOutcome[cfoSolvedExact] > 0
    check not r.ar.admitted
    check not r.retained
    check concolicSeedsRetained(o) == 0
    check concolicYield(o).admitOutcomes[caoSupersededByRace] == 1
    check concolicYield(o).admitOutcomes[caoRetained] == 0

  test "re-verify confirming the seed's coverage retains it, verdict still not admitted":
    let faithful = proc(): Worker[int] =
      newWorker(proc(input: ChoiceSeq): Observation[int] =
        Observation[int](verdict: vOk, coverage: Coverage(counters: @[1'u8, 0'u8])))
    stalledOrch(o, true, faithful)
    let r = tryConcolicBridge(o, @[integerChoice(0, 0, 10, 0)])
    # The bridge fired and solved a flip; otherwise nothing below means anything.
    check concolicYield(o).flip.byOutcome[cfoSolvedExact] > 0
    check not r.ar.admitted
    check r.retained
    check concolicYield(o).admitOutcomes[caoRetained] == 1
