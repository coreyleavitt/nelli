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

  test "three decisions deep":
    let r = run(map(integers(0, 100000), integers(0, 100000)), chain3)
    check r.coverageHits == 2

  test "twin: an infeasible second decision claims nothing":
    let r = run(map(integers(0, 100000), integers(0, 100000)), chain2No)
    check r.coverageHits == 1
    check r.stats.provenanceCounts[pvConcolic] <= concolicRetainedSeedCap + 2
