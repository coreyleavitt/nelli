## RFC-0016 HRV-13h (slice 114g): an identical flip is solved once.
##
## The float infeasible twin of `tsymex_0016_hrv13h_mappedvar_kinds` re-solved
## the same flip of the same trace on every stalled iteration (58 times, three
## solver checks each, 329 s). The assist's bridge now remembers a flip's
## result by (trace, target) and answers a repeat from it. The solves are
## bounded by a step limit, not a clock, so the same flip gets the same
## verdict; a result is remembered only when no wall-clock limit could have
## shaped it. The bounds here are the requirement itself: how many solver
## checks ran, not how long they took.

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/int128
import nelli/symex

proc gateNo(x: int) {.cover.} =
  if x == 250000: discard "gate"
  else: discard "miss"

proc two(x: int) {.cover.} =
  if x > 5:
    if x == 250000: discard "gate"
    else: discard "miss"
  else: discard "low"

proc tr(v: int): seq[ChoiceNode] = @[integerChoice(v, 0, 100000, 0)]

proc attempts(y: ConcolicYield): int =
  for o in ConcolicFlipOutcome: result += y.flip.byOutcome[o]

suite "HRV-13h flip memo: a repeated flip is solved once":
  test "an infeasible flip repeated three times runs one solve":
    let assist = concolicAssist(integers(0, 100000), gateNo)
    let a = assist.bridge(tr(50), 0).flip
    let b = assist.bridge(tr(50), 0).flip
    let c = assist.bridge(tr(50), 0).flip
    check a.flipCounters.solvesRun >= 1
    check a.flipCounters.memoHits == 0
    check b.flipCounters.solvesRun == 0
    check c.flipCounters.solvesRun == 0
    check b.flipCounters.memoHits == 1
    check c.flipCounters.memoHits == 1
    check b.outcome == a.outcome
    check c.outcome == a.outcome

  test "a repeat answers exactly what the first did, and still counts":
    let assist = concolicAssist(integers(0, 100000), two)
    let a = assist.bridge(tr(50), 1).flip
    let b = assist.bridge(tr(50), 1).flip
    check a.flipCounters.solvesRun >= 1
    check b.flipCounters.solvesRun == 0
    check b.flipCounters.memoHits == 1
    check b.outcome == a.outcome
    check b.coverage == a.coverage
    check b.materialized == a.materialized
    check b.replayPath == a.replayPath
    check b.flipCounters.relaxationAttemptsUsed == a.flipCounters.relaxationAttemptsUsed
    # the attempt is counted in the outcome tallies, as without the memo
    check b.flipCounters.byOutcome[b.outcome] == 1
    check b.flipCounters.byCoverage[b.coverage] == 1

  test "another target of the same trace is its own flip":
    let assist = concolicAssist(integers(0, 100000), two)
    let t0 = assist.bridge(tr(50), 0).flip
    let t1 = assist.bridge(tr(50), 1).flip
    check t0.flipCounters.memoHits == 0
    check t1.flipCounters.memoHits == 0
    check t1.flipCounters.solvesRun >= 1
    check t0.outcome != t1.outcome

  test "another trace of the same target is its own flip":
    let assist = concolicAssist(integers(0, 100000), two)
    let hi = assist.bridge(tr(50), 1).flip
    let lo = assist.bridge(tr(3), 1).flip   # x <= 5: no second decision to flip
    check hi.flipCounters.memoHits == 0
    check lo.flipCounters.memoHits == 0
    check lo.outcome == cfoUnmodelable
    check hi.outcome != lo.outcome

suite "HRV-13h flip memo: a campaign re-solves nothing it already solved":
  test "an infeasible gate under a stalled campaign":
    let assist = concolicAssist(integers(0, 100000), gateNo)
    var frontier = newCoverageFrontier()
    let r = fuzz(integers(0, 100000), inProcessTarget(gateNo), frontier,
                 FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)
    let y = r.stats.concolicYield
    echo "FLIPMEMO attempts=", attempts(y), " solvesRun=", y.flip.solvesRun,
         " memoHits=", y.flip.memoHits
    check attempts(y) >= 3
    check y.flip.memoHits >= 1
    # every attempt that was not a hit solved its flip once (two checks:
    # the exact one and one relaxation, as the unmemoized run did per attempt)
    check y.flip.solvesRun == 2 * (attempts(y) - y.flip.memoHits)
    check y.intendedCovered == 0

# A `typed` template parameter is checked once and its tree pasted at every use
# of the parameter, so one `concolicAssist(...)` call is instantiated three
# times here, and the three instantiations share the symbols the macro
# generated. `tsymex_0016_hrv13d_concolic_compound` reads `run(...)` this way
# (`reached` / `claimsNothing` name their parameter three times).
proc campaign(a: ConcolicAssist): int =
  var frontier = newCoverageFrontier()
  let r = fuzz(integers(0, 100000), inProcessTarget(gateNo), frontier,
               FuzzSettings(seed: 42'u64, maxIterations: 60), assist = a)
  r.stats.concolicYield.flip.memoHits

template threeCampaigns(a: ConcolicAssist): seq[int] =
  @[campaign(a), campaign(a), campaign(a)]

suite "HRV-13h flip memo: the memo lives as long as the bridge":
  test "an assist expression instantiated three times answers from its memo each time":
    # The memo was a `var` of the block the macro generated. The bridge
    # outlived that block, whose end destroyed the memo: the next campaign
    # read a freed `keys` seq (AddressSanitizer: heap-use-after-free in
    # `find` under `memoLookup`; without it a crash, or a wrong seq copy).
    let hits = threeCampaigns(concolicAssist(integers(0, 100000), gateNo))
    check hits.len == 3
    for h in hits: check h >= 1
