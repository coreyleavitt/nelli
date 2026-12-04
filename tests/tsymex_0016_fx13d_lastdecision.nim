## RFC-0016 FX-13d: a concolic flip reports when its target is the trace's
## last decision (`noLaterDecision`), and the fuzzer's bounded attempt loop
## (`tryConcolicBridge`) stops there instead of re-collecting the trace once
## per remaining index, each a certain `cfoUnmodelable`. A campaign over a
## two-decision property spent three quarters of its collects on those
## indices (348 of 464 flips in the `bytes()` twin below), which put
## `tsymex_0016_hrv13d_concolic_compound` (ten such campaigns, 600-720 s)
## past the 900 s bound on a loaded host. The campaign pin is a count, so a
## regression fails here at once rather than as a slow suite.

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc twoDecisions(s: seq[int]) =
  if s.len == 1: discard "a"
  else: discard "b"
  if s.len == 3: discard "c"
  else: discard "d"

proc bytesGateNo(b: seq[byte]) {.cover.} =
  if b.len == 3 and int(b[0]) + int(b[1]) == 600:
    discard "gate"
  else:
    discard "miss"

proc listOf2(): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(6, 0, 100000, 0),
    booleanChoice(false, 0.9)]

proc listBindings(): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clList, parts: @[
      ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])]))]

suite "RFC-0016 FX-13d: a flip names the trace's last decision":
  test "a decision followed by another is not the last":
    let r = concolicFlip(twoDecisions, listOf2(), listBindings(), 0)
    checkpoint "outcome=" & $r.outcome
    check r.outcome != cfoUnmodelable
    check not r.noLaterDecision

  test "the second of two decisions is the last":
    let r = concolicFlip(twoDecisions, listOf2(), listBindings(), 1)
    checkpoint "outcome=" & $r.outcome
    check r.outcome != cfoUnmodelable
    check r.noLaterDecision

  test "an index past the decisions is unmodelable and the last":
    let r = concolicFlip(twoDecisions, listOf2(), listBindings(), 5)
    check r.outcome == cfoUnmodelable
    check r.noLaterDecision

suite "RFC-0016 FX-13d: the attempt loop stops at the last decision":
  test "a campaign over a two-decision property flips no index past them":
    let assist = concolicAssist(bytes(3, 3), bytesGateNo)
    var frontier = newCoverageFrontier()
    let r = fuzz(bytes(3, 3), inProcessTarget(bytesGateNo), frontier,
                 FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)
    checkpoint "flip=" & $r.stats.concolicYield.flip
    check r.coverageHits == 1
    # Every stall round still flips the property's decisions ...
    check r.stats.concolicYield.unsat + r.stats.concolicYield.solvedExact +
          r.stats.concolicYield.solvedOptimistic > 0
    # ... and none of the indices past them (348 before the stop).
    check r.stats.concolicYield.unmodelable == 0
