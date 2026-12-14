## RFC-0016 HRV-13h: `intendedCovered` is native-confirmed. `tryConcolicBridge`
## used to fold the flip's coverage claim BEFORE running the materialized seed
## natively, so a seed the native run rejects (a `filter` or `assume` that
## discards it) was still tallied as intended coverage, and HRV-13e item 4
## retention trusted the same claim. The native run now comes first and a
## rejected seed is demoted to `ccoUnrelatedCoverage` (counters, fold and
## retention all see the demoted value). Rule: a rejected seed is not admitted,
## so it adds nothing to `coverageHits` or the corpus; only the claim moves.
##
## The rejection must be one the walker cannot see (otherwise the solver
## already excludes the value): an opaque filter predicate and an opaque
## `Rejection` raised by the property.

import std/[unittest]
import nelli
import nelli/concolic
import nelli/fuzz
import nelli/choice

proc gate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc noteq(k: int): proc(x: int): bool =
  (proc(x: int): bool = x != k)
let opaqueNe = noteq(77777)

# The rejection lives in the property, behind an opaque predicate.
proc gateRej(x: int) {.cover.} =
  if not opaqueNe(x): raise newException(Rejection, "rejected")
  if x == 77777: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped; iters = 40): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: iters), assist = assist)

suite "RFC-0016 HRV-13h: a natively rejected flip is not intended coverage":
  test "twin: the gate with no rejection claims intended coverage":
    let r = run(integers(0, 100000), gate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
  test "a filter the walker models never claims the rejected value (already excluded)":
    let s = integers(0, 100000).filter(opaqueNe)
    let r = run(s, gate)
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.admitOutcomes[caoRetained] == 0
    check r.coverageHits == 1
  test "a property that rejects the solved value claims nothing":
    let r = run(integers(0, 100000), gateRej)
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.admitOutcomes[caoRetained] == 0
    check r.stats.concolicYield.admitOutcomes[caoRejectedAtReplay] > 0
    check r.stats.concolicYield.unrelatedCoverage > 0
    check r.coverageHits == 1
