## RFC-0016 HRV-13e item 2 (first shape): a strategy bound by `let` (or
## `const`) is recognised as its initializer, so a compound param over it binds
## from its draws as the inline spelling does. A `var`-bound strategy can be
## reassigned between the binding and the use, so (HRV-13h) it is resolved as a
## hypothesis and the claim is confirmed against the value the native run
## received: a never-reassigned `var` binds and claims as its `let` twin does
## (the reassigned twins are pinned in `tsymex_0016_hrv13h_varbound`).

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc diffGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

proc diffGateNo(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 150000: discard "gate"
  else: discard "miss"

proc seqGate(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 77777: discard "gate"
  else: discard "miss"

proc seqGateNo(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 150000: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

let letPair = map(integers(0, 100000), integers(0, 100000))
let letList = lists(integers(0, 100000), 2, 6)
let letOuter = letList            # a let bound to a let
const constBound = 100000
var varList = lists(integers(0, 100000), 2, 6)

suite "RFC-0016 HRV-13e item 2: a let-bound strategy":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

  test "a let-bound product is bound from its draws":
    let r = run(letPair, diffGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.paramsConcretized == 0

  test "a let-bound list is bound from its draws":
    let r = run(letList, seqGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "a let bound to a let":
    check run(letOuter, seqGate).coverageHits == 2

  test "twin: the let-bound infeasible gates claim nothing":
    let a = run(letPair, diffGateNo)
    check a.coverageHits == 1
    check a.stats.concolicYield.intendedCovered == 0
    let b = run(letList, seqGateNo)
    check b.coverageHits == 1
    check b.stats.concolicYield.intendedCovered == 0

  test "a never-reassigned var-bound strategy binds and is confirmed, as its let twin":
    let r = run(varList, seqGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.paramsConcretized == 0
