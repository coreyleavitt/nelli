## RFC-0016 HRV-13h: a `var`-bound strategy binds from its initializer, and the
## claim is confirmed against the value the native run received. A `var` may be
## reassigned between its initializer and the run, so the layout read from the
## initializer is a hypothesis: the binding states the value it bound for the
## materialized seed (the same draw walk that builds the symbolic value), the
## native run of that seed carries the value the property got, and an intended
## claim survives only when the two are equal. A missing native value is no
## confirmation.

import std/[unittest, strutils]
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
