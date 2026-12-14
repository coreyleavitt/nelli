## RFC-0016 HRV-13e item 2: the assumed-binding demotion through the real
## entry point, over ONE tuple parameter drawn from a compound strategy.
## Component 0 is exact; component 1 is an opaque `map` by a closure value, so
## only its own draw is assumed. A gate on component 0 counts as intended, a
## gate on component 1 as unrelated, and both are still covered natively.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc gate0(p: (int, int)) {.cover.} =
  if p[0] == 77777: discard "gate"
  else: discard "miss"

proc gate1(p: (int, int)) {.cover.} =
  if p[1] == 88888: discard "gate"
  else: discard "miss"

proc makeOffset(k: int): proc(x: int): int = (proc(x: int): int = x + k)
let opaqueFn = makeOffset(1000)

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

let opaquePair = map(integers(0, 100000),
                     integers(0, 100000).map(opaqueFn))
let walkPair = map(integers(0, 100000),
                   integers(0, 100000).map(proc(x: int): int = x + 1000))

suite "HRV-13e assumed tuple":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

  test "a gate on the exact component is intended":
    let r = run(opaquePair, gate0)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.unrelatedCoverage == 0

  test "a gate on the opaque component is unrelated":
    let r = run(opaquePair, gate1)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.unrelatedCoverage > 0

  test "twin: a walkable lambda counts both gates as intended":
    let a = run(walkPair, gate0)
    check a.coverageHits == 2
    check a.stats.concolicYield.intendedCovered > 0
    let b = run(walkPair, gate1)
    check b.coverageHits == 2
    check b.stats.concolicYield.intendedCovered > 0
    check b.stats.concolicYield.unrelatedCoverage == 0
