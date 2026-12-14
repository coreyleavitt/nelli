## RFC-0016 HRV-13e item 2: a `oneOf` strategy, and `recursive` (which is
## `extend` applied `maxDepth` times), bind from their draws (layout kinds
## `clOneOf`, `clAffine`). The draws of a `oneOf` are one swarm mute boolean per
## branch, the index, then the chosen branch's own draws; the mutes and the
## index are pinned to the recorded values, so a flip moves the chosen branch's
## draws and never which branch it is. `recursive` is unrolled from the call's
## `extend` body, its parameter standing for the layout built so far. Each
## positive has an infeasible twin and an opaque-transform twin that claim
## nothing. About 7 campaigns per binary (memory).

import std/unittest
import nelli
import nelli/concolic
import nelli/symex

proc seqGate(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 77777: discard "gate"
  else: discard "miss"

proc seqNo(s: seq[int]) {.cover.} =
  ## Elements span at most 100002, so a difference of 300000 is infeasible.
  if s[1] - s[0] == 300000: discard "gate"
  else: discard "miss"

proc intGate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc intNo(x: int) {.cover.} =
  if x == 250000: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

template plain(strat, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60))

proc makeOffset(k: int): proc(x: int): int = (proc(x: int): int = x + k)
let opaqueFn = makeOffset(1000)

# Measured (c, `lists(recursive(integers(0, 100000), oneOf([c, c.map(+1)]), 2),
# 2, 6)`, gate `s[1] - s[0] == 77777`, 60 iterations, seeds 1..6, coverageHits
# assist/plain): base 01b0c1a3 `1/1` on every seed; head `2/1` on every seed.
# The gate is a difference of two draws in 0..100000, so plain fuzzing does not
# reach it; the pinned seed is 42.

suite "HRV-13e item 2: oneOf and recursive bind from their draws":
  test "a seq of recursive elements is reached (plain fuzz is not)":
    let el = recursive(integers(0, 100000),
                       proc(c: Strategy[int]): Strategy[int] =
                         oneOf([c, c.map(proc(x: int): int = x + 1)]), 2)
    let r = run(lists(el, 2, 6), seqGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.paramsConcretized == 0
    check plain(lists(el, 2, 6), seqGate).coverageHits == 1

  test "a scalar recursive strategy is reached":
    let r = run(recursive(integers(0, 100000),
                          proc(c: Strategy[int]): Strategy[int] =
                            oneOf([c, c.map(proc(x: int): int = x + 3)]), 3),
                intGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.paramsConcretized == 0

  test "a plain oneOf of leaves is reached":
    let r = run(oneOf([integers(0, 100000), integers(0, 50)]), intGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.paramsConcretized == 0

  test "infeasible twin: an out-of-range gate claims nothing":
    let el = recursive(integers(0, 100000),
                       proc(c: Strategy[int]): Strategy[int] =
                         oneOf([c, c.map(proc(x: int): int = x + 1)]), 2)
    let r = run(lists(el, 3, 3), seqNo)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
    let s = run(recursive(integers(0, 100000),
                          proc(c: Strategy[int]): Strategy[int] =
                            oneOf([c, c.map(proc(x: int): int = x + 1)]), 2),
                intNo)
    check s.coverageHits == 1
    check s.stats.concolicYield.intendedCovered == 0

  test "an opaque transform in a branch stays free":
    # `x * x` is not affine, a closure value has no body: neither is stated.
    let sq = recursive(integers(0, 100000),
                       proc(c: Strategy[int]): Strategy[int] =
                         oneOf([c, c.map(proc(x: int): int = x * x)]), 2)
    let a = run(lists(sq, 2, 6), seqGate)
    check a.coverageHits == 1
    check a.stats.concolicYield.intendedCovered == 0
    check a.stats.concolicYield.paramsConcretized > 0
    let cl = recursive(integers(0, 100000),
                       proc(c: Strategy[int]): Strategy[int] =
                         oneOf([c, c.map(opaqueFn)]), 2)
    let b = run(lists(cl, 2, 6), seqGate)
    check b.coverageHits == 1
    check b.stats.concolicYield.intendedCovered == 0
    check b.stats.concolicYield.paramsConcretized > 0

  test "an opaque base is assumed, never intended":
    let el = recursive(integers(0, 100000).map(opaqueFn),
                       proc(c: Strategy[int]): Strategy[int] =
                         oneOf([c, c.map(proc(x: int): int = x + 1)]), 2)
    let r = run(el, intGate)
    check r.stats.concolicYield.intendedCovered == 0
