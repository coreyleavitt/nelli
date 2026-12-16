## RFC-0016 slice 114ac': an `OrderedTable` reaches a gate on its LAST key.
##
## 114ac steered the first key in insertion order (a `for` with `break`). A
## gate on the last key is the natural fold with no `break`: every iteration
## overwrites the accumulator, so the decision is on the entry placed last.
## Each gate is ONE decision on the steered value; each property counts its
## own gate executions, the native ground truth every claim must agree with.
##
## Before this slice every flip was `cfoUnsat` and the gate was never
## offered: the loop lowering emitted two decisions per iteration (the
## iterator's length assert and the key-removal check), false on every path
## of a body that cannot write the table, and the bridge tries the first
## `concolicMaxBranchAttempts` (8) decisions of a trace, so a four-entry
## fold's gate sat at index 8. The removal check's decline was also a parse
## record of every such loop (`parseDeclines`, one per collect).

import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/symex

let orderStrat = orderedTables(integers(0, 1_000_000), integers(0, 9), 3, 8)
let entryStrat = orderedTables(integers(0, 1_000_000), integers(0, 40000), 3, 8)
let plainStrat = tables(integers(0, 1_000_000), integers(0, 9), 3, 8)

var lastHits, pairsHits, lastValHits, twinHits, plainHits: int

proc lastGate(t: OrderedTable[int, int]) {.cover.} =
  ## the LAST key in iteration order: a fold over the keys, no `break`
  var last = 0
  for k in t.keys:
    last = k
  if last == 4242: inc lastHits
  else: discard "miss"

proc pairsLastGate(t: OrderedTable[int, int]) {.cover.} =
  ## the same fold over `pairs`
  var last = 0
  for k, v in t.pairs:
    last = k
  if last == 4242: inc pairsHits
  else: discard "miss"

proc lastValGate(t: OrderedTable[int, int]) {.cover.} =
  ## the VALUE of the last entry in iteration order
  var lv = -1
  for k, v in t.pairs:
    lv = v
  if lv == 31337: inc lastValHits
  else: discard "miss"

proc twinGate(t: OrderedTable[int, int]) {.cover.} =
  ## the keys draw in [0, 1_000_000]: a last key past that is unreachable.
  ## One decision on the steered value.
  var last = 0
  for k in t.keys:
    last = k
  if last > 1_000_000: inc twinHits
  else: discard "miss"

proc plainGate(t: Table[int, int]) {.cover.} =
  ## the same fold over a plain `Table`: its order is hash order
  var last = 0
  for k in t.keys:
    last = k
  if last == 4242: inc plainHits
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60),
         assist = concolicAssist(strat, prop))

template plain(strat, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60))

suite "114ac' OrderedTable last key steered":
  test "floor":
    check parseInt(symexWalkerVersion) >= 965
  test "the last key in insertion order is steered exactly":
    lastHits = 0
    discard plain(orderStrat, lastGate)
    check lastHits == 0
    let r = run(orderStrat, lastGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.collect.parseDeclines == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check lastHits > 0
  test "the last key through a pairs fold is steered exactly":
    pairsHits = 0
    discard plain(orderStrat, pairsLastGate)
    check pairsHits == 0
    let r = run(orderStrat, pairsLastGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.collect.parseDeclines == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check pairsHits > 0
  test "the last entry's value in insertion order is steered exactly":
    lastValHits = 0
    discard plain(entryStrat, lastValGate)
    check lastValHits == 0
    let r = run(entryStrat, lastValGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.collect.parseDeclines == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check lastValHits > 0
  test "INFEASIBLE: a last key outside the key strategy's range claims nothing":
    twinHits = 0
    let r = run(orderStrat, twinGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check twinHits == 0
  test "CONTROL: the same fold over a plain Table claims no order":
    # A `Table` iterates in hash order, which the model does not hold: the
    # key enumeration is free (`feTableIterOrder`), so the concrete follow
    # cannot tell which key is last and stops at the gate, an ambiguous
    # decision, not a recorded one. Bound from its draws, and no claim.
    plainHits = 0
    let r = run(plainStrat, plainGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.collect.ambiguousBranches > 0
    check y.intendedCovered == 0
    check y.unrelatedCoverage == 0
    check plainHits == 0
