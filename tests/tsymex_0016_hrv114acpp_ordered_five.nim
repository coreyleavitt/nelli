## RFC-0016 slice 114ac''': a gate after a fold over an `OrderedTable` of
## five or more entries.
##
## 114ac' steered a gate on the last key, but only from tables of up to four
## entries: the concrete follow unwound a `while` at most `maxLoopUnwind` (5)
## times, and a table of five entries needs a sixth guard (the one that
## exits), so the follow was cut (`ckLoopUnwindFollow`) and no decision after
## the loop was flipped. A table drawn with five entries reached the gate
## only when two of its key draws collided (`len` below the iteration
## count, which `tables` allows), so the gate here also asks `t.len >= 5`.
## `maxLoopUnwind` bounds SYMBOLIC unwinding; a `for` over a table lowers to
## a counted loop (`iv < L`, `iv` from 0 by one per iteration, `L` the entry
## length, both fixed by the lowering), whose trip count the followed run's
## pins fix. The follow unwinds it exactly that many times.

import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/symex
import ./s8cu_helpers

let fiveStrat = orderedTables(integers(0, 1_000_000), integers(0, 9), 5, 8)
let fiveEntryStrat =
  orderedTables(integers(0, 1_000_000), integers(0, 40000), 5, 8)

var lastHits, pairsHits, lastValHits, twinHits: int
var hitLens: seq[int]

proc lastGate5(t: OrderedTable[int, int]) {.cover.} =
  ## the LAST key in iteration order: a fold over the keys, no `break`
  var last = 0
  for k in t.keys:
    last = k
  if t.len >= 5 and last == 4242:
    inc lastHits
    hitLens.add t.len
  else: discard "miss"

proc pairsLastGate5(t: OrderedTable[int, int]) {.cover.} =
  ## the same fold over `pairs`
  var last = 0
  for k, v in t.pairs:
    last = k
  if t.len >= 5 and last == 4242:
    inc pairsHits
    hitLens.add t.len
  else: discard "miss"

proc lastValGate5(t: OrderedTable[int, int]) {.cover.} =
  ## the VALUE of the last entry in iteration order
  var lv = -1
  for k, v in t.pairs:
    lv = v
  if t.len >= 5 and lv == 31337:
    inc lastValHits
    hitLens.add t.len
  else: discard "miss"

proc twinGate5(t: OrderedTable[int, int]) {.cover.} =
  ## the keys draw in [0, 1_000_000]: a last key past that is unreachable.
  ## One decision on the steered value.
  var last = 0
  for k in t.keys:
    last = k
  if last > 1_000_000: inc twinHits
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

template steered(strat, prop: untyped; hits: var int) =
  hits = 0
  hitLens = @[]
  discard plain(strat, prop)
  check hits == 0
  let r = run(strat, prop)
  let y = r.stats.concolicYield
  check y.paramsConcretized == 0
  check y.collect.parseDeclines == 0
  check y.intendedCovered > 0
  check y.unrelatedCoverage == 0
  check hits > 0
  check hitLens.len == hits
  for n in hitLens: check n in 5 .. 8

suite "114ac''' a post-loop gate on a table of five or more entries":
  test "floor":
    check parseInt(symexWalkerVersion) >= 966
  test "the last key of a five-to-eight entry table is steered exactly":
    steered(fiveStrat, lastGate5, lastHits)
  test "the last key through a pairs fold is steered exactly":
    steered(fiveStrat, pairsLastGate5, pairsHits)
  test "the last entry's value is steered exactly":
    steered(fiveEntryStrat, lastValGate5, lastValHits)
  test "INFEASIBLE: a last key outside the key strategy's range claims nothing":
    twinHits = 0
    let r = run(fiveStrat, twinGate5)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check twinHits == 0
