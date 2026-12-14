## RFC-0016 HRV-13e item 2: end-to-end pins that a flip grows a Table or
## HashSet, through `concolicAssist` and `fuzz`, the harness the reach pins in
## `tsymex_0016_hrv13h_tablegrow` use. Those four pass at the base d3c88eb1
## too (plain fuzzing and a long-enough recorded seed reach their gates), so
## only the flip-level pins there prove growth. Here each gate needs MORE
## entries than the seed has: `tables` / `sets` continue with p = 0.9, so a
## recorded seed has `>= k` entries with probability 0.9^k, and the gate needs
## both a long container and a key (77777 of 0..100000) plain fuzzing cannot
## draw. Without growth the assist can only move the keys of a seed that is
## already long enough.
##
## Measured (c backend, `FuzzSettings(seed: s, maxIterations: n)`, gate
## `len >= 13 and t.getOrDefault(77777, 0) == 99` over `tables(.., 0, 16)`;
## `len >= 11 and 77777 in s` over `sets(.., 0, 14)`; coverageHits, 1 = gate
## missed). Table, n = 12, seeds 1..8:
##   d3c88eb1: 2 1 1 1 1 1 1 1   (seed 1 has a long enough seed itself)
##   4f1a5625: 2 1 1 2 1 1 1 1   (seed 4 reached by growth, intended 13)
## Set, n = 12, seeds 1..8:
##   d3c88eb1: 1 2 1 1 1 1 1 2
##   4f1a5625: 2 2 1 2 1 2 2 1   (seeds 1, 4, 6, 7 reached by growth)
## Plain fuzzing (no assist) at the pinned seeds: coverageHits 1 (the key).
## The pins use table seed 4 and set seed 6: base 1 / intended 0, head 2 /
## intended > 0 (13 and 11).

import std/[unittest, tables, sets]
import nelli
import nelli/concolic
import nelli/symex

proc growTab(t: Table[int, int]) {.cover.} =
  if t.len >= 13 and t.getOrDefault(77777, 0) == 99: discard "gate"
  else: discard "miss"

proc growSet(s: HashSet[int]) {.cover.} =
  if s.len >= 11 and 77777 in s: discard "gate"
  else: discard "miss"

# One condition, over the strategy's maxSize: infeasible at any length.
proc noTab(t: Table[int, int]) {.cover.} =
  if t.len >= 17: discard "gate"
  else: discard "miss"

proc noSet(s: HashSet[int]) {.cover.} =
  if s.len >= 15: discard "gate"
  else: discard "miss"

template run(strat, prop, sd, n: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: uint64(sd), maxIterations: n), assist = assist)

template plain(strat, prop, sd, n: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: uint64(sd), maxIterations: n))

suite "RFC-0016 HRV-13e item 2: growth reaches a gate through concolicAssist":
  test "a table needing 13 entries and a key is reached from a shorter seed":
    let s = tables(integers(0, 100000), integers(0, 100), 0, 16)
    check plain(s, growTab, 4, 12).coverageHits == 1
    let r = run(s, growTab, 4, 12)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.paramsConcretized == 0
  test "a set needing 11 elements and a key is reached from a shorter seed":
    let s = sets(integers(0, 100000), 0, 14)
    check plain(s, growSet, 6, 12).coverageHits == 1
    let r = run(s, growSet, 6, 12)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
  test "twin: a table gate of 17 over a maxSize of 16 claims nothing":
    let r = run(tables(integers(0, 100000), integers(0, 100), 0, 16), noTab, 4, 12)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
  test "twin: a set gate of 15 over a maxSize of 14 claims nothing":
    let r = run(sets(integers(0, 100000), 0, 14), noSet, 6, 12)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
