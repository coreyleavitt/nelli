## RFC-0016 slice 114n': a drawn `Table` whose VALUE is a float64 binds from
## its draws as a float draw does (IEEE bits), and the signed-zero fold of a
## float key (`foldBound`'s `canonZeroKey`) is pinned: a seed whose recorded
## key is `-0.0` must still be CONFIRMED natively, because the native value
## flattens the key folded. A NaN value never breaks key dedup (only keys are
## compared), so it does not decline. About 6 campaigns per binary (memory).

import std/[unittest, tables, sets, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc negZeroKey(t: Table[float, int]) {.cover.} =
  ## The only key drawable is `-0.0`; the gate is on the value read at `0.0`.
  if t.len == 1 and t.getOrDefault(0.0, 0) == 77777: discard "gate"
  else: discard "miss"

proc valExact(t: Table[int, float]) {.cover.} =
  if t.getOrDefault(77777, 0.0) == 2.5: discard "gate"
  else: discard "miss"

proc valHigh(t: Table[int, float]) {.cover.} =
  if t.len == 2 and t.getOrDefault(77777, 0.0) > 999.5: discard "gate"
  else: discard "miss"

proc valNo(t: Table[int, float]) {.cover.} =
  # at most 3 entries are drawn, so `len == 4` is not reachable
  if t.len == 4 and t.getOrDefault(77777, 0.0) == 2.5: discard "gate"
  else: discard "miss"

proc valOut(t: Table[int, float]) {.cover.} =
  # 2.5e9 is outside the value domain: never reached natively (the walker
  # counts a key-presence flip as intended, as it does for an int value)
  if t.getOrDefault(77777, 0.0) == 2.5e9: discard "gate"
  else: discard "miss"

proc fkv(t: Table[float, float]) {.cover.} =
  if t.len == 2 and t.getOrDefault(2.5, 0.0) == 7.25: discard "gate"
  else: discard "miss"

proc skv(t: Table[string, float]) {.cover.} =
  if t.getOrDefault("key", 0.0) == 7.25: discard "gate"
  else: discard "miss"

proc nanVal(t: Table[int, float]) {.cover.} =
  let v = t.getOrDefault(77777, 0.0)
  if t.hasKey(77777) and v != v: discard "gate"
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

template reached(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 2
  check r.stats.concolicYield.intendedCovered > 0
  check r.stats.concolicYield.paramsConcretized == 0

template claimsNothing(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 1
  check r.stats.concolicYield.intendedCovered == 0

suite "114n' float table values":
  test "a recorded -0.0 key is folded as the native value folds it":
    # Every recorded key is `-0.0`; the flip moves only the value, so the
    # materialized seed keeps `-0.0` and the bound value must fold it.
    let strat = tables(floats(-0.0, -0.0, false), integers(0, 100000), 1, 1)
    check plain(strat, negZeroKey).coverageHits == 1
    reached run(strat, negZeroKey)
  test "the bound fold agrees with the native flattening for a -0.0 key":
    # The solver never has to pick `-0.0` (a gate cannot read a key's sign
    # through the walker's folded key cell), so the fold is pinned at its own
    # boundary: a recorded `-0.0` key folded as `foldBoundEntries` does must
    # equal the native table's flattening, whichever zero native stored.
    let negBits = cast[int64](-0.0)
    var nat: Table[float, int]
    nat[-0.0] = 5
    var natFlat: seq[ConcolicScalar]
    check flattenConcolic(nat, natFlat)
    check foldBoundEntries(@[@[cscInt(negBits), cscInt(5)]], true, true) == natFlat
    var natSet: HashSet[float]
    natSet.incl -0.0
    natSet.incl 0.0
    var setFlat: seq[ConcolicScalar]
    check flattenConcolic(natSet, setFlat)
    check foldBoundEntries(@[@[cscInt(negBits)], @[cscInt(0)]], false, true) == setFlat
  test "an exact float value gate is reached":
    let strat = tables(integers(0, 100000), floats(0.0, 1000.0, false), 1, 3)
    check plain(strat, valExact).coverageHits == 1
    reached run(strat, valExact)
  test "a threshold float value gate is reached":
    let strat = tables(integers(0, 100000), floats(0.0, 1000.0, false), 2, 2)
    check plain(strat, valHigh).coverageHits == 1
    reached run(strat, valHigh)
  test "float keys with float values":
    let strat = tables(floats(0.0, 1000.0, false), floats(0.0, 1000.0, false), 2, 3)
    check plain(strat, fkv).coverageHits == 1
    reached run(strat, fkv)
  test "string keys with float values":
    let strat = tables(strings(0, 6), floats(0.0, 1000.0, false), 0, 3)
    check plain(strat, skv).coverageHits == 1
    reached run(strat, skv)
  test "a NaN value does not decline the table":
    # The solver's NaN has no numeral (kept as the recorded node), so the
    # gate is not claimed; what must hold is that the parameter still binds.
    let r = run(tables(integers(0, 100000), floats(0.0, 1000.0, true), 1, 3), nanVal)
    check r.stats.concolicYield.paramsConcretized == 0
  test "an infeasible float value gate claims nothing":
    let strat = tables(integers(0, 100000), floats(0.0, 1000.0, false), 1, 3)
    claimsNothing run(strat, valNo)
    check run(strat, valOut).coverageHits == 1
