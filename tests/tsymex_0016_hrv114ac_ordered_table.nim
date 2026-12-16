## RFC-0016 slice 114ac: an `OrderedTable` strategy, steered.
##
## `orderedTables(k, v, minSize, maxSize)` draws as `tables` does (a continue
## boolean before each `(key, value)` entry, a final `false`), inserting in
## draw order: a repeated key keeps its first position and takes the last
## value, as `std/tables`' `[]=` has it. `arbitrary(OrderedTable[K, V])`
## derives to it.
##
## The concolic layout reads it as a `tables` layout (`clTable`), and the
## bound value carries the drawn insertion order through the walker's own
## representation of it (PRC-42h: the stamp array and counter of an
## `OrderedTable` whose order is known, `tabOrderKnown`), so a decision on the
## iteration order is steered exactly. Each gate is ONE decision on the
## steered value; each property counts its own gate executions, the native
## ground truth every claim must agree with. Before this slice the layout
## declined every table that is not a plain `Table` (`paramsConcretized`).

import std/[unittest, tables, sequtils]
import nelli
import nelli/concolic
import nelli/[rng, datasource]

let lookStrat = orderedTables(integers(0, 20), integers(0, 40000), 0, 8)
let orderStrat = orderedTables(integers(0, 1_000_000), integers(0, 9), 3, 8)
let entryStrat = orderedTables(integers(0, 1_000_000), integers(0, 40000), 3, 8)

var lookHits, orderHits, firstValHits, twinHits: int

proc lookGate(t: OrderedTable[int, int]) {.cover.} =
  if t.getOrDefault(7, 0) == 31337: inc lookHits
  else: discard "miss"

proc orderGate(t: OrderedTable[int, int]) {.cover.} =
  ## the FIRST key in iteration order: an order-dependent decision (every
  ## table here holds at least three entries, so a key placed anywhere but
  ## first misses)
  var first = -1
  for k in t.keys:
    first = k
    break
  if first == 777777: inc orderHits
  else: discard "miss"

proc firstValGate(t: OrderedTable[int, int]) {.cover.} =
  ## the VALUE of the first entry in iteration order. A first-key gate alone
  ## cannot tell a reversed order: a solve that repeats the target key at
  ## both ends of the draws satisfies either order (a repeated key keeps its
  ## first position). Its value can: it is the LAST value drawn for that key,
  ## so a reversed order names a different draw.
  var v0 = -1
  for k, v in t.pairs:
    v0 = v
    break
  if v0 == 31337: inc firstValHits
  else: discard "miss"

proc twinGate(t: OrderedTable[int, int]) {.cover.} =
  ## the keys draw in [0, 1_000_000]: a first key past that is unreachable.
  ## Not a `getOrDefault` gate: `t.getOrDefault(7, 0) == v` is TWO decisions,
  ## the key-presence test inside `getOrDefault` and the comparison, and the
  ## presence one is reachable, so its flips are genuine intended claims even
  ## when the comparison cannot be met. One decision on the steered value.
  var first = -1
  for k in t.keys:
    first = k
    break
  if first > 1_000_000: inc twinHits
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

var drawnKeys: seq[int]

suite "114ac OrderedTable strategy":
  test "draws tables of the requested size range":
    var sizes: seq[int]
    var ds = newDataSource(initSplitMix64(7'u64))
    for _ in 0 ..< 200:
      let t = orderedTables(integers(0, 1_000_000), integers(0, 9), 2, 5).generate(ds)
      check t.len >= 2
      check t.len <= 5
      sizes.add t.len
    check sizes.anyIt(it == 2)
    check sizes.anyIt(it == 5)
  test "insertion order is draw order; a repeated key keeps its first position":
    # keys from a narrow range repeat often; `drawnKeys` records each key
    # draw as it happens
    let s = orderedTables(integers(0, 4).map(proc(x: int): int =
                            drawnKeys.add x
                            x),
                          integers(0, 9), 0, 12)
    var ds = newDataSource(initSplitMix64(11'u64))
    var sawRepeat = false
    for _ in 0 ..< 100:
      drawnKeys.setLen 0
      let t = s.generate(ds)
      var want: seq[int]
      for k in drawnKeys:
        if k notin want: want.add k
      if want.len < drawnKeys.len: sawRepeat = true
      check toSeq(t.keys) == want
    check sawRepeat
  test "the derived strategy is the OrderedTable strategy":
    var ds = newDataSource(initSplitMix64(3'u64))
    var nonEmpty = 0
    for _ in 0 ..< 50:
      if arbitrary(OrderedTable[int, int]).generate(ds).len > 0: inc nonEmpty
    check nonEmpty > 0
  test "shrinking heads to the empty table":
    let r = forAll(orderedTables(integers(0, 100), integers(0, 100), 0, 8),
                   proc(t: OrderedTable[int, int]) = ensure false)
    check r.outcome == otFalsified
    check r.counterexample.get.len == 0
    let r2 = forAll(orderedTables(integers(0, 100), integers(0, 100), 0, 8),
                    proc(t: OrderedTable[int, int]) = ensure t.len < 2)
    check r2.outcome == otFalsified
    let c2 = r2.counterexample.get
    check toSeq(c2.pairs) == @[(0, 0), (1, 0)]

suite "114ac OrderedTable steered":
  test "a value lookup reaches an exact value":
    lookHits = 0
    discard plain(lookStrat, lookGate)
    check lookHits == 0
    let r = run(lookStrat, lookGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check lookHits > 0
  test "the first key in insertion order is steered exactly":
    orderHits = 0
    discard plain(orderStrat, orderGate)
    check orderHits == 0
    let r = run(orderStrat, orderGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check orderHits > 0
  test "the first entry's value in insertion order is steered exactly":
    firstValHits = 0
    discard plain(entryStrat, firstValGate)
    check firstValHits == 0
    let r = run(entryStrat, firstValGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check firstValHits > 0
  test "INFEASIBLE: a first key outside the key strategy's range claims nothing":
    twinHits = 0
    let r = run(orderStrat, twinGate)
    let y = r.stats.concolicYield
    # modelled (bound from its draws), not declined to a free parameter
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check twinHits == 0
