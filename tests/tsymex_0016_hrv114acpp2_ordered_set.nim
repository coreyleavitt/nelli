## RFC-0016 slice 114ac'': an `OrderedSet` strategy, walked and steered.
##
## Nim's `OrderedSet[T]` is the `OrderedTable` layout without values
## (`setimpl.nim`: the same probe, the same `first`/`next` chain): `incl` of
## a present element keeps its position, `excl` rebuilds the chain without
## it (as OrderedTable `del` does), and `items` walks the chain, so the
## iteration order is the insertion order. The walker holds one as the
## ordered map of its elements to `true` (`tOrderedSet`), so its order is
## the OrderedTable's (PRC-42h).
##
## `orderedSets(e, minSize, maxSize)` draws as `sets` does (a continue
## boolean before each element, a final `false`), including in draw order.
## The concolic layout reads it as a `sets` layout (`clSet`), and the bound
## value is folded through the OrderedTable store, so its order is the draw
## order and a decision on an element's position is steered exactly. Each
## gate is ONE decision on the steered value; each property counts its own
## gate executions, the native ground truth every claim must agree with.
## Before this slice there was no `orderedSets`, and the walker declined
## `initOrderedSet` (`feUnadmitted`).

import std/[unittest, sets, sequtils, strutils]
import nelli
import nelli/concolic
import nelli/symex
import nelli/[rng, datasource]
import ./s8cu_helpers

# ---- the walker: local OrderedSets, each checked against the native run ----

proc firstOf(s: OrderedSet[int]): int =
  result = -1
  for e in s:
    result = e
    break

proc ordFirst(v: int) =
  ## a repeated `incl` keeps the element's first position
  var s = initOrderedSet[int]()
  s.incl v
  s.incl 5
  s.incl v
  var first = -1
  for e in s:
    first = e
    break
  if first == 7 and s.len == 2: symexTarget("hit")

proc ordFirstNo(v: int) =
  ## `5` is included second and never first, whatever `v` is (`v == 5` is
  ## one element, first; the length then is 1)
  var s = initOrderedSet[int]()
  s.incl v
  s.incl 5
  s.incl v
  var first = -1
  for e in s:
    first = e
    break
  if first == 5 and s.len == 2: symexTarget("hit")

proc ordExcl(v: int) =
  ## `excl` then `incl` of an element moves it last
  var s = initOrderedSet[int]()
  s.incl 1
  s.incl v
  s.incl 3
  s.excl 1
  s.incl 1
  var got: seq[int]
  for e in s: got.add e
  if got == @[9, 3, 1]: symexTarget("hit")

proc ordExclNo(v: int) =
  ## the order an `excl` that left the element in place would give
  var s = initOrderedSet[int]()
  s.incl 1
  s.incl v
  s.incl 3
  s.excl 1
  s.incl 1
  var got: seq[int]
  for e in s: got.add e
  if got == @[1, 9, 3]: symexTarget("hit")

proc ordMember(v: int) =
  var s = initOrderedSet[int](8)
  s.incl 4
  s.incl v
  if 11 in s and s.contains(4) and s.len == 2 and s.card == 2:
    symexTarget("hit")

proc ordMemberNo(v: int) =
  var s = initOrderedSet[int](8)
  s.incl 4
  s.incl v
  s.excl v
  if v in s: symexTarget("hit")

proc ordTo(v: int) =
  ## `toOrderedSet` is the `incl` fold in element order
  let s = toOrderedSet([v, 2, v, 6])
  var got: seq[int]
  for e in s: got.add e
  if got == @[8, 2, 6]: symexTarget("hit")

proc ordToNo(v: int) =
  let s = toOrderedSet([v, 2, v, 6])
  var got: seq[int]
  for e in s: got.add e
  if got == @[2, 8, 6]: symexTarget("hit")

proc ordCall(v: int) =
  ## the set handed to a routine that iterates it
  var s = initOrderedSet[int]()
  s.incl 3
  s.incl v
  if firstOf(s) == 3 and s.len == 2 and v == 12: symexTarget("hit")

type Holder = object
  s: OrderedSet[int]

proc ordField(v: int) =
  ## `incl` / `excl` through a field path
  var h: Holder
  h.s.incl 2
  h.s.incl v
  h.s.excl 2
  h.s.incl 2
  var got: seq[int]
  for e in h.s: got.add e
  if got == @[21, 2]: symexTarget("hit")

proc ordFieldNo(v: int) =
  var h: Holder
  h.s.incl 2
  h.s.incl v
  h.s.excl 2
  h.s.incl 2
  var got: seq[int]
  for e in h.s: got.add e
  if got == @[2, 21]: symexTarget("hit")

proc ordEq(v: int) =
  ## `==` of OrderedSets sees the order
  var a = initOrderedSet[int]()
  var b = initOrderedSet[int]()
  a.incl 1
  a.incl v
  b.incl v
  b.incl 1
  if a == b: symexTarget("hit")

proc ordPairs(v: int) =
  ## `pairs` yields `(index, element)`, not the map's `(element, true)`
  var s = initOrderedSet[int]()
  s.incl v
  for i, e in s.pairs:
    if i == 0 and e == 4: symexTarget("hit")

proc ordParam(s: OrderedSet[int]) =
  ## a parameter OrderedSet: its witness is read back (`readOrderedSetAs`)
  ## and replayed natively by `pinFind`
  if 7 in s and 9 in s and s.len == 2: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "114ac'' OrderedSet: native ground truth":
  test "the values the pins expect":
    check native(ordFirst(7)) == "hit"
    check native(ordFirstNo(5)) == "ran"
    check native(ordExcl(9)) == "hit"
    check native(ordExclNo(9)) == "ran"
    check native(ordMember(11)) == "hit"
    check native(ordMemberNo(4)) == "ran"
    check native(ordTo(8)) == "hit"
    check native(ordToNo(8)) == "ran"
    check native(ordCall(12)) == "hit"
    check native(ordField(21)) == "hit"
    check native(ordFieldNo(21)) == "ran"
    check native(ordEq(1)) == "hit"
    check native(ordEq(2)) == "ran"
    check native(ordPairs(4)) == "hit"

suite "114ac'' OrderedSet: the walker":
  test "a repeated `incl` keeps the first position":
    sat(ordFirst); unsat(ordFirstNo)
  test "`excl` then `incl` moves the element last":
    sat(ordExcl); unsat(ordExclNo)
  test "`in`, `contains`, `len`, `card`":
    sat(ordMember); unsat(ordMemberNo)
  test "`toOrderedSet` folds in element order":
    sat(ordTo); unsat(ordToNo)
  test "a callee iterates the caller's order":
    sat(ordCall)
  test "`incl` / `excl` through a field":
    sat(ordField); unsat(ordFieldNo)
  test "`==` sees the order":
    sat(ordEq)
  test "`pairs` declines by name":
    let r = pinFind(ordPairs, tLabel("hit"))
    check r.status != sxSat
    check not r.trusted
    var named = false
    for e in r.errors:
      if e.kind == feUnsupportedOp and "`pairs` of an OrderedSet" in e.msg:
        named = true
    check named
  test "a parameter OrderedSet's witness replays":
    let r = pinFind(ordParam, tLabel("hit"))
    check r.status == sxSat
    check r.trusted

# ---- the strategy and the concolic steering ---------------------------------

let firstStrat = orderedSets(integers(0, 1_000_000), 3, 8)
let lookStrat = orderedSets(integers(0, 40000), 0, 8)

var firstHits, lookHits, lenHits, twinHits: int

proc firstGate(s: OrderedSet[int]) {.cover.} =
  ## the FIRST element in iteration order: an order-dependent decision
  ## (every set here holds at least three draws, so an element drawn
  ## anywhere but first, and not repeated there, misses)
  var first = -1
  for e in s:
    first = e
    break
  if first == 777777: inc firstHits
  else: discard "miss"

proc lookGate(s: OrderedSet[int]) {.cover.} =
  if 31337 in s: inc lookHits
  else: discard "miss"

proc lenGate(s: OrderedSet[int]) {.cover.} =
  if s.len == 6: inc lenHits
  else: discard "miss"

proc twinGate(s: OrderedSet[int]) {.cover.} =
  ## the elements draw in [0, 1_000_000]: a first element past that is
  ## unreachable. One decision on the steered value.
  var first = -1
  for e in s:
    first = e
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

var drawnElems: seq[int]

suite "114ac'' OrderedSet strategy":
  test "draws sets of the requested size range":
    var sizes: seq[int]
    var ds = newDataSource(initSplitMix64(7'u64))
    for _ in 0 ..< 200:
      let s = orderedSets(integers(0, 1_000_000), 2, 5).generate(ds)
      check s.len >= 2
      check s.len <= 5
      sizes.add s.len
    check sizes.anyIt(it == 2)
    check sizes.anyIt(it == 5)
  test "insertion order is draw order; a repeated element keeps its first position":
    let s = orderedSets(integers(0, 4).map(proc(x: int): int =
                          drawnElems.add x
                          x), 0, 12)
    var ds = newDataSource(initSplitMix64(11'u64))
    var sawRepeat = false
    for _ in 0 ..< 100:
      drawnElems.setLen 0
      let o = s.generate(ds)
      var want: seq[int]
      for k in drawnElems:
        if k notin want: want.add k
      if want.len < drawnElems.len: sawRepeat = true
      check toSeq(o.items) == want
    check sawRepeat
  test "the constraint digest names the strategy":
    check orderedSets(integers(0, 9), 1, 4).constraintDigest.startsWith(
      "orderedSets:elem=")
    check orderedSets(integers(0, 9), 1, 4).constraintDigest !=
      sets(integers(0, 9), 1, 4).constraintDigest
  test "shrinking heads to the empty set":
    let r = forAll(orderedSets(integers(0, 100), 0, 8),
                   proc(s: OrderedSet[int]) = ensure false)
    check r.outcome == otFalsified
    check r.counterexample.get.len == 0
    let r2 = forAll(orderedSets(integers(0, 100), 0, 8),
                    proc(s: OrderedSet[int]) = ensure s.len < 2)
    check r2.outcome == otFalsified
    check toSeq(r2.counterexample.get.items) == @[0, 1]

suite "114ac'' OrderedSet steered":
  test "the first element in insertion order is steered exactly":
    firstHits = 0
    discard plain(firstStrat, firstGate)
    check firstHits == 0
    let r = run(firstStrat, firstGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check firstHits > 0
  test "a membership test reaches an exact element":
    lookHits = 0
    discard plain(lookStrat, lookGate)
    check lookHits == 0
    let r = run(lookStrat, lookGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check lookHits > 0
  test "a length is steered":
    lenHits = 0
    let r = run(lookStrat, lenGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check lenHits > 0
  test "INFEASIBLE: a first element outside the element strategy's range claims nothing":
    twinHits = 0
    let r = run(firstStrat, twinGate)
    let y = r.stats.concolicYield
    # modelled (bound from its draws), not declined to a free parameter
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check twinHits == 0

suite "114ac'' OrderedSet: walker version":
  test "measured against walker 968 or later":
    check parseInt(symexWalkerVersion) >= 968
