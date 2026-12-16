## RFC-0016 slice 114ab9: a nil-capable `ref` field is modelled exactly.
## Slice 114ab5' steers a derived object's nested ref field, which is always
## allocated. A hand-written field strategy that can yield nil, here
## `oneOf([just(InnerR(nil)), arbitrary(InnerR)])`, used to have no concolic
## layout: the parameter was walked free and nothing over it was claimed.
## `just(nil)` of a ref type is now a nil layout leaf: it binds the field to
## the nil of its sort and allocates nothing. The `oneOf` binds the arm the
## recorded mute and index draws chose (pinned, as for every oneOf whose arms
## draw different counts before later draws), so each arm is exact: the nil
## arm is nil, the allocated arm a fresh non-nil cell (114ab5'). A `just` of
## any other constant ref is not known to be nil and still declines. Each
## property counts its own gate executions: the native ground truth every
## claim must agree with.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/[rng, datasource]
import nelli/symex

type
  InnerR = ref object
    a: int
    b: int
  Holder = object
    r: InnerR
    k: int

var nilHits, liveHits, twinHits, constHits, paramHits, paramTwinHits: int

proc nilGate(h: Holder) {.cover.} =
  if h.r == nil and h.k == 9001: inc nilHits
  else: discard "miss"

proc liveGate(h: Holder) {.cover.} =
  if h.r != nil and h.r.a == 777: inc liveHits
  else: discard "miss"

proc twinGate(h: Holder) {.cover.} =
  ## the strategy is `just(nil)` only: unreachable
  if h.r != nil and h.k == 9001: inc twinHits
  else: discard "miss"

proc constGate(h: Holder) {.cover.} =
  if h.r != nil and h.k == 9001: inc constHits
  else: discard "miss"

proc paramGate(h: Holder) {.cover.} =
  if h.r.a == 777 and h.k == 9001: inc paramHits
  else: discard "miss"

proc paramTwinGate(h: Holder) {.cover.} =
  ## `a` cannot exceed itself: unreachable. One condition, so no edge of
  ## the gate is feasible (a conjunction's first conjunct is a real flip
  ## target once the ref binds).
  if h.r.a > h.r.a: inc paramTwinHits
  else: discard "miss"

proc mkHolder(r: InnerR; k: int): Holder = Holder(r: r, k: k)

proc nilable(): Strategy[Holder] =
  map(oneOf([just(InnerR(nil)), arbitrary(InnerR)]), integers(0, 1_000_000),
      mkHolder)

proc fromParam(): Strategy[Holder] =
  ## the ref is the map function's parameter, built by a non-nil strategy
  map(arbitrary(InnerR), integers(0, 1_000_000), mkHolder)

proc nilOnly(): Strategy[Holder] =
  map(just(InnerR(nil)), integers(0, 1_000_000), mkHolder)

proc constLive(): Strategy[Holder] =
  map(just(InnerR(a: 777, b: 1)), integers(0, 1_000_000), mkHolder)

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

proc recordedLive(): seq[ChoiceNode] =
  ## a trace whose `oneOf` recorded the allocated arm
  for seed in 1'u64 .. 500'u64:
    var ds = newDataSource(initSplitMix64(seed))
    let h = nilable().generate(ds)
    if h.r != nil: return ds.recorded
  doAssert false, "no seed recorded the allocated arm"

proc replayed[T](s: Strategy[T], t: seq[ChoiceNode]): T =
  var ds = newReplaySource(t)
  s.generate(ds)

suite "114ab9 nil-capable ref fields":
  test "floor":
    check parseInt(symexWalkerVersion) >= 959
  test "the nil arm of a nil-capable field reaches its gate":
    nilHits = 0
    check plain(nilable(), nilGate).coverageHits == 1
    check nilHits == 0
    let r = run(nilable(), nilGate)
    checkpoint "concretized " & $r.stats.concolicYield.paramsConcretized
    check r.stats.concolicYield.drawsSymbolicated > 0
    check r.stats.concolicYield.intendedCovered > 0
    check nilHits > 0
    check r.coverageHits == 2
  test "flipping a recorded allocated arm to nil binds the untaken nil arm":
    # Fuzzing can reach nil on a trace that already recorded the nil arm.
    # Here only the flip can: the recorded arm is allocated, so `h.r == nil`
    # holds only through the fresh binding of the arm the trace did not take.
    let tr = recordedLive()
    check replayed(nilable(), tr).r != nil
    let assist = concolicAssist(nilable(), nilGate)
    let f = assist.bridge(tr, 0).flip
    # exact: the nil arm's fresh binding is nil. A relaxation (dropped
    # prefix conjuncts) would reach nil without it, and the native replay
    # would still confirm the claim.
    check f.outcome == cfoSolvedExact
    check f.coverage == ccoIntendedCovered
    check f.flipCounters.byCoverage[ccoIntendedCovered] == 1
    let h = replayed(nilable(), f.materialized)
    check h.r == nil
  test "the allocated arm of a nil-capable field reaches its gate":
    liveHits = 0
    check plain(nilable(), liveGate).coverageHits == 1
    check liveHits == 0
    let r = run(nilable(), liveGate)
    check r.stats.concolicYield.intendedCovered > 0
    check liveHits > 0
    check r.coverageHits == 2
  test "INFEASIBLE: a just(nil) field is never allocated, nothing is claimed":
    twinHits = 0
    let r = run(nilOnly(), twinGate)
    # modelled (bound nil), not declined to a free parameter
    check r.stats.concolicYield.paramsConcretized == 0
    check r.stats.concolicYield.intendedCovered == 0
    check twinHits == 0
    check r.coverageHits == 1
  test "a just of a non-nil constant ref is not guessed: it declines":
    constHits = 0
    let r = run(constLive(), constGate)
    check r.stats.concolicYield.paramsConcretized > 0
    check r.stats.concolicYield.intendedCovered == 0
  test "a ref built by a map function's parameter reaches its gate":
    paramHits = 0
    check plain(fromParam(), paramGate).coverageHits == 1
    check paramHits == 0
    let r = run(fromParam(), paramGate)
    checkpoint "concretized " & $r.stats.concolicYield.paramsConcretized
    check r.stats.concolicYield.drawsSymbolicated > 0
    check r.stats.concolicYield.intendedCovered > 0
    check paramHits > 0
    check r.coverageHits == 2
  test "INFEASIBLE: a map parameter's ref field cannot exceed itself":
    paramTwinHits = 0
    let r = run(fromParam(), paramTwinGate)
    check r.stats.concolicYield.intendedCovered == 0
    check paramTwinHits == 0
    check r.coverageHits == 1
