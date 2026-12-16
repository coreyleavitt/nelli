## RFC-0016 slice 114ab5: a ref field inside a derived value object. The
## derived strategy builds `Holder(r: InnerR(a: .., b: ..), k: ..)` in one
## object constructor, so its ref field is always allocated (derive emits an
## `nnkObjConstr`, which allocates for a ref type, and only a direct
## self-reference leaf is ever `nil`). Under `concolicAssist` the walk of that
## generator used to abort with a `KeyError` in `nilDerefFork`; a property over
## an ordinary derived type must never crash the fuzzer. A hand-written
## strategy that can produce a `nil` field must be modelled exactly: neither
## assumed non-nil nor assumed nil. Each property counts its own gate
## executions; the count is the ground truth the metric must agree with.
##
## The parameter is declined, not steered (slice 114ab5, option b): the
## layout binder has no arm for a product layout over a ref field, and the
## map call `nelliMapFn(nelliDraws[0], ..)` passes a ref by value, which the
## parser declines (S8cq `sharedTouch`). The decline is pinned so a later
## slice that models the field replaces these pins with a reach.

import std/[unittest, strutils]
import nelli
import nelli/concolic

type
  InnerR = ref object
    a: int
    b: int
  Holder = object
    r: InnerR
    k: int

var holderHits, nilHits, liveHits, neverHits: int

proc holderGate(h: Holder) {.cover.} =
  if h.r.a == 777 and h.r.b == 888 and h.k == 5: inc holderHits
  else: discard "miss"

proc nilGate(h: Holder) {.cover.} =
  if h.r == nil and h.k == 31337: inc nilHits
  else: discard "miss"

proc liveGate(h: Holder) {.cover.} =
  if h.r != nil and h.r.a == 777 and h.k == 31337: inc liveHits
  else: discard "miss"

proc neverGate(h: Holder) {.cover.} =
  ## the derived strategy never produces a nil field: unreachable
  if h.r == nil and h.k == 31337: inc neverHits
  else: discard "miss"

proc mkHolder(r: InnerR; k: int): Holder = Holder(r: r, k: k)

proc nilable(): Strategy[Holder] =
  map(oneOf([just(InnerR(nil)), arbitrary(InnerR)]), integers(0, 1_000_000),
      mkHolder)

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

suite "114ab5 nested ref fields of derived objects":
  test "floor":
    check parseInt(symexWalkerVersion) >= 955
  test "a derived object's nested ref field walks, declines, and claims nothing":
    # the walk dereferences `h.r` (it raised `KeyError` in `nilDerefFork`)
    let strat = arbitrary(Holder)
    holderHits = 0
    check plain(strat, holderGate).coverageHits == 1
    check holderHits == 0
    let r = run(strat, holderGate)
    check r.stats.concolicYield.drawsSymbolicated > 0
    check r.stats.concolicYield.paramsConcretized > 0
    check r.stats.concolicYield.intendedCovered == 0
    check holderHits == 0
    check r.coverageHits == 1
  test "a derived ref field is never nil: the nil arm claims nothing":
    neverHits = 0
    let r = run(arbitrary(Holder), neverGate)
    check neverHits == 0
    check r.stats.concolicYield.intendedCovered == 0
    check r.coverageHits == 1
  test "a field that can be nil: neither arm is assumed, nothing is claimed":
    let strat = nilable()
    nilHits = 0
    liveHits = 0
    check plain(strat, nilGate).coverageHits == 1
    check plain(strat, liveGate).coverageHits == 1
    let rn = run(strat, nilGate)
    let rl = run(strat, liveGate)
    # a claim stands only with the native run behind it
    if rn.stats.concolicYield.intendedCovered > 0: check nilHits > 0
    if rl.stats.concolicYield.intendedCovered > 0: check liveHits > 0
    # declined today: the parameter binds free, so a flip over it claims nothing
    check rn.stats.concolicYield.paramsConcretized > 0
    check rl.stats.concolicYield.paramsConcretized > 0
    check rn.stats.concolicYield.intendedCovered == 0
    check rl.stats.concolicYield.intendedCovered == 0
    check nilHits == 0
    check liveHits == 0
