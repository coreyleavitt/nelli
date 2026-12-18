## RFC-0016 slice 114ab10': an `Option` field whose payload is a float, a
## string or a ref is steered exactly.
##
## Slice 114ab10 bound an `Option[T]` field of a derived object over an int
## `T`: the none arm `(default(T), false)`, the some arm `(x, true)` over the
## payload's own layout. Any other payload declined the whole parameter.
## The payload's layout is now the one a plain field of that type binds as:
## a float draw, a string draw, or a ref the derived constructor allocates.
## `Option[ref T]` is the one-field object `(val: ref T)` in `std/options`:
## `none` is the nil `val` and `some` asserts a non-nil payload, so the
## model's none arm is nil and its some arm a fresh, live cell (a derived
## ref type always allocates); the two never alias.
##
## Gate shape (slice 114ab10): each goal sums `ord`s rather than `and`-ing
## its conjuncts, so the gate's `if` is the one decision with a native edge;
## each infeasible twin is a single unreachable decision. A flip from a
## recorded `some` to `none` needs only the untaken none arm bound fresh; the
## reverse needs fresh payload draws: a ref payload's int fields, or one
## float or string draw under the payload strategy's own domain (its
## constraints, sampled from the strategy when the layout is built), so a
## fresh payload outside `floats(0.0, 10.0)` or past `strings()`' 100
## characters is never claimed.

import std/[unittest, strutils, options]
import nelli
import nelli/concolic
import nelli/choice
import nelli/[rng, datasource]
import nelli/symex

type
  Pct = range[0 .. 1000]
  Box = ref object
    a: Pct
  WithF = object
    o: Option[float]
    n: int
  WithS = object
    s: Option[string]
    n: int
  WithR = object
    r: Option[Box]
    n: int

var fHits, fNoneHits, fTwinHits, sHits, sNoneHits, sTwinHits: int
var rHits, rNoneHits, rTwinHits: int
var bHits, bTwinHits: int

let bounded = oneOf([
  just(none(float)),
  map(floats(0.0, 10.0, allowNan = false),
      proc(x: float): Option[float] = some(x))])

proc bGate(o: Option[float]) {.cover.} =
  if o.get(-1.0) == 7.5: inc bHits
  else: discard "miss"

proc bTwinGate(o: Option[float]) {.cover.} =
  ## the payload strategy draws in [0.0, 10.0]: unreachable
  if o.get(-1.0) > 10.0: inc bTwinHits
  else: discard "miss"

proc fGate(w: WithF) {.cover.} =
  if ord(w.o.get(0.0) == 31337.5) + ord(w.n == 4242) == 2: inc fHits
  else: discard "miss"

proc fNoneGate(w: WithF) {.cover.} =
  if ord(w.o.isNone) + ord(w.n == 4242) == 2: inc fNoneHits
  else: discard "miss"

proc fTwinGate(w: WithF) {.cover.} =
  ## no float exceeds +Inf: unreachable
  if w.o.get(0.0) > Inf: inc fTwinHits
  else: discard "miss"

proc sGate(w: WithS) {.cover.} =
  if ord(w.s.get("") == "zz9") + ord(w.n == 4242) == 2: inc sHits
  else: discard "miss"

proc sNoneGate(w: WithS) {.cover.} =
  if ord(w.s.isNone) + ord(w.n == 4242) == 2: inc sNoneHits
  else: discard "miss"

proc sTwinGate(w: WithS) {.cover.} =
  ## the payload strategy draws at most 100 characters: unreachable
  if w.s.get("").len > 100: inc sTwinHits
  else: discard "miss"

proc rGate(w: WithR) {.cover.} =
  if ord(int(w.r.get(Box(a: 0)).a) == 777) + ord(w.n == 4242) == 2: inc rHits
  else: discard "miss"

proc rNoneGate(w: WithR) {.cover.} =
  if ord(w.r.isNone) + ord(w.n == 4242) == 2: inc rNoneHits
  else: discard "miss"

proc rTwinGate(w: WithR) {.cover.} =
  ## the payload's field draws in [0, 1000]: unreachable
  if int(w.r.get(Box(a: 0)).a) > 1000: inc rTwinHits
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

proc recordedArm[T](s: Strategy[T]; isSome: proc(w: T): bool;
                    wantSome: bool): seq[ChoiceNode] =
  ## a trace whose option field recorded the `some` arm (or the `none` arm)
  for seed in 1'u64 .. 500'u64:
    var ds = newDataSource(initSplitMix64(seed))
    let w = s.generate(ds)
    if isSome(w) == wantSome: return ds.recorded
  doAssert false, "no seed recorded the wanted arm"

template flipBoth(assist, tr: untyped): seq[ChoiceNode] =
  ## Flip the option test (decision 0), then `n` (decision 1) from the seed
  ## that produced (slice 114ab10's chained flips).
  block:
    let a = assist
    let f0 = a.bridge(tr, 0).flip
    check f0.outcome == cfoSolvedExact
    check f0.coverage == ccoIntendedCovered
    let f1 = a.bridge(f0.materialized, 1).flip
    check f1.outcome == cfoSolvedExact
    check f1.coverage == ccoIntendedCovered
    f1.materialized

proc replayed[T](s: Strategy[T], t: seq[ChoiceNode]): T =
  var ds = newReplaySource(t)
  s.generate(ds)

template reaches(strat, gate: untyped; hits: var int) =
  hits = 0
  check plain(strat, gate).coverageHits == 1
  check hits == 0
  let r = run(strat, gate)
  let y = r.stats.concolicYield
  checkpoint "concretized " & $y.paramsConcretized & " intended " &
    $y.intendedCovered & " unrelated " & $y.unrelatedCoverage
  check y.paramsConcretized == 0
  check y.intendedCovered > 0
  check y.unrelatedCoverage == 0
  check r.coverageHits == 2
  check hits > 0

template someReachesBy(strat, gate, isSome: untyped; hits: var int): untyped =
  ## The gate reached from a recorded some by chained flips (the payload
  ## equality, then `n`), confirmed by the gate's own native arm.
  block:
    let s = strat
    let tr = recordedArm(s, isSome, wantSome = true)
    let w = replayed(s, flipBoth(concolicAssist(s, gate), tr))
    hits = 0
    gate(w)
    check hits == 1
    w

template noneFlipsToSome(strat, gate, isSome: untyped; hits: var int): untyped =
  ## A recorded none re-aimed at the some arm: the payload's fresh draw is
  ## solved and replayed (then `n`), confirmed by the gate's native arm.
  block:
    let s = strat
    let tr = recordedArm(s, isSome, wantSome = false)
    check not isSome(replayed(s, tr))
    let w = replayed(s, flipBoth(concolicAssist(s, gate), tr))
    hits = 0
    gate(w)
    check hits == 1
    w

template noneNeverLeavesDomain(strat, gate, isSome: untyped) =
  ## A recorded none aimed at a payload outside the strategy's domain: no
  ## exact solve, nothing intended, and no off-domain payload replayed.
  let s = strat
  let tr = recordedArm(s, isSome, wantSome = false)
  let f = concolicAssist(s, gate).bridge(tr, 0).flip
  check f.outcome != cfoSolvedExact
  check f.coverage != ccoIntendedCovered

template claimsNothing(strat, gate: untyped; hits: var int) =
  hits = 0
  let r = run(strat, gate)
  let y = r.stats.concolicYield
  checkpoint "concretized " & $y.paramsConcretized & " intended " &
    $y.intendedCovered
  # modelled (bound from its draws), not declined to a free parameter
  check y.paramsConcretized == 0
  check y.drawsSymbolicated > 0
  check y.intendedCovered == 0
  check hits == 0
  check r.coverageHits == 1

suite "114ab10' Option payloads of float, string and ref":
  test "floor":
    check parseInt(symexWalkerVersion) >= 971

  test "an Option[float] some arm reaches a payload equality":
    reaches(arbitrary(WithF), fGate, fHits)
  test "chained flips from a recorded Option[float] some":
    let w = someReachesBy(arbitrary(WithF), fGate,
                          proc(w: WithF): bool = w.o.isSome, fHits)
    check w.o.get == 31337.5
    check w.n == 4242
  test "flipping a recorded Option[float] none to some draws the payload":
    let w = noneFlipsToSome(arbitrary(WithF), fGate,
                            proc(w: WithF): bool = w.o.isSome, fHits)
    check w.o.get == 31337.5
    check w.n == 4242
  test "an Option[float] none arm reaches its gate":
    reaches(arbitrary(WithF), fNoneGate, fNoneHits)
  test "flipping a recorded Option[float] some to none":
    let tr = recordedArm(arbitrary(WithF), proc(w: WithF): bool = w.o.isSome,
                         wantSome = true)
    check replayed(arbitrary(WithF), tr).o.isSome
    let w = replayed(arbitrary(WithF),
                     flipBoth(concolicAssist(arbitrary(WithF), fNoneGate), tr))
    check w.o.isNone
    check w.n == 4242
  test "INFEASIBLE: an Option[float] payload above +Inf claims nothing":
    claimsNothing(arbitrary(WithF), fTwinGate, fTwinHits)

  test "an Option[string] some arm reaches a payload equality":
    reaches(arbitrary(WithS), sGate, sHits)
  test "chained flips from a recorded Option[string] some":
    let w = someReachesBy(arbitrary(WithS), sGate,
                          proc(w: WithS): bool = w.s.isSome, sHits)
    check w.s.get == "zz9"
    check w.n == 4242
  test "flipping a recorded Option[string] none to some draws the payload":
    let w = noneFlipsToSome(arbitrary(WithS), sGate,
                            proc(w: WithS): bool = w.s.isSome, sHits)
    check w.s.get == "zz9"
    check w.n == 4242
  test "an Option[string] none arm reaches its gate":
    reaches(arbitrary(WithS), sNoneGate, sNoneHits)
  test "flipping a recorded Option[string] some to none":
    let tr = recordedArm(arbitrary(WithS), proc(w: WithS): bool = w.s.isSome,
                         wantSome = true)
    check replayed(arbitrary(WithS), tr).s.isSome
    let w = replayed(arbitrary(WithS),
                     flipBoth(concolicAssist(arbitrary(WithS), sNoneGate), tr))
    check w.s.isNone
    check w.n == 4242
  test "INFEASIBLE: an Option[string] payload past its length bound claims nothing":
    claimsNothing(arbitrary(WithS), sTwinGate, sTwinHits)

  test "an Option[ref] some arm reaches a payload field equality":
    reaches(arbitrary(WithR), rGate, rHits)
  test "an Option[ref] none arm reaches its gate":
    reaches(arbitrary(WithR), rNoneGate, rNoneHits)
  test "flipping a recorded Option[ref] some to none":
    let tr = recordedArm(arbitrary(WithR), proc(w: WithR): bool = w.r.isSome,
                         wantSome = true)
    check replayed(arbitrary(WithR), tr).r.isSome
    let w = replayed(arbitrary(WithR),
                     flipBoth(concolicAssist(arbitrary(WithR), rNoneGate), tr))
    check w.r.isNone
    check w.n == 4242
  test "flipping a recorded Option[ref] none to some allocates the payload":
    let tr = recordedArm(arbitrary(WithR), proc(w: WithR): bool = w.r.isSome,
                         wantSome = false)
    check replayed(arbitrary(WithR), tr).r.isNone
    let w = replayed(arbitrary(WithR),
                     flipBoth(concolicAssist(arbitrary(WithR), rGate), tr))
    check w.r.isSome
    check w.r.get != nil
    check int(w.r.get.a) == 777
    check w.n == 4242
  test "INFEASIBLE: an Option[ref] payload field outside its range claims nothing":
    claimsNothing(arbitrary(WithR), rTwinGate, rTwinHits)
  test "INFEASIBLE: a recorded Option[string] none is never re-aimed past 100 characters":
    noneNeverLeavesDomain(arbitrary(WithS), sTwinGate,
                          proc(w: WithS): bool = w.s.isSome)

  test "a recorded none flips to a payload inside floats(0.0, 10.0)":
    let tr = recordedArm(bounded, proc(o: Option[float]): bool = o.isSome,
                         wantSome = false)
    let f = concolicAssist(bounded, bGate).bridge(tr, 0).flip
    check f.outcome == cfoSolvedExact
    check f.coverage == ccoIntendedCovered
    let o = replayed(bounded, f.materialized)
    check o.isSome
    check o.get == 7.5
  test "INFEASIBLE: a recorded none is never re-aimed above floats' max":
    noneNeverLeavesDomain(bounded, bTwinGate,
                          proc(o: Option[float]): bool = o.isSome)
  test "INFEASIBLE: an Option payload above floats' max claims nothing":
    claimsNothing(bounded, bTwinGate, bTwinHits)
