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

# --- Named declines (slice 114ab10', third pass) ----------------------------
# A fresh payload binds only under a domain recorded at layout build: a bare
# `floats(..)` / `strings(..)` call over closed arguments, whose string
# alphabet is ASCII. Each payload below has no such domain, so the untaken
# some arm is not bound and a recorded none is not re-aimed at the payload:
# the exact flip is infeasible and the bounded relaxation finds a seed that
# keeps the none (`cfoSolvedOptimistic`, `ccoUnrelatedCoverage`).

let mappedF = oneOf([
  just(none(float)),
  map(map(floats(0.0, 10.0, allowNan = false), proc(x: float): float = x * 0.5),
      proc(x: float): Option[float] = some(x))])
let filteredF = oneOf([
  just(none(float)),
  map(filter(floats(0.0, 10.0, allowNan = false), proc(x: float): bool = x != 3.0),
      proc(x: float): Option[float] = some(x))])
let mappedS = oneOf([
  just(none(string)),
  map(map(strings(0, 5), proc(x: string): string = x & "!"),
      proc(x: string): Option[string] = some(x))])
let filteredS = oneOf([
  just(none(string)),
  map(filter(strings(0, 5), proc(x: string): bool = x != "q"),
      proc(x: string): Option[string] = some(x))])
let latinS = oneOf([
  just(none(string)),
  map(strings(intervals([(0x61'i32, 0x7a'i32), (0xe9'i32, 0xe9'i32)]), 0, 5),
      proc(x: string): Option[string] = some(x))])
let badS = oneOf([
  just(none(string)),
  map(strings(5, 2), proc(x: string): Option[string] = some(x))])
let f32 = oneOf([
  just(none(float32)),
  map(float32s(0'f32, 10'f32, allowNan = false),
      proc(x: float32): Option[float32] = some(x))])
let boundF = flatMap(floats(0.0, 5.0, allowNan = false),
  proc(lo: float): Strategy[Option[float]] =
    oneOf([just(none(float)),
           map(floats(lo, lo + 10.0, allowNan = false),
               proc(x: float): Option[float] = some(x))]))

proc dfGate(o: Option[float]) {.cover.} =
  if o.get(-1.0) == 2.5: inc bHits
  else: discard "miss"

proc dsGate(o: Option[string]) {.cover.} =
  if o.get("") == "ab": inc bHits
  else: discard "miss"

proc d32Gate(o: Option[float32]) {.cover.} =
  if o.get(-1'f32) == 2.5'f32: inc bHits
  else: discard "miss"

proc isSome32(o: Option[float32]): bool = o.isSome
proc isSomeF(o: Option[float]): bool = o.isSome

proc dnGate(o: Option[float]) {.cover.} =
  if o.isNone: inc bHits
  else: discard "miss"
proc isSomeS(o: Option[string]): bool = o.isSome

template noneDeclines(strat, gate, isSome: untyped) =
  ## The named decline: a recorded none aimed at the payload is not re-aimed.
  let s = strat
  let tr = recordedArm(s, isSome, wantSome = false)
  let f = concolicAssist(s, gate).bridge(tr, 0).flip
  check f.outcome == cfoSolvedOptimistic
  check f.coverage == ccoUnrelatedCoverage
  check not isSome(replayed(s, f.materialized))

template noneDeclinesS(strat, gate, isSome: untyped) =
  ## The named decline for a string payload: no relaxation keeps the gate's
  ## equality satisfiable over the none arm's "" either.
  let s = strat
  let tr = recordedArm(s, isSome, wantSome = false)
  let f = concolicAssist(s, gate).bridge(tr, 0).flip
  checkpoint "outcome " & $f.outcome & " " & $f.coverage & " " & $f.materialized.len
  check f.outcome == cfoUnsat
  check f.coverage == ccoNotApplicable

proc noneTrace[T](s: Strategy[Option[T]]): seq[ChoiceNode] =
  ## a recorded none of a strategy whose some arm raises
  for seed in 1'u64 .. 500'u64:
    var ds = newDataSource(initSplitMix64(seed))
    try:
      if s.generate(ds).isNone: return ds.recorded
    except ValueError: discard
  doAssert false, "no seed recorded none"

suite "114ab10' named declines":
  test "DECLINE: a mapped float payload has no domain; none stays none":
    noneDeclines(mappedF, dfGate, isSomeF)
  test "a mapped float payload's recorded some still flips to none":
    # the taken arm binds from its own draws; only the untaken arms must be
    # fresh-bindable, and `none` always is
    let tr = recordedArm(mappedF, isSomeF, wantSome = true)
    let f = concolicAssist(mappedF, dnGate).bridge(tr, 0).flip
    check f.outcome == cfoSolvedExact
    check f.coverage == ccoIntendedCovered
    check replayed(mappedF, f.materialized).isNone
  test "DECLINE: a filtered float payload has no domain; none stays none":
    noneDeclines(filteredF, dfGate, isSomeF)
  test "DECLINE: a mapped string payload has no domain; none stays none":
    noneDeclinesS(mappedS, dsGate, isSomeS)
  test "DECLINE: a filtered string payload has no domain; none stays none":
    noneDeclinesS(filteredS, dsGate, isSomeS)
  test "DECLINE: a non-ASCII string alphabet is not modelled; none stays none":
    noneDeclinesS(latinS, dsGate, isSomeS)
  test "DECLINE: a payload strategy that raises has no domain":
    let tr = noneTrace(badS)
    let f = concolicAssist(badS, dsGate).bridge(tr, 0).flip
    checkpoint "outcome " & $f.outcome & " " & $f.coverage
    check f.outcome == cfoUnsat
    check f.coverage == ccoNotApplicable
  test "DECLINE: a binder-dependent float payload has no domain; none stays none":
    noneDeclines(boundF, bGate, isSomeF)
  test "a binder-dependent float payload stays exact from its recorded some":
    let tr = recordedArm(boundF, isSomeF, wantSome = true)
    let f = concolicAssist(boundF, bGate).bridge(tr, 0).flip
    check f.outcome == cfoSolvedExact
    check f.coverage == ccoIntendedCovered
    check replayed(boundF, f.materialized).get == 7.5
  test "DECLINE: an Option[float32] parameter is not modelled (no float32 payload)":
    let tr = recordedArm(f32, isSome32, wantSome = false)
    let f = concolicAssist(f32, d32Gate).bridge(tr, 0).flip
    check f.outcome == cfoUnmodelable
    check f.coverage == ccoNotApplicable
    let tr2 = recordedArm(f32, isSome32, wantSome = true)
    let f2 = concolicAssist(f32, d32Gate).bridge(tr2, 0).flip
    check f2.outcome == cfoUnmodelable
    check f2.coverage == ccoNotApplicable
