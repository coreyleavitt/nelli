## RFC-0016 slice 114ab10: `distinct` and `Option` fields of a derived object
## are steered exactly.
##
## A `distinct` field derives as `map(arbitrary(Base), proc(u): D = D(u))`.
## Its value representation is the base's: the field binds as its base's
## draw, boxed in the distinct sort (the walker ejects it back wherever the
## property converts it). A distinct over a range keeps the range's domain.
##
## An `Option[T]` field derives as
## `oneOf([just(none(T)), map(arbitrary(T), proc(x): Option[T] = some(x))])`.
## Its IR value is the object `(val: T, has: bool)`: the none arm is
## `(default(T), false)` and draws nothing, the some arm is `(x, true)` over
## the payload's own draw. The recorded arm binds from the trace, the other
## from fresh variables, so a flip can move a recorded `some` to `none` and a
## recorded `none` to `some`.
##
## Each property counts its own gate executions: the native ground truth
## every claim must agree with. A gate is ONE decision on the steered field.
## A conjunction `a and b` is two decisions (the short-circuit `a`, then the
## `if` over the merged value), and a flip aimed at the `if` from a trace
## whose `a` was false lands on a seed that flips `a` without taking the
## `if`: unrelated by definition, and equally so for a plain `int` field.
## `unrelatedCoverage == 0` holds the binding to every claim it makes only
## when the gate has no such second decision. A gate over two fields sums
## the `ord` of each test instead: each `ord` is a value if (no native edge,
## so its claim stands on value evidence) and the gate's `if` is the one
## decision with a native edge, which no flip lands on without taking it.
## An Option gate reads
## the payload through `get(otherwise)` (a value if): `get()`'s own raise
## check is a decision no flip under its `isSome` prefix can take, and the
## optimistic relaxation's landing there is unrelated by the same rule. Before this slice both fields declined the
## whole parameter.

import std/[unittest, strutils, options]
import nelli
import nelli/concolic
import nelli/choice
import nelli/[rng, datasource]
import nelli/symex

type
  Dist = distinct int
  Pct = range[0 .. 1000]
  DistR = distinct Pct
  WithDist = object
    d: Dist
    n: int
  WithDistR = object
    d: DistR
    n: int
  WithOpt = object
    o: Option[int]
    n: int
  WithOptR = object
    o: Option[Pct]
    n: int

var distHits, distRHits, distRTwinHits, someHits, noneHits, optTwinHits: int

proc distGate(w: WithDist) {.cover.} =
  if int(w.d) == 31337: inc distHits
  else: discard "miss"

proc distRGate(w: WithDistR) {.cover.} =
  if int(w.d) == 777: inc distRHits
  else: discard "miss"

proc distRTwinGate(w: WithDistR) {.cover.} =
  ## the base strategy draws in [0, 1000]: unreachable
  if int(w.d) == 31337: inc distRTwinHits
  else: discard "miss"

proc someGate(w: WithOpt) {.cover.} =
  # `get(otherwise)` is a value if, and only the some arm yields 31337
  if ord(w.o.get(0) == 31337) + ord(w.n == 4242) == 2: inc someHits
  else: discard "miss"

proc noneGate(w: WithOpt) {.cover.} =
  if ord(w.o.isNone) + ord(w.n == 4242) == 2: inc noneHits
  else: discard "miss"

proc optTwinGate(w: WithOptR) {.cover.} =
  ## the payload strategy draws in [0, 1000]: unreachable
  if int(w.o.get(Pct(0))) > 1000: inc optTwinHits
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

proc recordedArm(wantSome: bool): seq[ChoiceNode] =
  ## a trace whose option field recorded the `some` arm (or the `none` arm)
  for seed in 1'u64 .. 500'u64:
    var ds = newDataSource(initSplitMix64(seed))
    let w = arbitrary(WithOpt).generate(ds)
    if w.o.isSome == wantSome: return ds.recorded
  doAssert false, "no seed recorded the wanted arm"

template flipBoth(assist, tr: untyped): seq[ChoiceNode] =
  ## The gate records three decisions: the two `ord` value ifs (the option
  ## test, then `w.n == 4242`) and the gate's `if`. A flip keeps every
  ## earlier decision as its prefix, so the `if` itself is unsat from a trace
  ## whose conjuncts were both false. Flip the option test (decision 0), then
  ## `n` (decision 1) from the seed that produced: the second flip's prefix
  ## holds the option test at the arm the first flip bound.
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

suite "114ab10 distinct and Option fields":
  test "floor":
    check parseInt(symexWalkerVersion) >= 963
  test "a distinct int field reaches its gate":
    distHits = 0
    check plain(arbitrary(WithDist), distGate).coverageHits == 1
    check distHits == 0
    let r = run(arbitrary(WithDist), distGate)
    let y = r.stats.concolicYield
    checkpoint "concretized " & $y.paramsConcretized
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check r.coverageHits == 2
    check distHits > 0
  test "a distinct range field reaches its gate":
    distRHits = 0
    check plain(arbitrary(WithDistR), distRGate).coverageHits == 1
    check distRHits == 0
    let r = run(arbitrary(WithDistR), distRGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check r.coverageHits == 2
    check distRHits > 0
  test "INFEASIBLE: a distinct range field outside its range claims nothing":
    distRTwinHits = 0
    let r = run(arbitrary(WithDistR), distRTwinGate)
    let y = r.stats.concolicYield
    # modelled (bound from its draw), not declined to a free parameter
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check distRTwinHits == 0
    check r.coverageHits == 1
  test "an Option field's some arm reaches a payload equality":
    someHits = 0
    check plain(arbitrary(WithOpt), someGate).coverageHits == 1
    check someHits == 0
    let r = run(arbitrary(WithOpt), someGate)
    let y = r.stats.concolicYield
    checkpoint "concretized " & $y.paramsConcretized
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check r.coverageHits == 2
    check someHits > 0
  test "an Option field's none arm reaches its gate":
    noneHits = 0
    check plain(arbitrary(WithOpt), noneGate).coverageHits == 1
    check noneHits == 0
    let r = run(arbitrary(WithOpt), noneGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check r.coverageHits == 2
    check noneHits > 0
  test "flipping a recorded some to none binds the untaken none arm":
    let tr = recordedArm(wantSome = true)
    check replayed(arbitrary(WithOpt), tr).o.isSome
    let w = replayed(arbitrary(WithOpt),
                     flipBoth(concolicAssist(arbitrary(WithOpt), noneGate), tr))
    check w.o.isNone
    check w.n == 4242
  test "flipping a recorded none to some binds the untaken payload":
    let tr = recordedArm(wantSome = false)
    check replayed(arbitrary(WithOpt), tr).o.isNone
    let w = replayed(arbitrary(WithOpt),
                     flipBoth(concolicAssist(arbitrary(WithOpt), someGate), tr))
    check w.o.isSome
    check w.o.get == 31337
    check w.n == 4242
  test "INFEASIBLE: an Option payload outside its range claims nothing":
    optTwinHits = 0
    let r = run(arbitrary(WithOptR), optTwinGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check optTwinHits == 0
    check r.coverageHits == 1
