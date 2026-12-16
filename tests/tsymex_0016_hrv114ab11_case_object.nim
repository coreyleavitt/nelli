## RFC-0016 slice 114ab'': a derived case object is steered through its
## per-tag `oneOf`.
##
## `derive` emits a case object as `oneOf([<arm_0>, .., <arm_k>])`, one arm
## per discriminator value in declaration order, each arm the field-order
## product `map(arbitrary(common..), arbitrary(arm fields..), proc(..): T =
## T(kind: <tag>, ..))` (an arm with no field at all is `just(T(kind: tag))`).
## The layout reads it as a `clOneOf` of per-tag arms: the discriminator is
## the arm's literal tag, the `oneOf` index is the steering variable, and the
## arm's fields bind from their draws (the recorded arm) or from fresh
## variables (every other arm), so a flip can move the tag.
##
## Each gate is ONE decision on the steered value (see slice 114ab10: a
## conjunction is two decisions). A field of an arm is read under a `case`
## on the discriminator, so the read never raises: the tag test and the field
## test are two separate single decisions. Each property counts its own gate
## executions: the native ground truth every claim must agree with. Before
## this slice the whole parameter bound free (`paramsConcretized`).

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/[rng, datasource]
import nelli/symex

type
  Shape = enum skDot, skLine, skBox
  Pct = range[0 .. 1000]
  Fig = object
    id: int
    case kind: Shape
    of skDot: discard
    of skLine: len: int
    of skBox:
      w: Pct
      h: int
  Only = enum okOnly
  Solo = object
    case kind: Only
    of okOnly: w: Pct

var boxHits, lineHits, idHits, twinHits: int

proc boxGate(f: Fig) {.cover.} =
  if f.kind == skBox:
    if f.h == 4242: inc boxHits
    else: discard "miss"
  else: discard "other"

proc lineGate(f: Fig) {.cover.} =
  if f.kind == skLine: inc lineHits
  else: discard "miss"

proc idGate(f: Fig) {.cover.} =
  if f.id == 4242: inc idHits
  else: discard "miss"

proc twinGate(s: Solo) {.cover.} =
  ## the arm field draws in [0, 1000]: unreachable
  if int(s.w) > 1000: inc twinHits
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

proc recordedTag(want: Shape): seq[ChoiceNode] =
  ## a trace whose case object recorded the `want` arm
  for seed in 1'u64 .. 500'u64:
    var ds = newDataSource(initSplitMix64(seed))
    let f = arbitrary(Fig).generate(ds)
    if f.kind == want: return ds.recorded
  doAssert false, "no seed recorded the wanted arm"

proc replayed[T](s: Strategy[T], t: seq[ChoiceNode]): T =
  var ds = newReplaySource(t)
  s.generate(ds)

suite "114ab'' derived case object":
  test "floor":
    check parseInt(symexWalkerVersion) >= 964
  test "a field of a non-first arm reaches an exact value":
    boxHits = 0
    discard plain(arbitrary(Fig), boxGate)
    check boxHits == 0
    let r = run(arbitrary(Fig), boxGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check boxHits > 0
  test "the discriminator is steered to a non-first tag":
    lineHits = 0
    let r = run(arbitrary(Fig), lineGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.unrelatedCoverage == 0
    check lineHits > 0
  test "a common field reaches an exact value":
    idHits = 0
    check plain(arbitrary(Fig), idGate).coverageHits == 1
    check idHits == 0
    let r = run(arbitrary(Fig), idGate)
    let y = r.stats.concolicYield
    check y.paramsConcretized == 0
    check y.intendedCovered > 0
    check y.unrelatedCoverage == 0
    check r.coverageHits == 2
    check idHits > 0
  test "INFEASIBLE: an arm field outside its strategy range claims nothing":
    twinHits = 0
    let r = run(arbitrary(Solo), twinGate)
    let y = r.stats.concolicYield
    # modelled (bound from its draw), not declined to a free parameter
    check y.paramsConcretized == 0
    check y.drawsSymbolicated > 0
    check y.intendedCovered == 0
    check twinHits == 0
    check r.coverageHits == 1
  test "a bridge flip moves the recorded tag":
    let tr = recordedTag(skDot)
    check replayed(arbitrary(Fig), tr).kind == skDot
    # `lineGate` records one decision, the gate's own `if`: index 0
    let f0 = concolicAssist(arbitrary(Fig), lineGate).bridge(tr, 0).flip
    check f0.outcome == cfoSolvedExact
    check f0.coverage == ccoIntendedCovered
    check replayed(arbitrary(Fig), f0.materialized).kind == skLine
  test "a bridge flip from the first tag binds the untaken arm's field":
    let tr = recordedTag(skDot)
    # `boxGate` records the tag test first: index 0 moves the tag to skBox,
    # then index 1 is the field test under that arm
    let a = concolicAssist(arbitrary(Fig), boxGate)
    let f0 = a.bridge(tr, 0).flip
    check f0.outcome == cfoSolvedExact
    check f0.coverage == ccoIntendedCovered
    check replayed(arbitrary(Fig), f0.materialized).kind == skBox
    let f1 = a.bridge(f0.materialized, 1).flip
    check f1.outcome == cfoSolvedExact
    check f1.coverage == ccoIntendedCovered
    let f = replayed(arbitrary(Fig), f1.materialized)
    check f.kind == skBox
    check f.h == 4242
  test "shrinking heads to the first discriminator value":
    # the `oneOf` index shrinks toward 0 and its mutes toward muted (the
    # never-all-muted fallback is arm 0): the first declared tag
    let r = forAll(arbitrary(Fig), proc(f: Fig) = ensure false)
    check r.outcome == otFalsified
    check r.counterexample.get.kind == skDot
    check r.counterexample.get.id == 0
    # Under `kind == skDot` the mute mask decides the minimum. The shrinker
    # lowers the mask's booleans left to right (false = muted) with the index
    # following toward 0: the first mute lowers freely (skLine or skBox stays
    # enabled), the second too (skBox stays enabled), and the third cannot
    # (all muted is the arm-0 fallback, skDot, which passes). The least
    # failing mask is (muted, muted, enabled): skBox alone, its fields at 0.
    # skLine needs the second mute enabled, larger at that position, and no
    # pass trades a mute flag for a dropped arm field, so skBox is the
    # minimum the per-position reduction justifies.
    let r2 = forAll(arbitrary(Fig), proc(f: Fig) = ensure f.kind == skDot)
    check r2.outcome == otFalsified
    let c2 = r2.counterexample.get
    check c2.kind == skBox
    check c2.id == 0
    check int(c2.w) == 0
    check c2.h == 0
