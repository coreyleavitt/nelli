## RFC-0016 slice 114n'': float table values. A drawn `Table` with a float32
## VALUE binds as a float32 draw does (the float64 draw rounded, 114z); a
## trailing table of float values or keys grows under a flip, each grown slot
## a fresh float64 draw (IEEE bits) bound as a recorded slot is, under the
## draw's own domain; and `derive`'s float32 strategy is `float32s`, so a
## derived type with a float32 field is steerable. About 6 campaigns per
## binary (memory).

import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc valTenth(t: Table[int, float32]) {.cover.} =
  ## 0.1'f32 is not the float64 0.1: the value must be the rounded draw.
  if t.getOrDefault(77777, 0.0'f32) == 0.1'f32: discard "gate"
  else: discard "miss"

proc valTooHigh(t: Table[int, float32]) {.cover.} =
  # the value domain ends at 1000.0
  if t.getOrDefault(77777, 0.0'f32) > 1000.5'f32: discard "gate"
  else: discard "miss"

proc derTenth(y: float32) {.cover.} =
  ## 0.1'f32 is not the float64 0.1: the value is the rounded draw.
  if y == 0.1'f32: discard "gate"
  else: discard "miss"

proc growF64(t: Table[float, float]) {.cover.} =
  if t.len >= 3 and t.getOrDefault(2.5, 0.0) == 7.25: discard "gate"
  else: discard "miss"

proc growF32TooHigh(t: Table[float, float32]) {.cover.} =
  # keys are drawn from [0, 1000]: no grown key reaches 5000
  if t.len >= 3 and t.getOrDefault(5000.0, 0.0'f32) == 1.0'f32: discard "gate"
  else: discard "miss"

proc f32Len3(t: Table[int, float32]) =
  if t.len == 3: discard "a"
  else: discard "b"

proc f32KeyLen3(t: Table[float32, int]) =
  if t.len == 3: discard "a"
  else: discard "b"

proc fLen3(t: Table[float, float]) =
  if t.len == 3: discard "a"
  else: discard "b"

proc fseed(k, v: float64): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), floatChoice(k, 0.0, 10.0, false, 0.0),
    floatChoice(v, 0.0, 10.0, false, 0.0), booleanChoice(false, 0.9)]

proc fb(): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout, layout: ConcolicLayout(kind: clTable,
    parts: @[ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[]),
             ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])],
    listMax: 6))]

template runSeed(strat, prop, sd: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[sd]), assist = assist)

template plainSeed(strat, prop, sd: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[sd]))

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

suite "114n'' float32 table values":
  test "floor":
    check parseInt(symexWalkerVersion) >= 953
  test "a float32 table value that needs the rounding is reached":
    let strat = tables(integers(77777, 77777), float32s(0.0'f32, 1000.0'f32, false), 1, 1)
    check plain(strat, valTenth).coverageHits == 1
    reached run(strat, valTenth)
  test "twin: a float32 value gate past the domain claims nothing":
    claimsNothing run(tables(integers(77777, 77777),
                             float32s(0.0'f32, 1000.0'f32, false), 1, 1), valTooHigh)

let f64Seed = @[booleanChoice(true, 0.9), floatChoice(1.0, 0.0, 1000.0, false, 0.0),
                floatChoice(1.0, 0.0, 1000.0, false, 0.0),
                booleanChoice(false, 0.9)]

suite "114n'' float table growth":
  test "grown float32 keys are distinct AFTER rounding":
    # Four float32s lie in [1, 1 + 3 ulp]; the float64 draws in that range
    # are far more numerous, so slots that skip the rounding collide natively.
    let hi = 1.0 + 3.0 * 1.1920928955078125e-7
    let tr = @[booleanChoice(true, 0.9), floatChoice(1.0, 1.0, hi, false, 0.0),
               integerChoice(5, 0, 100, 0), booleanChoice(false, 0.9)]
    let r = concolicFlip(f32KeyLen3, tr,
      @[ConcolicParamBinding(kind: cbLayout, layout: ConcolicLayout(kind: clTable,
        parts: @[ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[]),
                 ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                                lHasDom: true, lLo: 0, lHi: 100)],
        listMax: 6))], 0)
    check r.coverage == ccoIntendedCovered
    var t: Table[float32, int]
    var i = 1
    while r.materialized[i - 1].boolVal:
      t[float32(r.materialized[i].floatVal)] = int(toInt64(r.materialized[i + 1].intVal))
      i += 3
    check t.len == 3
  test "a float-keyed, float-valued table grows (a folded key cell)":
    let strat = tables(floats(0.0, 1000.0, false), floats(0.0, 1000.0, false), 0, 6)
    check plainSeed(strat, growF64, f64Seed).coverageHits == 1
    let r = runSeed(strat, growF64, f64Seed)
    check r.coverageHits == 2
    check r.stats.concolicYield.paramsConcretized == 0
  test "grown float slots stay in their domain, keys distinct and not NaN":
    # An unconstrained grown slot would be solved outside [0, 10] (or NaN).
    let r = concolicFlip(fLen3, fseed(1.0, 1.0), fb(), 0)
    check r.coverage == ccoIntendedCovered
    var t: Table[float, float]
    var i = 1
    while r.materialized[i - 1].boolVal:
      let k = r.materialized[i].floatVal
      let v = r.materialized[i + 1].floatVal
      check k >= 0.0 and k <= 10.0
      check v >= 0.0 and v <= 10.0
      t[k] = v
      i += 3
    check t.len == 3
    # float32 values: the same domain, through the rounded binding
    let rf = concolicFlip(f32Len3, @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
      floatChoice(1.0, 0.0, 10.0, false, 0.0), booleanChoice(false, 0.9)],
      @[ConcolicParamBinding(kind: cbLayout, layout: ConcolicLayout(kind: clTable,
        parts: @[ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                                lHasDom: true, lLo: 0, lHi: 100000),
                 ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])],
        listMax: 6))], 0)
    check rf.coverage == ccoIntendedCovered
    check rf.materialized.len == 10
    for at in [2, 5, 8]:
      check rf.materialized[at].floatVal >= 0.0 and rf.materialized[at].floatVal <= 10.0
  test "twin: a float32 key gate outside the key domain claims nothing":
    let strat = tables(floats(0.0, 1000.0, false),
                       float32s(0.0'f32, 1000.0'f32, false), 0, 6)
    check plainSeed(strat, growF32TooHigh, f64Seed).coverageHits == 1
    let r = runSeed(strat, growF32TooHigh, f64Seed)
    check r.coverageHits == 1

suite "114n'' derived float32":
  test "a derived float32 strategy is steerable":
    # A derived OBJECT is one opaque `newStrategy` (no layout), so the
    # derived float32 leaf is exercised through `arbitrary(float32)` itself.
    let strat = arbitrary(float32)
    check plain(strat, derTenth).coverageHits == 1
    reached run(strat, derTenth)
