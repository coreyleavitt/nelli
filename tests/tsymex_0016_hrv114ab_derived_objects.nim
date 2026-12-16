## RFC-0016 slice 114ab: a derived object carries a concolic layout. `arbitrary`
## of an object or ref object type is `map(arbitrary(F1), .., arbitrary(Fn),
## ctor)` -- the product combinator the layout already reads -- so the draws
## the layout lists ARE the draws the value is built from, and a field of a
## derived type is steerable. A constructor that is not the fields in
## declaration order declines the whole parameter. (A case object declined
## here too until slice 114ab'', which derives it as a per-tag `oneOf`.)

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import nelli/[rng, datasource]
import nelli/serialize

type
  Rec = object
    a: int
    b: float32
    s: string
  Outer = object
    inner: Rec
    k: int
  RObj = ref object
    a: int
    b: float32
  Kind = enum kA, kB
  Var = object
    case k: Kind
    of kA: x: int
    of kB: y: int
  Tri = object
    x, y, z: int
  Wrap = object
    t: Tri
    n: int

proc recGate(r: Rec) {.cover.} =
  if r.a == 31337 and r.b == 0.5'f32 and r.s == "go": discard "gate"
  else: discard "miss"

proc outerGate(o: Outer) {.cover.} =
  if o.inner.a == 777 and o.k == 5 and o.inner.b == 0.25'f32: discard "gate"
  else: discard "miss"

proc refGate(r: RObj) {.cover.} =
  if r.a == 4242 and r.b == 0.25'f32: discard "gate"
  else: discard "miss"

proc varGate(v: Var) {.cover.} =
  if v.k == kB and v.y == 9999: discard "gate"
  else: discard "miss"

proc infeasibleGate(r: Rec) {.cover.} =
  if r.a > 100 and r.a < 50 and r.s == "go": discard "gate"
  else: discard "miss"

proc wrapGate(w: Wrap) {.cover.} =
  if w.t.x == 11 and w.t.y == 22 and w.n == 5: discard "gate"
  else: discard "miss"

proc mkTriSwap(a, b, c: int): Tri = Tri(x: b, y: a, z: c)
proc mkTriPartial(a, b: int): Tri = Tri(x: a, y: b, z: 7)

proc mkWrap(t: Tri, n: int): Wrap = Wrap(t: t, n: n)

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

proc fp(ds: DataSource): string =
  ## An FNV-1a fingerprint of the recorded choices (with their constraints) and
  ## the spans: the choice sequence a strategy produced.
  var h = 14695981039346656037'u64
  for b in toBytes(ds.recorded):
    h = (h xor uint64(b)) * 1099511628211'u64
  for sp in ds.spans:
    for v in [sp.label, sp.start, sp.finish]:
      h = (h xor uint64(v)) * 1099511628211'u64
  $ds.recorded.len & ":" & $ds.spans.len & ":" & toHex(h)

proc drawFp[T](s: Strategy[T]; seed: uint64): string =
  var ds = newDataSource(initSplitMix64(seed))
  for _ in 0 ..< 5: discard s.generate(ds)
  fp(ds)

suite "114ab derived objects":
  test "a derived int + float32 + string object reaches a multi-field gate":
    let strat = arbitrary(Rec)
    check plain(strat, recGate).coverageHits == 1
    reached run(strat, recGate)
  test "a nested derived object reaches a gate across both levels":
    let strat = arbitrary(Outer)
    check plain(strat, outerGate).coverageHits == 1
    reached run(strat, outerGate)
  test "a derived ref object reaches its gate":
    let strat = arbitrary(RObj)
    check plain(strat, refGate).coverageHits == 1
    reached run(strat, refGate)
  test "a case object is bound through its per-tag arms (slice 114ab'')":
    # Bound, not declined free; the per-arm goals are pinned in
    # `tsymex_0016_hrv114ab11_case_object.nim`.
    let r = run(arbitrary(Var), varGate)
    check r.stats.concolicYield.paramsConcretized == 0
    check r.stats.concolicYield.intendedCovered > 0
  test "the derived strategies draw the choice sequence they always did":
    check drawFp(arbitrary(Rec), 7'u64) == "15:0:72077CEAB2B0766D"
    check drawFp(arbitrary(Outer), 7'u64) == "20:0:9724FF0728B46FBB"
    check drawFp(arbitrary(RObj), 7'u64) == "10:0:F545D4054C4277B4"
    # re-recorded by slice 114ab'' (was "10:0:30F2ACCB4B3E0F6B"): a case
    # object now draws as a per-tag `oneOf` (arm mutes, then the arm index,
    # then the arm's fields) instead of the inline tag-then-fields draws
    check drawFp(arbitrary(Var), 7'u64) == "20:0:922D54A417F9A8F5"
  test "twin: an infeasible gate over a derived object claims nothing":
    # bound (nothing concretized), yet the gate cannot be claimed
    let r = run(arbitrary(Rec), infeasibleGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.paramsConcretized == 0
  test "a nested object built with its fields swapped is declined whole":
    let strat = map(map(integers(low(int), high(int)), integers(low(int), high(int)),
                integers(low(int), high(int)), mkTriSwap),
                    integers(low(int), high(int)), mkWrap)
    claimsNothing run(strat, wrapGate)
  test "a nested object built without covering every field is declined whole":
    let strat = map(map(integers(low(int), high(int)), integers(low(int), high(int)), mkTriPartial),
                    integers(low(int), high(int)), mkWrap)
    claimsNothing run(strat, wrapGate)
