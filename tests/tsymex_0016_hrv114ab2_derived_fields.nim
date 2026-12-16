## RFC-0016 slice 114ab': fields of a derived object. The product's parts are
## told apart by their leaves, a single-field or nested-ref object carries a
## layout, and an enum or distinct field binds through its own draw; a holey
## enum or an option field declines the whole parameter.

import std/[unittest, strutils, options]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import nelli/[rng, datasource]
import nelli/serialize

type
  Two = object
    a: int
    b: int
  One = object
    a: int
  ROne = ref object
    a: int
  Col = enum cA, cB, cC
  Hole = enum hA = 0, hB = 5, hC = 9
  Dist = distinct int
  WithEnum = object
    c: Col
    n: int
  WithHole = object
    c: Hole
    n: int
  WithDist = object
    d: Dist
    n: int
  WithOpt = object
    o: Option[int]
    n: int
  InnerR = ref object
    a: int
    b: int
  Holder = object
    r: InnerR
    k: int

proc mkTwo(a, b: int): Two = Two(a: a, b: b)

proc twoGate(t: Two) {.cover.} =
  if t.a == 77 and t.b == 150000: discard "gate"
  else: discard "miss"

proc enumGate(w: WithEnum) {.cover.} =
  if w.c == cC and w.n == 4242: discard "gate"
  else: discard "miss"

proc holeGate(w: WithHole) {.cover.} =
  if w.c == hC and w.n == 4242: discard "gate"
  else: discard "miss"

proc distGate(w: WithDist) {.cover.} =
  if int(w.d) == 31337 and w.n == 4242: discard "gate"
  else: discard "miss"

proc optGate(w: WithOpt) {.cover.} =
  if w.o.isSome and w.o.get == 31337 and w.n == 4242: discard "gate"
  else: discard "miss"

proc nestGate(t: (int, (int, int))) {.cover.} =
  if t[0] == 77 and t[1][0] == 150000 and t[1][1] == 33: discard "gate"
  else: discard "miss"

proc oneGate(o: One) {.cover.} =
  if o.a == 31337: discard "gate"
  else: discard "miss"

proc roneGate(o: ROne) {.cover.} =
  if o.a == 31337: discard "gate"
  else: discard "miss"

proc holderGate(h: Holder) {.cover.} =
  if h.r.a == 777 and h.r.b == 888 and h.k == 5: discard "gate"
  else: discard "miss"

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


suite "114ab' derived fields":
  test "the product's parts are not interchangeable (disjoint leaf ranges)":
    let strat = map(integers(0, 100), integers(100000, 200000), mkTwo)
    check plain(strat, twoGate).coverageHits == 1
    reached run(strat, twoGate)
    # a nested product part is told apart from the leaf before it: exchanging
    # the two parts breaks the binding of every draw
    let nest = map(integers(0, 100),
                   map(integers(100000, 200000), integers(0, 50)))
    check plain(nest, nestGate).coverageHits == 1
    reached run(nest, nestGate)
  test "the derived strategies draw the choice sequence they always did":
    # recorded from the code BEFORE the single-field/enum/distinct/ref change
    check drawFp(arbitrary(One), 7'u64) == "5:0:5C99A4D4C022E74F"
    check drawFp(arbitrary(ROne), 7'u64) == "5:0:5C99A4D4C022E74F"
    check drawFp(arbitrary(WithEnum), 7'u64) == "10:0:EBD97688DECF3695"
    check drawFp(arbitrary(WithDist), 7'u64) == "10:0:B3DD41FC17928052"
    check drawFp(arbitrary(Holder), 7'u64) == "15:0:2CA064DF0D786A64"
  test "an enum field is steerable":
    let strat = arbitrary(WithEnum)
    check plain(strat, enumGate).coverageHits == 1
    reached run(strat, enumGate)
  test "a holey enum field is declined whole":
    claimsNothing run(arbitrary(WithHole), holeGate)
  test "an option field is declined whole":
    claimsNothing run(arbitrary(WithOpt), optGate)
  test "a single-field object":
    let strat = arbitrary(One)
    check plain(strat, oneGate).coverageHits == 1
    reached run(strat, oneGate)
    let rs = arbitrary(ROne)
    check plain(rs, roneGate).coverageHits == 1
    reached run(rs, roneGate)
