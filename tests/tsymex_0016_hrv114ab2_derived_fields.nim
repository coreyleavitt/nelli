## RFC-0016 slice 114ab': fields of a derived object. The product's parts are
## told apart by their leaves, a single-field or nested-ref object carries a
## layout, and an enum or distinct field binds through its own draw (a holey
## enum's through its ordinal table); an option field binds through its
## `oneOf` arm (slice 114ab10).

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
  ## in-range ordinals: member index 2 holds value 3, index 3 holds value 4
  Gap = enum gA = 0, gB = 1, gC = 3, gD = 4, gE = 5
  Big = enum b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15
  Dist = distinct int
  WithEnum = object
    c: Col
    n: int
  WithHole = object
    c: Hole
    n: int
  WithBig = object
    c: Big
    n: int
  WithGap = object
    c: Gap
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

var optHits: int
var bigHits, gapCHits, gapDHits, holeHits, gapTwoHits, holeTwoHits: int

proc holeGate(w: WithHole) {.cover.} =
  if w.c == hC and w.n == 4242: inc holeHits
  else: discard "miss"

proc holeTwoGate(w: WithHole) {.cover.} =
  # ordinal 2 is the index of `hC`, never a member's value
  if ord(w.c) == 2 and w.n == 4242: inc holeTwoHits
  else: discard "miss"

proc gapTwoGate(w: WithGap) {.cover.} =
  # ordinal 2 is the hole of `Gap` (and the index of `gC`)
  if ord(w.c) == 2 and w.n == 4242: inc gapTwoHits
  else: discard "miss"

proc bigGate(w: WithBig) {.cover.} =
  if w.c == b11 and w.n == 4242: inc bigHits
  else: discard "miss"

proc gapCGate(w: WithGap) {.cover.} =
  if w.c == gC and w.n == 4242: inc gapCHits
  else: discard "miss"

proc gapDGate(w: WithGap) {.cover.} =
  if w.c == gD and w.n == 4242: inc gapDHits
  else: discard "miss"

proc distGate(w: WithDist) {.cover.} =
  if int(w.d) == 31337 and w.n == 4242: discard "gate"
  else: discard "miss"

proc optGate(w: WithOpt) {.cover.} =
  # `ord`s and `get(otherwise)` are value ifs; the gate's `if` is the one
  # decision with a native edge, and only the some arm yields 31337
  if ord(w.o.get(0) == 31337) + ord(w.n == 4242) == 2: inc optHits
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
  test "an enum draw is its ordinal exactly (sixteen members, one gated)":
    # the property's own counter, not coverage: an off-by-one from draw to
    # ordinal solves a neighbouring member and never reaches the gate
    let strat = arbitrary(WithBig)
    bigHits = 0
    check plain(strat, bigGate).coverageHits == 1
    check bigHits == 0
    reached run(strat, bigGate)
    check bigHits > 0
  test "a holey enum field is steered through its ordinal table":
    # the member index is not the ordinal: the draw is the index, the value
    # the declared ordinal at it. An out-of-range ordinal (9 at index 2) and
    # in-range ones at an index that holds a different value (3 at index 2,
    # 4 at index 3) are each reached, the gate body runs
    let hole = arbitrary(WithHole)
    holeHits = 0
    check plain(hole, holeGate).coverageHits == 1
    check holeHits == 0
    reached run(hole, holeGate)
    check holeHits > 0
    let gap = arbitrary(WithGap)
    gapCHits = 0
    gapDHits = 0
    check plain(gap, gapCGate).coverageHits == 1
    check plain(gap, gapDGate).coverageHits == 1
    check gapCHits == 0
    check gapDHits == 0
    reached run(gap, gapCGate)
    check gapCHits > 0
    reached run(gap, gapDGate)
    check gapDHits > 0
  test "a hole of an enum is never produced or claimed":
    # ordinal 2 is no member of either enum (it is an index of both)
    holeTwoHits = 0
    gapTwoHits = 0
    claimsNothing run(arbitrary(WithHole), holeTwoGate)
    claimsNothing run(arbitrary(WithGap), gapTwoGate)
    check holeTwoHits == 0
    check gapTwoHits == 0
  test "the walker version is at least the ordinal-table floor":
    check parseInt(symexWalkerVersion) >= 960
  test "an option field is steered through its some arm":
    optHits = 0
    check plain(arbitrary(WithOpt), optGate).coverageHits == 1
    check optHits == 0
    reached run(arbitrary(WithOpt), optGate)
    check optHits > 0
  test "a single-field object":
    let strat = arbitrary(One)
    check plain(strat, oneGate).coverageHits == 1
    reached run(strat, oneGate)
    let rs = arbitrary(ROne)
    check plain(rs, roneGate).coverageHits == 1
    reached run(rs, roneGate)
