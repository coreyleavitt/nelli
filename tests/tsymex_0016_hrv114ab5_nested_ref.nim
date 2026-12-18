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
## Slice 114ab5': the field is steered. The layout binder allocates the ref
## field as the constructor does (a fresh, non-nil cell holding the drawn
## fields), and the map call `nelliMapFn(nelliDraws[0], ..)` is walked: the
## ref it passes sits in a field of the wrapper's own by-value tuple, a slot
## no routine can overwrite but through its name, so the callee's cursor over
## it never outlives its cell (S8cq). A ref actual whose slot the callee CAN
## overwrite (a field of a heap object it reaches) still declines.

import std/[unittest, strutils, sets]
import nelli
import nelli/concolic
import nelli/symex
import ./s8cu_helpers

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

type
  Cell = ref object
    r: InnerR

proc pFree(h: Holder) =
  ## a free parameter's ref field may be nil, or not: neither is assumed
  if h.r == nil and h.k == 31337: symexTarget("free_nil")
  if h.r != nil and h.r.a == 777: symexTarget("free_live")

proc pTup(x: int) =
  ## the ref sits in a local tuple's own slot: the callee cannot overwrite
  ## it, and its write through the ref is the heap's (read back through `c`)
  var c: InnerR
  new c
  c.a = x
  var t = (c, 1)
  let f = proc (r: InnerR; k: int): int = (r.a = r.a + k; r.a)
  let v = f(t[0], t[1])
  if v == 51 and c.a == 51: symexTarget("tup_51")

proc pSlot(x: int) =
  ## the ref sits in a heap cell the callee reaches and overwrites: under
  ## ARC/ORC the formal is a cursor over the freed cell (no defined answer)
  var c: Cell
  new c
  c.r = InnerR(a: x)
  let f = proc (r: InnerR; cc: Cell): int = (cc.r = InnerR(a: 50); r.a)
  let v = f(c.r, c)
  if v == x: symexTarget("slot_rx")

var natHits: HashSet[string]
for x in [1, 50]:
  symexCaptureBegin()
  pTup(x)
  for h in symexCaptureEnd(): natHits.incl h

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
    check parseInt(symexWalkerVersion) >= 956
  test "a derived object's nested ref field reaches its gate":
    let strat = arbitrary(Holder)
    holderHits = 0
    check plain(strat, holderGate).coverageHits == 1
    check holderHits == 0
    let r = run(strat, holderGate)
    check r.stats.concolicYield.drawsSymbolicated > 0
    check r.stats.concolicYield.intendedCovered > 0
    check holderHits > 0
    check r.coverageHits == 2
  test "a derived ref field is never nil: the nil arm claims nothing":
    neverHits = 0
    let r = run(arbitrary(Holder), neverGate)
    check neverHits == 0
    check r.stats.concolicYield.intendedCovered == 0
    check r.coverageHits == 1
  test "a field that can be nil: neither arm is assumed, each arm is claimed natively":
    let strat = nilable()
    nilHits = 0
    liveHits = 0
    check plain(strat, nilGate).coverageHits == 1
    check plain(strat, liveGate).coverageHits == 1
    check nilHits == 0
    check liveHits == 0
    let rn = run(strat, nilGate)
    let rl = run(strat, liveGate)
    # a claim stands only with the native run behind it
    if rn.stats.concolicYield.intendedCovered > 0: check nilHits > 0
    if rl.stats.concolicYield.intendedCovered > 0: check liveHits > 0
    # slice 114ab9: `just(nil)` is a nil leaf, the recorded arm binds
    # exactly (nil, or a fresh live cell), and each gate is reached
    check rn.stats.concolicYield.intendedCovered > 0
    check rl.stats.concolicYield.intendedCovered > 0
    check nilHits > 0
    check liveHits > 0
    # the free binding models nil exactly: each arm is satisfiable
    check pinFind(pFree, tLabel("free_nil")).status == sxSat
    check pinFind(pFree, tLabel("free_live")).status == sxSat
  test "a ref actual in a frame-owned slot is walked; its writes are the heap's":
    check "tup_51" in natHits
    let r = pinFind(pTup, tLabel("tup_51"))
    var parts: seq[string]
    for e in r.errors: parts.add $e.kind & ": " & e.msg
    checkpoint $r.status & " [" & parts.join(", ") & "]"
    check r.status == sxSat
  test "SOUNDNESS: a ref actual in a slot the callee overwrites still declines":
    let r = symexFind(pSlot, tLabel("slot_rx"))
    var parts: seq[string]
    var shared = false
    for e in r.errors:
      parts.add $e.kind & ": " & e.msg
      # K9c: the decline is named by its kind, not only by its message
      if e.kind == feUnsupportedOp and
         "a by-value argument may share its memory" in e.msg: shared = true
    checkpoint $r.status & " [" & parts.join(", ") & "]"
    check r.status == sxUnknown
    check shared
