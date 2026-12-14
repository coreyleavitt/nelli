## RFC-0016 HRV-13d: a compound top-level param of a concolic run (a tuple,
## an array, a seq, `bytes()`) is bound from its draws, so a flip over it
## solves for the strategy's own choice sequence. Every reach check runs
## through the public `fuzz` entry point with `concolicAssist`: a branch only
## a solver can find is reached (`coverageHits`, `pvConcolic`,
## `intendedCovered`), and its infeasible twin claims nothing. The seq length
## model (free below the recorded length when the list ends the trace, pinned
## otherwise) is pinned through `concolicFlip` on hand-built traces.

import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import ./s8cu_helpers

# ---- the gates (`fuzz` + `concolicAssist`) ----------------------------------
proc diffGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777:
    discard "gate"
  else:
    discard "miss"

proc diffGateNo(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 150000:
    discard "gate"
  else:
    discard "miss"

proc namedGate(p: tuple[x, y: int]) {.cover.} =
  if p.x - p.y == 77777:
    discard "gate"
  else:
    discard "miss"

proc oddGateNo(p: (int, int)) {.cover.} =
  if p[0] == 77778:
    discard "gate"
  else:
    discard "miss"

proc arrGate(a: array[3, int]) {.cover.} =
  if a[0] - a[2] == 77777:
    discard "gate"
  else:
    discard "miss"

proc arrGateNo(a: array[3, int]) {.cover.} =
  if a[0] - a[2] == 150000:
    discard "gate"
  else:
    discard "miss"

proc seqGate(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 77777:
    discard "gate"
  else:
    discard "miss"

proc seqGateNo(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 150000:
    discard "gate"
  else:
    discard "miss"

proc bytesGate(b: seq[byte]) {.cover.} =
  if b.len == 3 and int(b[0]) * 65536 + int(b[1]) * 256 + int(b[2]) == 0x7F454C:
    discard "gate"
  else:
    discard "miss"

proc bytesGateNo(b: seq[byte]) {.cover.} =
  if b.len == 3 and int(b[0]) + int(b[1]) == 600:
    discard "gate"
  else:
    discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

template reached(r: FuzzReport) =
  check r.coverageHits == 2
  check r.stats.provenanceCounts[pvConcolic] > 0
  check r.stats.concolicYield.intendedCovered > 0

template claimsNothing(r: FuzzReport) =
  check r.coverageHits == 1
  check r.stats.provenanceCounts[pvConcolic] == 0
  check r.stats.concolicYield.intendedCovered == 0

# ---- the walker verdicts the flips rest on (`pinFind`, refuting twins) ------
# (equalities only: a difference of two free ints overflows natively, and
# that raise is the first thing the walker finds)
proc pfTuple(p: (int, int)) =
  if p[0] == 77777 and p[1] == 33333: symexTarget("hit")
proc pfTupleNo(p: (int, int)) =
  if p[0] == 77777 and p[1] == 33333 and p[0] == p[1]: symexTarget("hit")
proc pfArr(a: array[3, int]) =
  if a[0] == 77777 and a[2] == 33333: symexTarget("hit")
proc pfArrNo(a: array[3, int]) =
  if a[0] == 77777 and a[2] == 33333 and a[0] == a[2]: symexTarget("hit")
proc pfSeq(s: seq[int]) =
  if s.len == 2 and s[1] == 77777 and s[0] == 33333: symexTarget("hit")
proc pfSeqNo(s: seq[int]) =
  if s.len == 2 and s[1] == 77777 and s[0] == 33333 and s[0] == s[1]: symexTarget("hit")
proc pfBytes(b: seq[byte]) =
  if b.len == 3 and b[0] == 0x7F'u8 and b[2] == 0x4C'u8: symexTarget("hit")
proc pfBytesNo(b: seq[byte]) =
  if b.len == 3 and int(b[0]) + int(b[1]) == 600: symexTarget("hit")

# ---- the seq length model (hand-built traces through `concolicFlip`) --------
proc lenGate1(s: seq[int]) =
  if s.len == 1: discard "a"
  else: discard "b"

proc lenGate3(s: seq[int]) =
  if s.len == 3: discard "a"
  else: discard "b"

proc headLenGate(p: (seq[int], int)) =
  if p[0].len == 1: discard "a"
  else: discard "b"

proc listOf2(): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(6, 0, 100000, 0),
    booleanChoice(false, 0.9)]

proc intLeaf(): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])

suite "RFC-0016 HRV-13d: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "RFC-0016 HRV-13d: the walker verdicts over a compound param":
  test "tuple, array, seq, seq[byte]: each sat with a refuting twin":
    check pinFind(pfTuple, tLabel("hit")).status == sxSat
    check pinFind(pfTupleNo, tLabel("hit")).status == sxUnsat
    check pinFind(pfArr, tLabel("hit")).status == sxSat
    check pinFind(pfArrNo, tLabel("hit")).status == sxUnsat
    check pinFind(pfSeq, tLabel("hit")).status == sxSat
    check pinFind(pfSeqNo, tLabel("hit")).status == sxUnsat
    check pinFind(pfBytes, tLabel("hit")).status == sxSat
    check pinFind(pfBytesNo, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-13d: a tuple param is bound from its draws (map(sa, sb))":
  test "a difference of the fields is reached":
    let r = run(map(integers(0, 100000), integers(0, 100000)), diffGate)
    reached r
    check r.stats.concolicYield.paramsConcretized == 0

  test "the infeasible twin (the fields' domain excludes it) claims nothing":
    claimsNothing run(map(integers(0, 100000), integers(0, 100000)), diffGateNo)

  test "the named form map(x = sa, y = sb) is reached":
    reached run(map(x = integers(0, 100000), y = integers(0, 100000)), namedGate)

  test "an affine field (an odd map) cannot be even: claims nothing":
    claimsNothing run(map(integers(0, 100000).map(proc(x: int): int = x * 2 + 1),
                          integers(0, 100000)), oddGateNo)

suite "RFC-0016 HRV-13d: an array param is bound from its draws (arrays)":
  test "a solver-only element difference is reached":
    reached run(arrays[3, int](integers(0, 100000)), arrGate)

  test "the infeasible twin claims nothing":
    claimsNothing run(arrays[3, int](integers(0, 100000)), arrGateNo)

suite "RFC-0016 HRV-13d: a seq param is bound from its draws (lists, bytes)":
  test "a solver-only element difference is reached":
    reached run(lists(integers(0, 100000), 2, 6), seqGate)

  test "the infeasible twin claims nothing":
    claimsNothing run(lists(integers(0, 100000), 2, 6), seqGateNo)

  test "a bytes() magic header is reached":
    reached run(bytes(3, 3), bytesGate)

  test "the infeasible bytes twin (a byte is at most 255) claims nothing":
    claimsNothing run(bytes(3, 3), bytesGateNo)

suite "RFC-0016 HRV-13d: the seq length under a flip":
  test "a trailing list shortens: s.len == 1 from a recorded length 2":
    let bindings = @[ConcolicParamBinding(kind: cbLayout,
      layout: ConcolicLayout(kind: clList, parts: @[intLeaf()]))]
    let r = concolicFlip(lenGate1, listOf2(), bindings, 0)
    checkpoint "outcome=" & $r.outcome & " materialized=" & $r.materialized &
      " collect=" & $r.collectCounters & " flips=" & $r.flipCounters
    check r.coverage == ccoIntendedCovered
    check r.collectCounters.paramsConcretized == 0
    check r.materialized.len == 5
    if r.materialized.len == 5:
      check r.materialized[0].boolVal
      check not r.materialized[2].boolVal

  test "a list grows past the recorded draws: s.len == 3 is reached (HRV-13e item 3)":
    let bindings = @[ConcolicParamBinding(kind: cbLayout,
      layout: ConcolicLayout(kind: clList, parts: @[intLeaf()]))]
    let r = concolicFlip(lenGate3, listOf2(), bindings, 0)
    checkpoint "outcome=" & $r.outcome
    check r.coverage == ccoIntendedCovered
    check r.collectCounters.paramsConcretized == 0
    check r.materialized.len == 7

  test "a list followed by another draw keeps its recorded length":
    let bindings = @[ConcolicParamBinding(kind: cbLayout,
      layout: ConcolicLayout(kind: clProduct,
        parts: @[ConcolicLayout(kind: clList, parts: @[intLeaf()]), intLeaf()]))]
    let r = concolicFlip(headLenGate, listOf2() & @[integerChoice(9, 0, 100000, 0)],
                         bindings, 0)
    checkpoint "outcome=" & $r.outcome
    check r.coverage != ccoIntendedCovered
    check r.collectCounters.paramsConcretized == 0

  test "a layout whose leaf reads a draw of another kind binds free":
    let bindings = @[ConcolicParamBinding(kind: cbLayout,
      layout: ConcolicLayout(kind: clList, parts: @[intLeaf()]))]
    let r = concolicFlip(lenGate1, @[booleanChoice(true, 0.9), booleanChoice(true, 0.9),
                                     booleanChoice(false, 0.9)], bindings, 0)
    check r.collectCounters.paramsConcretized == 1
    check r.coverage != ccoIntendedCovered
