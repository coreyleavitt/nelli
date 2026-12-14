## RFC-0016 HRV-13e item 3: a flip can lengthen a list. A solution that needs
## more elements than the trace recorded produces a choice sequence that draws
## the extra `(continue, element)` pairs, so the target is reached. Hand-built
## traces go through `concolicFlip`; the end-to-end reach checks go through the
## public `fuzz` entry with `concolicAssist`. Each exact pin has a refuting
## twin (a list at its `maxLen`, a recorded list forced at its `maxLen`, an
## element outside its domain, a list that is not the layout's last segment).

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc lenGate3(s: seq[int]) =
  if s.len == 3: discard "a"
  else: discard "b"

proc lenGate20(s: seq[int]) =
  if s.len == 20: discard "a"
  else: discard "b"

proc elemGate(s: seq[int]) =
  if s.len == 3 and s[2] == 77777: discard "a"
  else: discard "b"

proc elemGateNo(s: seq[int]) =
  if s.len == 3 and s[2] == 150000: discard "a"
  else: discard "b"

proc headGate(p: (seq[int], int)) =
  if p[0].len == 3: discard "a"
  else: discard "b"

proc growGate(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] - s[0] == 77777:
    discard "gate"
  else:
    discard "miss"

proc bytesGrow(b: seq[byte]) {.cover.} =
  if b.len == 4 and b[3] == 0x7F'u8:
    discard "gate"
  else:
    discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

proc intLeaf(): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])

proc domLeaf(lo, hi: int64): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                 lHasDom: true, lLo: lo, lHi: hi)

proc listBinding(el: ConcolicLayout, mx = 0): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clList, parts: @[el], listMax: mx))]

proc listOf2(p = 0.9): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(6, 0, 100000, 0),
    booleanChoice(false, p)]

proc shape(t: seq[ChoiceNode]): string =
  for n in t:
    if n.kind == ckBoolean: result.add(if n.boolVal: 'T' else: 'F')
    else: result.add 'i'

suite "RFC-0016 HRV-13e item 3: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "RFC-0016 HRV-13e item 3: a list grows under a flip":
  test "s.len == 3 from a recorded 2 draws one more pair, before the final false":
    let r = concolicFlip(lenGate3, listOf2(), listBinding(intLeaf()), 0)
    checkpoint "outcome=" & $r.outcome & " shape=" & shape(r.materialized)
    check r.coverage == ccoIntendedCovered
    check shape(r.materialized) == "TiTiTiF"

  test "the new element is the solver's: grow, then flip the element's decision":
    # `s.len == 3 and s[2] == 77777` is two decisions: the first flip grows the
    # list (the element is the solver's free choice), the second, over the
    # grown trace, pins that element.
    let b = listBinding(intLeaf())
    let r1 = concolicFlip(elemGate, listOf2(), b, 0)
    check r1.coverage == ccoIntendedCovered
    check shape(r1.materialized) == "TiTiTiF"
    let r2 = concolicFlip(elemGate, r1.materialized, b, 1)
    check r2.coverage == ccoIntendedCovered
    check shape(r2.materialized) == "TiTiTiF"
    check toInt64(r2.materialized[5].intVal) == 77777

  test "twin: an element outside the recorded domain claims nothing":
    let b = listBinding(intLeaf())
    let r1 = concolicFlip(elemGateNo, listOf2(), b, 0)
    check r1.coverage == ccoIntendedCovered
    let r2 = concolicFlip(elemGateNo, r1.materialized, b, 1)
    check r2.coverage != ccoIntendedCovered

  test "an empty recorded list grows under the layout's literal domain":
    let b = listBinding(domLeaf(0, 100000))
    let r1 = concolicFlip(elemGate, @[booleanChoice(false, 0.9)], b, 0)
    checkpoint "outcome=" & $r1.outcome & " shape=" & shape(r1.materialized)
    check r1.coverage == ccoIntendedCovered
    check shape(r1.materialized) == "TiTiTiF"
    let r2 = concolicFlip(elemGate, r1.materialized, b, 1)
    check r2.coverage == ccoIntendedCovered
    check toInt64(r2.materialized[5].intVal) == 77777

  test "twin: the literal domain bounds the new element":
    let b = listBinding(domLeaf(0, 1000))
    let r1 = concolicFlip(elemGate, @[booleanChoice(false, 0.9)], b, 0)
    check r1.coverage == ccoIntendedCovered
    let r2 = concolicFlip(elemGate, r1.materialized, b, 1)
    check r2.coverage != ccoIntendedCovered

  test "twin: an empty recorded list with no known domain declines":
    let r = concolicFlip(lenGate3, @[booleanChoice(false, 0.9)],
                         listBinding(intLeaf()), 0)
    check r.coverage != ccoIntendedCovered

  test "twin: the layout's maxLen bounds the grown list":
    check concolicFlip(lenGate3, listOf2(), listBinding(intLeaf(), 3), 0).coverage ==
      ccoIntendedCovered
    check concolicFlip(lenGate3, listOf2(), listBinding(intLeaf(), 2), 0).coverage !=
      ccoIntendedCovered

  test "twin: a list recorded at its maxLen (final false forced) does not grow":
    let r = concolicFlip(lenGate3, listOf2(0.0), listBinding(intLeaf()), 0)
    check r.coverage != ccoIntendedCovered

  test "a flip grows by at most concolicGrowSlots":
    check concolicFlip(lenGate20, listOf2(), listBinding(intLeaf()), 0).coverage !=
      ccoIntendedCovered   # 18 extra pairs > 16

  test "twin: a list that is not the layout's last segment does not grow":
    let b = @[ConcolicParamBinding(kind: cbLayout,
      layout: ConcolicLayout(kind: clProduct, parts: @[
        ConcolicLayout(kind: clList, parts: @[intLeaf()]), intLeaf()]))]
    let r = concolicFlip(headGate, listOf2() & @[integerChoice(9, 0, 100000, 0)], b, 0)
    check r.coverage != ccoIntendedCovered

suite "RFC-0016 HRV-13e item 3: through fuzz + concolicAssist":
  test "a solver-only gate that needs a longer list is reached":
    let r = run(lists(integers(0, 100000), 0, 8), growGate)
    check r.coverageHits == 2
    check r.stats.provenanceCounts[pvConcolic] > 0
    check r.stats.concolicYield.intendedCovered > 0

  test "twin: the same gate with maxLen 3 claims nothing":
    let r = run(lists(integers(0, 100000), 0, 3), growGate)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

  test "a bytes() payload grows to the length the gate needs":
    let r = run(bytes(0, 8), bytesGrow)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "twin: bytes(0, 3) cannot reach a length-4 gate":
    let r = run(bytes(0, 3), bytesGrow)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
