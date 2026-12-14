## RFC-0016 HRV-13e item 2, the shapes that stay free (a Table or HashSet is
## no longer one: it binds from its draws, see the last test). Each is a strategy
## whose draw layout the assist cannot state, so the property's parameter binds
## free (`paramsConcretized`): a flip cannot steer it and a campaign claims
## nothing over it. Pinned so that a later change that lowers one must move its
## pin on purpose. The shapes that ARE lowered are in
## `tsymex_0016_hrv13h_mapped`, each with a twin.

import std/[unittest, strutils, tables, sets]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc seqGate(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] - s[0] == 77777: discard "gate"
  else: discard "miss"

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

proc intGate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc lenGate4(s: seq[int]) =
  if s.len == 4: discard "a"
  else: discard "b"

proc tableGate(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t.hasKey(77777): discard "gate"
  else: discard "miss"

proc setGate(t: HashSet[int]) {.cover.} =
  if t.len == 2 and 77777 in t: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

var varPair = map(integers(0, 100000), integers(0, 100000))
let letPair = map(integers(0, 100000), integers(0, 100000))

# A closure VALUE: its body is not recoverable, so it cannot be walked.
proc makeOffset(k: int): proc(x: int): int = (proc(x: int): int = x + k)
let opaqueFn = makeOffset(1000)

suite "HRV-13e item 2 declines: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "HRV-13e item 2 declines: shapes that bind free":
  test "an element with filter conjuncts does not grow under a flip":
    # `lists(integers(..).filter(p), ..)`: a new element would have to satisfy
    # the filter, which the growth slots do not state.
    let conj = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoGt, lit: 5)
    let lay = ConcolicLayout(kind: clList, listMax: 0, parts: @[
      ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[conj],
                     lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: lay)]
    let trace = @[booleanChoice(true, 0.9), integerChoice(9, 0, 100000, 0),
                  booleanChoice(true, 0.9), integerChoice(8, 0, 100000, 0),
                  booleanChoice(false, 0.9)]
    check concolicFlip(lenGate4, trace, b, 0).coverage != ccoIntendedCovered
    # twin: the same layout without the conjunct does grow.
    let free = ConcolicLayout(kind: clList, listMax: 0, parts: @[
      ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                     lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])
    check concolicFlip(lenGate4, trace,
      @[ConcolicParamBinding(kind: cbLayout, layout: free)], 0).coverage ==
      ccoIntendedCovered

  test "a var-bound product binds free; its let-bound twin is bound":
    let a = run(varPair, pairGate)
    check a.stats.concolicYield.intendedCovered == 0
    check a.stats.concolicYield.paramsConcretized > 0
    let b = run(letPair, pairGate)
    check b.coverageHits == 2
    check b.stats.concolicYield.paramsConcretized == 0

  test "a seq of recursive elements binds from its draws (no longer declined)":
    # Each element's `oneOf` choice is pinned to the recorded one, so the
    # draw structure is fixed (`clOneOf`). The opaque-branch twins, which
    # stay free, are in `tsymex_0016_hrv13h_recseq`.
    let el = recursive(integers(0, 100000),
                       proc(c: Strategy[int]): Strategy[int] =
                         oneOf([c, c.map(proc(x: int): int = x + 1)]), 2)
    let r = run(lists(el, 2, 6), seqGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check r.stats.concolicYield.paramsConcretized == 0

  test "a scalar mapped by a closure VALUE is not steered":
    # `dkOpaque` binds the parameter as the draw itself (`cbDrawLinked`), so the
    # solver's model claims the gate (`intendedCovered`) while the native run,
    # where the value is `draw + 1000`, never takes it. The pin is the native
    # fact: the campaign does not reach the gate.
    let r = run(integers(0, 100000).map(opaqueFn), intGate)
    check r.coverageHits == 1
    # the flip still solves (on the draw), but it is not claimed as intended
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.solvedExact +
          r.stats.concolicYield.solvedOptimistic > 0
    check r.stats.concolicYield.unrelatedCoverage > 0
    # twin: a walkable lambda is exact and counts as intended.
    let t = run(integers(0, 100000).map(proc(x: int): int = x + 1000), intGate)
    check t.coverageHits == 2
    check t.stats.concolicYield.intendedCovered > 0

  test "tables and sets bind from their draws (no longer declined)":
    # A Table or HashSet is built by folding the recorded draws through the
    # walker's own `[]=` / `incl` (`clTable`, `clSet`), so a gate over its
    # contents is reached. The opaque-key and opaque-value shapes, which stay
    # free, are pinned in `tsymex_0016_hrv13h_tableset`.
    let a = run(tables(integers(0, 100000), integers(0, 9), 0, 4), tableGate)
    check a.coverageHits == 2
    check a.stats.concolicYield.intendedCovered > 0
    check a.stats.concolicYield.paramsConcretized == 0
    let b = run(sets(integers(0, 100000), 0, 4), setGate)
    check b.coverageHits == 2
    check b.stats.concolicYield.intendedCovered > 0
    check b.stats.concolicYield.paramsConcretized == 0
