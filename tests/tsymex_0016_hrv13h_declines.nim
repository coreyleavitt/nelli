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

let letPair = map(integers(0, 100000), integers(0, 100000))

# A closure VALUE: its body is not recoverable, so it cannot be walked.
proc makeOffset(k: int): proc(x: int): int = (proc(x: int): int = x + k)
let opaqueFn = makeOffset(1000)

suite "HRV-13e item 2 declines: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "HRV-13e item 2 declines: shapes that bind free":
  test "an element with an unresolvable conjunct draw does not grow under a flip":
    # Slices 114s/114w: a grown slot states each conjunct over the draw it
    # names (`drawIndex` relative to the element: 0 its own, -2 the previous
    # element; see `tsymex_0016_hrv114w_xconj_grow`). `drawIndex` 1 is the
    # next continue flag, a draw no slot variable stands for: it declines.
    proc layoutAt(off: int): ConcolicLayout =
      let conj = ConcolicConjunct(drawIndex: off, a: 1, b: 0, op: ccoGt, lit: 5)
      ConcolicLayout(kind: clList, listMax: 0, parts: @[
        ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[conj],
                       lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])
    let trace = @[booleanChoice(true, 0.9), integerChoice(9, 0, 100000, 0),
                  booleanChoice(true, 0.9), integerChoice(8, 0, 100000, 0),
                  booleanChoice(false, 0.9)]
    for off in [1, -1, 2, -100]:
      check concolicFlip(lenGate4, trace,
        @[ConcolicParamBinding(kind: cbLayout, layout: layoutAt(off))],
        0).coverage != ccoIntendedCovered
    # twins: the element's own draw and the previous element do grow, and so
    # does the same layout without the conjunct.
    for off in [0, -2]:
      check concolicFlip(lenGate4, trace,
        @[ConcolicParamBinding(kind: cbLayout, layout: layoutAt(off))],
        0).coverage == ccoIntendedCovered
    let free = ConcolicLayout(kind: clList, listMax: 0, parts: @[
      ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                     lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])
    check concolicFlip(lenGate4, trace,
      @[ConcolicParamBinding(kind: cbLayout, layout: free)], 0).coverage ==
      ccoIntendedCovered

  test "a let-bound product is bound":
    # Its `var` twin is bound too, and confirmed against the native value
    # (`tsymex_0016_hrv13h_varbound`).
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

  test "a scalar mapped by a closure VALUE is steered by inversion":
    # Slice 114v. `dkOpaque` used to bind the parameter as the draw itself
    # (`cbDrawLinked`), so the solver's model claimed a gate the native run,
    # where the value is `draw + 1000`, never took (`coverageHits == 1`). The
    # parameter now binds free and a solved value is inverted through the
    # strategy by concrete evaluation, verified before it is a seed; the
    # shapes it cannot invert are pinned in `tsymex_0016_hrv114v_opaque_map`.
    let r = run(integers(0, 100000).map(opaqueFn), intGate)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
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
