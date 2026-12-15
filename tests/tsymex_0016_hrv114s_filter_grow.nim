## RFC-0016 slice 114s: a list grows under a flip when its element carries
## filter conjuncts. A grown element satisfies the same conjuncts as a
## recorded one, instantiated over its own fresh variable. The replay stays
## the arbiter: every reach pin is end to end through `fuzz`.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc lenGate4(s: seq[int]) =
  if s.len == 4: discard "a"
  else: discard "b"

proc elemGate9(s: seq[int]) =
  if s.len == 4 and s[3] == 9: discard "a"
  else: discard "b"

proc evenGate(s: seq[int]) {.cover.} =
  if s.len >= 12 and s[11] == 778: discard "gate"
  else: discard "miss"

proc lowGate(s: seq[int]) {.cover.} =
  if s.len >= 12 and s[11] == 50: discard "gate"
  else: discard "miss"

# A native filter rejects the whole example, and `fuzz`'s one fallback seed
# has no retry, so a filtered-element list started from nothing runs zero
# iterations (measured: iterations = 0 for every `lists(..filter..)` with and
# without the assist). The campaigns therefore start from one hand-recorded
# accepted seed: two elements, both passing the filter.
let filtSeed = @[booleanChoice(true, 0.9), integerChoice(900, 0, 1000, 0),
                 booleanChoice(true, 0.9), integerChoice(800, 0, 1000, 0),
                 booleanChoice(false, 0.9)]

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[filtSeed]), assist = assist)

template runNoAssist(strat, prop: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[filtSeed]))

proc gtLayout(): ConcolicLayout =
  let conj = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoGt, lit: 5)
  ConcolicLayout(kind: clList, listMax: 0, parts: @[
    ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[conj],
                   lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])

let rec2 = @[booleanChoice(true, 0.9), integerChoice(9, 0, 100000, 0),
             booleanChoice(true, 0.9), integerChoice(8, 0, 100000, 0),
             booleanChoice(false, 0.9)]

suite "114s: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "114s: a filtered element grows":
  test "grown elements satisfy the conjunct":
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: gtLayout())]
    let r = concolicFlip(lenGate4, rec2, b, 0)
    check r.coverage == ccoIntendedCovered
    check r.materialized.len == 9
    check toInt64(r.materialized[5].intVal) > 5
    check toInt64(r.materialized[7].intVal) > 5

  test "grown elements respect an upper-bound conjunct the solver would not pick":
    # `x < 3` over the domain 0..100000: an unconstrained slot is solved to
    # a large value (measured: 34465), so this fails if a grown slot drops
    # the conjunct (the mutation run).
    let conj = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoLt, lit: 3)
    let lay = ConcolicLayout(kind: clList, listMax: 0, parts: @[
      ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[conj],
                     lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: lay)]
    let tr = @[booleanChoice(true, 0.9), integerChoice(1, 0, 100000, 0),
               booleanChoice(true, 0.9), integerChoice(2, 0, 100000, 0),
               booleanChoice(false, 0.9)]
    let r = concolicFlip(lenGate4, tr, b, 0)
    check r.coverage == ccoIntendedCovered
    check r.materialized.len == 9
    check toInt64(r.materialized[5].intVal) < 3
    check toInt64(r.materialized[7].intVal) < 3

  test "a grown element is pinned by a later decision, within the filter":
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: gtLayout())]
    let r1 = concolicFlip(elemGate9, rec2, b, 0)
    check r1.coverage == ccoIntendedCovered
    let r2 = concolicFlip(elemGate9, r1.materialized, b, 1)
    check r2.coverage == ccoIntendedCovered
    check toInt64(r2.materialized[7].intVal) == 9

  test "twin: a conjunct on a draw other than the element's own declines":
    var lay = gtLayout()
    lay.parts[0].lConjuncts[0].drawIndex = 1
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: lay)]
    check concolicFlip(lenGate4, rec2, b, 0).coverage != ccoIntendedCovered

suite "114s: through fuzz + concolicAssist":
  # `x >= 100` is a modelled conjunct; `x mod 2 == 0` is not an affine
  # comparison, so it stays a decline (the layout is free).
  test "a filtered list grows to reach s[11] == 778":
    let strat = lists(integers(0, 1000).filter(proc(x: int): bool = x >= 100), 0, 20)
    let base = runNoAssist(strat, evenGate)
    checkpoint "baseline hits=" & $base.coverageHits
    let r = run(strat, evenGate)
    checkpoint "assist hits=" & $r.coverageHits & " intended=" &
      $r.stats.concolicYield.intendedCovered
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

  test "twin: a target the filter excludes (s[11] == 50 < 100) claims nothing":
    let strat = lists(integers(0, 1000).filter(proc(x: int): bool = x >= 100), 0, 20)
    let r = run(strat, lowGate)
    # The gate edge is never hit. `intendedCovered` is not asserted zero: the
    # `s.len >= 12` decision alone is a legitimate growth reach.
    check r.coverageHits == 1
