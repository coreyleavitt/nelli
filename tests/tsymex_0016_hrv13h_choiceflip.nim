## RFC-0016 HRV-13e item 2: a flip may choose another `oneOf` branch. The
## draws of a `oneOf` are one swarm mute boolean per branch, the index into
## the enabled branches, then the chosen branch's draws. The value is the
## `ite` over branches (a choice variable; the recorded branch bound to its
## recorded draws, every other branch to fresh draw variables of its own
## layout), and the materialized seed writes the CHOSEN branch's draws: its
## mute enabled (kept as recorded when it already is), the index re-encoded as
## its rank among the enabled branches, then its draws.
##
## Which flips are allowed: the `oneOf` is the last draw-consuming part (a
## different branch's draws replace everything from its first mute), or every
## branch draws the same number of draws (they replace the recorded span
## exactly, so later draws keep their positions). Anything else stays pinned.
## Every materialized seed is replayed through the real strategy here.

## Measured (c backend, n=6, assisted coverage hits; base c53c1abc / head):
##   seed: 1  2  3  4  5  6  7  8
##   wide  base 1 1 1 2 1 1 1 1, head 2 on every seed (plain fuzz: 1)
##   list  base 1 on every seed, head 2 on every seed
##   deep  base 2 1 1 1 1 1 1 2, head 2 2 2 2 2 2 1 2
## The end-to-end pins use wide seed 1, list seed 1, deep seed 2 (base 1, head 2).

import std/unittest
import nelli
import nelli/concolic
import nelli/choice
import nelli/datasource
import nelli/int128
import nelli/symex

proc gate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc gateNo(x: int) {.cover.} =
  if x == 250000: discard "gate"
  else: discard "miss"

proc never(x: int) =
  if x == 40000: discard "a"
  else: discard "b"

proc listGate(s: seq[int]) {.cover.} =
  if s.len >= 2 and s[1] == 77777: discard "gate"
  else: discard "miss"

proc flipGate(x: int) =
  if x == 77777: discard "a"
  else: discard "b"

proc pairGate(t: (int, int)) =
  if t[0] == 77777: discard "a"
  else: discard "b"

proc makeOffset(k: int): proc(x: int): int = (proc(x: int): int = x + k)
let opaqueFn = makeOffset(1000)

template run(strat, prop: untyped; sd: uint64; n: int): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: sd, maxIterations: n), assist = assist)

template plain(strat, prop: untyped; sd: uint64; n: int): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: sd, maxIterations: n))

template wide(): Strategy[int] =
  oneOf([integers(0, 50), integers(0, 50), integers(0, 50), integers(0, 50),
         integers(0, 50), integers(0, 50), integers(0, 50),
         integers(70000, 80000)])

template wideOpaque(): Strategy[int] =
  oneOf([integers(0, 50), integers(0, 50), integers(0, 50), integers(0, 50),
         integers(0, 50), integers(0, 50), integers(0, 50),
         integers(70000, 80000).map(opaqueFn)])

template deep(): Strategy[int] =
  recursive(integers(0, 50),
            proc(c: Strategy[int]): Strategy[int] =
              oneOf([c, c.map(proc(x: int): int = x + 1), integers(70000, 80000)]), 2)

template elems(): Strategy[int] =
  oneOf([integers(0, 50), integers(0, 50), integers(0, 50), integers(0, 50),
         integers(0, 50), integers(0, 50), integers(0, 50),
         integers(70000, 80000)])

proc domLeaf(lo, hi: int64): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                 lHasDom: true, lLo: lo, lHi: hi)

proc oneOfBinding(parts: varargs[ConcolicLayout]): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clOneOf, parts: @parts))]

proc oneNode(mutes: openArray[bool], pick: int, enabled: int,
             v: int64, lo, hi: int64): seq[ChoiceNode] =
  for m in mutes: result.add booleanChoice(m, 0.8)
  result.add integerChoice(pick, 0, enabled - 1, 0)
  result.add integerChoice(v, lo, hi, 0)

proc shape(t: seq[ChoiceNode]): string =
  for n in t:
    if n.kind == ckBoolean: result.add(if n.boolVal: 'T' else: 'F')
    else: result.add 'i'

proc replayed[T](s: Strategy[T], t: seq[ChoiceNode]): T =
  var ds = newReplaySource(t)
  s.generate(ds)

suite "HRV-13e item 2: a flip chooses another oneOf branch (flip level)":
  test "an enabled other branch: the index is re-encoded and the replay is the gate value":
    # Recorded: both enabled, branch 0 (value 5). Branch 1 holds 70000..80000.
    let b = oneOfBinding(domLeaf(0, 50), domLeaf(70000, 80000))
    let tr = oneNode([true, true], 0, 2, 5, 0, 50)
    let r = concolicFlip(flipGate, tr, b, 0)
    check r.coverage == ccoIntendedCovered
    check shape(r.materialized) == "TTii"
    check r.materialized[2].intVal == toInt128(1)
    let s = oneOf([integers(0, 50), integers(70000, 80000)])
    check replayed(s, r.materialized) == 77777

  test "a muted other branch is enabled; an all-muted recording is read as branch 0":
    let s = oneOf([integers(0, 50), integers(70000, 80000)])
    let b = oneOfBinding(domLeaf(0, 50), domLeaf(70000, 80000))
    # [true, false]: only branch 0 enabled (index 0); branch 1 needs its mute.
    let r1 = concolicFlip(flipGate, oneNode([true, false], 0, 1, 5, 0, 50), b, 0)
    check r1.coverage == ccoIntendedCovered
    check r1.materialized[0].boolVal and r1.materialized[1].boolVal
    check replayed(s, r1.materialized) == 77777
    # [false, false]: the engine enables branch 0; only branch 1 is wanted.
    let r2 = concolicFlip(flipGate, oneNode([false, false], 0, 1, 5, 0, 50), b, 0)
    check r2.coverage == ccoIntendedCovered
    check (not r2.materialized[0].boolVal) and r2.materialized[1].boolVal
    check r2.materialized[2].intVal == toInt128(0)
    check replayed(s, r2.materialized) == 77777
    # [false, true] recorded on branch 1: choosing branch 0 enables its mute,
    # the index becomes the rank 0 of two enabled.
    let b2 = oneOfBinding(domLeaf(70000, 80000), domLeaf(0, 50))
    let r3 = concolicFlip(flipGate, oneNode([false, true], 0, 1, 5, 0, 50), b2, 0)
    check r3.coverage == ccoIntendedCovered
    check replayed(oneOf([integers(70000, 80000), integers(0, 50)]), r3.materialized) == 77777

  test "a nested oneOf in another branch chooses its own inner branch":
    let inner = ConcolicLayout(kind: clOneOf, parts: @[domLeaf(0, 50), domLeaf(70000, 80000)])
    let b = oneOfBinding(domLeaf(0, 50), inner)
    let tr = oneNode([true, true], 0, 2, 5, 0, 50)
    let r = concolicFlip(flipGate, tr, b, 0)
    check r.coverage == ccoIntendedCovered
    check shape(r.materialized) == "TTiTTii"
    let s = oneOf([integers(0, 50), oneOf([integers(0, 50), integers(70000, 80000)])])
    check replayed(s, r.materialized) == 77777

  test "a oneOf nested in the recorded branch has its own choice":
    let inner = ConcolicLayout(kind: clOneOf, parts: @[domLeaf(0, 50), domLeaf(70000, 80000)])
    let b = oneOfBinding(inner, domLeaf(0, 50))
    # Outer picks branch 0 (the inner oneOf), which picks its branch 0.
    let tr = @[booleanChoice(true, 0.8), booleanChoice(true, 0.8), integerChoice(0, 0, 1, 0),
               booleanChoice(true, 0.8), booleanChoice(true, 0.8), integerChoice(0, 0, 1, 0),
               integerChoice(5, 0, 50, 0)]
    let r = concolicFlip(flipGate, tr, b, 0)
    check r.coverage == ccoIntendedCovered
    let s = oneOf([oneOf([integers(0, 50), integers(70000, 80000)]), integers(0, 50)])
    check replayed(s, r.materialized) == 77777

  test "infeasible twin: a value in no branch claims nothing":
    let b = oneOfBinding(domLeaf(0, 50), domLeaf(70000, 80000))
    let tr = oneNode([true, true], 0, 2, 5, 0, 50)
    check concolicFlip(never, tr, b, 0).coverage != ccoIntendedCovered

  test "a branch with an opaque leaf is not bound fresh: nothing is claimed":
    let opaque = ConcolicLayout(kind: clFree)
    let b = oneOfBinding(domLeaf(0, 50), opaque)
    let tr = oneNode([true, true], 0, 2, 5, 0, 50)
    check concolicFlip(flipGate, tr, b, 0).coverage != ccoIntendedCovered

  test "a non-trailing oneOf whose branches draw different counts stays pinned":
    let inner = ConcolicLayout(kind: clOneOf, parts: @[domLeaf(0, 50), domLeaf(70000, 80000)])
    let one = ConcolicLayout(kind: clOneOf, parts: @[domLeaf(0, 50), inner])
    let b = @[ConcolicParamBinding(kind: cbLayout,
      layout: ConcolicLayout(kind: clProduct, parts: @[one, domLeaf(0, 50)]))]
    let tr = oneNode([true, true], 0, 2, 5, 0, 50) & @[integerChoice(3, 0, 50, 0)]
    check concolicFlip(pairGate, tr, b, 0).coverage != ccoIntendedCovered
    # The same with equal counts is exact: positions after it are unchanged.
    let b2 = @[ConcolicParamBinding(kind: cbLayout,
      layout: ConcolicLayout(kind: clProduct, parts: @[
        ConcolicLayout(kind: clOneOf, parts: @[domLeaf(0, 50), domLeaf(70000, 80000)]),
        domLeaf(0, 50)]))]
    let r = concolicFlip(pairGate, tr, b2, 0)
    check r.coverage == ccoIntendedCovered
    check shape(r.materialized) == "TTiii"
    # The trailing draw is the solver's (the property does not read it): it
    # keeps its position and stays inside its own domain.
    check r.materialized[4].kind == ckInteger
    check r.materialized[4].intVal >= toInt128(0) and r.materialized[4].intVal <= toInt128(50)

suite "HRV-13e item 2: a flip chooses another oneOf branch (end to end)":
  test "a gate behind a branch the seed did not take is reached":
    let r = run(wide(), gate, 1'u64, 6)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check plain(wide(), gate, 1'u64, 6).coverageHits == 1

  test "a gate in a list element's other branch is reached (equal draw counts)":
    let r = run(lists(elems(), 2, 2), listGate, 1'u64, 6)
    check r.coverageHits == 2
    check plain(lists(elems(), 2, 2), listGate, 1'u64, 6).coverageHits == 1

  test "a recursive strategy's other branch is reached":
    let r = run(deep(), gate, 2'u64, 6)
    check r.coverageHits == 2
    check plain(deep(), gate, 2'u64, 6).coverageHits == 1

  test "twins: an unreachable gate and an opaque other branch claim nothing":
    let a = run(wide(), gateNo, 1'u64, 6)
    check a.coverageHits == 1
    check a.stats.concolicYield.intendedCovered == 0
    let o = run(wideOpaque(), gate, 1'u64, 6)
    check o.stats.concolicYield.intendedCovered == 0
