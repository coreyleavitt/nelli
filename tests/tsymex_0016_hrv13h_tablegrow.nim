## RFC-0016 HRV-13e item 2: a flip can grow a Table or HashSet parameter, as
## it lengthens a list. A solution that needs more entries than the trace
## recorded draws the extra `(continue, key, value)` / `(continue, element)`
## groups before the final `false`, each guarded by its continue being true,
## never past the strategy's literal `maxSize`. A repeated key or element
## added by growth does not raise the size, as in Nim: the materialized trace
## is folded here through a real `Table` / `HashSet` (the native run) and must
## be the table the solver chose. Hand-built traces go through `concolicFlip`;
## the reach checks go through `fuzz` with `concolicAssist`.

import std/[unittest, tables, sets]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc lenKey(t: Table[int, int]) =
  if t.len == 4 and t.getOrDefault(9, 0) == 99: discard "a"
  else: discard "b"

proc lenOnly(t: Table[int, int]) =
  if t.len == 3: discard "a"
  else: discard "b"

proc lenFive(t: Table[int, int]) =
  if t.len == 5: discard "a"
  else: discard "b"

proc setGate(s: HashSet[int]) =
  if s.len == 3 and 9 in s: discard "a"
  else: discard "b"

proc setOnly(s: HashSet[int]) =
  if s.len == 3: discard "a"
  else: discard "b"

proc dupTab(t: Table[int, int]) =
  if t.len == 1 and t.getOrDefault(0, 0) == 77: discard "a"
  else: discard "b"

proc dupTabNo(t: Table[int, int]) =
  if t.len == 2: discard "a"
  else: discard "b"

proc dupSetNo(s: HashSet[int]) =
  if s.len == 2: discard "a"
  else: discard "b"

proc growTab(t: Table[int, int]) {.cover.} =
  if t.len == 4 and t.getOrDefault(77777, 0) == 99: discard "gate"
  else: discard "miss"

proc growSet(s: HashSet[int]) {.cover.} =
  if s.len == 3 and 77777 in s: discard "gate"
  else: discard "miss"

proc noTab(t: Table[int, int]) {.cover.} =
  if t.len == 5: discard "gate"
  else: discard "miss"

proc noSet(s: HashSet[int]) {.cover.} =
  if s.len == 3: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

proc domLeaf(lo, hi: int64): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                 lHasDom: true, lLo: lo, lHi: hi)

proc tabBinding(k, v: ConcolicLayout, mx: int): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clTable, parts: @[k, v], listMax: mx))]

proc setBinding(e: ConcolicLayout, mx: int): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clSet, parts: @[e], listMax: mx))]

proc tab2(p = 0.9): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
    integerChoice(6, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(7, 0, 100000, 0),
    integerChoice(8, 0, 100000, 0),
    booleanChoice(false, p)]

proc set2(p = 0.9): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(6, 0, 100000, 0),
    booleanChoice(false, p)]

proc shape(t: seq[ChoiceNode]): string =
  for n in t:
    if n.kind == ckBoolean: result.add(if n.boolVal: 'T' else: 'F')
    else: result.add 'i'

proc foldTable(t: seq[ChoiceNode]): Table[int, int] =
  ## The native run of `tables`: a continue, a key, a value, per entry.
  var i = 0
  while t[i].boolVal:
    result[int(toInt64(t[i + 1].intVal))] = int(toInt64(t[i + 2].intVal))
    i += 3

proc foldSet(t: seq[ChoiceNode]): HashSet[int] =
  var i = 0
  while t[i].boolVal:
    result.incl int(toInt64(t[i + 1].intVal))
    i += 2

suite "RFC-0016 HRV-13e item 2: a table grows under a flip":
  test "t.len == 3 from a recorded 2 draws one more entry before the final false":
    let r = concolicFlip(lenOnly, tab2(), tabBinding(domLeaf(0, 100000), domLeaf(0, 100000), 4), 0)
    check r.coverage == ccoIntendedCovered
    check shape(r.materialized) == "TiiTiiTiiF"
    check foldTable(r.materialized).len == 3

  test "len == 4 and t[9] == 99: grow, then pin the key; the replay is the solver's table":
    let b = tabBinding(domLeaf(0, 100000), domLeaf(0, 100000), 4)
    let r1 = concolicFlip(lenKey, tab2(), b, 0)
    check r1.coverage == ccoIntendedCovered
    check shape(r1.materialized) == "TiiTiiTiiTiiF"
    # `getOrDefault` reads as a presence decision, then the value compare.
    let r2 = concolicFlip(lenKey, r1.materialized, b, 1)
    check r2.coverage == ccoIntendedCovered
    let r3 = concolicFlip(lenKey, r2.materialized, b, 2)
    check r3.coverage == ccoIntendedCovered
    let t = foldTable(r3.materialized)
    check t.len == 4
    check t.getOrDefault(9, 0) == 99

  test "twin: more entries than the maxSize claims nothing":
    let b = tabBinding(domLeaf(0, 100000), domLeaf(0, 100000), 4)
    check concolicFlip(lenFive, tab2(), b, 0).coverage != ccoIntendedCovered
    check concolicFlip(lenOnly, tab2(), tabBinding(domLeaf(0, 100000), domLeaf(0, 100000), 2), 0).coverage !=
      ccoIntendedCovered

  test "twin: a table recorded at its maxSize (final false forced) does not grow":
    let b = tabBinding(domLeaf(0, 100000), domLeaf(0, 100000), 4)
    check concolicFlip(lenOnly, tab2(0.0), b, 0).coverage != ccoIntendedCovered

  test "twin: an unknown maxSize does not grow":
    let b = tabBinding(domLeaf(0, 100000), domLeaf(0, 100000), 0)
    check concolicFlip(lenOnly, tab2(), b, 0).coverage != ccoIntendedCovered

suite "RFC-0016 HRV-13e item 2: a set grows under a flip":
  test "s.len == 3 and 9 in s from a recorded 2":
    let b = setBinding(domLeaf(0, 100000), 4)
    let r1 = concolicFlip(setGate, set2(), b, 0)
    check r1.coverage == ccoIntendedCovered
    check shape(r1.materialized) == "TiTiTiF"
    let r2 = concolicFlip(setGate, r1.materialized, b, 1)
    check r2.coverage == ccoIntendedCovered
    let s = foldSet(r2.materialized)
    check s.len == 3
    check 9 in s

  test "twin: more elements than the maxSize claims nothing":
    check concolicFlip(setOnly, set2(), setBinding(domLeaf(0, 100000), 2), 0).coverage !=
      ccoIntendedCovered

suite "RFC-0016 HRV-13e item 2: growth that repeats a key or element":
  test "an empty table over one possible key: len 1, the last write wins":
    # Growth may add several entries, all key 0; Nim keeps one, the last value.
    let b = tabBinding(domLeaf(0, 0), domLeaf(0, 100000), 4)
    let r1 = concolicFlip(dupTab, @[booleanChoice(false, 0.9)], b, 0)
    check r1.coverage == ccoIntendedCovered
    let r2 = concolicFlip(dupTab, r1.materialized, b, 2)
    check r2.coverage == ccoIntendedCovered
    let t = foldTable(r2.materialized)
    check t.len == 1
    check t[0] == 77

  test "twin: one possible key, len 2 is infeasible however many entries grow":
    check concolicFlip(dupTabNo, @[booleanChoice(false, 0.9)],
                       tabBinding(domLeaf(0, 0), domLeaf(0, 100000), 4), 0).coverage !=
      ccoIntendedCovered
    check concolicFlip(dupSetNo, @[booleanChoice(false, 0.9)],
                       setBinding(domLeaf(0, 0), 4), 0).coverage !=
      ccoIntendedCovered

suite "RFC-0016 HRV-13e item 2: reach through concolicAssist":
  test "a table gate needing 4 entries and a key is reached":
    let r = run(tables(integers(0, 100000), integers(0, 100), 0, 4), growTab)
    check r.coverageHits == 2
    check r.stats.concolicYield.paramsConcretized == 0
  test "a set gate needing 3 elements and one value is reached":
    let r = run(sets(integers(0, 100000), 0, 4), growSet)
    check r.coverageHits == 2
  test "twin: len 5 over a maxSize of 4 claims nothing":
    let r = run(tables(integers(0, 100000), integers(0, 100), 0, 4), noTab)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
  test "twin: len 3 over a maxSize of 2 claims nothing":
    let r = run(sets(integers(0, 100000), 0, 2), noSet)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
