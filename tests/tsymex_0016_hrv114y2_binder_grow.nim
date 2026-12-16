## RFC-0016 slice 114y': a list, a Table and a HashSet grow under a flip when
## the element or entry leaf carries a filter conjunct on a `flatMap` binder
## (an outer draw). Each grown slot states the conjunct over its own variable
## against the binder's one shared solver variable, as the recorded entries'
## conjuncts are (114w). A binder with no enclosing `flatMap` still declines.

import std/[unittest, tables, sets]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc setLen3(s: HashSet[int]) =
  if s.len == 3: discard "a"
  else: discard "b"

proc tabLen3(t: Table[int, int]) =
  if t.len == 3: discard "a"
  else: discard "b"

proc listReach(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 50000: discard "gate"
  else: discard "miss"

proc setReach(s: HashSet[int]) {.cover.} =
  if s.len >= 4 and 777 in s: discard "gate"
  else: discard "miss"

proc setReach5(s: HashSet[int]) {.cover.} =
  if s.len >= 4 and 5 in s: discard "gate"
  else: discard "miss"

proc tabReach(t: Table[int, int]) {.cover.} =
  if t.len >= 4 and t.getOrDefault(777, 0) == 500: discard "gate"
  else: discard "miss"

proc bconj(op: ConcolicConjunctOp): ConcolicConjunct =
  ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: op, lit: 0,
                   refKind: crBinder, refA: 1)

proc leaf(cs: varargs[ConcolicConjunct]): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @cs,
                 lHasDom: true, lLo: 0'i64, lHi: 100000'i64)

proc first(): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lHasDom: true,
                 lLo: 0'i64, lHi: 100'i64)

proc thenB(inner: ConcolicLayout): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clThen, parts: @[first(), inner]))]

proc setL(e: ConcolicLayout): ConcolicLayout =
  ConcolicLayout(kind: clSet, parts: @[e], listMax: 6)

proc tabL(k, v: ConcolicLayout): ConcolicLayout =
  ConcolicLayout(kind: clTable, parts: @[k, v], listMax: 6)

proc setTr(y, a, b: int64): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(true, 0.9),
    integerChoice(b, 0, 100000, 0), booleanChoice(false, 0.9)]

proc tabTr(y, k1, v1, k2, v2: int64): seq[ChoiceNode] =
  @[integerChoice(y, 0, 100, 0), booleanChoice(true, 0.9),
    integerChoice(k1, 0, 100000, 0), integerChoice(v1, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(k2, 0, 100000, 0),
    integerChoice(v2, 0, 100000, 0), booleanChoice(false, 0.9)]

let listSeed = @[integerChoice(3, 0, 100, 0), booleanChoice(true, 0.9),
                 integerChoice(900, 0, 100000, 0), booleanChoice(false, 0.9)]
let setSeed = @[integerChoice(3, 0, 100, 0), booleanChoice(true, 0.9),
                integerChoice(900, 0, 100000, 0), booleanChoice(true, 0.9),
                integerChoice(800, 0, 100000, 0), booleanChoice(false, 0.9)]
let tabSeed = @[integerChoice(3, 0, 100, 0), booleanChoice(true, 0.9),
                integerChoice(900, 0, 100000, 0),
                integerChoice(900, 0, 100000, 0), booleanChoice(true, 0.9),
                integerChoice(800, 0, 100000, 0),
                integerChoice(800, 0, 100000, 0), booleanChoice(false, 0.9)]

template run(strat, prop, sd: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[sd]), assist = assist)

template runNoAssist(strat, prop, sd: untyped): FuzzReport =
  block:
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[sd]))

suite "114y': growth under a flatMap-binder filter conjunct":
  test "a list grows to reach a gate over its tail":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6))
    check runNoAssist(strat, listReach, listSeed).coverageHits == 1
    check run(strat, listReach, listSeed).coverageHits == 2

  test "a set grows to reach 777 in s":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      sets(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6))
    check runNoAssist(strat, setReach, setSeed).coverageHits == 1
    let r = run(strat, setReach, setSeed)
    checkpoint "assist hits=" & $r.coverageHits
    check r.coverageHits == 2

  test "a table grows to reach t[777] == 500":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      tables(integers(0, 100000).filter(proc(x: int): bool = x > y),
             integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6))
    check runNoAssist(strat, tabReach, tabSeed).coverageHits == 1
    let r = run(strat, tabReach, tabSeed)
    checkpoint "assist hits=" & $r.coverageHits
    check r.coverageHits == 2

  test "every grown set element and table entry honours the binder":
    # `x < y`: an unconstrained grown slot is solved large (114s), so this
    # fails when a grown slot drops its binder conjunct.
    let rs = concolicFlip(setLen3, setTr(10, 1, 2),
                          thenB(setL(leaf(bconj(ccoLt)))), 0)
    check rs.coverage == ccoIntendedCovered
    let ys = toInt64(rs.materialized[0].intVal)
    var hs: HashSet[int]
    var i = 1
    while rs.materialized[i].boolVal:
      let x = int(toInt64(rs.materialized[i + 1].intVal))
      check x < ys
      hs.incl x
      i += 2
    check hs.len == 3
    let rt = concolicFlip(tabLen3, tabTr(10, 1, 1, 2, 2),
                          thenB(tabL(leaf(bconj(ccoLt)), leaf(bconj(ccoLt)))), 0)
    check rt.coverage == ccoIntendedCovered
    let yt = toInt64(rt.materialized[0].intVal)
    var t: Table[int, int]
    i = 1
    while rt.materialized[i].boolVal:
      let k = int(toInt64(rt.materialized[i + 1].intVal))
      let v = int(toInt64(rt.materialized[i + 2].intVal))
      check k < yt
      check v < yt
      t[k] = v
      i += 3
    check t.len == 3

  test "twin: elements that must exceed y >= 10 never reach 5 in s":
    let strat = integers(10, 100).flatMap(proc(y: int): auto =
      sets(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6))
    let corpus = @[integerChoice(20, 10, 100, 0), booleanChoice(true, 0.9),
                   integerChoice(900, 0, 100000, 0), booleanChoice(true, 0.9),
                   integerChoice(800, 0, 100000, 0), booleanChoice(false, 0.9)]
    check run(strat, setReach5, corpus).coverageHits == 1
    check run(strat, setReach, corpus).coverageHits == 2

  test "twin: a binder with no enclosing flatMap still declines":
    let sb = @[ConcolicParamBinding(kind: cbLayout,
                                    layout: setL(leaf(bconj(ccoGt))))]
    let tr = @[booleanChoice(true, 0.9), integerChoice(9, 0, 100000, 0),
               booleanChoice(true, 0.9), integerChoice(8, 0, 100000, 0),
               booleanChoice(false, 0.9)]
    check concolicFlip(setLen3, tr, sb, 0).coverage != ccoIntendedCovered
