## RFC-0016 slice 114y: a Table or HashSet grows under a flip when its entry
## leaves carry filter conjuncts on their own draw, as a list does (114s).
## Each grown key, value or element states the same conjuncts over its own
## variable; a conjunct on another draw still declines. Reach pins go end to
## end through `fuzz`, each with a plain-fuzzer control.

import std/[unittest, tables, sets]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc setLen3(s: HashSet[int]) =
  if s.len == 3: discard "a"
  else: discard "b"

proc setHas200(s: HashSet[int]) =
  if s.len == 3 and 200 in s: discard "a"
  else: discard "b"

proc tabLen3(t: Table[int, int]) =
  if t.len == 3: discard "a"
  else: discard "b"

proc setReach(s: HashSet[int]) {.cover.} =
  if s.len >= 4 and 777 in s: discard "gate"
  else: discard "miss"

proc tabReach(t: Table[int, int]) {.cover.} =
  if t.len >= 4 and t.getOrDefault(777, 0) == 500: discard "gate"
  else: discard "miss"

proc conj(op: ConcolicConjunctOp, lit: int64, drawIndex = 0): ConcolicConjunct =
  ConcolicConjunct(drawIndex: drawIndex, a: 1, b: 0, op: op, lit: lit)

proc leaf(cs: varargs[ConcolicConjunct]): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @cs,
                 lHasDom: true, lLo: 0'i64, lHi: 100000'i64)

proc setB(e: ConcolicLayout): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clSet, parts: @[e], listMax: 6))]

proc tabB(k, v: ConcolicLayout): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout,
    layout: ConcolicLayout(kind: clTable, parts: @[k, v], listMax: 6))]

proc setTr(a, b: int64): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(a, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(b, 0, 100000, 0),
    booleanChoice(false, 0.9)]

proc tabTr(k1, v1, k2, v2: int64): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(k1, 0, 100000, 0),
    integerChoice(v1, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(k2, 0, 100000, 0),
    integerChoice(v2, 0, 100000, 0), booleanChoice(false, 0.9)]

let setSeed = @[booleanChoice(true, 0.9), integerChoice(900, 0, 1000, 0),
                booleanChoice(true, 0.9), integerChoice(800, 0, 1000, 0),
                booleanChoice(false, 0.9)]
let tabSeed = @[booleanChoice(true, 0.9), integerChoice(900, 0, 1000, 0),
                integerChoice(900, 0, 1000, 0),
                booleanChoice(true, 0.9), integerChoice(800, 0, 1000, 0),
                integerChoice(800, 0, 1000, 0), booleanChoice(false, 0.9)]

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

suite "114y: a filtered set grows":
  test "a grown element satisfies the own-draw conjunct":
    let r = concolicFlip(setLen3, setTr(9, 8), setB(leaf(conj(ccoGt, 5))), 0)
    check r.coverage == ccoIntendedCovered
    check r.materialized.len == 7
    check toInt64(r.materialized[5].intVal) > 5

  test "a grown set element and table key and value respect an upper bound":
    # `x < 3` over 0..100000: an unconstrained slot is solved large (114s),
    # so this fails when a grown slot drops its conjuncts.
    let rs = concolicFlip(setLen3, setTr(1, 2), setB(leaf(conj(ccoLt, 3))), 0)
    check rs.coverage == ccoIntendedCovered
    # growth may add repeated elements (only 0..2 are allowed); each one is
    # below 3 and the set the replay folds has three members
    var hs: HashSet[int]
    var i = 1
    while rs.materialized[i - 1].boolVal:
      let x = int(toInt64(rs.materialized[i].intVal))
      check x < 3
      hs.incl x
      i += 2
    check hs.len == 3
    let rt = concolicFlip(tabLen3, tabTr(1, 1, 2, 2),
                          tabB(leaf(conj(ccoLt, 3)), leaf(conj(ccoLt, 3))), 0)
    check rt.coverage == ccoIntendedCovered
    var t: Table[int, int]
    i = 1
    while rt.materialized[i - 1].boolVal:
      let k = int(toInt64(rt.materialized[i].intVal))
      let v = int(toInt64(rt.materialized[i + 1].intVal))
      check k < 3
      check v < 3
      t[k] = v
      i += 3
    check t.len == 3

  test "a table grows with a conjunct on its key and one on its value":
    let b = tabB(leaf(conj(ccoGt, 5)), leaf(conj(ccoGt, 50)))
    let r = concolicFlip(tabLen3, tabTr(10, 60, 11, 61), b, 0)
    check r.coverage == ccoIntendedCovered
    check r.materialized.len == 10
    check toInt64(r.materialized[7].intVal) > 5
    check toInt64(r.materialized[8].intVal) > 50

  test "twin: a conjunct on another draw still declines growth":
    var e = leaf(conj(ccoGt, 5, 1))
    check concolicFlip(setLen3, setTr(9, 8), setB(e), 0).coverage !=
      ccoIntendedCovered
    check concolicFlip(tabLen3, tabTr(10, 60, 11, 61),
                       tabB(leaf(conj(ccoGt, 5, 1)), leaf()), 0).coverage !=
      ccoIntendedCovered

  test "twin: a gate the conjunct excludes claims nothing":
    # elements are below 3, the gate wants 200 in the grown set
    let b = setB(leaf(conj(ccoLt, 3)))
    let r1 = concolicFlip(setHas200, setTr(1, 2), b, 0)
    check r1.coverage == ccoIntendedCovered
    check concolicFlip(setHas200, r1.materialized, b, 1).coverage !=
      ccoIntendedCovered

suite "114y: through fuzz + concolicAssist":
  test "a filtered set grows to reach 777 in s":
    let strat = sets(integers(0, 1000).filter(proc(x: int): bool = x >= 100), 0, 6)
    check runNoAssist(strat, setReach, setSeed).coverageHits == 1
    let r = run(strat, setReach, setSeed)
    checkpoint "assist hits=" & $r.coverageHits
    check r.coverageHits == 2

  test "a filtered table grows to reach t[777] == 500":
    let strat = tables(integers(0, 1000).filter(proc(x: int): bool = x >= 100),
                       integers(0, 1000).filter(proc(x: int): bool = x >= 100), 0, 6)
    check runNoAssist(strat, tabReach, tabSeed).coverageHits == 1
    let r = run(strat, tabReach, tabSeed)
    checkpoint "assist hits=" & $r.coverageHits
    check r.coverageHits == 2
