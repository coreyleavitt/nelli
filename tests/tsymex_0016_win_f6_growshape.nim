## RFC-0016 WIN-F6 (hrv13h). A flip that grows a Table or HashSet chains one
## `tableStoreIfSV` / `setInclIfSV` per growth slot (`concolicGrowSlots`).
## Each slot used to mention the previous value twice (`ite(active,
## store(A, k, x), A)` for an array, `ite(active, ite(w, s, s + 1), s)` for
## the size), so the term's TREE grew as 2^N and 3^N over N slots while its
## DAG stayed linear. Z3 5.1 decides the growth twins of
## `tsymex_0016_hrv13h_tablegrow_reach` in under a second; Z3 4.13.4 spent
## the whole 14M `defaultFlipRLimit` on the set twin's one flip (`unknown`,
## 380 s) and 671 s on the table twin, and the suite was killed at 914 s.
##
## Pins: over N slots the size term nests no `ite` in an `ite` branch (was
## 2N deep) and no array is an `ite` of two arrays (was one per slot), and
## both infeasible twins decide with no flip timing out, under the
## unchanged flip limit.
##
## Minimal growth: a SAT flip that grows a container lowers its count to the
## least the same query allows (`minimalGrowthCount`, a binary search of
## bounded re-checks). Z3 5.1 answered `t.len == 3` from two recorded entries
## with two more (one a repeated key), so the seed answered to the solver's
## model choice. Pins: the search returns the least SAT count and has asked
## the one below it (UNSAT), an UNKNOWN probe keeps the best count proven so
## far, and a flip that needs one more entry or element draws exactly one
## under a maxSize that leaves room for more.

import std/[unittest, tables, sets]
import z3
import nelli
import nelli/concolic
import nelli/symex
import nelli/smt/[types, symval, lower_expr, heap_model, runtime]
import nelli/choice

proc opName(a: Z3AnyAst): string =
  if getAstKind(a) != akApp: return ""
  declName(a.ctx, getAppDecl(a))

proc iteDepth(a: Z3AnyAst; memo: var Table[int, int]): int =
  ## How many `ite`s nest through their BRANCHES (a condition, and a read of
  ## an array, start no nesting): `ite(c, ite(w, s, s + 1), s)` per slot
  ## nests one deeper each slot, `s + ite(c, 1, 0)` does not.
  let id = astId(a.ctx, a.raw)
  if id in memo: return memo[id]
  result = 0
  let op = opName(a)
  if op == "if":
    result = 1 + max(iteDepth(getAppArg(a, 1), memo), iteDepth(getAppArg(a, 2), memo))
  elif op notin ["", "select", "store"]:
    for i in 0 ..< getAppNumArgs(a):
      result = max(result, iteDepth(getAppArg(a, i), memo))
  memo[id] = result

proc depth(a: Z3AnyAst): int =
  var memo = initTable[int, int]()
  iteDepth(a, memo)

proc arrayItes(a: Z3AnyAst; seen: var HashSet[int]): int =
  ## The `ite`s of array sort in the DAG of `a`: a merge of two arrays, one
  ## of which is the other under a store.
  let id = astId(a.ctx, a.raw)
  if id in seen: return 0
  seen.incl id
  if getAstKind(a) != akApp: return 0
  if opName(a) == "if" and getSortKind(a) == skArray: inc result
  for i in 0 ..< getAppNumArgs(a):
    result += arrayItes(getAppArg(a, i), seen)

proc arrayItes(a: Z3AnyAst): int =
  var seen = initHashSet[int]()
  arrayItes(a, seen)

proc grownSet(n: int): SymVal =
  result = defaultZero(IRType(kind: itSet, setElemTy: tInt()), "gs")
  let extra = mkIntVar("gs.extra")
  for j in 0 ..< n:
    result = setInclIfSV(result, extra > mkInt(j), bvVar(tInt(), "gs.e." & $j))

proc grownTable(n: int): SymVal =
  result = defaultZero(IRType(kind: itTable, tabKeyTy: tInt(), tabValTy: tInt()),
                       "gt").withTabCap(mkInt(64))
  let extra = mkIntVar("gt.extra")
  for j in 0 ..< n:
    result = tableStoreIfSV(result, extra > mkInt(j), bvVar(tInt(), "gt.k." & $j),
                            bvVar(tInt(), "gt.v." & $j))

proc noTab(t: Table[int, int]) {.cover.} =
  if t.len >= 17: discard "gate"
  else: discard "miss"

proc noSet(s: HashSet[int]) {.cover.} =
  if s.len >= 15: discard "gate"
  else: discard "miss"

template run(strat, prop, sd, n: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: uint64(sd), maxIterations: n), assist = assist)

suite "RFC-0016 WIN-F6 hrv13h: a grown container's terms stay small":
  setup:
    let zctx = newContext()
    setCurrentContext(zctx)

  test "a set grown by 14 slots: a flat size, no merged arrays":
    let s = grownSet(14)
    check depth(toAnyAst(s.setSize)) <= 1      # was 28
    check arrayItes(s.setMembersRaw) == 0       # was 14
    check arrayItes(toAnyAst(s.setSize)) == 0

  test "a table grown by 16 slots: a flat size, no merged arrays":
    let t = grownTable(16)
    check depth(toAnyAst(t.tabSize)) <= 1      # was 32
    check arrayItes(t.tabPresentRaw) == 0       # was 16
    check arrayItes(t.tabDataRaw) == 0          # was 16
    check arrayItes(toAnyAst(t.tabSize)) == 0

suite "RFC-0016 WIN-F6 hrv13h: the growth twins decide with no flip timing out":
  test "set twin (len >= 15 over maxSize 14, seed 6)":
    let r = run(sets(integers(0, 100000), 0, 14), noSet, 6, 12)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.flip.byOutcome[cfoTimedOut] == 0
  test "table twin (len >= 17 over maxSize 16, seed 4)":
    let r = run(tables(integers(0, 100000), integers(0, 100), 0, 16), noTab, 4, 12)
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.flip.byOutcome[cfoTimedOut] == 0

proc lenThree(t: Table[int, int]) =
  if t.len == 3: discard "a"
  else: discard "b"

proc setThree(s: HashSet[int]) =
  if s.len == 3: discard "a"
  else: discard "b"

proc domLeaf(lo, hi: int64): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                 lHasDom: true, lLo: lo, lHi: hi)

proc entries(t: seq[ChoiceNode]; width: int): int =
  ## How many `(continue, part...)` groups precede the final `false`.
  var i = 0
  while t[i].boolVal:
    inc result
    i += 1 + width

suite "RFC-0016 WIN-F6 hrv13h: a grown container's count is the least SAT one":
  test "the search returns the least SAT count and asked the one below it":
    for least in 2 .. 9:
      var asked: seq[int]
      let probe = proc (bound: int): tuple[status: Z3Status, at: int] =
        asked.add bound
        if bound >= least: (zsSat, bound)   # a model at the bound: the worst case
        else: (zsUnsat, 0)
      let r = minimalGrowthCount(2, 18, probe)
      check r.count == least
      if least > 2: check (least - 1) in asked
      check r.probes == asked.len
      check r.probes <= 5                    # ceil(log2(18 - 2 + 1))

  test "a SAT model below the bound moves the top to its count":
    let probe = proc (bound: int): tuple[status: Z3Status, at: int] =
      if bound >= 4: (zsSat, 4) else: (zsUnsat, 0)
    check minimalGrowthCount(2, 18, probe).count == 4

  test "an UNKNOWN probe ends the search with the best count proven so far":
    let probe = proc (bound: int): tuple[status: Z3Status, at: int] =
      if bound >= 10: (zsSat, bound) else: (zsUnknown, 0)
    let r = minimalGrowthCount(2, 18, probe)
    check r.count == 10
    check r.count <= 18                      # never worse than the first model

  test "no growth to lower asks nothing":
    let probe = proc (bound: int): tuple[status: Z3Status, at: int] =
      (zsSat, bound)
    check minimalGrowthCount(5, 5, probe).probes == 0

  test "t.len == 3 from a recorded 2 under maxSize 16: exactly one more entry":
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: ConcolicLayout(
      kind: clTable, parts: @[domLeaf(0, 100000), domLeaf(0, 100000)], listMax: 16))]
    let tr = @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
      integerChoice(6, 0, 100000, 0), booleanChoice(true, 0.9),
      integerChoice(7, 0, 100000, 0), integerChoice(8, 0, 100000, 0),
      booleanChoice(false, 0.9)]
    let r = concolicFlip(lenThree, tr, b, 0)
    check r.coverage == ccoIntendedCovered
    check entries(r.materialized, 2) == 3
    check r.flipCounters.growthProbes >= 1   # the count 2 was asked: UNSAT

  test "s.len == 3 from a recorded 2 under maxSize 14: exactly one more element":
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: ConcolicLayout(
      kind: clSet, parts: @[domLeaf(0, 100000)], listMax: 14))]
    let tr = @[booleanChoice(true, 0.9), integerChoice(5, 0, 100000, 0),
      booleanChoice(true, 0.9), integerChoice(6, 0, 100000, 0),
      booleanChoice(false, 0.9)]
    let r = concolicFlip(setThree, tr, b, 0)
    check r.coverage == ccoIntendedCovered
    check entries(r.materialized, 1) == 3
    check r.flipCounters.growthProbes >= 1
