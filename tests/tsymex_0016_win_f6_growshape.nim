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

import std/[unittest, tables, sets]
import z3
import nelli
import nelli/concolic
import nelli/symex
import nelli/smt/[types, symval, lower_expr, heap_model]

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
