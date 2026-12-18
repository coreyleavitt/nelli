## RFC-0016 HRV-13h cost. `tsymex_0016_hrv13h_mappedtbl`'s zero-keyed
## `Table[float, int]` test (a combiner `float(-a - 1) * 0.0`, `float(b) + 0.5`)
## spent 413M units in 76 Z3 calls, its twin 207M in 38. The flip of the first
## decision (`t.len == 2`) is UNSAT exactly and then every relaxation (drop the
## last k prefix conjuncts) runs to the full flip bound on the float circuit:
## 7 x 14M units. The fuzz loop asks that flip again for each new trace, and the
## query is the same one each time (the trace's bytes differ, the formula does
## not), so the memo keyed on trace and target missed and the same 19 queries
## were solved 4 times (twin: 2).
##
## Pin: no flip query is solved twice per bridge, however many traces ask it.
## The bridge's memo (`FlipQueryMemo`) tallies, from the real solve path, the
## distinct queries asked, the solver checks run and the asks it answered; the
## pin is `solves == distinctQueries` and `hits > 0`. The absolute counts are
## recorded readings (20 for the reached shape: 19 distinct queries plus a
## second SAT flip whose roots and units differ from the first, so it is a
## different query; 19 for the twin), not derived bounds.
import std/[unittest, strutils, tables]
import nelli
import nelli/concolic
import nelli/symex
import z3
import nelli/smt/runtime
import nelli/smt/concolictaxonomy

proc tblZKGate(t: Table[float, int]) {.cover.} =
  if t.len == 2 and 0.0 in t and 77777.5 in t: discard "gate"
  else: discard "miss"

proc tblSOrdGate(t: Table[string, int]) {.cover.} =
  if t.len == 2 and "x77777" in t: discard "gate"

var tblVarSOrd = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[string, int] =
                       result["x" & $a] = 1
                       result["y" & $b] = 2)

var tblVarZK = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[float, int] =
                     result[float(-a - 1) * 0.0] = 1
                     result[float(b) + 0.5] = 2)
var tblVarZKShift = map(integers(0, 100000), integers(0, 100000),
                        proc(a, b: int): Table[float, int] =
                          result[float(-a - 1) * 0.0] = 1
                          result[float(b) + 0.5] = 2)
tblVarZKShift = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): Table[float, int] =
                      result[float(-a - 1) * 0.0] = 1
                      result[float(b) + 250000.5] = 2)

template run(strat, prop: untyped): tuple[report: FuzzReport, memo: FlipQueryMemo] =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    let rep = fuzz(strat, inProcessTarget(prop), frontier,
                   FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)
    (rep, assist.queryMemo)

suite "HRV-13h mapped table cost: a flip query is solved once":
  test "floor":
    check parseInt(symexWalkerVersion) >= 976

  test "the zero-keyed table reaches its gate and solves no query twice":
    let c0 = symexZ3CallCount
    let u0 = ownContextUnits
    let (r, memo) = run(tblVarZK, tblZKGate)
    let calls = symexZ3CallCount - c0
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    # No wall clock ended a solve: the outcome is the step bound's, so it is
    # the same on a loaded host (HRV-13h load).
    check r.stats.concolicYield.flip.clockCuts == 0
    # The memo's contract: every distinct flip query is solved exactly once,
    # and the memo engaged (a later trace asked a query already solved).
    check memo.solves == memo.distinctQueries
    check calls == memo.solves
    check memo.hits > 0
    # Recorded reading (eos, c, 2026-12-18), not a derived bound: 20 solves.
    # That is 19 distinct queries plus a second SAT flip whose roots and units
    # differ from the first, so it is a different query, not a repeat.
    check calls == 20
    # Recorded reading (eos, c, 2026-12-18): 107.7M units for this run; the
    # bound is about 3x that.
    check ownContextUnits - u0 <= 330_000_000

  test "twin: the shifted table claims nothing and solves no query twice":
    let c0 = symexZ3CallCount
    let (r, memo) = run(tblVarZKShift, tblZKGate)
    let calls = symexZ3CallCount - c0
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.flip.clockCuts == 0
    check memo.solves == memo.distinctQueries
    check calls == memo.solves
    check memo.hits > 0
    # Recorded reading (eos, c, 2026-12-18): 19 solves, all distinct queries.
    check calls == 19

suite "HRV-13h mapped table cost: the x/y-keyed string table":
  test "the x/y-keyed table solves no flip query twice":
    let (r, memo) = run(tblVarSOrd, tblSOrdGate)
    check r.coverageHits >= 1
    check memo.solves == memo.distinctQueries
    check memo.hits > 0
    # Recorded reading (eos, c, 2026-12-18): 11 solves, 19 asks answered from
    # the memo (each a repeat the loop used to solve again).
    check memo.solves == 11

suite "HRV-13h mapped table cost: the flip query key":
  test "sorts are part of the key, and a key is context-independent":
    let memo = FlipQueryMemo()
    proc keyOf(mk: proc (c: Z3Context): Z3Bool): FlipKey =
      let c = newContext()
      flipQueryKey(memo, @[mk(c)], 14_000_000'u)
    let intEq = proc (c: Z3Context): Z3Bool =
      mkIntVar(c, "x") == mkIntVar(c, "y")
    let bvEq = proc (c: Z3Context): Z3Bool =
      mkBitVecVar[64](c, "x") == mkBitVecVar[64](c, "y")
    let fpEq = proc (c: Z3Context): Z3Bool =
      mkFloat64Var(c, "x") == mkFloat64Var(c, "y")
    let ki = keyOf(intEq)
    check keyOf(intEq) == ki
    check keyOf(bvEq) != ki
    check keyOf(fpEq) != ki
    check keyOf(fpEq) != keyOf(bvEq)
    # the step bound is part of the key; the order of the roots is not
    let c = newContext()
    let a = mkIntVar(c, "x") == mkIntVar(c, "y")
    let b = mkIntVar(c, "y") > mkInt(c, 3)
    check flipQueryKey(memo, @[a, b], 1'u) == flipQueryKey(memo, @[b, a, b], 1'u)
    check flipQueryKey(memo, @[a, b], 1'u) != flipQueryKey(memo, @[a, b], 2'u)
