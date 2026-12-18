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
## Pin: a flip query decided without a model (UNSAT, or UNKNOWN at its step
## bound) is solved once per bridge, however many traces ask it. The run's Z3
## call count is the number of DISTINCT queries (19 for this shape; the
## twin's own 19 differ from it in the last key's query, so the twin is not
## answered from the reached shape's entries within one bridge either: each
## run has its own bridge).
import std/[unittest, strutils, tables]
import nelli
import nelli/concolic
import nelli/symex

proc tblZKGate(t: Table[float, int]) {.cover.} =
  if t.len == 2 and 0.0 in t and 77777.5 in t: discard "gate"
  else: discard "miss"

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

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

suite "HRV-13h mapped table cost: a flip query is solved once":
  test "floor":
    check parseInt(symexWalkerVersion) >= 976

  test "the zero-keyed table reaches its gate on its 19 distinct queries":
    let c0 = symexZ3CallCount
    let r = run(tblVarZK, tblZKGate)
    let calls = symexZ3CallCount - c0
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check calls == 19

  test "twin: the shifted table claims nothing on its own 19 queries":
    let c0 = symexZ3CallCount
    let r = run(tblVarZKShift, tblZKGate)
    let calls = symexZ3CallCount - c0
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
    check calls == 19
