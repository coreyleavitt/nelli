## RFC-0016 HRV-114r: a symbolic index into a constant array literal is
## bounds-checked like any array index.
import std/[unittest]
import nelli
import nelli/symex
import ./s8cu_helpers
import std/tables
import nelli/concolic
import nelli/choice

const tbl = [10, 20, 30]

proc cArr(i: int) =
  let v = tbl[i]
  if v > 0 and i == 5: symexTarget("hit")
proc lArr(i: int) =
  let t = [10, 20, 30]
  let v = t[i]
  if v > 0 and i == 5: symexTarget("hit")
proc pArr(t: array[3, int]; i: int) =
  let v = t[i]
  if v > 0 and i == 5: symexTarget("hit")
proc cArrIn(i: int) =
  if i < 0 or i > 2: return
  let v = tbl[i]
  if v > 100: symexTarget("hit")
proc cArrIn2(i: int) =
  if i < 0 or i > 2: return
  let v = tbl[i]
  if v > 0: symexTarget("hit")

template raised(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxRaised
template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-114r: constant-array index":
  test "an out-of-range index of a const array raises IndexDefect":
    raised(cArr)
  test "a let array literal":
    raised(lArr)
  test "an array parameter":
    raised(pArr)
  test "a guarded in-range index claims no defect":
    unsat(cArrIn); sat(cArrIn2)

# A const array read in a mapped combiner: the concolic flip solves through
# the index and its seed runs natively without the IndexDefect.
proc tblGate(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 77777 + 20: discard "gate"
  else: discard "miss"
proc tblGateNo(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 5000000: discard "gate"
  else: discard "miss"

let viaConst = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[int, int] =
                     {1: tbl[a div 33334], 2: b}.toTable)

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

suite "HRV-114r: concolic through a const array":
  test "a gate behind a const-array read is reached, no IndexDefect escapes":
    var crashed = false
    var r: FuzzReport
    try: r = run(viaConst, tblGate)
    except Defect: crashed = true
    check not crashed
    if not crashed:
      check r.coverageHits == 2
      check r.stats.concolicYield.intendedCovered > 0
  test "twin: an infeasible gate claims nothing":
    var crashed = false
    var r: FuzzReport
    try: r = run(viaConst, tblGateNo)
    except Defect: crashed = true
    check not crashed
    if not crashed:
      check r.coverageHits == 1
      check r.stats.concolicYield.intendedCovered == 0
