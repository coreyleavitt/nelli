## RFC-0016 HRV-13h (slice 114g): a strategy MAPPED to a table or a set. The
## assist walks the combining function's construction (`toTable`, `[]=`,
## `incl`), so a gate over the mapped value is reached by the flip. Each reach
## has an infeasible twin that claims nothing.

import std/[unittest, strutils, tables, sets]
import nelli
import nelli/concolic
import nelli/symex

proc tblGate(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 77777: discard "gate"
  else: discard "miss"

proc tblGateNo(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 250000: discard "gate"
  else: discard "miss"

proc setGate(s: HashSet[int]) {.cover.} =
  if 77777 in s: discard "gate"
  else: discard "miss"

proc setGateNo(s: HashSet[int]) {.cover.} =
  if 250000 in s: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

template reached(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 2
  check r.stats.concolicYield.intendedCovered > 0
  check r.stats.concolicYield.paramsConcretized == 0

template claimsNothing(rr: FuzzReport) =
  let r = rr
  check r.coverageHits == 1
  check r.stats.concolicYield.intendedCovered == 0

proc pairTable(a, b: int): Table[int, int] = {1: a, 2: b}.toTable

proc built(a, b: int): Table[int, int] =
  result[1] = a
  result[2] = b

let tblLet = map(integers(0, 100000), integers(0, 100000), pairTable)
let tblLetNo = map(integers(0, 100000), integers(0, 100000), pairTable)
let tblBuilt = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[int, int] =
                     result[1] = a
                     result[2] = b)
let setLet = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): HashSet[int] =
                   result.incl a
                   result.incl b)
let setLetNo = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): HashSet[int] =
                     result.incl a
                     result.incl b)

suite "HRV-13h mapped table and set: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 944

suite "HRV-13h mapped table and set: a let-held mapped value":
  test "a mapped table (named toTable) reaches its gate":
    reached run(tblLet, tblGate)
  test "twin: an infeasible mapped table gate claims nothing":
    claimsNothing run(tblLetNo, tblGateNo)
  test "a mapped table built by []= reaches its gate":
    reached run(tblBuilt, tblGate)
  test "a mapped set (incl) reaches its gate":
    reached run(setLet, setGate)
  test "twin: an infeasible mapped set gate claims nothing":
    claimsNothing run(setLetNo, setGateNo)
