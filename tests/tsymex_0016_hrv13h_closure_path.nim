## RFC-0016 HRV-13h (slice 114o'): the path a flip of a decision INSIDE a
## closure descent must carry. A mapped combiner calls a routine; the walk
## descends the routine from an empty pc, so
##  (a) a decision in the routine recorded the descent's own pc as its prefix,
##      lacking the caller's facts at the call (a division the caller made
##      defined only for `a != 50000`), and
##  (b) a closure exit arm's guard holds the exit's defect-survivor facts, which
##      a flip's query did not carry: the solver satisfied the gate on a model
##      where the routine's own `div` by zero fires and the mapped value is
##      unbound.
## Before the fix the flip's seed made the native confirm run divide by zero
## (the model chose the defect), so each pin runs the fuzz under a catch of
## DivByZeroDefect and checks that none escaped. Each reach has an infeasible
## twin that claims nothing.

import std/[unittest, strutils, tables]
import nelli
import nelli/concolic
import nelli/symex

proc tblGate(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 77777: discard "gate"
  else: discard "miss"

proc tblGateNo(t: Table[int, int]) {.cover.} =
  # Infeasible by the model: `1000000 div x` lies in [-1000000, 1000000] and
  # the draws in 0 .. 100000, so `t[2] - t[1]` is within +-1100000.
  if t.len == 2 and t[2] - t[1] == 5000000: discard "gate"
  else: discard "miss"

template run(strat, prop: untyped): FuzzReport =
  block:
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60), assist = assist)

template reached(body: untyped) =
  var crashed = false
  var r: FuzzReport
  try: r = body
  except DivByZeroDefect: crashed = true
  check not crashed
  if not crashed:
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

template claimsNothing(body: untyped) =
  var crashed = false
  var r: FuzzReport
  try: r = body
  except DivByZeroDefect: crashed = true
  check not crashed
  if not crashed:
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0

proc pick2(a, b: int): Table[int, int] =
  if a > b: {1: a, 2: a}.toTable
  else: {1: a, 2: b}.toTable

proc pick2Dead(a, b: int): Table[int, int] =
  ## `pick2` with a decision that cannot flip (`b` is drawn from 0 .. 100000,
  ## so `b < 0` is infeasible), as `pickTableDead` in the mappedtbl suite: a
  ## covered flip of the routine's own decision would otherwise count as
  ## `intendedCovered` and hide a claim on the gate.
  if b < 0: {1: a, 2: a}.toTable
  else: {1: a, 2: b}.toTable

proc divTable(a, b: int): Table[int, int] =
  {1: a, 2: 1000000 div (b - 50000)}.toTable

# (a) the caller's `1000000 div (a - 50000)` precedes the call; the decision
# is inside pick2.
let callerFact = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, int] =
                       let k = 1000000 div (a - 50000)
                       pick2(k, b))
let callerFactNo = map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): Table[int, int] =
                         let k = 1000000 div (a - 50000)
                         pick2Dead(k, b))
# (b) the routine's own division is the defect.
let survivor = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[int, int] = divTable(a, b))
let survivorNo = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, int] = divTable(a, b))

suite "HRV-13h closure path: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 951

suite "HRV-13h closure path: a flip through a closure descent":
  test "a decision in a routine after a caller's division reaches its gate":
    reached run(callerFact, tblGate)
  test "twin: an infeasible gate after a caller's division claims nothing":
    claimsNothing run(callerFactNo, tblGateNo)
  test "a routine's own division does not leave its mapped value unbound":
    reached run(survivor, tblGate)
  test "twin: an infeasible gate over a routine's division claims nothing":
    claimsNothing run(survivorNo, tblGateNo)
