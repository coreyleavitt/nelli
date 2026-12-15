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
import nelli/choice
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
  except Defect: crashed = true
  check not crashed
  if not crashed:
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0

template claimsNothing(body: untyped) =
  var crashed = false
  var r: FuzzReport
  try: r = body
  except Defect: crashed = true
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

proc pickNe(a, b: int): Table[int, int] =
  ## Only the `else` arm reaches the gate (its entries differ by `b - a`), and
  ## it needs `a == 50000`.
  if a != 50000: {1: a, 2: a}.toTable
  else: {1: a, 2: b}.toTable

proc pickIdxDead(k, b: int): Table[int, int] =
  ## The gate arm needs `k == 77`, which no element of `idxArr` is.
  if k != 77: {1: k, 2: k}.toTable
  else: {1: k, 2: b}.toTable

const idxArr = [3, 4]
  ## Two elements; the index below is `0` for every draw but `a mod 1000 == 999`,
  ## where it is `2`: the one `IndexDefect` point, 1 draw in 1000.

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
# (a3) the caller's `doAssert a != 50000` is a DECISION of the lambda's own
# descent (`if not cond: raise AssertionDefect`), not a pc fact: its raise arm
# is a flip target like any other, and the flip is the finding. Slice 114o''
# measured it: the crash of the 114o' probe was the flip of decision 0 (this
# assertion), solved exact, not a gate flip that lacked the guard.
let callerAssert = map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): Table[int, int] =
                         doAssert a != 50000
                         pickNe(a, b))
# Its infeasible twin: every draw is below 50000 (0 .. 40000), so the
# assertion's raise arm and the routine's gate arm are both unreachable.
let callerAssertNo = map(integers(0, 40000), integers(0, 100000),
                         proc(a, b: int): Table[int, int] =
                           doAssert a != 50000
                           pickNe(a, b))
# (a2) a defect survivor of the caller at the call: `idxArr[...]` in range is a
# survivor of the lambda's path, not a decision or a defined fact. The
# routine's decision flips to the arm that needs `k == 77`: unsat with the
# in-range fact, SAT without it (an out-of-range index leaves `k` free), and
# that model is `a mod 1000 == 999`, the native `IndexDefect`.
let callerIdx = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): Table[int, int] =
                      let k = idxArr[((a mod 1000) div 999) * 2]
                      pickIdxDead(k, b))
let callerLocal = map(integers(0, 100000), integers(0, 100000),
                      proc(a, b: int): Table[int, int] =
                        let k = 1000000 div (a - 50000)
                        let g = proc(x, y: int): Table[int, int] =
                          if x != 77: {1: x, 2: x}.toTable
                          else: {1: x, 2: y}.toTable
                        g(k, b))
# (b) the routine's own division is the defect.
let survivor = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): Table[int, int] = divTable(a, b))
let survivorNo = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, int] = divTable(a, b))

proc tblGateCrash(t: Table[int, int]) {.cover.} =
  if t.len == 2 and t[2] - t[1] == 77777: doAssert false, "gate"

suite "HRV-13h closure path: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 952

suite "HRV-13h closure path: a flip through a closure descent":
  test "a decision in a routine after a caller's division reaches its gate":
    reached run(callerFact, tblGate)
  test "twin: an infeasible gate after a caller's division claims nothing":
    claimsNothing run(callerFactNo, tblGateNo)
  test "a routine's own division does not leave its mapped value unbound":
    reached run(survivor, tblGate)
  test "twin: an infeasible gate over a routine's division claims nothing":
    claimsNothing run(survivorNo, tblGateNo)

suite "HRV-13h closure path: a Defect a seed raises natively":
  test "an assertion in a mapped combiner is a finding of the ordinary worker":
    # RFC-0016 114q: the worker the loop and the bridge share
    # (`newInProcessWorker`) reports a Defect the generator raises as a
    # `vInteresting` observation (as a property Defect is), not an escape.
    # Stronger than the 114o'' pin, which only fixed that it escaped.
    let w = newInProcessWorker(callerAssert, inProcessTarget(tblGate))
    var escaped = false
    var o: Observation[Table[int, int]]
    try:
      o = w.submit(@[integerChoice(50000, 0, 100000, 0),
                     integerChoice(0, 0, 100000, 0)])
    except Defect: escaped = true
    check not escaped
    check o.verdict == vInteresting
  test "the bridge's flip of that assertion is reported as a finding":
    # The flip of decision 0 solves `a == 50000`; the native run goes through
    # the same worker, so the run returns with the generator crash recorded.
    var escaped = false
    var r: FuzzReport
    try: r = run(callerAssert, tblGate)
    except Defect: escaped = true
    check not escaped
    if not escaped:
      var found = false
      for c in r.irCrashes:
        if "generator crashed" in c.message: found = true
      check found
  test "twin: an assertion no draw reaches claims nothing":
    claimsNothing run(callerAssertNo, tblGate)
  test "a Defect the property raises on a flipped seed is a finding":
    # The property's own Defect is the verdict `observeInProcess` maps (the
    # same for a seed the ordinary runner draws): the run returns.
    var escaped = false
    var r: FuzzReport
    try: r = run(survivor, tblGateCrash)
    except Defect: escaped = true
    check not escaped
    if not escaped: check r.irCrashes.len > 0


# (a2) a defect survivor of the caller at the call that is NOT a defined fact:
# a `range` conversion's in-range bound is a survivor fact of the lambda's path
# (`drainRangeRaises`), while `definedFacts` holds only the unchecked-build
# undefined ops. The local closure's decision is walked from an empty descent
# path, so without the caller's survivors a flip of it may solve `x == 300`,
# which no in-range value makes, with `a mod 997 == 996`: the native
# conversion then raises `RangeDefect` (1 draw in 997, an interior value the
# draws (0, 1, 100000, ...) do not favour).
type R250 = range[0 .. 250]

let rangeTrap = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): Table[int, int] =
                      let k = int(R250(((a mod 997) div 996) * 300))
                      let g = proc(x, y: int): Table[int, int] =
                        if x != 300: {1: x, 2: x}.toTable
                        else: {1: x, 2: y}.toTable
                      g(k, b))
# The same shape with a reachable gate: `a div 1000 == 77` is in range.
let rangeReach = map(integers(0, 100000), integers(0, 100000),
                     proc(a, b: int): Table[int, int] =
                       let k = int(R250(a div 1000 + ((a mod 997) div 996) * 300))
                       let g = proc(x, y: int): Table[int, int] =
                         if x != 77: {1: x, 2: x}.toTable
                         else: {1: x, 2: y}.toTable
                       g(k, b))

suite "HRV-13h closure path: a caller's defect survivor at the call":
  test "precondition: the draws alone do not trap the conversion":
    var crashed = false
    try:
      var frontier = newCoverageFrontier()
      discard fuzz(rangeTrap, inProcessTarget(tblGate), frontier,
                   FuzzSettings(seed: 42'u64, maxIterations: 60))
    except Defect: crashed = true
    check not crashed
  test "a flip inside a local closure keeps the caller's range bound":
    # Gate: `x == 300` and `y - x == 77777`, `y` drawn up to 100000: only the
    # out-of-range `x` makes it, so it is infeasible and claims nothing.
    claimsNothing run(rangeTrap, tblGate)
  test "a reachable gate behind the same conversion is reached":
    reached run(rangeReach, tblGate)
