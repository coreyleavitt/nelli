## RFC-0016 slice 114u': the branching forms 114u declined, part 1.
##
## `case` on a `flatMap` parameter or a combinator argument (int literals,
## literal ranges, comma lists, `else`), `and`/`or`/`not` guards over the
## parameter, and a bool first draw. Each is the equivalent guard chain over
## the RECORDED first draw (or, for a combinator, a compile-time fold).
## The arms differ in layout (`small()` scales a leaf by 2), so binding the
## wrong arm misses the gate; the first draws are fixed (`integers(k, k)`)
## wherever a partial mis-evaluation would otherwise still reach through a
## correctly chosen iteration.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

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

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

proc pairGateNo(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 250000: discard "gate"
  else: discard "miss"

proc small(): Strategy[(int, int)] =
  map(integers(0, 10), integers(0, 10).map(proc(x: int): int = x * 2))

proc big(): Strategy[(int, int)] =
  map(integers(0, 100000), integers(0, 100000))


proc caseList(x: int): Strategy[(int, int)] =
  case x
  of 0: small()
  of 3, 4: big()
  else: small()

proc caseRange(x: int): Strategy[(int, int)] =
  case x
  of 0: small()
  of 1 .. 2: big()
  else: small()

proc pickCase(k: int): Strategy[(int, int)] =
  case k
  of 0, 1: small()
  of 2 .. 5: big()
  else: small()

proc andGuard(x: int): Strategy[(int, int)] =
  if x > 2 and x < 6: small() else: big()

proc orNotGuard(x: int): Strategy[(int, int)] =
  if not (x == 1 or x == 3): small() else: big()

proc boolGuard(b: bool): Strategy[(int, int)] =
  if b: big() else: small()

proc boolSmall(b: bool): Strategy[(int, int)] =
  if b: small() else: big()

suite "114u': case":
  test "a comma list of literals selects its arm":
    reached run(integers(4, 4).flatMap(caseList), pairGate)

  test "a literal range selects its arm":
    reached run(integers(2, 2).flatMap(caseRange), pairGate)

  test "a combinator argument folds the case":
    reached run(pickCase(3), pairGate)

  test "twin: the case selects the other arm, nothing reachable is claimed":
    # `of 0` selects `small()`, which bounds its leaves: no model satisfies the
    # gate exactly, so every flip is an optimistic solve with one relaxation
    # attempt. Binding `big()` (a wrong arm) widens the layout: the same run
    # measures 116 attempts against 58 optimistic solves.
    let rr = run(integers(0, 0).flatMap(caseRange), pairGate)
    claimsNothing rr
    let y = rr.stats.concolicYield
    check y.solvedOptimistic > 0
    check y.solvedExact == 0
    check y.relaxationAttemptsUsed == y.solvedOptimistic

suite "114u': boolean guards":
  test "and of two comparisons selects its arm":
    # 7 is outside `2 < x < 6`: the `else` arm (`big`). `and` read as `or`
    # would hold for 7 and bind `small`.
    reached run(integers(7, 7).flatMap(andGuard), pairGate)

  test "not of an or selects its arm":
    reached run(integers(3, 3).flatMap(orNotGuard), pairGate)

suite "114u': bool first draw":
  test "the guard is the draw itself":
    reached run(booleans().flatMap(boolGuard), pairGate)

  test "twin: the draw selects the bounded arm, nothing reachable is claimed":
    # `boolSmall` binds `small()` for a true draw: bounded leaves, so no model
    # satisfies the gate exactly and every flip is an optimistic solve with
    # one relaxation attempt. A negated guard binds `big()` (two attempts per
    # solve: 116 against 58).
    let rr = run(booleans().flatMap(boolSmall), pairGateNo)
    claimsNothing rr
    let y = rr.stats.concolicYield
    check y.solvedOptimistic > 0
    check y.solvedExact == 0
    check y.relaxationAttemptsUsed == y.solvedOptimistic
