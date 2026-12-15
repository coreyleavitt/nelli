## RFC-0016 slice 114u: a branching `flatMap` and a branching user combinator.
##
## `flatMap(s, f)` pins the first draw in the flip formula (the property never
## sees it), so a flip can never change which arm of an `if` in `f` ran: the
## assist lowers a branching `f` to one layout per arm and binds the arm the
## RECORDED first draw selects. A user combinator whose branch guard folds at
## compile time (its arguments are literals or consts) is its selected arm's
## layout (a pair result: a scalar result is bound to the draw regardless,
## which cannot tell the arms apart). A guard that is not foldable, or not an affine comparison of the
## first draw, declines: the value binds free and nothing is claimed.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc intGate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc intGateNo(x: int) {.cover.} =
  if x == 500: discard "gate"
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

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

proc pick(big: bool): Strategy[(int, int)] =
  if big: map(integers(0, 100000), integers(0, 100000))
  else: map(integers(0, 10), integers(0, 10))

const bigConst = true

proc runPick(flag: bool): FuzzReport =
  run(pick(flag), pairGate)

suite "114u: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "114u: branching flatMap":
  test "a gate in the arm the recorded draw does not take is reached":
    reached run(integers(0, 1).flatMap(
                  proc(x: int): Strategy[int] =
                    (if x == 0: integers(0, 10) else: integers(1000, 100000))),
                intGate)

  test "twin: a gate no arm can satisfy claims nothing":
    claimsNothing run(integers(0, 1).flatMap(
                        proc(x: int): Strategy[int] =
                          (if x == 0: integers(0, 10)
                           else: integers(1000, 100000))),
                      intGateNo)

  test "an elif chain binds the arm its guard selects":
    reached run(integers(0, 2).flatMap(
                  proc(x: int): Strategy[int] =
                    (if x == 0: integers(0, 10)
                     elif x == 1: integers(1000, 100000)
                     else: integers(0, 5))),
                intGate)

suite "114u: branching user combinator":
  test "a literal argument folds the guard":
    reached run(pick(true), pairGate)

  test "a const argument folds the guard":
    reached run(pick(bigConst), pairGate)

  test "the guard selects the other arm: nothing reachable is claimed":
    claimsNothing run(pick(false), pairGate)

  test "a runtime-valued argument stays declined":
    let r = runPick(true)
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.paramsConcretized > 0
