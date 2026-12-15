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

suite "114u: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

# The arms differ in LAYOUT (a leaf scaled by 2 against a plain one): a
# scalar result is bound to the draw whichever arm is chosen, and arms that are
# both a bare `integers` have the same layout, so neither could tell a wrong
# arm from the right one.
proc pairGateNo(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 250000: discard "gate"
  else: discard "miss"

proc small(): Strategy[(int, int)] =
  map(integers(0, 10), integers(0, 10).map(proc(x: int): int = x * 2))

proc big(): Strategy[(int, int)] =
  map(integers(0, 100000), integers(0, 100000))

proc pick(isBig: bool): Strategy[(int, int)] =
  if isBig: big() else: small()

const bigConst = true

proc runPick(flag: bool): FuzzReport =
  run(pick(flag), pairGate)

suite "114u: branching flatMap":
  test "a gate in the arm the recorded draw selects is reached":
    # With the first draw recorded as 1 (half the iterations) the arm is
    # `big`; binding `small`'s layout there mis-solves the scaled leaf.
    reached run(integers(0, 1).flatMap(
                  proc(x: int): Strategy[(int, int)] =
                    (if x == 0: small() else: big())),
                pairGate)

  test "twin: a gate no arm can satisfy claims nothing":
    claimsNothing run(integers(0, 1).flatMap(
                        proc(x: int): Strategy[(int, int)] =
                          (if x == 0: small() else: big())),
                      pairGateNo)

  test "an elif chain binds the arm its guard selects":
    # Guard 0 never holds; guard 1 selects `big`; `else` is `small`.
    reached run(integers(0, 1).flatMap(
                  proc(x: int): Strategy[(int, int)] =
                    (if x < 0: small()
                     elif x == 1: big()
                     else: small())),
                pairGate)

suite "114u: branching user combinator":
  test "a literal argument folds the guard":
    reached run(pick(true), pairGate)

  test "a const argument folds the guard":
    reached run(pick(bigConst), pairGate)

  test "the guard selects the other arm: nothing reachable is claimed":
    let rr = run(pick(false), pairGate)
    claimsNothing rr
    # `small()` bounds its leaves (0..10, and 0..20 scaled), so no model
    # satisfies `p[0] - p[1] == 77777` exactly: every flip is an optimistic
    # solve with one relaxation attempt, never an exact one. Binding `big()`
    # (the inverted fold) widens the layout, and each flip then burns a second
    # relaxation attempt (measured 116 against 58 optimistic solves).
    let y = rr.stats.concolicYield
    check y.solvedExact == 0
    check y.solvedOptimistic > 0
    check y.relaxationAttemptsUsed == y.solvedOptimistic

  test "a runtime-valued argument stays declined":
    let r = runPick(true)
    check r.stats.concolicYield.intendedCovered == 0
    check r.stats.concolicYield.paramsConcretized > 0
