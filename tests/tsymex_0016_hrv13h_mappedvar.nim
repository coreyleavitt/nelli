## RFC-0016 HRV-13h (slice 114d, HRV-13e item 4): a `var`-bound strategy under a
## MAPPED plan. The plan binds the wrapper's draws, while the native run
## receives `f(draws)`, so the two never compare. The confirmation compares
## what the walker's own model of `f` says the property receives for the
## materialized seed (the mapped output's term under the model of the replay)
## with what the native run received. A `var` never reassigned confirms; one
## reassigned to a strategy whose value differs (or an infeasible gate)
## claims nothing.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc intGate(x: int) {.cover.} =
  if x == 77777: discard "gate"
  else: discard "miss"

proc intGateNo(x: int) {.cover.} =
  if x == 250000: discard "gate"
  else: discard "miss"

proc pairGate(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
  else: discard "miss"

proc pairGateNo(p: (int, int)) {.cover.} =
  if p[0] - p[1] == 250000: discard "gate"
  else: discard "miss"

# Slice 114d': an array result, asymmetric in its two elements, so a
# `flattenModelValue` that visits `svArray` elements in the wrong order
# predicts [b, a] where native holds [a, b] and the claim is dropped.
# Bounds: draws are 0..100000, so a - b == 77777 is feasible (measured:
# the gate is reached, coverageHits == 2).
proc arrGate(p: array[2, int]) {.cover.} =
  if p[0] - p[1] == 77777: discard "gate"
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

# Never reassigned.
var diffVar = map(integers(0, 100000), integers(0, 100000),
                  proc(a, b: int): int = a - b)
var diffVarNo = map(integers(0, 100000), integers(0, 100000),
                    proc(a, b: int): int = a - b)
var tupVar = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): (int, int) = (a, b + 1))
var tupVarNo = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): (int, int) = (a, b + 1))
var arrVar = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): array[2, int] = [a, b])
let diffLet = map(integers(0, 100000), integers(0, 100000),
                  proc(a, b: int): int = a - b)

# Reassigned to a combining function whose value differs: the initializer's
# model says a - b, the native run receives a - b + 1.
var shiftVar = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): int = a - b)
shiftVar = map(integers(0, 100000), integers(0, 100000),
               proc(a, b: int): int = a - b + 1)

# Reassigned to the same draws and function behind an opaque filter that
# rejects every gate value.
proc ne77777(x: int): bool = x != 77777
let opaqueNe = ne77777
var filtVar = map(integers(0, 100000), integers(0, 100000),
                  proc(a, b: int): int = a - b)
filtVar = map(integers(0, 100000), integers(0, 100000),
              proc(a, b: int): int = a - b).filter(opaqueNe)

suite "HRV-13h mapped var: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "HRV-13h mapped var: a var under a mapped plan confirms":
  test "a var holding map(sa, sb, f) reaches a gate over f's value":
    reached run(diffVar, intGate)

  test "its let twin reaches it (control)":
    reached run(diffLet, intGate)

  test "a var whose combining function builds a tuple":
    reached run(tupVar, pairGate)

  test "a var whose combining function builds an array (element order)":
    reached run(arrVar, arrGate)

  test "twin: an infeasible gate over the var claims nothing":
    claimsNothing run(diffVarNo, intGateNo)

  test "twin: an infeasible gate over the tuple var claims nothing":
    claimsNothing run(tupVarNo, pairGateNo)

  test "twin: a var reassigned to a different combining function claims nothing":
    claimsNothing run(shiftVar, intGate)

  test "twin: a var reassigned behind a filter that rejects the solved value":
    let r = run(filtVar, intGate)
    check r.stats.concolicYield.intendedCovered == 0
