## RFC-0016 HRV-13h (slice 114e): a `var`-bound mapped strategy whose output is
## a float or a seq. The confirmation compares the walker's
## model of the mapped output with the native value, both flattened the same
## way (`flattenModelValue` / `flattenConcolic`); a var reassigned to a
## different function claims nothing. Split from `tsymex_0016_hrv13h_mappedvar`
## so each file stays inside the 900 s run bound.
##
## Table and set outputs are not here: see the slice 114e handoff entry.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex

proc floatGate(x: float) {.cover.} =
  if x == 77777.0: discard "gate"
  else: discard "miss"

proc floatGateNo(x: float) {.cover.} =
  if x == 250000.0: discard "gate"
  else: discard "miss"

proc seqGate(s: seq[int]) {.cover.} =
  if s.len == 2 and s[1] - s[0] == 77777: discard "gate"
  else: discard "miss"

proc seqGateNo(s: seq[int]) {.cover.} =
  if s.len == 2 and s[1] - s[0] == 250000: discard "gate"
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

var fltVar = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): float = float(a - b))
var fltVarNo = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): float = float(a - b))
var fltShift = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): float = float(a - b))
fltShift = map(integers(0, 100000), integers(0, 100000),
               proc(a, b: int): float = float(a - b) + 1.0)

var seqVar = map(integers(0, 100000), integers(0, 100000),
                 proc(a, b: int): seq[int] = @[a, b])
var seqVarNo = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): seq[int] = @[a, b])
var seqShift = map(integers(0, 100000), integers(0, 100000),
                   proc(a, b: int): seq[int] = @[a, b])
seqShift = map(integers(0, 100000), integers(0, 100000),
               proc(a, b: int): seq[int] = @[a, b + 1])

suite "HRV-13h mapped var kinds: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "HRV-13h mapped var kinds: a float or seq output confirms":
  test "a var whose combining function returns a float":
    reached run(fltVar, floatGate)

  test "twin: an infeasible float gate claims nothing":
    claimsNothing run(fltVarNo, floatGateNo)

  test "twin: a float var reassigned to a different function claims nothing":
    claimsNothing run(fltShift, floatGate)

  test "a var whose combining function returns a seq":
    reached run(seqVar, seqGate)

  test "twin: an infeasible seq gate claims nothing":
    claimsNothing run(seqVarNo, seqGateNo)

  test "twin: a seq var reassigned to a different function claims nothing":
    claimsNothing run(seqShift, seqGate)
