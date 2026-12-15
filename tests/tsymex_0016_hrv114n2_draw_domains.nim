## RFC-0016 HRV-114n': a draw's domain that no clamp can repair is in EVERY
## flip query. The optimistic fallback drops the LAST prefix conjuncts, and
## the draws' own domains are the first conjuncts of the prefix, so a late
## draw's domain went first. An int draw's dropped bound is repaired by the
## clamp in `materializeConcolicModel`; a forced boolean, a float's range and
## NaN exclusion and a string's alphabet and length have no repair, so the
## model took the value the strategy can never draw, the materialization kept
## the recorded node (114n's two fallbacks), and the flip was claimed as a
## prediction no replay could confirm. These pins go through `concolicFlip`
## on a hand-built trace: the exact query is infeasible, so nothing may be
## solved by dropping a domain that cannot be dropped.

import std/[unittest, sets, strutils, math]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc forcedGate(b: bool) =
  if not b: discard "gate"
  else: discard "miss"

proc freeGate(b: bool) =
  if not b: discard "gate"
  else: discard "miss"

proc outOfRange(x: float) =
  if x > 5.0: discard "gate"
  else: discard "miss"

proc inRange(x: float) =
  if x > 0.5: discard "gate"
  else: discard "miss"

proc nanGate(x: float) =
  if x != x: discard "gate"
  else: discard "miss"

proc longStr(s: string) =
  if s == "zzzzzz": discard "gate"
  else: discard "miss"

proc shortStr(s: string) =
  if s == "zz": discard "gate"
  else: discard "miss"

proc coupled(y, z: int) =
  if y == z: discard "gate"
  else: discard "miss"

proc oneSet(s: HashSet[float]) =
  if s.len == 1 and 0.0 in s: discard "gate"
  else: discard "miss"

let one = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]

suite "HRV-114n' a forced boolean's constraint is in every flip query":
  test "floor":
    check parseInt(symexWalkerVersion) >= 950
  test "flipping a forced true draw is infeasible, not a prediction":
    let r = concolicFlip(forcedGate, @[booleanChoice(true, 1.0, true)], one, 0)
    check r.outcome == cfoUnsat
    check r.coverage == ccoNotApplicable
  test "twin: an unforced boolean flips exactly":
    let r = concolicFlip(freeGate, @[booleanChoice(true, 0.5)], one, 0)
    check r.outcome == cfoSolvedExact
    check r.coverage == ccoIntendedCovered
    check r.materialized[0].boolVal == false
  test "a forced draw LATE in the trace stays forced when a bound is relaxed":
    # `y == z` over disjoint domains needs a dropped int bound; the forced
    # boolean after them is the last prefix conjunct, the first one dropped.
    let trace = @[integerChoice(7, 0, 100, 0), integerChoice(205, 200, 210, 0),
                  booleanChoice(true, 1.0, true)]
    let bs = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0),
               ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 1)]
    let r = concolicFlip(coupled, trace, bs, 0)
    check r.outcome == cfoSolvedOptimistic   # the int bound is still relaxed
    check r.materialized[2].boolVal == true

suite "HRV-114n' a float draw's range and NaN exclusion are in every flip query":
  test "a gate outside the range is infeasible":
    let r = concolicFlip(outOfRange, @[floatChoice(0.25, 0.0, 1.0, false, 0.0)], one, 0)
    check r.outcome == cfoUnsat
    check r.coverage == ccoNotApplicable
  test "a NaN gate on a draw that excludes NaN is infeasible":
    let r = concolicFlip(nanGate, @[floatChoice(0.25, 0.0, 1.0, false, 0.0)], one, 0)
    check r.outcome == cfoUnsat
    check r.coverage == ccoNotApplicable
  test "twin: a NaN gate on a draw that allows NaN is solved to NaN":
    let r = concolicFlip(nanGate, @[floatChoice(0.25, -1.0, 1.0, true, 0.0)], one, 0)
    check r.outcome == cfoSolvedExact
    check r.coverage == ccoIntendedCovered
    check r.materialized[0].floatVal.isNaN
  test "twin: a gate inside the range flips exactly":
    let r = concolicFlip(inRange, @[floatChoice(0.25, 0.0, 1.0, false, 0.0)], one, 0)
    check r.outcome == cfoSolvedExact
    check r.coverage == ccoIntendedCovered
    check r.materialized[0].floatVal > 0.5 and r.materialized[0].floatVal <= 1.0

suite "HRV-114n' a string draw's alphabet and length are in every flip query":
  let iv = intervals([(97'i32, 122'i32)])
  test "a gate longer than the draw may be is infeasible":
    let r = concolicFlip(longStr, @[stringChoice("ab", iv, 0, 3)], one, 0)
    check r.outcome == cfoUnsat
    check r.coverage == ccoNotApplicable
  test "twin: a gate within the length flips exactly":
    let r = concolicFlip(shortStr, @[stringChoice("ab", iv, 0, 3)], one, 0)
    check r.outcome == cfoSolvedExact
    check r.coverage == ccoIntendedCovered
    check r.materialized[0].strVal == "zz"

suite "HRV-114n' a recorded -0.0 set key is bound as native flattens it":
  test "the bound value folds the signed zero":
    let lay = ConcolicLayout(kind: clSet, listMax: 2, parts: @[
      ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])])
    let bs = @[ConcolicParamBinding(kind: cbLayout, layout: lay)]
    let neg = floatChoice(-0.0, -1.0, 1.0, false, 0.0)
    let pos = floatChoice(0.0, -1.0, 1.0, false, 0.0)
    let a = concolicCollect(oneSet, @[booleanChoice(true, 0.9), neg,
                                      booleanChoice(false, 0.9)], bs)
    let b = concolicCollect(oneSet, @[booleanChoice(true, 0.9), pos,
                                      booleanChoice(false, 0.9)], bs)
    check a.boundKnown
    check a.bound == b.bound
