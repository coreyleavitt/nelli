## RFC-0016 HRV-13e item 2: an ASSUMED binding (a parameter bound as its draw
## because the strategy's transform is opaque) demotes only the flips whose
## solver query depends on it. In a two-parameter property, a gate on the
## exactly-bound parameter is provably intended; a gate on the assumed one is
## solved for the draw, not the value the property sees, and counts as
## unrelated coverage.

import std/unittest
import nelli/symex
import nelli/choice

proc twoGates(x: int, y: int) =
  if x == 77777: discard "gx"
  else: discard "mx"
  if y == 55555: discard "gy"
  else: discard "my"

proc bindings(assumedY: bool): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbTransformLinked, tDrawIndex: 0,
                         tA: 1'i64, tB: 0'i64, tConjuncts: @[]),
    ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 1, assumed: assumedY)]

let trace = @[integerChoice(5, 0, 100000, 0), integerChoice(6, 0, 100000, 0)]

suite "HRV-13e item 2: an assumed binding demotes only what depends on it":
  test "the gate on the exact parameter is intended":
    let r = concolicFlip(twoGates, trace, bindings(true), 0)
    check r.outcome in {cfoSolvedExact, cfoSolvedOptimistic}
    check r.coverage == ccoIntendedCovered

  test "the gate on the assumed parameter is not":
    let r = concolicFlip(twoGates, trace, bindings(true), 1)
    check r.outcome in {cfoSolvedExact, cfoSolvedOptimistic}
    check r.coverage == ccoUnrelatedCoverage

  test "twin: the same gate with an exact binding is intended":
    let r = concolicFlip(twoGates, trace, bindings(false), 1)
    check r.coverage == ccoIntendedCovered
