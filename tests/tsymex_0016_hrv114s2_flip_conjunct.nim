## RFC-0016 slice 114s': a flip of a RECORDED filtered draw honours the
## draw's filter conjuncts, in every flip attempt (they are not relaxable).

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc elemGate3(s: seq[int]) =
  if s.len == 4 and s[3] == 3: discard "a"
  else: discard "b"

proc elemGate7(s: seq[int]) =
  if s.len == 4 and s[3] == 7: discard "a"
  else: discard "b"

proc scalarGate3(x: int) =
  if x == 3: discard "a"
  else: discard "b"

proc scalarGate7(x: int) =
  if x == 7: discard "a"
  else: discard "b"

proc gtLeaf(): ConcolicLayout =
  let conj = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoGt, lit: 5)
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[conj],
                 lHasDom: true, lLo: 0'i64, lHi: 1000'i64)

proc scalarB(): seq[ConcolicParamBinding] =
  let conj = ConcolicConjunct(drawIndex: 0, a: 1, b: 0, op: ccoGt, lit: 5)
  @[ConcolicParamBinding(kind: cbTransformLinked, tDrawIndex: 0, tA: 1, tB: 0,
                         tConjuncts: @[conj])]

proc gtLayout(): ConcolicLayout =
  ConcolicLayout(kind: clList, listMax: 4, parts: @[gtLeaf()])

let rec4 = @[booleanChoice(true, 0.9), integerChoice(10, 0, 1000, 0),
             booleanChoice(true, 0.9), integerChoice(11, 0, 1000, 0),
             booleanChoice(true, 0.9), integerChoice(12, 0, 1000, 0),
             booleanChoice(true, 0.9), integerChoice(13, 0, 1000, 0),
             booleanChoice(false, 0.9)]

suite "114s2: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "114s2: a recorded list element":
  test "twin: a flip toward s[3] == 3 under x > 5 claims nothing":
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: gtLayout())]
    let r = concolicFlip(elemGate3, rec4, b, 1)
    check r.coverage != ccoIntendedCovered

  test "a flip toward s[3] == 7 is covered":
    let b = @[ConcolicParamBinding(kind: cbLayout, layout: gtLayout())]
    let r = concolicFlip(elemGate7, rec4, b, 1)
    check r.coverage == ccoIntendedCovered
    check toInt64(r.materialized[7].intVal) == 7

suite "114s2: a recorded scalar":
  test "twin: a flip toward x == 3 under x > 5 claims nothing":
    let b = scalarB()
    let r = concolicFlip(scalarGate3, @[integerChoice(10, 0, 1000, 0)], b, 0)
    check r.coverage != ccoIntendedCovered

  test "a flip toward x == 7 is covered":
    let b = scalarB()
    let r = concolicFlip(scalarGate7, @[integerChoice(10, 0, 1000, 0)], b, 0)
    check r.coverage == ccoIntendedCovered
    check toInt64(r.materialized[0].intVal) == 7
