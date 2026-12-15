## RFC-0016 slice 114s'': a filter conjunct stated on ANOTHER draw than the
## leaf that carries it is stated over the variable the flip solves for that
## draw, and kept in every attempt; table and set entry leaves share the arm.

import std/[unittest, strutils, tables, sets]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc secondGate3(p: (int, int)) =
  if p[1] == 3: discard "a"
  else: discard "b"

proc secondGate7(p: (int, int)) =
  if p[1] == 7: discard "a"
  else: discard "b"

proc setGate3(s: HashSet[int]) =
  if s.len == 1 and 3 in s: discard "a"
  else: discard "b"

proc setGate7(s: HashSet[int]) =
  if s.len == 1 and 7 in s: discard "a"
  else: discard "b"

proc tabGate3(t: Table[int, int]) =
  if t.len == 1 and t.getOrDefault(10, 0) == 3: discard "a"
  else: discard "b"

proc tabGate7(t: Table[int, int]) =
  if t.len == 1 and t.getOrDefault(10, 0) == 7: discard "a"
  else: discard "b"

proc conj(di: int): ConcolicConjunct =
  ConcolicConjunct(drawIndex: di, a: 1, b: 0, op: ccoGt, lit: 5)

proc leaf(cs: seq[ConcolicConjunct]): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: cs,
                 lHasDom: true, lLo: 0'i64, lHi: 1000'i64)

proc iv(v: int64): ChoiceNode = integerChoice(v, 0, 1000, 0)

proc bind1(l: ConcolicLayout): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout, layout: l)]

proc prod(a, b: ConcolicLayout): ConcolicLayout =
  ConcolicLayout(kind: clProduct, parts: @[a, b])

proc setL(e: ConcolicLayout): ConcolicLayout =
  ConcolicLayout(kind: clSet, parts: @[e], listMax: 1)

proc tabL(k, v: ConcolicLayout): ConcolicLayout =
  ConcolicLayout(kind: clTable, parts: @[k, v], listMax: 1)

let set1 = @[booleanChoice(true, 0.9), iv(10), booleanChoice(false, 0.9)]
let tab1 = @[booleanChoice(true, 0.9), iv(10), iv(11), booleanChoice(false, 0.9)]

suite "114s3: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "114s3: a conjunct on the next draw of a tuple":
  let lay = prod(leaf(@[conj(1)]), leaf(@[]))
  test "twin: a flip toward p[1] == 3 under the other draw's > 5 claims nothing":
    let r = concolicFlip(secondGate3, @[iv(10), iv(11)], bind1(lay), 0)
    check r.coverage != ccoIntendedCovered
  test "a flip toward p[1] == 7 is covered":
    let r = concolicFlip(secondGate7, @[iv(10), iv(11)], bind1(lay), 0)
    check r.coverage == ccoIntendedCovered
    check toInt64(r.materialized[1].intVal) == 7

suite "114s3: a conjunct on an EARLIER draw of a tuple":
  let lay = prod(leaf(@[]), leaf(@[conj(-1)]))
  proc firstGate3(p: (int, int)) =
    if p[0] == 3: discard "a"
    else: discard "b"
  proc firstGate7(p: (int, int)) =
    if p[0] == 7: discard "a"
    else: discard "b"
  test "twin: a flip toward p[0] == 3 claims nothing":
    let r = concolicFlip(firstGate3, @[iv(10), iv(11)], bind1(lay), 0)
    check r.coverage != ccoIntendedCovered
  test "a flip toward p[0] == 7 is covered":
    let r = concolicFlip(firstGate7, @[iv(10), iv(11)], bind1(lay), 0)
    check r.coverage == ccoIntendedCovered

suite "114s3: set entry leaf":
  test "twin: an own conjunct, 3 in s claims nothing":
    let r = concolicFlip(setGate3, set1, bind1(setL(leaf(@[conj(0)]))), 1)
    check r.coverage != ccoIntendedCovered
  test "7 in s is covered":
    let r = concolicFlip(setGate7, set1, bind1(setL(leaf(@[conj(0)]))), 1)
    check r.coverage == ccoIntendedCovered

suite "114s3: table entry leaves":
  test "twin: a value conjunct, t[10] == 3 claims nothing":
    let r = concolicFlip(tabGate3, tab1,
                         bind1(tabL(leaf(@[]), leaf(@[conj(0)]))), 2)
    check r.coverage != ccoIntendedCovered
  test "t[10] == 7 is covered":
    let r = concolicFlip(tabGate7, tab1,
                         bind1(tabL(leaf(@[]), leaf(@[conj(0)]))), 2)
    check r.coverage == ccoIntendedCovered
  test "twin: a cross conjunct (key leaf, on the value) claims nothing":
    let r = concolicFlip(tabGate3, tab1,
                         bind1(tabL(leaf(@[conj(1)]), leaf(@[]))), 2)
    check r.coverage != ccoIntendedCovered
  test "t[10] == 7 under the cross conjunct is covered":
    let r = concolicFlip(tabGate7, tab1,
                         bind1(tabL(leaf(@[conj(1)]), leaf(@[]))), 2)
    check r.coverage == ccoIntendedCovered
