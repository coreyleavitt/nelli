## RFC-0016 slice 114w: a grown list element states its filter conjuncts over
## the draw each one names. `drawIndex` is relative to the element's own draw
## (0 = the element). A slot's draw sits at `finalFlag + 1 + 2 * k`, so a
## negative offset reaches the previous element (a recorded one: one variable
## all slots share; or an earlier grown slot: that slot's variable). A flag, a
## later slot or a draw outside the trace is unresolvable and still declines.

import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc lenGate4(s: seq[int]) =
  if s.len == 4: discard "a"
  else: discard "b"

proc slot0Nine(s: seq[int]) =
  if s.len == 4 and s[2] == 9: discard "a"
  else: discard "b"

proc layoutAt(off: int, op: ConcolicConjunctOp, lit: int64): ConcolicLayout =
  let conj = ConcolicConjunct(drawIndex: off, a: 1, b: 0, op: op, lit: lit)
  ConcolicLayout(kind: clList, listMax: 0, parts: @[
    ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[conj],
                   lHasDom: true, lLo: 0'i64, lHi: 100000'i64)])

proc rec(a, b: int): seq[ChoiceNode] =
  @[booleanChoice(true, 0.9), integerChoice(a, 0, 100000, 0),
    booleanChoice(true, 0.9), integerChoice(b, 0, 100000, 0),
    booleanChoice(false, 0.9)]

# each element must be below 3 where the PREVIOUS element is
proc prevLt3(): seq[ConcolicParamBinding] =
  @[ConcolicParamBinding(kind: cbLayout, layout: layoutAt(-2, ccoLt, 3))]

suite "114w: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 700

suite "114w: a conjunct on the previous element":
  test "grown slots state the conjunct over the previous element":
    let r = concolicFlip(lenGate4, rec(1, 2), prevLt3(), 0)
    check r.coverage == ccoIntendedCovered
    check r.materialized.len == 9
    # slot 0 (index 5) is the previous element of slot 1 (index 7): below 3
    check toInt64(r.materialized[5].intVal) < 3

  test "slot 0's conjunct is over the one recorded element every slot shares":
    # The recorded element (index 3, value 5) breaks slot 0's `< 3`, so the
    # solver must move THAT draw; a fresh per-slot copy would leave it at 5.
    let r = concolicFlip(lenGate4, rec(1, 5), prevLt3(), 0)
    check r.coverage == ccoIntendedCovered
    check toInt64(r.materialized[3].intVal) < 3

  test "a gate that contradicts the earlier slot's conjunct claims nothing":
    # slot 1 needs slot 0 < 3; the second decision wants slot 0 == 9.
    let r1 = concolicFlip(slot0Nine, rec(1, 2), prevLt3(), 0)
    check r1.coverage == ccoIntendedCovered
    check concolicFlip(slot0Nine, r1.materialized, prevLt3(), 1).coverage !=
      ccoIntendedCovered
    # twin: with no conjunct the same second decision is reachable.
    let free = @[ConcolicParamBinding(kind: cbLayout,
                                      layout: layoutAt(0, ccoGe, 0))]
    let f1 = concolicFlip(slot0Nine, rec(1, 2), free, 0)
    check f1.coverage == ccoIntendedCovered
    check concolicFlip(slot0Nine, f1.materialized, free, 1).coverage ==
      ccoIntendedCovered

suite "114w: an unresolvable index declines (fail closed)":
  test "a continue flag, a later slot, a draw outside the trace":
    for off in [1, -1, 2, 4, -100]:
      let b = @[ConcolicParamBinding(kind: cbLayout,
                                     layout: layoutAt(off, ccoGt, 5))]
      check concolicFlip(lenGate4, rec(9, 8), b, 0).coverage !=
        ccoIntendedCovered
    # twin: the own draw (0) grows.
    check concolicFlip(lenGate4, rec(9, 8),
      @[ConcolicParamBinding(kind: cbLayout, layout: layoutAt(0, ccoGt, 5))],
      0).coverage == ccoIntendedCovered

suite "114w: the outer-draw filter shape through fuzz + concolicAssist":
  # No real strategy puts a conjunct on another draw into a layout: the
  # classifier's predicate is `(a*x + b) op LITERAL` over the element's own
  # draw, and every emitter writes `drawIndex` 0. A filter that reads the OUTER
  # draw (`x > y`, `y` a closure parameter) is not a modelled conjunct, so
  # the element is free: the assist claims nothing and the gate stays
  # unreached (measured: coverageHits 1, intendedCovered 0, 60 iterations).
  test "a filter on an outer draw is not modelled and claims nothing":
    proc g(s: seq[int]) {.cover.} =
      if s.len >= 4 and s[3] == 50000: discard "gate"
      else: discard "miss"
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6))
    let seed = @[integerChoice(3, 0, 100, 0), booleanChoice(true, 0.9),
                 integerChoice(900, 0, 100000, 0), booleanChoice(false, 0.9)]
    let assist = concolicAssist(strat, g)
    var frontier = newCoverageFrontier()
    let r = fuzz(strat, inProcessTarget(g), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[seed]), assist = assist)
    check r.iterations == 60
    check r.coverageHits == 1
    check r.stats.concolicYield.intendedCovered == 0
