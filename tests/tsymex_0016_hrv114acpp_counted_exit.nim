## RFC-0016 slice 114ac''': a flip's optimistic relaxation never drops a
## counted loop's exit fact.
##
## A `for` over an OrderedTable lowers to a counted `while`
## (`IRStmt.wCounted`); the follow walk folds its exit (`not (n < len)`)
## into the path. A gate after the loop that needs more entries than the
## replay drew is UNSAT exactly, because of that exit. Dropping the exit
## would let the model grow the table while every term computed after the
## loop (`last` here) still holds the replay's trip-count value: a seed off
## the path by construction, whose replay misses the gate. So the target's
## `relaxFloor` keeps the exit fact, and the flip is not attempted through
## relaxation (`relaxationAttemptsUsed == 0`, `cfoUnsat`), exactly like an
## exhausted relaxation. Twins: the same post-loop gate that the replay's
## trip count allows flips exactly; a gate with no counted loop still
## relaxes past its prefix.
import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc lenAfterLoop(t: OrderedTable[int, int]) =
  var last = 0
  for k in t.keys:
    last = k
  if t.len >= 5 and last == 4242: discard "hit"
  else: discard "miss"

proc lastAfterLoop(t: OrderedTable[int, int]) =
  var last = 0
  for k in t.keys:
    last = k
  if last == 4242: discard "hit"
  else: discard "miss"

proc domLeaf(lo, hi: int64): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                 lHasDom: true, lLo: lo, lHi: hi)

let binding = @[ConcolicParamBinding(kind: cbLayout,
  layout: ConcolicLayout(kind: clTable,
                         parts: @[domLeaf(0, 100000), domLeaf(0, 100000)],
                         listMax: 8))]

proc tab4(): seq[ChoiceNode] =
  for k in [5, 6, 7, 8]:
    result.add booleanChoice(true, 0.9)
    result.add integerChoice(k, 0, 100000, 0)
    result.add integerChoice(k + 10, 0, 100000, 0)
  result.add booleanChoice(false, 0.9)

suite "114ac''' relaxation keeps a counted loop's exit fact":
  test "floor":
    check parseInt(symexWalkerVersion) >= 966
  test "a gate needing more entries than the loop ran is not relaxed":
    let r = concolicFlip(lenAfterLoop, tab4(), binding, 0)
    check r.outcome == cfoUnsat
    check r.flipCounters.relaxationAttemptsUsed == 0
    check r.coverage == ccoNotApplicable
  test "twin: a gate the trip count allows flips exactly":
    let r = concolicFlip(lastAfterLoop, tab4(), binding, 0)
    check r.outcome == cfoSolvedExact
    check r.coverage == ccoIntendedCovered
