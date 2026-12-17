## RFC-0016 slice 114ac^5: a concolic replay that appends to a module-level
## seq reports no internal walker fault.
##
## ordered_five's properties record each hit with `hitLens.add t.len`, a
## module-level `seq[int]`. The concrete follow (`wmFollowConcrete`) does not
## bind globals: a read of an unbound name falls to a free havoc
## (`__freeRefHavoc_`). That havoc was typed by the read's prototype, or
## `int` when there was none, and ignored the global's declared type, which
## the emitter puts on the read (`iekVar.vGlobalTy`, RFC-0005 S8bw). The
## receiver of the `add` was then a fixed-width integer, and `iekSeqAdd`
## reported `weInternalWalkerFault` on every replay that reached the add.
## No table is needed to reproduce it; the table case is the one
## ordered_five hit.
import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

var hitsA: int
var lensA: seq[int]

proc addOnHit(x: int) =
  if x == 4242:
    inc hitsA
    lensA.add x
  else: discard "miss"

proc addThenGate(x: int) =
  ## a gate after the add: the add must not break the path it is on
  if x >= 100:
    lensA.add x
  if x == 4242: discard "hit"
  else: discard "miss"

proc addThenGateInfeasible(x: int) =
  ## `x mod 1000` is in (-1000, 1000) whatever the draw: the gate is
  ## unreachable with or without the decision before the add (a relaxation
  ## may drop that decision)
  if x >= 100:
    lensA.add x
  if x mod 1000 == 4242: discard "hit"
  else: discard "miss"

proc tableAdd(t: OrderedTable[int, int]) =
  var last = 0
  for k in t.keys:
    last = k
  if last == 4242:
    inc hitsA
    lensA.add t.len
  else: discard "miss"

proc domLeaf(lo, hi: int64): ConcolicLayout =
  ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                 lHasDom: true, lLo: lo, lHi: hi)

let tbind = @[ConcolicParamBinding(kind: cbLayout,
  layout: ConcolicLayout(kind: clTable,
                         parts: @[domLeaf(0, 100000), domLeaf(0, 100000)],
                         listMax: 8))]
let one = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]

proc tab(keys: openArray[int]): seq[ChoiceNode] =
  for k in keys:
    result.add booleanChoice(true, 0.9)
    result.add integerChoice(k, 0, 100000, 0)
    result.add integerChoice(k + 10, 0, 100000, 0)
  result.add booleanChoice(false, 0.9)

proc faults(errs: seq[SymexErrorInfo]): int =
  for e in errs:
    if e.kind == weInternalWalkerFault: inc result

suite "114ac^5 a replay that appends to a module-level seq":
  test "floor":
    check parseInt(symexWalkerVersion) >= 967
  test "the add on a hit is collected without a walker fault":
    let r = concolicCollect(addOnHit, @[integerChoice(4242, 0, 100000, 0)], one)
    check faults(r.errors) == 0
    check r.errors.len == 0
    check r.branchTrace.len == 1
  test "the same add after a fold over a five-entry OrderedTable":
    let r = concolicCollect(tableAdd, tab([5, 6, 7, 8, 4242]), tbind)
    check faults(r.errors) == 0
    check r.errors.len == 0
  test "a gate after the add flips exactly":
    let r = concolicFlip(addThenGate, @[integerChoice(150, 0, 100000, 0)],
                         one, 1)
    check r.collectCounters.walkDegradeCount == 0
    check r.outcome == cfoSolvedExact
    check r.coverage == ccoIntendedCovered
    check toInt64(r.materialized[0].intVal) == 4242
  test "twin: an unreachable gate after the add claims nothing":
    let r = concolicFlip(addThenGateInfeasible,
                         @[integerChoice(150, 0, 100000, 0)], one, 1)
    check r.collectCounters.walkDegradeCount == 0
    check r.outcome == cfoUnsat
    check r.coverage == ccoNotApplicable
