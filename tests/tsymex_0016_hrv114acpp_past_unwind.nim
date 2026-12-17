## RFC-0016 slice 114ac''': a table built from the empty one spells every
## position its store chain can fill, not only the first `maxLoopUnwind`.
##
## A `for` over an OrderedTable is a counted `while` whose follow walks to
## the exit, so a fold over seven keys reads positions 5 and 6, past the
## k-unroll's reach (`maxLoopUnwind = 5`). The key-sequence facts
## (presence, `pos[ks[j]] == j`, stamp order, the store chain's key
## domain) are spelled for as many positions as the chain has stores; a
## position with no facts would be a free select, which the solver could
## set to the gate's literal whatever the input is. Deterministic: the
## table is built in the SUT from six literal keys and one drawn key, so
## no fuzzer draw has to be distinct. The gate on the last key flips
## exactly to a drawn key of 4242; the same gate on a seventh key that
## cannot be 4242 claims nothing.
import std/[unittest, tables, strutils]
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex

proc builtLast(x: int) =
  var t = initOrderedTable[int, int]()
  t[1] = 0
  t[2] = 0
  t[3] = 0
  t[4] = 0
  t[5] = 0
  t[6] = 0
  t[x] = 0
  var last = 0
  for k in t.keys:
    last = k
  if last == 4242: discard "hit"
  else: discard "miss"

proc builtLastInfeasible(x: int) =
  ## the seventh key is `x mod 1000`, in (-1000, 1000) whatever the draw's
  ## bounds: a last key of 4242 is a key the chain never stores
  var t = initOrderedTable[int, int]()
  t[1] = 0
  t[2] = 0
  t[3] = 0
  t[4] = 0
  t[5] = 0
  t[6] = 0
  t[x mod 1000] = 0
  var last = 0
  for k in t.keys:
    last = k
  if last == 4242: discard "hit"
  else: discard "miss"

let one = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]

suite "114ac''' a built table's positions past maxLoopUnwind are spelled":
  test "floor":
    check parseInt(symexWalkerVersion) >= 966
  test "a gate on the seventh key flips exactly":
    let r = concolicFlip(builtLast, @[integerChoice(50, 0, 100000, 0)], one, 0)
    check r.outcome == cfoSolvedExact
    check r.coverage == ccoIntendedCovered
    check toInt64(r.materialized[0].intVal) == 4242
  test "twin: a last key the chain never stored claims nothing":
    let r = concolicFlip(builtLastInfeasible,
                         @[integerChoice(50, 0, 100000, 0)], one, 0)
    check r.outcome == cfoUnsat
    check r.coverage == ccoNotApplicable
