## RFC-0016 HRV-13h load sensitivity: a flip's verdict is the step bound's,
## never the wall clock's.
##
## Two wall-clock sites could change a concolic outcome under host load:
##
## 1. `memoStore` refused to remember a flip whose whole elapsed time reached
##    `queryTimeoutMs`, so a slow host skipped the memo and the same flip was
##    solved again on a later pass.
## 2. `flipCheck` ran each query under `queryTimeoutMs`, so a query that
##    finishes within its step bound on a quiet host was cut to UNKNOWN by the
##    clock on a loaded one, and a flip that should be SAT was lost.
##
## Load is made observable without being slow: `queryTimeoutMs = 1` is a clock
## that has expired before any real query finishes, on every host, while the
## step bound (`queryRLimit`) is untouched. The pins say a run under that
## clock reaches the verdict, coverage and materialized input of the run with
## the default clock.
import std/[unittest, os]
import nelli
import nelli/choice
import nelli/concolic
import nelli/int128
import nelli/symex
import nelli/smt/concolictaxonomy
import nelli/smt/runtime

# a query that takes Z3 well over a millisecond (a wide product), SAT
proc productGate(a, b: int) =
  if a * b == 1234567 and a > 1 and b > 1: symexTarget("hit")
  else: symexTarget("miss")

# the same shape with the exact query UNSAT by domain (relaxation decides)
proc productNever(a, b: int) =
  if a * b == 1234567 and a > 200 and b > 200: symexTarget("hit")
  else: symexTarget("miss")

# the R26 fixture (`tsymex_g2_flip.nim` `concolicTimeoutGate`): an exact
# query Z3 cannot decide inside any clock the tests below set
proc hardGate(a, b, c, d: int) =
  if a * b * c * d == 1234567: symexTarget("rare")

const quickClock = withSymexSettings() do (s: var SymexSettings):
  s.budget.queryTimeoutMs = 1

proc tr(a, b: int): seq[ChoiceNode] =
  @[integerChoice(a, 1, 100000, 0), integerChoice(b, 1, 100000, 0)]

let binds = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0),
              ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 1)]

suite "HRV-13h flip clock: the verdict does not depend on the wall clock":
  test "a SAT flip is SAT under an expired clock, with the same input":
    let quiet = concolicFlip(productGate, tr(7, 7), binds, 0)
    let loaded = concolicFlip(productGate, tr(7, 7), binds, 0,
                              settings = quickClock)
    check quiet.outcome == cfoSolvedExact
    check loaded.outcome == quiet.outcome
    check loaded.coverage == quiet.coverage
    check loaded.materialized == quiet.materialized
    check loaded.flipCounters.clockCuts == 0
    check quiet.flipCounters.clockCuts == 0

  test "a flip that needs relaxation keeps its verdict under an expired clock":
    let quiet = concolicFlip(productNever, tr(7, 7), binds, 0)
    let loaded = concolicFlip(productNever, tr(7, 7), binds, 0,
                              settings = quickClock)
    check loaded.outcome == quiet.outcome
    check loaded.coverage == quiet.coverage
    check loaded.flipCounters.byOutcome == quiet.flipCounters.byOutcome

suite "HRV-13h flip clock: the collect passes run under the step bound alone":
  # The collect (and each replay) of a flip ran under the settings'
  # `queryTimeoutMs`: a host slow enough to spend 1 ms before Z3 answered a
  # concrete-pinned check made the flip `cfoUnmodelable` (seen on eos under
  # load, never on a quiet host). Whether a host is slow cannot be pinned, so
  # the pin is on the settings the collect passes receive.
  test "a step-bounded flip drops the settings' clock for its collects":
    var s = defaultSymexSettings()
    s.budget.queryTimeoutMs = 1
    check flipCollectSettings(s).budget.queryTimeoutMs == 0
    check flipCollectSettings(s).budget.queryRLimit == s.budget.queryRLimit

  test "with the step bound off the settings' clock stays the one bound":
    var s = defaultSymexSettings()
    s.budget.queryRLimit = 0
    s.budget.queryTimeoutMs = 1
    check flipCollectSettings(s).budget.queryTimeoutMs == 1

suite "HRV-13h flip clock: a clock that does cut is reported, not hidden":
  test "a caller's z3TimeoutMs that ends a solve is a counted degrade":
    # `z3TimeoutMs` is the caller's own wall-clock cap. The result when it
    # ends a solve is an explicit timeout with the cut counted, never a
    # verdict equal to the uncut one.
    #
    # The query must not be one a fast host can finish inside the cap: the
    # earlier fixture (`productGate`, a SAT 2-factor product) can be solved
    # in under 1 ms by Z3, so whether the 1 ms cap cut it was the host's
    # speed (the intermittent `cfoSolvedExact` on the Windows mingw leg).
    # `hardGate` is the 4-factor product of `tsymex_g2_flip.nim`'s R26
    # suite: its exact query is UNSAT by domain (1234567 = 127 * 9721 and
    # 9721 is outside every draw's [-1000, 1000]) and Z3 does not decide it
    # within the step bound there, measured "stays zsUnknown, never reaches
    # zsUnsat" at `defaultConcreteBranchRLimit` (that file, R26 suite); the
    # flip's own bound is `defaultFlipRLimit` = 14,000,000 units, about 3 s
    # at the 4,449 units/ms its doc measures for g2_flip. So no host finishes
    # the exact query inside the 1 ms cap, and relaxation is off
    # (`maxRelaxationAttempts = 0`) so no easier relaxed query can solve:
    # the cap is the only thing that ends the one solve.
    let hardTrace = @[integerChoice(2, -1000, 1000, 0),
                      integerChoice(3, -1000, 1000, 0),
                      integerChoice(5, -1000, 1000, 0),
                      integerChoice(7, -1000, 1000, 0)]
    let hardBinds = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0),
                      ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 1),
                      ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 2),
                      ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 3)]
    let r = concolicFlip(hardGate, hardTrace, hardBinds, 0, z3TimeoutMs = 1,
                         maxRelaxationAttempts = 0)
    check r.outcome == cfoTimedOut
    check r.flipCounters.clockCuts >= 1
    check r.flipCounters.clockCuts <= r.flipCounters.solvesRun

  test "a result a clock cut is not remembered":
    var solves = 0
    let q = newFlipQueryMemo()
    let bridge = memoizedFlipBridge(
      proc (trace: seq[ChoiceNode]; target: int;
            queryMemo: FlipQueryMemo): ConcolicFlipResult {.closure.} =
        inc solves
        result.flipCounters.clockCuts = 1,
      q, 0'u)
    discard bridge(tr(7, 7), 0)
    let b = bridge(tr(7, 7), 0).flip
    check solves == 2
    check b.flipCounters.memoHits == 0

  test "the campaign tally carries the cuts":
    var y: ConcolicYield
    var r = ConcolicFlipResult()
    r.flipCounters.clockCuts = 2
    foldFlipResult(y, r)
    check y.flip.clockCuts == 2

suite "HRV-13h flip clock: the trace memo stores by result, not elapsed time":
  test "a slow flip is remembered":
    var solves = 0
    let q = newFlipQueryMemo()
    let bridge = memoizedFlipBridge(
      proc (trace: seq[ChoiceNode]; target: int;
            queryMemo: FlipQueryMemo): ConcolicFlipResult {.closure.} =
        inc solves
        sleep(20)   # longer than the 1 ms clock below, on every host
        ConcolicFlipResult(outcome: cfoSolvedExact),
      q, 0'u)
    let a = bridge(tr(7, 7), 0).flip
    let b = bridge(tr(7, 7), 0).flip
    check solves == 1
    check a.flipCounters.memoHits == 0
    check b.flipCounters.memoHits == 1
    check b.outcome == a.outcome
