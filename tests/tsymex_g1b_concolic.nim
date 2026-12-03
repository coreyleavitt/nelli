## RFC-fuzzer-nextgen G1b — draw-symbolication + concrete-trace constraint
## collection (concolic mechanism steps 2-3 ONLY; no branch-flipping, that's
## G2).
##
## Design confirmed before implementing (see the module-section comment
## above `runConcolicCollectImpl` in `smt/runtime.nim`):
##   (a) a recorded `seq[ChoiceNode]` maps cleanly onto the walker's existing
##       symbolic-var machinery — each node already carries its own concrete
##       value AND declared constraint, so "fresh symbolic var + declared
##       constraint" is `mkIntVar`/`mkBoolVar` + the same range-constraint
##       idiom `runSymexImpl` already uses for params.
##   (b) `Strategy.run` is a genuinely opaque runtime closure (confirmed —
##       `strategy.nim` has no retrievable AST); the walker's only door stays
##       `fn: typed`. So this mechanism does not "walk the strategy" — the
##       caller (`bindings`) says which property parameters are direct draws
##       (kept symbolic) vs. behind a combinator (concretized to the
##       observed value). No escalation needed — the RFC's own text names
##       this same resolution ("anything the walker cannot model is
##       concretized to its observed value").
##   (c) `wmFollowConcrete` fits the G1a arm-dispatch seam exactly:
##       `walkIfFollowConcrete` reuses `lowerBoolInExpr`/`forkPath` and picks
##       the one concretely-taken arm via a scratch-solver check against the
##       recorded draw values (`concreteEq`), never asserted onto the live
##       path.
import std/[unittest, tables]
import nelli/symex

# ---- fixtures ---------------------------------------------------------------

proc concolicIfGate(x: int) =
  ## The RFC's own worked example: `if drawnInt > 5` over `integers(0, 10)`.
  if x > 5:
    symexTarget("g1b_hi")
  else:
    symexTarget("g1b_lo")

proc whileThenIfGate(n: int) =
  ## R14: a `while` loop whose trip count is driven by a symbolic draw,
  ## followed by exactly one `if`. `walkWhileFollowConcrete` must follow
  ## ONLY the concretely-taken iteration count — no hypothetical exits at
  ## earlier iterations, no hypothetical extra iterations past the real
  ## one. Pre-fix, `wmExplore`'s fork-both-ways k-unroll ran regardless of
  ## `w.mode`, producing one bogus surviving path per unrolled iteration;
  ## the trailing `if` then recorded one `branchTrace` entry PER bogus
  ## survivor instead of the single real decision.
  var i = 0
  while i < n:
    i = i + 1
  if i > 100:
    symexTarget("big")
  else:
    symexTarget("small")

proc concolicMultGate(a, b, c, d: int) =
  ## R7: mirrors `tsymex_phase13_rlimit.nim`'s `multConstraint` — a
  ## four-variable BV multiplication comparison Z3 resolves easily at
  ## default settings but which reliably burns well past a 1-step rlimit
  ## internally. Reused here (same proven shape) to force
  ## `concreteBranchOutcome`'s own scratch solves to exhaust their bound.
  if a * b * c * d == 1234567:
    symexTarget("rare")

proc concolicMultWhileGate(n, a, b, c, d: int) =
  ## R28: the SAME rlimit-starvation shape as `concolicMultGate`, moved onto
  ## a `while` GUARD instead of an `if` condition — proves the ambiguous-
  ## branch degrade attributes to `wckWhile`, not `wckIf`, when the walker
  ## actually degrades on a while guard. No trailing `if` in this fixture:
  ## the degrade at the FIRST guard check stops the walk before one could
  ## ever be reached anyway (see `walkWhileFollowConcrete`'s doc), so this
  ## isolates the while-guard attribution cleanly.
  var i = 0
  while i < n and a * b * c * d != 1234567:
    i = i + 1
  symexTarget("done")

# R7: same tiny-rlimit-budget idiom as `tsymex_phase13_rlimit.nim`'s
# `tightSettings` — explicit literal (not `defaultSymexSettings()` mutated)
# so the `static SymexSettings` macro parameter gets a plain const value.
const tightMultSettings = SymexSettings(
  integerSemantics: isOptimised,
  budget: ResourceBudget(
    queryRLimit: 1'u,
    maxFrontierSize: 0,
    maxCallDepth: 3,
    maxLoopUnwind: 5))

# R14: a tiny `maxLoopUnwind` to force the k-unroll safety backstop without
# needing a slow, deeply-nested trace.
const tightUnwindSettings = SymexSettings(
  integerSemantics: isOptimised,
  budget: ResourceBudget(
    queryRLimit: 0'u,
    maxFrontierSize: 0,
    maxCallDepth: 3,
    maxLoopUnwind: 2))

suite "RFC-fuzzer-nextgen G1b — concolic draw-symbolication + collection":

  test "soundness pin: collected constraints are satisfied by the original concrete draw (true arm)":
    # integers(0, 10) drew 7 -> x > 5 is concretely true.
    let trace = @[integerChoice(7, 0, 10, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(concolicIfGate, trace, bindings)
    check r.pcSatByConcreteInputs
    check r.counters.drawsSymbolicated == 1
    check r.counters.paramsConcretized == 0
    check r.counters.ambiguousBranches == 0
    check r.counters.tracesTruncated == 0

  test "soundness pin: collected constraints are satisfied by the original concrete draw (false arm)":
    # integers(0, 10) drew 2 -> x > 5 is concretely false; the ELSE arm's
    # negated predicate must be the one collected.
    let trace = @[integerChoice(2, 0, 10, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(concolicIfGate, trace, bindings)
    check r.pcSatByConcreteInputs
    check r.counters.drawsSymbolicated == 1

  test "soundness pin: boundary draw (x == 5, false arm)":
    let trace = @[integerChoice(5, 0, 10, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(concolicIfGate, trace, bindings)
    check r.pcSatByConcreteInputs

  test "combinator/closure boundary: an opaque-strategy binding concretizes without crashing":
    # Stands in for e.g. `integers(0, 10).map(v => v * 2)`: the recorded
    # draw is still one ckInteger node, but the PARAMETER value (14) is the
    # observed post-map value, not the draw itself — the draw/branch link is
    # severed at the combinator (RFC §G-concolic), so G1b concretizes rather
    # than guessing at the transform.
    let trace = @[integerChoice(7, 0, 10, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbConcretized, concreteInt: 14)]
    let r = concolicCollect(concolicIfGate, trace, bindings)
    check r.counters.paramsConcretized == 1
    check r.counters.drawsSymbolicated == 1  ## the draw itself is still
                                              ## symbolicated (it's the
                                              ## PARAMETER binding, not the
                                              ## draw, that's concretized
    check r.pcSatByConcreteInputs  ## trivially true: the env is a ground
                                    ## literal, so the collected pc has no
                                    ## free variable left to fail SAT on

  test "bounded trace length: truncates gracefully past the cap and is counted, not silently dropped":
    var trace: seq[ChoiceNode]
    for i in 0 ..< 5:
      trace.add integerChoice(i, 0, 10, 0)
    # drawIndex 4 falls past a cap of 3 -> falls back to concretizing that
    # draw's own recorded value (4) rather than crashing or hanging.
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 4)]
    let r = concolicCollect(concolicIfGate, trace, bindings, maxDraws = 3)
    check r.counters.tracesTruncated == 1
    check r.counters.drawsSymbolicated == 3
    check r.counters.paramsConcretized == 1
    check r.pcSatByConcreteInputs

  test "unsupported draw kind (non-ASCII string) degrades to concretization without crashing":
    # RFC-0016 HRV-13c: a `ckFloat` draw is symbolicated now (an int param
    # bound to it still concretizes: a kind mismatch), and a string draw
    # over a non-ASCII interval set is the unsupported kind.
    let ft = @[floatChoice(3.5, 0.0, 10.0, false, 0.0)]
    let fb = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let fr = concolicCollect(concolicIfGate, ft, fb)
    check fr.counters.unsupportedDrawKinds == 0
    check fr.counters.drawsSymbolicated == 1
    check fr.counters.paramsConcretized == 1   ## itInt param, ckFloat draw
    check fr.pcSatByConcreteInputs
    let trace = @[stringChoice("\u00e9", intervals([(0xe0'i32, 0xff'i32)]), 1, 1)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(concolicIfGate, trace, bindings)
    check r.counters.unsupportedDrawKinds == 1
    check r.counters.paramsConcretized == 1   ## itInt param, ckString draw:
                                               ## kind mismatch -> concretize
    check r.pcSatByConcreteInputs

  test "R1: an int64-unrepresentable integer draw degrades to concretization, not a corrupt Z3 domain":
    # Mirrors `derive.nim`'s stock `uint64`/`uint` strategy:
    # `drawInteger(toInt128(0'u64), toInt128(high(uint64)), toInt128(0))` — a
    # `ChoiceInt` (`Int128`) range whose `max` does not fit `int64`.
    # `toInt64(high(uint64))` silently wraps to `-1`; asserting that
    # unguarded as a Z3 bound would produce the inverted, unsatisfiable
    # domain `[0, -1]`, which `materializeConcolicModel` cannot construct an
    # `integerChoice` from (it raises `ValueError`, aborting the whole
    # campaign — the defect this test pins). The fix must treat this draw
    # the same way an unsupported `ChoiceKind` (ckFloat/ckBytes/ckString) is
    # treated: not symbolicated, concretized to its recorded value, counted
    # rather than silently dropped.
    let trace = @[integerChoice(0'u64, 0'u64, high(uint64), 0'u64)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(concolicIfGate, trace, bindings)
    check r.pcSatByConcreteInputs
    check r.counters.nonInt64Draws == 1
    check r.counters.drawsSymbolicated == 0
    check r.counters.paramsConcretized == 1

suite "R7 — concreteBranchOutcome is genuinely rlimit-bounded (not silently 0/unlimited)":

  test "concreteBranchRLimit: default settings get a genuine non-zero bound":
    # Pins the actual regression this finding is about: if the fix ever
    # regressed to reading `settings.budget.queryRLimit` directly (this
    # codebase's normal "0 = unbounded" convention), this would read `0`
    # under `defaultSymexSettings()` and `concreteBranchOutcome` would be
    # exactly as unbounded as it was before the fix.
    check defaultConcreteBranchRLimit > 0'u
    check concreteBranchRLimit(defaultSymexSettings()) == defaultConcreteBranchRLimit
    check concreteBranchRLimit(defaultSymexSettings()) > 0'u

  test "concreteBranchRLimit: an explicit caller budget always wins over the default":
    var bigger = defaultSymexSettings()
    bigger.budget.queryRLimit = 777'u
    check concreteBranchRLimit(bigger) == 777'u   ## caller wanting MORE wins
    var smaller = defaultSymexSettings()
    smaller.budget.queryRLimit = 1'u
    check concreteBranchRLimit(smaller) == 1'u    ## caller wanting LESS wins too

  test "an exhausted rlimit degrades the branch to ambiguous, never a wrong definite answer":
    # `tightMultSettings.budget.queryRLimit = 1` forces BOTH of
    # `concreteBranchOutcome`'s scratch solves (`cond` and `not cond` under
    # the concrete pins) to exhaust before deciding — `zsUnknown` on both,
    # which is neither the "exactly one SAT + one UNSAT" case, so the
    # result can only fall through to `none(bool)`: never a wrong
    # `some(true)`/`some(false)`. The caller (`walkIfFollowConcrete`)
    # observes this as an ambiguous branch — counted, path truncated
    # gracefully — not a hang, not a crash, not an unsound constraint.
    let trace = @[integerChoice(2, -1000, 1000, 0), integerChoice(3, -1000, 1000, 0),
                  integerChoice(5, -1000, 1000, 0), integerChoice(7, -1000, 1000, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 1),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 2),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 3)]
    let r = concolicCollect(concolicMultGate, trace, bindings, tightMultSettings)
    check r.counters.ambiguousBranches == 1
    ## RFC-0005 S8o: the soundness check itself now runs under the same
    ## bound (`concreteBranchRLimit`; it was unbounded), so at one unit it
    ## proves nothing -- `false`, not a claim. Was: `true`.
    check not r.pcSatByConcreteInputs
    # Degrading early asserts nothing false: the same trace under the
    # default budget decides the branch and the check proves the draws
    # satisfy the collected pc.
    let rd = concolicCollect(concolicMultGate, trace, bindings)
    check rd.counters.ambiguousBranches == 0
    check rd.pcSatByConcreteInputs
    # RFC-fuzzer-nextgen R28: the SAME degrade, attributed by construct —
    # see the "R28" suite below for the differential proof against a while
    # guard's ambiguity landing under a DIFFERENT key.
    check r.counters.ambiguousByConstruct.getOrDefault(wckIf, 0) == 1
    check r.counters.ambiguousByConstruct.getOrDefault(wckWhile, 0) == 0

suite "R14 — wmFollowConcrete extended to while (no hypothetical unrolling)":

  test "3-iteration while before one if: exactly one branchTrace entry, soundness pin holds":
    # n = 3 -> the loop guard `i < n` is concretely true at i=0,1,2 and
    # false at i=3 (three real iterations). Pre-fix, `wmExplore`'s
    # fork-both-ways k-unroll ran regardless of mode: one bogus surviving
    # path per unrolled iteration (up to `maxLoopUnwind`, default 10) each
    # reaching the trailing `if` independently and adding its OWN
    # `branchTrace` entry — this is the reviewer's measured benchmark
    # (`branchTrace.len == 6`, `pcSatByConcreteInputs == false`). The fix
    # follows only the real 3-iteration trajectory: exactly ONE surviving
    # path reaches the `if`, so exactly one `branchTrace` entry, and the
    # union of that single survivor's `pc` with `concreteEq` is consistent
    # (no bogus loop-exit paths contradicting each other).
    let trace = @[integerChoice(3, 0, 10, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(whileThenIfGate, trace, bindings)
    check r.counters.ambiguousBranches == 0
    check r.branchTrace.len == 1          ## only the trailing `if` — was 6 pre-fix
    check r.branchTrace[0].armTaken == -1 ## `i > 100` is false -> else/fallthrough
    check r.pcSatByConcreteInputs         ## was false pre-fix

  test "0-iteration while before one if: the guard is concretely false on entry, no fork at all":
    let trace = @[integerChoice(0, 0, 10, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(whileThenIfGate, trace, bindings)
    check r.counters.ambiguousBranches == 0
    check r.branchTrace.len == 1
    check r.pcSatByConcreteInputs

  test "while trip count at the maxLoopUnwind bound still degrades gracefully (not a hang, not a false answer)":
    # A concrete trace that genuinely iterates MORE than `maxLoopUnwind`
    # allows must still terminate the walk (safety backstop), marking the
    # exhausted path uncertain rather than either hanging or silently
    # fabricating a definite outcome.
    let trace = @[integerChoice(5, 0, 10, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0)]
    let r = concolicCollect(whileThenIfGate, trace, bindings, tightUnwindSettings)
    check r.counters.ambiguousBranches == 0
    check r.pcSatByConcreteInputs

suite "R28 — ambiguousByConstruct differentiates WHICH construct degraded, not just that one did":
  ## The RFC's G2 yield taxonomy is `Table[WalkerConstructKind, FailureCounts]`
  ## specifically so it can drive the walker-widening work-list: someone
  ## debugging low concolic yield needs to tell "the solver is bad at `if`"
  ## from "the solver is bad at `while`" — opposite fixes. A single collect
  ## call can only ever attribute ONE ambiguous decision (the walk stops at
  ## the first one it hits — see `walkIfFollowConcrete`/
  ## `walkWhileFollowConcrete`'s early `return`), so this suite proves
  ## differentiation the way a real campaign actually populates the table:
  ## across separate concolic-bridge attempts, each degrading on a
  ## DIFFERENT construct.

  test "an ambiguous `if` (R7's proven rlimit-starvation shape) attributes to wckIf, not wckWhile":
    let trace = @[integerChoice(2, -1000, 1000, 0), integerChoice(3, -1000, 1000, 0),
                  integerChoice(5, -1000, 1000, 0), integerChoice(7, -1000, 1000, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 1),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 2),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 3)]
    let r = concolicCollect(concolicMultGate, trace, bindings, tightMultSettings)
    check r.counters.ambiguousBranches == 1
    check r.counters.ambiguousByConstruct.getOrDefault(wckIf, 0) == 1
    check r.counters.ambiguousByConstruct.getOrDefault(wckWhile, 0) == 0

  test "the SAME rlimit-starvation shape moved onto a `while` guard attributes to wckWhile, not wckIf":
    # `concolicMultWhileGate` is `concolicMultGate`'s multiplication
    # comparison conjoined into a `while` guard instead of an `if` — the
    # first guard check (i=0) is already ambiguous under the same starved
    # `tightMultSettings`, so `walkWhileFollowConcrete` degrades before the
    # loop ever runs once, exactly mirroring how `concolicMultGate`'s `if`
    # degrades on its first (only) evaluation.
    let trace = @[integerChoice(10, 0, 1000, 0), integerChoice(2, -1000, 1000, 0),
                  integerChoice(3, -1000, 1000, 0), integerChoice(5, -1000, 1000, 0),
                  integerChoice(7, -1000, 1000, 0)]
    let bindings = @[ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 0),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 1),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 2),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 3),
                     ConcolicParamBinding(kind: cbDrawLinked, drawIndex: 4)]
    let r = concolicCollect(concolicMultWhileGate, trace, bindings, tightMultSettings)
    check r.counters.ambiguousBranches == 1
    check r.counters.ambiguousByConstruct.getOrDefault(wckWhile, 0) == 1
    check r.counters.ambiguousByConstruct.getOrDefault(wckIf, 0) == 0
    # Same total, opposite key from the `if` test above: proves the
    # breakdown actually discriminates by construct rather than lumping
    # every degrade into one flat counter (the R28 finding's own complaint).
