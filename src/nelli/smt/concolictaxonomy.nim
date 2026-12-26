## Shared concolic-bridge yield taxonomy (RFC-fuzzer-nextgen G2/G3 — R28/R29b
## hardening).
##
## `ConcolicFlipOutcome`/`ConcolicCoverageOutcome`/`ConcolicYieldCounters`/
## `ConcolicFlipCounters`/`ConcolicFlipResult` started life in
## `smt/runtime.nim` (the walker, which computes them — every field here is
## plain data, never a Z3 type). `fuzz.nim` (the orchestrator, which
## accumulates them into `CampaignStats.concolicYield`) needs the SAME
## types, but cannot `import ./smt/runtime` — that module `import z3`s, and
## `fuzz.nim` stays Z3-free so a plain `import nelli`/`import nelli/fuzz`
## never pulls the Z3 dependency in. Previously `fuzz.nim` hand-maintained
## an erased MIRROR of this taxonomy (`ConcolicOutcomeTag`/
## `ConcolicCoverageTag`/`ConcolicYieldTotals`), translated field-by-field
## in `fuzzmacro.nim` at every bridge call site — two independently-edited
## copies of the same enum arms, kept in sync by hand.
##
## Since none of these types actually reference Z3 (`ConcolicFlipResult`'s
## `materialized: seq[ChoiceNode]` is the only externally-defined type it
## touches, and `choice.nim` is itself Z3-free), the mirror was never
## necessary — moving them here, a leaf module that imports only
## `std/tables` and `../choice`, lets `smt/runtime.nim` (which re-exports
## this module, so its own public surface is unchanged) and `fuzz.nim`
## (which imports it directly) share the ONE taxonomy. Same technique
## `smt/transparency.nim` established for G6, and `../bootstrapbreaker.nim`
## for R29a's sibling import-cycle fix.
##
## `WalkerConstructKind` and `ConcolicAdmitOutcome` are new (R28/R29b —
## the RFC's own `Table[WalkerConstructKind, FailureCounts]` taxonomy plus
## the round-2 `solved-but-superseded` outcome); `ConcolicYield` is the
## campaign-level accumulator (`Orchestrator.concolicYield`/
## `CampaignStats.concolicYield`) that folds one call's `ConcolicFlipResult`
## (`foldFlipResult`) or one admission decision (`recordAdmitOutcome`) at a
## time, keyed by construct.

import std/[tables, strutils, sets, algorithm, typetraits, macros]
import ../choice
import ./soundness
import ./errorkind

type
  ConcolicScalar* = tuple[isStr: bool, i: int64, s: string]
    ## RFC-0016 HRV-13h (var-bound strategies). One scalar of a flattened
    ## concrete value: an integer, a bool (0/1), a float (its bits) or a
    ## string. A parameter's bound value and the value a native run received
    ## are both flattened to a `seq` of these, in declaration order, so the
    ## two compare with `==`. A seq or list is preceded by its length; a table
    ## or set by its entry count, then its entries sorted by key.

  WalkerConstructKind* = enum
    ## The walker-dispatch constructs `wmFollowConcrete` (RFC-fuzzer-nextgen
    ## G1b, widened by R14 — see `docs/rfc/0003-fuzzer-nextgen.handoff.md`'s R14
    ## entry) actually distinguishes today. Deliberately NOT "every IR node
    ## kind" — R14 narrowed exactly these five call sites (`isIf`, `isWhile`,
    ## `isIndex`, `isVariantField`, `isVariantReassignSymbolic`) with
    ## concrete-guidance logic; `isCall` and the static-tag
    ## `isVariantReassign` are mode-agnostic (correct by construction, per
    ## R14's own handoff note) and so earn no slot here. A construct is
    ## added only once the walker can actually attribute an outcome to it —
    ## an arm nothing ever increments would be exactly the dark-mechanism
    ## class this taxonomy exists to avoid.
    wckIf
      ## `walkIfFollowConcrete` — also the ONLY source of
      ## `ConcolicBranchRecord`s (`smt/runtime.nim`), i.e. today the only
      ## construct a G2 branch-flip solve can target. Every
      ## `ConcolicFlipCounters`/`ConcolicAdmitOutcome` attribution is
      ## therefore `wckIf` until the walker grows a second flip-targetable
      ## construct.
    wckWhile
      ## `walkWhileFollowConcrete` guard resolution.
    wckIndex
      ## `maybeForkDefect` via `isIndex` (OOB seq/array access).
    wckVariantField
      ## `maybeForkDefect` via `isVariantField` (out-of-arm field access).
    wckVariantReassign
      ## `followConcreteTag` via `isVariantReassignSymbolic`.

  ConcolicFlipOutcome* = enum
    ## RFC §G-concolic G2 yield taxonomy (typed, not stringly). One value
    ## per `runConcolicFlipImpl` call.
    cfoSolvedExact
      ## `prefix AND (not observedTruth)` was SAT with no relaxation needed.
    cfoSolvedOptimistic
      ## The exact formula was UNSAT/timed-out; a bounded relaxation attempt
      ## (dropped prefix conjuncts) found a model instead.
    cfoUnsat
      ## The exact formula, and every relaxation attempt up to
      ## `maxRelaxationAttempts`, came back UNSAT (proven infeasible; Z3
      ## never returned "unknown").
    cfoUnmodelable
      ## `targetBranchIndex` does not name a recorded decision: either it is
      ## out of range, or collection degraded (an ambiguous branch, G1b's
      ## `concolicAmbiguousBranches`) before the replay ever reached it — so
      ## the designated branch was never modeled in the first place.
    cfoTimedOut
      ## At least one attempt (exact or optimistic) returned Z3 "unknown"
      ## and no attempt ever returned SAT — reported as timed-out rather
      ## than unsat because Z3 never actually proved infeasibility.
    cfoSolverUnavailable
      ## RFC-z3-optional S1b2: the solver could not be reached at all — the
      ## lazy `libz3` load failed (`SoftlinkError`), so no query was ever
      ## posed. Distinct from every arm above, each of which reports what
      ## Z3 *answered*; this one reports that Z3 was never asked.
      ##
      ## Only `nelli/concolic`'s `guardSolverUnavailable` produces it: the
      ## catch cannot live in `fuzz.nim`, which must not name softlink.
      ## Appended rather than inserted so no existing ordinal shifts.

  ConcolicCoverageOutcome* = enum
    ## The intended-branch-covered vs unrelated-coverage split: does
    ## running the MATERIALIZED seed actually take the previously-untaken
    ## arm at the targeted decision, or not?
    ccoNotApplicable
      ## No seed was materialized (`cfoUnsat`/`cfoTimedOut`/`cfoUnmodelable`).
    ccoIntendedCovered
      ## Re-collecting on the materialized seed reaches the SAME decision
      ## index and takes a DIFFERENT arm than the original replay did, AND
      ## the native run of that seed is evidence the re-collect bound the
      ## value the property really receives: it reported a value for the
      ## bound parameter equal to the flip's `boundValue` (RFC-0016
      ## HRV-114ab6). The re-collect alone reads the seed through the same
      ## draw layout the solve used, so a layout that misstates the strategy
      ## would confirm itself. `runConcolicFlipImpl` proposes the claim;
      ## `fuzz.nim`'s `tryConcolicBridge` keeps it only on that native
      ## evidence and otherwise demotes it to `ccoUnrelatedCoverage`.
    ccoUnrelatedCoverage
      ## A seed WAS materialized, but replaying it does not flip the
      ## targeted decision (same arm as before, or the decision is no
      ## longer reached at all) — solved, but not the intended edge. Also
      ## every claim the native run gave no evidence for (HRV-114ab6: no
      ## stated `boundValue`, no native value reported, a different value,
      ## or a seed the native run rejected). Also
      ## the outcome of a flip solved on an ASSUMED binding (HRV-13e item 2:
      ## an opaque transform bound as its draw): the landing is not
      ## provably where the solver aimed, so it is never `ccoIntendedCovered`.

  ConcolicAdmitOutcome* = enum
    ## R28/round-2: what happened when a SOLVED, materialized seed was
    ## offered to the frontier for admission — a dimension
    ## `ConcolicFlipOutcome`/`ConcolicCoverageOutcome` cannot compute (both
    ## finish entirely inside `runConcolicFlipImpl`, before the orchestrator
    ## ever sees the seed). Owned by `fuzz.nim`'s `tryConcolicBridge`, the
    ## only site that calls `admit`.
    caoAdmitted
      ## The materialized seed earned a corpus slot.
    caoRejectedAtReplay
      ## Replaying the materialized seed (`orchestrator.run`) returned
      ## `vRejected` (a filter/precondition failure) — never reached
      ## `admit` at all.
    caoSupersededByRace
      ## The seed replayed cleanly (never hit `caoRejectedAtReplay`) and
      ## was offered to `admit`, but earned no corpus slot for any reason
      ## OTHER than a rejected replay. Most concretely: whatever edge it
      ## covers, something else (ordinary mutation, or an earlier concolic
      ## admission this same campaign) already got there first — the RFC's
      ## literal "sibling worker" framing, reproducible today within a
      ## single-worker campaign since the bridge only ever fires after many
      ## prior admits (it is stall-gated). The SAME bucket also covers a
      ## `reVerify`-enabled campaign whose independent fresh-worker replay
      ## never confirms the bridge's claimed coverage — mechanically
      ## identical from the bridge's own vantage point (solved, replayed,
      ## not admitted). Distinct from `cfoUnsat`/`cfoUnmodelable` — without
      ## this bucket a non-admission here reads as an unexplained
      ## `newEdges: 0`, indistinguishable from "the solver is bad at this
      ## construct" when the solver was actually fine and simply lost the
      ## race (or was never independently confirmed).
    caoRetained
      ## RFC-0016 HRV-13e item 4. Recorded IN ADDITION to
      ## `caoSupersededByRace` for a seed that earned no corpus slot by
      ## coverage (the admission verdict is unchanged) but was kept as a
      ## seed because its replay reached a path no retained flip had taken.
      ## When `reVerify` is on, only after a fresh worker reproduced the
      ## seed's coverage.

  ConcolicYieldCounters* = object
    ## RFC §G-concolic "Yield" subsection — G1b's collection-phase counters
    ## (draw-symbolication + concrete-trace following, no branch-flipping;
    ## that's G2's `ConcolicFlipCounters` below).
    tracesTruncated*:     int   ## 1 iff `trace.len > maxDraws` (bounded
                                ## trace length: graceful truncation, not a
                                ## crash or an unbounded Z3 formula)
    drawsSymbolicated*:   int   ## ChoiceNodes turned into fresh symbolic vars
    paramsConcretized*:   int   ## property params bound to a fixed value
                                ## rather than a symbolic draw (opaque
                                ## combinator, OR a draw referenced by index
                                ## that fell past the truncation cap)
    unsupportedDrawKinds*: int  ## ckFloat/ckBytes/ckString draws — not yet
                                ## symbolicated in G1b's fragment
    nonInt64Draws*:        int  ## a `ckInteger` draw whose `min`/`max`/
                                ## `shrinkTowards`/concrete value does not fit
                                ## `int64` — see `concolicIntRepresentable`
                                ## (`smt/runtime.nim`).
    ambiguousBranches*:   int   ## `wmFollowConcrete` hit an `if`/`while`
                                ## decision whose concrete outcome the
                                ## symbolicated-draws fragment alone could
                                ## not determine (walker-boundary
                                ## concretization for CONTROL FLOW;
                                ## collection stops there, gracefully, on
                                ## that path). Flat total across every
                                ## construct — see `ambiguousByConstruct`
                                ## for the R28 breakdown.
    ambiguousByConstruct*: Table[WalkerConstructKind, int]
      ## R28: the SAME degrade as `ambiguousBranches`, keyed by which
      ## construct actually produced it (`wckIf` from
      ## `walkIfFollowConcrete`, `wckWhile` from
      ## `walkWhileFollowConcrete` — the only two constructs whose
      ## concrete-outcome resolution can currently go ambiguous; `isIndex`/
      ## `isVariantField`/`isVariantReassignSymbolic` degrade to a
      ## conservative fork-every-arm instead of stopping the walk, so they
      ## have no ambiguity count to attribute). Additive-only: summing
      ## every value in this table always equals `ambiguousBranches`.
    walkDegradeCount*:    int   ## Issue #163 audit finding W10. Distinct
                                ## classified in-walk degrades
                                ## (`w.walkDegradeErrors`, deduped by
                                ## message — same rule `runSymexImpl`'s own
                                ## `exnWarnings` drain uses) that occurred
                                ## while following the concrete trace, e.g.
                                ## `feOpaqueCallUnmodelled` (#163) for an
                                ## opaque call whose result is used or that
                                ## takes a `var` argument. `runSymexImpl`
                                ## drains this sink into every verdict via
                                ## `exnWarnings`; `runConcolicCollectImpl`
                                ## walks the SUT the same way but, before
                                ## W10, never read it — a degrade silently
                                ## weakened the collected `branchTrace`/
                                ## `drawVars` with no way for a caller to
                                ## tell a clean collect from a tainted one.
                                ## Diagnostics only, never soundness: Track E
                                ## re-verifies every candidate concretely, so
                                ## a tainted collect can waste a candidate
                                ## but never produce a wrong verdict. Zero
                                ## for a SUT that reaches no opaque/
                                ## unmodelled call, and for a `{.cover.}`-
                                ## instrumented SUT (#163 slice 4 made
                                ## nelli's own instrumentation transparent).
    obligationsLive*:     int   ## Issue #163 round 10 (Design F1/F3,
                                ## Liveness F1). Count of `ObligationEntry`s
                                ## with `disposition == odLive` recorded in
                                ## `obligationLog` (`smt/types.nim`) during
                                ## THIS collect — the same threadvar
                                ## `runConcolicCollectImpl`'s
                                ## `ConcolicCollectResult.obligations` is
                                ## assigned from (see that field's own doc
                                ## comment, `smt/runtime.nim`), just counted
                                ## instead of copied wholesale. `obligations`
                                ## is the detail seq (which obligation, what
                                ## width/signedness); this is the live count
                                ## that actually reaches the fuzzer — folded
                                ## by `foldFlipResult` below into
                                ## `Orchestrator.concolicYield`/
                                ## `CampaignStats.concolicYield` on every real
                                ## fuzzing flip. An obligation going live
                                ## never flips `pcSatByConcreteInputs` or any
                                ## other verdict-shaped field — this counter
                                ## is diagnostics only, exactly like
                                ## `walkDegradeCount` above.
    parseDeclines*:       int   ## Issue #163 round 10 companion. Count of
                                ## `prog.parseErrors` entries with
                                ## `severity == sevError` for the program
                                ## THIS collect ran. That is the parse-time
                                ## RECORDS only: a Class-A decline
                                ## (`declineAtSite`, `dsl_parser.nim`) and the
                                ## `declineUnsafeCast` / `declineCallee`
                                ## records. A Class-B decline
                                ## (`declineMarker`) writes no parse record
                                ## (its only record is the walker's, on
                                ## reach), so it is NOT counted here: a
                                ## program whose only declines are Class-B
                                ## reads 0. This was the predicate
                                ## `runSymexImpl`'s `capForcedUnknown`
                                ## (`smt/runtime.nim`) used to force
                                ## `sxUnknown` on the `wmExplore` path until
                                ## RFC-0005 S9 replaced it with a per-decline
                                ## reach join. Deliberately NOT mirrored
                                ## here as an admission gate: a parse decline
                                ## means the SYMBOLIC MODEL of part of the
                                ## program is incomplete, but the materialized
                                ## seed this collect is following is a REAL
                                ## concrete input the fuzzer executes for real
                                ## against the SUT — rejecting it on account
                                ## of an incomplete model would cost coverage
                                ## and buy no soundness (Track E re-verifies
                                ## every candidate concretely regardless).
                                ## Count it, surface it, never refuse it on
                                ## this basis alone. `parseErrors`
                                ## (`ConcolicCollectResult`) is the detail
                                ## seq this counts; see its own doc comment.

  FlipQueryMemo* = ref object
    ## RFC-0016 HRV-13h cost. One bridge's flip-query verdicts, shared by every
    ## flip the bridge asks. This module is Z3-free, so the payload is opaque
    ## here: `smt/runtime.nim` fills `state` with a `FlipMemoState` (a Z3
    ## context of its own, the queries' roots translated into it, the verdicts
    ## keyed on those roots' ids). The memo owns that payload, and the payload
    ## its context, so releasing the bridge releases them.
    state*: RootRef
    distinctQueries*: int
      ## Test-readable tallies, set by the flip solve itself
      ## (`smt/runtime.nim` `flipCheck`): the distinct queries (keys) asked of
      ## this memo, the solver checks actually run, and the asks answered from
      ## the memo. The memo's contract is that no query is solved twice, so
      ## `solves == distinctQueries` unless an UNKNOWN the clock may have cut
      ## (never stored) is asked again.
    solves*: int
    hits*: int

  ConcolicFlipCounters* = object
    ## Keyed by outcome enum (never a string) — `array[Enum, int]` indexing
    ## is exhaustive at compile time, so every taxonomy value has a slot.
    byOutcome*:  array[ConcolicFlipOutcome, int]
    byCoverage*: array[ConcolicCoverageOutcome, int]
    relaxationAttemptsUsed*: int
      ## How many optimistic attempts this call actually ran (0 when the
      ## exact attempt already solved, or when there was nothing to target).
    undefinedReached*: int
      ## RFC-0016 K10a-concolic. How many operations the flip found an input
      ## for that drives them into undefined behaviour (`undefinedReached`
      ## on the result), each kept out of the seed.
    solvesRun*: int
      ## RFC-0016 HRV-13h (flip memo). How many solver checks this call ran
      ## (the exact check, each relaxation, each undefined-side check). `0` on
      ## a call answered from the flip memo.
    crossArmSolves*: int
      ## RFC-0016 slice 114w5. How many of `solvesRun` were a cross-arm
      ## query (an alternative arm of a guarded `flatMap`, tried only after
      ## the recorded arm's exact query was UNSAT). `0` when the recorded
      ## arm already reached the target.
    growthProbes*: int
      ## RFC-0016 WIN-F6 (hrv13h). How many of `solvesRun` lowered a grown
      ## container's count toward the least the flip's query allows
      ## (`minimalGrowthCount`). `0` when the solved model grew nothing.
    memoHits*: int
      ## RFC-0016 HRV-13h (flip memo). `1` when this call was answered from
      ## the memo of an identical earlier flip (same trace, same target, same
      ## solve bounds): the attempt still counts in `byOutcome` and
      ## `byCoverage`, with the outcome the first one had, and ran no solve.
    clockCuts*: int
      ## RFC-0016 HRV-13h load. How many of this call's solves a wall clock
      ## ended (`z3TimeoutMs`, or the stall backstop) before the step bound
      ## did: each is UNKNOWN, never a verdict, and a result with any is not
      ## remembered by the flip memo. `0` on every host the bound ends on.

  ConcolicUndefined* = object
    ## RFC-0016 K10a-concolic (section 9.1 item 5). One operation of the
    ## target decision's condition (or its prefix, on a relaxed solve) the
    ## definedness axis calls undefined, with an input that reaches it. A
    ## FINDING about the property, never a seed: a native run of this input
    ## executes the undefined operation.
    kind*: UbKind = ubUnsignedDivZero
    site*: string
    input*: seq[ChoiceNode]

  ConcolicFlipResult* = object
    boundKnown*: bool
      ## RFC-0016 HRV-13h. True when `boundValue` states the whole value the
      ## parameter was bound to for the MATERIALIZED seed (every part of it
      ## from a draw the binding explains). A free or concretized binding
      ## states none, and no claim over it is native-confirmable. Slice
      ## 114ab6r: an assumed COMPONENT of a compound parameter still has its
      ## cell in `boundValue`, listed in `boundAssumed`, so the exact
      ## components remain evidence; a wholly assumed binding states none.
    boundValue*: seq[ConcolicScalar]
      ## The flattened value the binding bound for `materialized`, produced
      ## by the same draw walk (`bindLayout`) that builds the symbolic value.
    boundAssumed*: seq[int]
      ## RFC-0016 slice 114ab6r. The indices of the cells of `boundValue`
      ## that stand in for an ASSUMED component (an opaque `map` inside a
      ## compound parameter): never evidence (`boundEvidenced`).
    aimedEdge*: int = -1
      ## RFC-0016 slice 114ab8. The native coverage slot (`{.cover.}`'s
      ## `recordEdge` literal) of the arm an `ccoIntendedCovered` claim names:
      ## the arm the materialized seed's replay took at the target decision.
      ## The bridge confirms the claim only when the native run hit that
      ## slot. -1 when the arm is not instrumented (or the claim is not
      ## intended), where the value evidence alone stands.
    outcome*:         ConcolicFlipOutcome
    coverage*:        ConcolicCoverageOutcome
    materialized*:    seq[ChoiceNode]
      ## Empty unless `outcome in {cfoSolvedExact, cfoSolvedOptimistic}`.
    collectCounters*: ConcolicYieldCounters   ## From the initial (G1b) collection pass.
    annotationViolations*: seq[AnnotationViolation]
      ## RFC-0016 K8-0 (INT-33's reader). The false user-annotation claims
      ## the initial collection pass found at parse time, copied from
      ## `ConcolicCollectResult.annotationViolations` on every outcome (they
      ## are facts about the property, independent of whether the flip
      ## solved). The fuzzer's `Orchestrator` accumulates them, de-duplicated,
      ## onto `FuzzReport.annotationViolations`. Verdict-neutral, so it is not
      ## folded into the yield counters.
    flipCounters*:    ConcolicFlipCounters
    soundness*: Soundness
      ## RFC-0016 W3-z R4 (U5). What the verdict stands on, as every other
      ## result type states it: `runTaint` is `runTaintOf` over the collect
      ## pass's parse-time declines, joined with `scIncomplete` when
      ## `undefinedReached` is non-empty, and `witnessUndefined` is those
      ## kinds. `replay` is `rsNotNeeded` on every outcome (a flip runs
      ## nothing natively). A consumer reads `trustedUnsat` / `trustedSat`
      ## off it, so an `cfoUnsat` taken over a decline or a reachable
      ## undefined operation is not a trusted `sxUnsat`.
    undefinedReached*: seq[ConcolicUndefined]
      ## RFC-0016 K10a-concolic. The second disjunct of the flip solve: the
      ## solve's seed (`materialized`) keeps every operation on the prefix
      ## and in the target's condition defined; an input that instead drives
      ## one of them undefined is reported here, once per (kind, site) and
      ## at most `maxConcolicUndefined` of them.
    replayPath*: uint64
      ## RFC-0016 HRV-13e item 4. A hash of the decisions (the arm each took,
      ## in order) the materialized seed's own replay resolved: the identity
      ## of the path the flip reached. `0` when no seed was solved. Two
      ## flips that reach the same path have the same value.
    noLaterDecision*: bool
      ## RFC-0016 FX-13d. The trace records no decision a flip can target
      ## past `targetBranchIndex` (the index is the last of its
      ## `soundBranches`, or past them), so a flip of any later index on the
      ## same trace is `cfoUnmodelable`. The fuzzer's bounded attempt loop
      ## (`tryConcolicBridge`) stops on it instead of re-collecting the trace
      ## once per remaining index. `false` when unknown (a hand-built
      ## result).

  ConstructTally* = object
    ## Per-construct-kind slice of a campaign's yield taxonomy —
    ## `ConcolicYield.byConstruct`'s value type. Only the fields a
    ## construct can actually produce are ever nonzero; see
    ## `WalkerConstructKind`'s doc for which constructs reach which fields.
    ambiguousBranches*:  int
    flipOutcomes*:       array[ConcolicFlipOutcome, int]
    coverageOutcomes*:   array[ConcolicCoverageOutcome, int]
    admitOutcomes*:      array[ConcolicAdmitOutcome, int]

  ConcolicYield* = object
    ## RFC §G-concolic: `Table[WalkerConstructKind, FailureCounts]` — the
    ## walker-widening work-list the mechanism section calls for, not a
    ## flat set of counters. `collect`/`flip`/`admitOutcomes` mirror the
    ## campaign-wide totals (summed across every construct) so a caller
    ## reading only the top level still sees the full picture; `byConstruct`
    ## is the R28 breakdown that drives which construct to widen next.
    collect*: ConcolicYieldCounters
    flip*:    ConcolicFlipCounters
    admitOutcomes*: array[ConcolicAdmitOutcome, int]
    byConstruct*: Table[WalkerConstructKind, ConstructTally]

proc oneShotFlip*(outcome: ConcolicFlipOutcome, coverage: ConcolicCoverageOutcome,
                  materialized: seq[ChoiceNode] = @[],
                  collectCounters: ConcolicYieldCounters = ConcolicYieldCounters(),
                  bound: seq[ConcolicScalar] = @[]
                 ): ConcolicFlipResult =
  ## Convenience constructor matching `runConcolicFlipImpl`'s own `finish`
  ## invariant (exactly one `byOutcome`/`byCoverage` slot set per call,
  ## consistent with the top-level `outcome`/`coverage` fields) — for a
  ## fake/test bridge that only needs to name the outcome, not hand-roll a
  ## `ConcolicFlipCounters` that could drift from it. `bound` is the
  ## flattened value the binding states for `materialized` (`boundValue`;
  ## empty states none): a `ccoIntendedCovered` claim stands only when the
  ## native run of the seed reports that same value (HRV-114ab6).
  result = ConcolicFlipResult(outcome: outcome, coverage: coverage,
                              materialized: materialized, collectCounters: collectCounters,
                              boundKnown: bound.len > 0, boundValue: bound)
  inc result.flipCounters.byOutcome[outcome]
  inc result.flipCounters.byCoverage[coverage]

proc foldFlipResult*(y: var ConcolicYield, r: ConcolicFlipResult,
                     construct: WalkerConstructKind = wckIf) =
  ## Fold ONE `runConcolicFlipImpl` call's result into a running campaign
  ## total (`Orchestrator.concolicYield`) — the one site
  ## `tryConcolicBridge` calls this, for every attempt, whether or not it
  ## goes on to solve or admit. `construct` defaults to `wckIf` because
  ## `if` is, today, the only construct whose decisions become
  ## `ConcolicBranchRecord`s a flip-solve can target (see
  ## `WalkerConstructKind`'s doc) — a caller targeting a future construct
  ## passes it explicitly once G2 grows past `if`.
  # #163 review round 11, Finding D5: this used to be nine hand-written
  # `+=` lines (eight scalars plus the table loop below), the SAME hazard
  # round 10 spent a commit closing one layer up in `ConcolicYieldCounters`
  # itself — a field can be added there and never wired here, because
  # wiring it is a thing a human must remember. `fieldPairs` walks BOTH
  # objects' fields in lockstep by declaration order (verified identical
  # since both operands are the same type, `ConcolicYieldCounters`) so a
  # future scalar `int` field sums automatically; the `when` covers every
  # field type that exists today and the `else` branch is a compile-time
  # error rather than a silent drop, so a field of some OTHER type (should
  # one ever be added) fails the build instead of vanishing from the fold.
  # `ambiguousByConstruct` (the one non-scalar field, a
  # `Table[WalkerConstructKind, int]`) keeps its own explicit merge below —
  # a per-key accumulation `+=` cannot express — including the
  # `byConstruct.ambiguousBranches` side-effect the flat scalar fields have
  # no equivalent of.
  for name, dst, src in fieldPairs(y.collect, r.collectCounters):
    when name == "ambiguousByConstruct":
      # #163 review round 12, Finding Q5/L12-3: this used to match on
      # `dst is Table[WalkerConstructKind, int]` -- the field's TYPE, not
      # its identity. `name` is already bound by the loop and unused in the
      # old condition; a second field of this exact same Table type (the
      # taxonomy's own natural per-construct shape, so a plausible future
      # addition) would have silently matched this branch too and been
      # discarded here with no fold and no compile error -- the exact
      # hazard this whole refactor exists to close, reintroduced for one
      # case. Matching by name means a same-typed but differently-named
      # field instead falls through to the `{.error.}` arm below.
      discard "handled explicitly below"
    elif dst is int:
      dst += src
    else:
      {.error: "ConcolicYieldCounters gained a field of type " & $typeof(dst) &
               " (" & name & ") -- teach foldFlipResult how to fold it".}
  for k, v in r.collectCounters.ambiguousByConstruct:
    y.collect.ambiguousByConstruct.mgetOrPut(k, 0) += v
    y.byConstruct.mgetOrPut(k, ConstructTally()).ambiguousBranches += v
  y.flip.relaxationAttemptsUsed += r.flipCounters.relaxationAttemptsUsed
  y.flip.undefinedReached += r.flipCounters.undefinedReached
  y.flip.solvesRun += r.flipCounters.solvesRun
  y.flip.crossArmSolves += r.flipCounters.crossArmSolves
  y.flip.growthProbes += r.flipCounters.growthProbes
  y.flip.memoHits += r.flipCounters.memoHits
  y.flip.clockCuts += r.flipCounters.clockCuts
  for o in ConcolicFlipOutcome:
    y.flip.byOutcome[o] += r.flipCounters.byOutcome[o]
    y.byConstruct.mgetOrPut(construct, ConstructTally()).flipOutcomes[o] += r.flipCounters.byOutcome[o]
  for c in ConcolicCoverageOutcome:
    y.flip.byCoverage[c] += r.flipCounters.byCoverage[c]
    y.byConstruct.mgetOrPut(construct, ConstructTally()).coverageOutcomes[c] += r.flipCounters.byCoverage[c]

proc recordAdmitOutcome*(y: var ConcolicYield, outcome: ConcolicAdmitOutcome,
                         construct: WalkerConstructKind = wckIf) =
  ## Fold in ONE admission decision for a solved/materialized concolic seed
  ## — the R28 fix for the missing "solved but superseded" outcome. See
  ## `ConcolicAdmitOutcome`'s doc for the three buckets and `construct`'s
  ## default for why it is `wckIf` today.
  inc y.admitOutcomes[outcome]
  inc y.byConstruct.mgetOrPut(construct, ConstructTally()).admitOutcomes[outcome]

# ---- Rendering --------------------------------------------------------------
#
# #163 review round 11, Finding L1(a): `fuzz.nim`'s `formatCampaignSummary`
# needs to render `CampaignStats.concolicYield` as part of covering the WHOLE
# `CampaignStats` struct, not just its own two newest fields. These live here
# rather than in `fuzz.nim` because the types they render do — matching this
# module's own reasoning for why the taxonomy types themselves live in this
# leaf module instead of being hand-mirrored downstream. Enum-driven
# iteration (declared order), never raw `Table` iteration, so the output is
# deterministic regardless of insertion history — the same reason
# `engine/render.nim`'s event-stats renderer sorts its `Table` keys before
# walking them.
#
# #163 review round 12, Finding Q2: round 11 fixed `foldFlipResult`'s
# hand-maintained field enumeration with a `fieldPairs` walk, then
# immediately hand-listed the SAME field set three more times below (each
# `` `$` `` overload, plus `fuzz.nim`'s `formatCampaignSummary`, plus that
# proc's own completeness test) with no equivalent protection — a future
# field would silently go unrendered. Every renderer below is now driven by
# `fieldPairs` too, with the same `{.error.}` compile-time escape
# `foldFlipResult` uses for a field type it doesn't know how to handle. Any
# field needing bespoke formatting (an enum-indexed array/table, a nested
# struct) is matched by NAME, not type — `foldFlipResult`'s own Q5 fix
# (matching `ambiguousByConstruct` by name rather than by its `Table`
# type) applies equally well here: two fields sharing a type but not a
# rendering rule must not silently share a branch.
#
# Round 12, Finding Q2 also asked for the structured sibling
# `engine/render.nim`'s `renderReport`/`renderJson` actually has (that
# precedent is an `OutputFormat` enum with a real `ofJson` arm — not, as
# round 11's doc comment claimed, a fixed text shape). `toJson` below
# follows `renderJson`'s conventions: hand-built `"key":value` fragments,
# not `std/json`'s `JsonNode` (matching the ONE JSON style already in this
# repo rather than inventing a second). It deliberately does NOT reuse
# `renderJson`'s private `jsonEscape` helper — none of these types carry a
# free-text `string` field (every value here is an int/float/bool/Duration
# or an enum name), so there is nothing that can contain a `"` or a
# control character in the first place, and importing `engine/render`
# (which pulls in `strategy`/`optbox`) into this leaf taxonomy module for
# an escaper it would never call is not a trade worth making.
#
# #163 review round 13, Finding R13-4: the `fieldPairs` walk above solved
# "did we forget a field" but not "did we update every rendering surface for
# a field's special case" -- each `$`/`toJson` pair still hand-duplicated the
# SAME "walk an enum-indexed array/table, optionally skip zero entries, join
# as k=v" loop once per style. `RenderStyle`/`renderEnumCounts`/
# `renderFloatSeq` below factor that shared knowledge (which separator, which
# quoting, whether zeros are skipped) into style-parameterized helpers used
# by both renderers, so a third rendering surface (a CSV exporter, say) has
# something to call instead of writing a thirteenth copy. `ConcolicYield`'s
# `byConstruct` walk (further down) is deliberately NOT folded into this —
# see the comment at its two call sites for why.

type
  RenderStyle* = enum
    ## Shared style discriminant for the `$`/`toJson` pairs below (and, via
    ## `renderEnumCounts`, `fuzz.nim`'s `provenanceCounts`) -- #163 review
    ## round 13, Finding R13-4. Every one of those renderer pairs was
    ## walking the exact same "iterate an enum, optionally skip zero
    ## entries, join as k=v" shape twice, differing only in separator and
    ## quoting; this enum names that difference so the walk itself can be
    ## written once.
    rsText   ## `key=value` entries joined by ", " -- the `` `$` `` style.
    rsJson   ## `"key":value` entries joined by "," -- the `toJson` style.

proc renderKV(style: RenderStyle; key: string; val: int): string =
  case style
  of rsText: key & "=" & $val
  of rsJson: "\"" & key & "\":" & $val

proc joinSep(style: RenderStyle): string =
  case style
  of rsText: ", "
  of rsJson: ","

proc renderEnumCounts*[E: enum](arr: array[E, int]; style: RenderStyle;
                                skipZero: bool): string =
  ## The shared body of every "walk an enum-indexed `int` array, join as
  ## k=v" loop that used to be hand-duplicated once per `$`/`toJson` pair
  ## (`ConcolicFlipCounters.byOutcome`/`byCoverage`, `ConstructTally`'s
  ## three outcome arrays, `ConcolicYield.admitOutcomes`) -- #163 review
  ## round 13, Finding R13-4. `fuzz.nim`'s `CampaignStats.provenanceCounts`
  ## is the same shape one module up and reuses this too. Callers still
  ## wrap the result in their own `name={...}`/`"name":{...}` -- that part
  ## is one line and differs only in the same way `renderKV` already
  ## captures, so a parameter for it would buy nothing.
  var xs: seq[string] = @[]
  for k in E:
    let n = arr[k]
    if skipZero and n == 0: continue
    xs.add(renderKV(style, $k, n))
  result = xs.join(joinSep(style))

proc renderEnumCounts*[E: enum](t: Table[E, int]; style: RenderStyle;
                                skipZero: bool): string =
  ## Same walk as the `array` overload above, for the one field
  ## (`ConcolicYieldCounters.ambiguousByConstruct`) that is a sparse
  ## `Table` rather than a dense `array` -- `getOrDefault` stands in for
  ## direct indexing so an absent key still renders as (or is skipped as)
  ## zero, matching the array overload's behavior for a key that was
  ## never incremented.
  var xs: seq[string] = @[]
  for k in E:
    let n = t.getOrDefault(k, 0)
    if skipZero and n == 0: continue
    xs.add(renderKV(style, $k, n))
  result = xs.join(joinSep(style))

proc renderFloatSeq*(xs: seq[float]; decimals: int; style: RenderStyle): string =
  ## `fuzz.nim`'s `CampaignStats.operatorPulls` walk (fixed-precision floats,
  ## joined) is the same "format each element, join with the style's
  ## separator" shape as `renderEnumCounts`, just without the enum keys --
  ## shared here for the same R13-4 reason rather than left as its own
  ## fourth hand-duplicated pair.
  var parts: seq[string] = @[]
  for x in xs: parts.add(x.formatFloat(ffDecimal, decimals))
  result = parts.join(joinSep(style))

proc `$`*(c: ConcolicYieldCounters): string =
  var lines: seq[string] = @[]
  for name, v in fieldPairs(c):
    when name == "ambiguousByConstruct":
      lines.add("ambiguousByConstruct={" &
                renderEnumCounts(v, rsText, skipZero = true) & "}")
    elif v is int:
      lines.add(name & "=" & $v)
    else:
      {.error: "ConcolicYieldCounters gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach `$`(ConcolicYieldCounters) how to render it".}
  result = lines.join("\n")

proc toJson*(c: ConcolicYieldCounters): string =
  var parts: seq[string] = @[]
  for name, v in fieldPairs(c):
    when name == "ambiguousByConstruct":
      parts.add("\"ambiguousByConstruct\":{" &
                renderEnumCounts(v, rsJson, skipZero = true) & "}")
    elif v is int:
      parts.add("\"" & name & "\":" & $v)
    else:
      {.error: "ConcolicYieldCounters gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach toJson(ConcolicYieldCounters) how to render it".}
  result = "{" & parts.join(",") & "}"

proc `$`*(c: ConcolicFlipCounters): string =
  var lines: seq[string] = @[]
  for name, v in fieldPairs(c):
    when name == "byOutcome":
      lines.add("byOutcome={" & renderEnumCounts(v, rsText, skipZero = false) & "}")
    elif name == "byCoverage":
      lines.add("byCoverage={" & renderEnumCounts(v, rsText, skipZero = false) & "}")
    elif v is int:
      lines.add(name & "=" & $v)
    else:
      {.error: "ConcolicFlipCounters gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach `$`(ConcolicFlipCounters) how to render it".}
  result = lines.join("\n")

proc toJson*(c: ConcolicFlipCounters): string =
  var parts: seq[string] = @[]
  for name, v in fieldPairs(c):
    when name == "byOutcome":
      parts.add("\"byOutcome\":{" & renderEnumCounts(v, rsJson, skipZero = false) & "}")
    elif name == "byCoverage":
      parts.add("\"byCoverage\":{" & renderEnumCounts(v, rsJson, skipZero = false) & "}")
    elif v is int:
      parts.add("\"" & name & "\":" & $v)
    else:
      {.error: "ConcolicFlipCounters gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach toJson(ConcolicFlipCounters) how to render it".}
  result = "{" & parts.join(",") & "}"

proc `$`*(t: ConstructTally): string =
  var parts: seq[string] = @[]
  for name, v in fieldPairs(t):
    when name == "flipOutcomes":
      parts.add("flipOutcomes={" & renderEnumCounts(v, rsText, skipZero = true) & "}")
    elif name == "coverageOutcomes":
      parts.add("coverageOutcomes={" & renderEnumCounts(v, rsText, skipZero = true) & "}")
    elif name == "admitOutcomes":
      parts.add("admitOutcomes={" & renderEnumCounts(v, rsText, skipZero = true) & "}")
    elif v is int:
      parts.add(name & "=" & $v)
    else:
      {.error: "ConstructTally gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach `$`(ConstructTally) how to render it".}
  result = parts.join(" ")

proc toJson*(t: ConstructTally): string =
  var parts: seq[string] = @[]
  for name, v in fieldPairs(t):
    when name == "flipOutcomes":
      parts.add("\"flipOutcomes\":{" & renderEnumCounts(v, rsJson, skipZero = true) & "}")
    elif name == "coverageOutcomes":
      parts.add("\"coverageOutcomes\":{" & renderEnumCounts(v, rsJson, skipZero = true) & "}")
    elif name == "admitOutcomes":
      parts.add("\"admitOutcomes\":{" & renderEnumCounts(v, rsJson, skipZero = true) & "}")
    elif v is int:
      parts.add("\"" & name & "\":" & $v)
    else:
      {.error: "ConstructTally gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach toJson(ConstructTally) how to render it".}
  result = "{" & parts.join(",") & "}"

proc `$`*(y: ConcolicYield): string =
  var lines: seq[string] = @[]
  for name, v in fieldPairs(y):
    when name == "collect":
      lines.add("collect:")
      for l in ($v).splitLines(): lines.add("  " & l)
    elif name == "flip":
      lines.add("flip:")
      for l in ($v).splitLines(): lines.add("  " & l)
    elif name == "admitOutcomes":
      lines.add("admitOutcomes={" & renderEnumCounts(v, rsText, skipZero = false) & "}")
    elif name == "byConstruct":
      # #163 review round 13, Finding R13-4: deliberately NOT routed through
      # `renderEnumCounts` even though it also walks `WalkerConstructKind`.
      # That helper's shared shape is "int value, one line, k=v"; this field
      # is `Table[WalkerConstructKind, ConstructTally]` (a NESTED struct
      # rendered via `$`/`toJson`, not a plain int) and the text style wants
      # an indented multi-line block, not a one-line `{...}` join — both
      # axes the helper does not parameterize. A shared helper covering both
      # shapes would need a value-formatting callback plus a block/flat
      # output switch, which is more machinery than the two call sites
      # (here and in `toJson` below) it would replace.
      var byConstruct: seq[string] = @[]
      for k in WalkerConstructKind:
        if v.hasKey(k): byConstruct.add($k & ": " & $v[k])
      if byConstruct.len > 0:
        lines.add("byConstruct:")
        for l in byConstruct: lines.add("  " & l)
      else:
        lines.add("byConstruct={}")
    else:
      {.error: "ConcolicYield gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach `$`(ConcolicYield) how to render it".}
  result = lines.join("\n")

proc toJson*(y: ConcolicYield): string =
  var parts: seq[string] = @[]
  for name, v in fieldPairs(y):
    when name == "collect":
      parts.add("\"collect\":" & toJson(v))
    elif name == "flip":
      parts.add("\"flip\":" & toJson(v))
    elif name == "admitOutcomes":
      parts.add("\"admitOutcomes\":{" & renderEnumCounts(v, rsJson, skipZero = false) & "}")
    elif name == "byConstruct":
      var xs: seq[string] = @[]
      for k in WalkerConstructKind:
        if v.hasKey(k): xs.add("\"" & $k & "\":" & toJson(v[k]))
      parts.add("\"byConstruct\":{" & xs.join(",") & "}")
    else:
      {.error: "ConcolicYield gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach toJson(ConcolicYield) how to render it".}
  result = "{" & parts.join(",") & "}"

# ---- Backward-compatible flat accessors ------------------------------------
#
# `CampaignStats.concolicYield`'s public surface predates the construct-keyed
# taxonomy (R28) and the shared-type merge (R29b) — these project the SAME
# underlying counters through the one real type instead of a second
# hand-maintained flat struct, so `report.stats.concolicYield.solvedExact`
# (and friends) keep compiling, unchanged, for every existing caller.

proc solvedExact*(y: ConcolicYield): int = y.flip.byOutcome[cfoSolvedExact]
proc solvedOptimistic*(y: ConcolicYield): int = y.flip.byOutcome[cfoSolvedOptimistic]
proc unsat*(y: ConcolicYield): int = y.flip.byOutcome[cfoUnsat]
proc unmodelable*(y: ConcolicYield): int = y.flip.byOutcome[cfoUnmodelable]
proc timedOut*(y: ConcolicYield): int = y.flip.byOutcome[cfoTimedOut]
proc solverUnavailable*(y: ConcolicYield): int = y.flip.byOutcome[cfoSolverUnavailable]
proc intendedCovered*(y: ConcolicYield): int = y.flip.byCoverage[ccoIntendedCovered]
proc unrelatedCoverage*(y: ConcolicYield): int = y.flip.byCoverage[ccoUnrelatedCoverage]
proc notApplicable*(y: ConcolicYield): int = y.flip.byCoverage[ccoNotApplicable]
proc relaxationAttemptsUsed*(y: ConcolicYield): int = y.flip.relaxationAttemptsUsed
proc tracesTruncated*(y: ConcolicYield): int = y.collect.tracesTruncated
proc drawsSymbolicated*(y: ConcolicYield): int = y.collect.drawsSymbolicated
proc paramsConcretized*(y: ConcolicYield): int = y.collect.paramsConcretized
proc unsupportedDrawKinds*(y: ConcolicYield): int = y.collect.unsupportedDrawKinds
proc ambiguousBranches*(y: ConcolicYield): int = y.collect.ambiguousBranches


# ---- RFC-0016 HRV-13h: the flattened concrete form ---------------------------

func cscInt*(v: int64): ConcolicScalar = (false, v, "")
func cscStr*(v: string): ConcolicScalar = (true, 0'i64, v)

const nanCellBits* = 0x7FF8_0000_0000_0000'i64
  ## The one cell every NaN flattens to (slice 114ab6). The walker's float
  ## sorts hold a single NaN (no payload, no sign), so a predicted NaN and a
  ## native one agree only as "a NaN"; the host's payload is not compared.

func floatCell*(f: float64): ConcolicScalar =
  ## The flattened cell of a float (a float32 widened to float64 first): its
  ## float64 bits, every NaN as `nanCellBits`. `flattenConcolic` (the native
  ## value) and the walk's bound (`flattenModelValue` and the draw-bound
  ## sites in `smt/runtime.nim`) all build a float cell here, so the two
  ## sides cannot encode a float differently.
  if f != f: cscInt(nanCellBits) else: cscInt(cast[int64](f))

func refTagCell*(isNil: bool): ConcolicScalar =
  ## The cell a ref flattens to ahead of its pointee (slice 114ab6): 0 for
  ## nil (nothing follows), 1 for a non-nil ref (its pointee's cells follow).
  ## A nil and a non-nil ref therefore never flatten equal.
  cscInt(if isNil: 0 else: 1)

const flattenCellCap* = 1 shl 16
  ## The most cells a flattened value holds through a ref: a ref graph with
  ## a cycle would flatten forever, so past this there is no flat form.

func boundEvidenced*(bound: seq[ConcolicScalar]; assumed: seq[int];
                     native: seq[ConcolicScalar]): bool =
  ## RFC-0016 slice 114ab6r. Whether the native run's flattened value
  ## `native` is evidence for a claim over the bound value `bound`. The
  ## cells at the indices in `assumed` are an ASSUMED binding's stand-in (an
  ## opaque `map` component bound as its raw draw): the solve never stated
  ## them, so they are never evidence, neither for nor against. Every other
  ## cell is exact and must equal the native cell at the same index. The two
  ## values must have the same shape, and at least one cell must be exact:
  ## a value that is all stand-in states nothing the native run could
  ## confirm.
  if bound.len == 0 or native.len != bound.len: return false
  var exact = 0
  for i in 0 ..< bound.len:
    if i in assumed: continue
    if native[i] != bound[i]: return false
    inc exact
  for a in assumed:
    if a < 0 or a >= bound.len: return false
  exact > 0

func cmpScalarKey(a, b: seq[ConcolicScalar]): int =
  if a.len == 0 or b.len == 0: return cmp(a.len, b.len)
  if a[0].isStr: cmp(a[0].s, b[0].s) else: cmp(a[0].i, b[0].i)

proc flattenEntries*(entries: seq[seq[ConcolicScalar]], isTable: bool;
                     ordered = false): seq[ConcolicScalar] =
  ## The one flattening of a table's or set's entries, shared by the binding
  ## (entries in draw order, a repeated key's LAST write wins) and the native
  ## value: the count of distinct keys, then each entry sorted by key.
  var uniq: seq[seq[ConcolicScalar]]
  for e in entries:
    var hit = false
    for k in 0 ..< uniq.len:
      if e.len > 0 and uniq[k].len > 0 and uniq[k][0] == e[0]:
        uniq[k] = e
        hit = true
        break
    if not hit: uniq.add e
  # Slice 114ac: an `OrderedTable`'s entries stay in insertion order (a
  # repeated key in its first position, above), which a property iterating
  # it observes; every other table or set is sorted by key.
  if not ordered: uniq.sort(cmpScalarKey)
  result.add cscInt(uniq.len.int64)
  for e in uniq: result.add e

func canonZeroKey*(one: var seq[ConcolicScalar]) =
  ## A float table or set key's zero is one key: `-0.0 == 0.0` and both hash
  ## alike, but the native table keeps the bits of whichever was inserted
  ## first. The flattened form folds `-0.0` onto `+0.0` (as the walker's
  ## `floatKeyCell` does), so a native value and a prediction agree modulo
  ## the sign of a zero key.
  if one.len > 0 and not one[0].isStr and one[0].i == low(int64):
    one[0].i = 0

func foldBoundEntries*(entries: seq[seq[ConcolicScalar]], isTab, floatKey: bool;
                       ordered = false): seq[ConcolicScalar] =
  ## The flattened form of the entries a layout bound from its draws (RFC-0016
  ## HRV-13h): a float key's zero is folded (`canonZeroKey`) exactly as
  ## `flattenConcolic` folds a native table's or set's key, so the bound value
  ## and the native value agree whichever zero was drawn.
  var es = entries
  if floatKey:
    for e in es.mitems: canonZeroKey(e)
  flattenEntries(es, isTab, ordered)


type CaseObjectPlan = tuple[ok: bool, disc: string, common: seq[string]]

proc planRecCase(fields: NimNode; common: var seq[string]): NimNode =
  ## Slice 114ab''. The one `case` of an object's top-level field list
  ## `fields`, adding the common fields' names to `common`; nil when the
  ## list holds no `case`, a second one, or any other node.
  for e in fields:
    case e.kind
    of nnkIdentDefs:
      for j in 0 ..< e.len - 2: common.add e[j].strVal
    of nnkRecCase:
      if result != nil: return nil
      result = e
    else: return nil  # k2: fail-closed: nil: caseObjectPlan is ok = false, so flattenConcolic has no flat form for the value

proc planArmReadable(br: NimNode): bool =
  ## Slice 114ab''. Whether a `case` arm's fields are plain `IdentDefs` (one,
  ## a `RecList` of them, or none): a nested `case` is not.
  let fs = br[^1]
  case fs.kind
  of nnkRecList:
    for d in fs:
      if d.kind notin {nnkIdentDefs, nnkNilLit, nnkEmpty}: return false
    true
  of nnkIdentDefs, nnkNilLit, nnkEmpty: true
  else: false  # k2: fail-closed: false: caseObjectPlan is ok = false, so flattenConcolic has no flat form for the value

macro caseObjectPlan(x: typed): CaseObjectPlan =
  ## Slice 114ab''. The flat-form plan of a case object with ONE top-level
  ## `case` (no subtype, no nested `case` in an arm): the discriminator's
  ## name and the common fields' names. `flattenConcolic` emits the cells
  ## as the walker binds the value: the discriminator, the common fields in
  ## declaration order, then the selected arm's fields. Any other shape is
  ## `ok = false` (no flat form). Only names are planned: the values are
  ## read through `fieldPairs`, which (unlike a field access from this
  ## module) reads a field the declaring module does not export.
  let no = quote do: (ok: false, disc: "", common: newSeq[string]())
  let impl = x.getTypeImpl
  if impl.kind != nnkObjectTy or impl[1].kind != nnkEmpty or
     impl[2].kind != nnkRecList:
    return no
  var common: seq[string]
  let rc = planRecCase(impl[2], common)
  if rc == nil: return no
  for br in rc[1 ..^ 1]:
    if not planArmReadable(br): return no
  let disc = newLit(rc[0][0].strVal)
  let cs = newLit(common)
  quote do: (ok: true, disc: `disc`, common: `cs`)

macro isCaseObject(x: typed): bool =
  ## Slice 114ab''. Whether `x`'s object type has a `case` section anywhere
  ## in its field list. Such a value is never flattened through `fields`:
  ## the iterator compiles for a case object and walks it in declaration
  ## order, while the walker binds the discriminator first
  ## (`caseObjectPlan`).
  let impl = x.getTypeImpl
  if impl.kind != nnkObjectTy or impl[2].kind != nnkRecList:
    return newLit(false)
  proc hasCase(n: NimNode): bool =
    if n.kind == nnkRecCase: return true
    for c in n:
      if hasCase(c): return true
    false
  newLit(hasCase(impl[2]))

proc flattenConcolic*[T](x: T; o: var seq[ConcolicScalar]): bool =
  ## Flatten a native value into the concrete form, in the order the IR lays
  ## its parts out. False (and `o` unspecified) for a type with no flat form
  ## (a cstring, a case object, a ref graph past `flattenCellCap`): the
  ## caller then has no value to confirm against. A ref is its tag cell
  ## (`refTagCell`) then, when not nil, its pointee's cells.
  when T is distinct:
    # Slice 114ab10: a distinct value is its base's
    flattenConcolic(distinctBase(x), o)
  elif T is bool:
    o.add cscInt(if x: 1 else: 0)
    true
  elif T is enum or T is char:
    o.add cscInt(int64(ord(x)))
    true
  elif T is SomeInteger:
    when T is uint64 or T is uint:
      o.add cscInt(cast[int64](x))
    else:
      o.add cscInt(int64(x))
    true
  elif T is SomeFloat:
    o.add floatCell(float64(x))
    true
  elif T is string:
    o.add cscStr(x)
    true
  elif T is seq:
    o.add cscInt(x.len.int64)
    for e in x:
      if not flattenConcolic(e, o): return false
    true
  elif T is array:
    for e in x:
      if not flattenConcolic(e, o): return false
    true
  elif T is Table or T is OrderedTable:
    var entries: seq[seq[ConcolicScalar]]
    for k, v in x.pairs:
      var one: seq[ConcolicScalar]
      if not flattenConcolic(k, one): return false
      when typeof(k) is SomeFloat: canonZeroKey(one)
      if not flattenConcolic(v, one): return false
      entries.add one
    o.add flattenEntries(entries, true, T is OrderedTable)
    true
  elif T is HashSet or T is OrderedSet:
    var entries: seq[seq[ConcolicScalar]]
    for k in x:
      var one: seq[ConcolicScalar]
      if not flattenConcolic(k, one): return false
      when typeof(k) is SomeFloat: canonZeroKey(one)
      entries.add one
    # Slice 114ac'': an `OrderedSet` in its iteration (insertion) order.
    o.add flattenEntries(entries, false, T is OrderedSet)
    true
  elif T is ref:
    if o.len > flattenCellCap: return false
    o.add refTagCell(x.isNil)
    if x.isNil: true else: flattenConcolic(x[], o)
  elif T is tuple:
    for f in fields(x):
      if not flattenConcolic(f, o): return false
    true
  elif T is object and isCaseObject(x):
    # Slice 114ab'': a case object flattens as the walker binds it, never
    # through `fields` alone (declaration order); one whose shape the walker
    # does not bind has no flat form
    const plan = caseObjectPlan(x)
    when not plan.ok: false
    else:
      for name, f in fieldPairs(x):
        when name == plan.disc:
          if not flattenConcolic(f, o): return false
      for name, f in fieldPairs(x):
        when name in plan.common:
          if not flattenConcolic(f, o): return false
      for name, f in fieldPairs(x):
        when name != plan.disc and name notin plan.common:
          if not flattenConcolic(f, o): return false
      true
  elif T is object and compiles(for f in fields(x): discard):
    for f in fields(x):
      if not flattenConcolic(f, o): return false
    true
  else:
    false

# ---- RFC-0016 WIN-F3a: the opaque-call samples ---------------------------------
#
# The values the replay child observes at a `{.symexOpaque.}` call
# (`engine/opaque_observe.nim` records and serialises them) and the walk's
# refinement reads (`walk_types.CandidateReplay`, `runtime.refineOpaque`).
# Plain data shared by the Z3-free observer and the walker, so it lives in
# this leaf for the reason the module header gives: the observer cannot
# import the walker's types (they `import z3`), and the walker's type leaf
# imports only leaves (`tsymex_0016_d3_include_census`). The observer
# re-exports both names, so its importers see them unchanged.

type
  OpaqueCell* = tuple[arg: int, field: string, val: int64]
    ## One observed value: argument index (0-based), the field name ("" for
    ## the argument itself), and the value as an `int64` (an unsigned 64-bit
    ## value keeps its bits).
  OpaqueSample* = object
    callee*: string          ## the routine's name, as the walk names it
    ins*: seq[OpaqueCell]    ## values before the call
    outs*: seq[OpaqueCell]   ## values after it (empty when it raised)
    raised*: string          ## the exception type's name; "" for a return
