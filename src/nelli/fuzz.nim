## Fuzz integration — the bytes-as-DataSource entry point and (in a
## later issue) the coverage-guided runner.
##
## This module is the **partitioned-fuzz half** of nelli: it shares
## the choice-sequence IR, Strategy[T], DataSource, ExampleDatabase,
## and shrinker with the PBT runner, but lives behind its own entry
## points so a user who only wants property tests never touches the
## fuzz API. Per the M12 design discussion, the partitioning is the
## architecture that lets us combine PBT and structured fuzzing in
## one library without entangling them.
##
## The first capability here is `fuzzOnce(s, prop, bytes)`: run a
## strategy + property against an externally-supplied byte buffer.
## This is the integration point for libFuzzer / AFL / custom mutator
## harnesses — they hand us bytes, we hand them back a verdict.

import std/[options, times, monotimes, os, strutils, sets, tables, algorithm]
import ./strategy, ./datasource, ./engine, ./rng, ./coverage, ./choice, ./fuzzir, ./db, ./bandit,
       ./learnedstate, ./crashinfo, ./bootstrapbreaker, ./fuzzcheckpoint, ./fuzzcorpus,
       ./fuzzoperator, ./fuzzcrash
import ./errorlog
import ./smt/concolictaxonomy, ./smt/soundness
export soundness
export fuzzir
export bandit
# `BootstrapBreaker` (R29a) and the concolic yield taxonomy (R28/R29b) are
# both Z3-free leaf modules `Orchestrator` uses directly — see
# `bootstrapbreaker.nim`/`smt/concolictaxonomy.nim` for why each lives on
# its own rather than being hand-mirrored here. Re-exported so an existing
# `import nelli/fuzz`/`import nelli` caller's surface is unchanged.
export bootstrapbreaker
export concolictaxonomy
export learnedstate
# `CrashKind`/`CrashInfo` moved to the leaf module `./crashinfo` (RFC-fuzzer-
# nextgen U0) so `engine/*` can share the same typed crash identity without a
# fuzz<->engine import cycle (`fuzz.nim` itself imports `engine`). Re-exported
# here so existing `import nelli/fuzz` callers' `CrashInfo`/`ckException`/etc.
# surface is unchanged — see `crashinfo.nim` for the type definitions.
export crashinfo
# The coverage runtime + `{.cover.}` pragma live in a dedicated leaf
# module (`./coverage`) so the PBT engine can depend on them (for #107
# coverage-guided forAll) without a fuzz↔engine cycle. Re-exported here
# so existing `import nelli/fuzz` callers don't break.
export coverage

# --- fuzzOnce: bytes → value → property -------------------------------------

type
  FuzzOnceOutcome* = enum
    foOk,         ## strategy produced a value; property held
    foRejected,   ## the byte buffer was too short to satisfy the strategy
                  ## (or a `filter`/`assume` rejected the example); the
                  ## fuzzer should drop this input from its corpus
    foFalsified   ## the property raised `FalsifiedError`; the bytes
                  ## are a crash-reproducing input (libFuzzer keeps it)

  FuzzOnceResult*[T] = object
    outcome*: FuzzOnceOutcome
    value*: Option[T]
    message*: string

proc fuzzOnce*[T](s: Strategy[T], prop: proc(x: T),
                  bytes: seq[byte]): FuzzOnceResult[T] =
  ## Run `s` then `prop` against a byte buffer. Insufficient bytes or
  ## strategy-side rejection both map to `foRejected` — the fuzzer drops
  ## the input. A property failure (`foFalsified`) is what the fuzzer
  ## corpus retains.
  var ds = newReplaySourceFromBytes(bytes)
  var x: T
  try:
    x = s.generate(ds)
  except Rejection, Overrun:
    return FuzzOnceResult[T](outcome: foRejected)
  result.value = some(x)
  try:
    prop(x)
    result.outcome = foOk
  except Rejection:
    result.outcome = foRejected
  except FalsifiedError as e:
    result.outcome = foFalsified
    result.message = e.msg
  except CatchableError as e:
    result.outcome = foFalsified
    result.message = $e.name & ": " & e.msg
  except Defect as e:
    result.outcome = foFalsified
    result.message = "crashed: " & $e.name & ": " & e.msg

proc fuzzOnceIR*[T](s: Strategy[T], prop: proc(x: T),
                    choices: seq[ChoiceNode]): FuzzOnceResult[T] =
  ## IR-level peer of `fuzzOnce`. Replays `choices` through the strategy
  ## (no byte-decode in the loop) and runs the property. The architectural
  ## entry point for IR-aware mutation: a mutator hands us a mutated
  ## sequence directly and we check it without ever round-tripping through
  ## bytes. Insufficient/misaligned choices map to `foRejected` per the
  ## same convention as `fuzzOnce`.
  var ds = newReplaySource(choices)
  var x: T
  try:
    x = s.generate(ds)
  except Rejection, Overrun:
    return FuzzOnceResult[T](outcome: foRejected)
  result.value = some(x)
  try:
    prop(x)
    result.outcome = foOk
  except Rejection:
    result.outcome = foRejected
  except FalsifiedError as e:
    result.outcome = foFalsified
    result.message = e.msg
  except CatchableError as e:
    result.outcome = foFalsified
    result.message = $e.name & ": " & e.msg
  except Defect as e:
    result.outcome = foFalsified
    result.message = "crashed: " & $e.name & ": " & e.msg

# --- FuzzSettings / FuzzReport / fuzzWith ------------------------------------

type
  FuzzCorpusKind* = enum
    fckIR
      ## RFC-fuzzer-nextgen U3: `fckBytes` (and the byte-mutation kernel
      ## that was its only producer, `fuzzWithBytes`) is gone — IR is the
      ## one fuzzing corpus representation now. The tag survives as a
      ## single-value enum rather than disappearing outright so
      ## `FuzzReport.corpus.kind == fckIR`, an invariant several suites
      ## already assert, keeps compiling and meaning the same thing.

  FuzzCorpus* = object
    ## The corpus a fuzz run collected. `kind` is always `fckIR` post-U3;
    ## kept as a tagged field — not reshaped to a bare `seq` — because
    ## `FuzzReport.corpus` is a stable, documented surface not worth
    ## breaking for a now-single-arm union.
    case kind*: FuzzCorpusKind
    of fckIR: irEntries*: seq[seq[ChoiceNode]]

  ExecutorConfig* = object
    ## RFC-fuzzer-nextgen Track E knobs (ADR-0031 configuration-surface rule:
    ## docs/rfc/0003-fuzzer-nextgen.md "Configuration surface" -- each track's
    ## knobs live in one nested config object, never scattered ad hoc onto
    ## whatever struct is nearest). Zero-value default (`ExecutorConfig()`)
    ## is byte-for-byte pre-ADR-0031 behavior for every field below.
    ##
    ## Track E's OTHER knobs -- `reVerify`, `reVerifyBudget`, `reproSamples`,
    ## `recycleAfterInputs`, the storm/bootstrap circuit breakers -- are
    ## `Orchestrator`-direct-construction-only settings: no `fuzz()`/
    ## `FuzzSettings` caller can reach them today (only a caller building its
    ## own `Orchestrator` via `newOrchestrator` can), so they live on
    ## `OrchestratorPolicy`, not here. `processIsolation` is the one Track-E
    ## knob `fuzz()` itself surfaces.
    processIsolation*: bool
      ## RFC-fuzzer-nextgen E-review (code-review headline finding, R3
      ## CRITICAL): opt IN to real OS-process isolation for the persistent
      ## structure-aware fuzzing tier. `false` (the default) is BYTE-FOR-
      ## BYTE unchanged from every pre-review caller: `newInProcessWorker`
      ## stays the only `Worker` `fuzz`/`fuzzWith` ever build, the same
      ## additive-knob convention as `GuidanceConfig.enableI2S`.
      ## `true` makes every submitted input run in a freshly
      ## spawned worker PROCESS (`fuzzworker.nim`'s `newProcessWorker`)
      ## instead of the shared in-process `Worker` -- the fully-built,
      ## CI-proven Track E worker tier (Job Object resource limits, the
      ## bootstrap circuit breaker, worker recycling, shm coverage
      ## transport) that sat entirely dark behind `fuzz`/`fuzzWith` before
      ## this field existed: every call site built its `Orchestrator`
      ## without ever supplying `spawnFreshWorker`, so
      ## `newProcessWorker`/`newForkWorker` had zero callers in `src/` even
      ## though they were fully tested and CI-green.
      ##
      ## REQUIRES THE `fuzz(...)` MACRO (fuzzmacro.nim). Worker-process
      ## re-entry needs to reconstruct `(Strategy[T], Target[T])` from
      ## scratch in a freshly exec'd process, which is only possible when
      ## the macro captured the construction EXPRESSIONS at the call site
      ## (see that module's doc comment, "the opaque-closure boundary") --
      ## `fuzzWith`/a direct `fuzz*[T]` call hand this proc an arbitrary
      ## runtime `proc(x: T)` closure with no recoverable source, so
      ## setting this to `true` without going through `fuzz(...)` raises
      ## `ProcessIsolationError` (see `fuzz*[T]`'s `spawnFreshWorker`
      ## parameter) rather than silently falling back to in-process
      ## execution -- a silent downgrade here is exactly the class of bug
      ## this field exists to close, so it is refused loudly instead.
      ##
      ## Does NOT affect `fuzzBinary`/`externalTarget`: that path is
      ## already genuinely process-isolated via `runChild` (real fork+exec
      ## / `CreateProcess` per input with its own `setrlimit`/Job Object)
      ## and is untouched by this field.

  GuidanceConfig* = object
    ## RFC-fuzzer-nextgen Track G knobs (ADR-0031): I2S settings. Zero-value
    ## default (`GuidanceConfig()`) disables every mechanism here,
    ## byte-for-byte the pre-Track-G loop.
    ##
    ## RFC-z3-optional removed this object's two concolic knobs
    ## (`stallRounds`, `concolicMaxBranchAttempts`). They were a fossil of
    ## auto-wiring: when core built a bridge for every caller, bridge
    ## presence carried no user intent, so a second key had to. Under the
    ## opt-in assist, `assist = ...` IS the request, and the activation
    ## policy travels with it (`ConcolicAssist`). Two independently
    ## omittable keys made either-key omission a silent no-op — the
    ## failure this deletion closes.
    enableI2S*: bool
      ## RFC-fuzzer-nextgen G5: opt IN to the I2S (input-to-state) replacement
      ## mutator + auto-dictionary — G4's `{.covercmp.}` operand log mapped
      ## back to choice nodes (`mutateIRI2SReplace`, fuzzir.nim), a 6th
      ## mutation operator alongside the existing five. `false` (the default)
      ## is byte-for-byte the pre-G5 loop: the pick distribution stays
      ## `mod 5`, the cmp log is never parsed, and the dictionary is never
      ## harvested — the same additive-knob convention as `stallRounds`/
      ## `SchedulingConfig.uniformSchedule`/`OrchestratorPolicy.reVerify`.
      ## Needs no `{.covercmp.}` instrumentation on the property to be
      ## harmless when on (an uninstrumented property's cmp log is simply
      ## always empty, so the operator degrades to identity/dictionary-only,
      ## exactly like an uninstrumented `{.cover.}`-less property degrades
      ## mutation-guidance to "random fuzzing").

  SchedulingConfig* = object
    ## RFC-fuzzer-nextgen Track S knobs (ADR-0031): power-schedule /
    ## operator-selection / havoc / corpus-culling / checkpoint settings.
    ## Zero-value default (`SchedulingConfig()`) is byte-for-byte the
    ## pre-Track-S trajectory (uniform parent selection, uniform operator
    ## pick, exactly one mutation op per iteration, ever-growing in-memory
    ## corpus, no checkpointing).
    ##
    ## The four `uniformXxx` fields read `true` for "reproduce the OLD
    ## trajectory," `false` for "use the new adaptive default" — each was
    ## added as an opt-OUT of an adaptive default that shipped after the
    ## uniform behavior already existed, so `SchedulingConfig()`'s
    ## all-`false` zero value is the adaptive (newest, richest) behavior,
    ## not the "uniform" one the name might suggest at a glance. Kept as
    ## four INDEPENDENT fields rather than collapsed into one "legacy mode"
    ## flag: the RFC's own ablation methodology (`Evaluation` — "energy
    ## schedule; bandit; havoc" as separate toggled cells) and the existing
    ## suites (tfuzzschedule/tfuzzoperatorbandit/tfuzzhavoc/tfuzzcull) each
    ## flip exactly ONE of these while the other three stay at their
    ## adaptive default, to isolate that one axis's own contribution —
    ## collapsing them would make that isolation inexpressible. Grouping
    ## them here (rather than leaving them scattered flat fields) still
    ## gives the "these four are one family" legibility ADR-0031 wants.
    uniformSchedule*: bool
      ## RFC-fuzzer-nextgen S1: opt OUT of the default Entropic (Böhme
      ## information-gain) power schedule and fall back to pure uniform
      ## random parent selection — reproduces the pre-S1 default trajectory
      ## byte-for-byte (same RNG consumption, same mutation/admission
      ## sequence; `FrontierStats` still updates as inert bookkeeping the
      ## loop simply doesn't consult). Also doubles as Track S's ablation-
      ## harness uniform baseline (RFC §Evaluation). Off by default:
      ## Entropic (`entropicEnergy`, coverage.nim) is now the schedule —
      ## this SUBSUMES the old opt-in `powerSchedule` flag and its coarse
      ## recency/lineage `2.0`/`+1.0` scheme, which is gone.
    uniformOperators*: bool
      ## RFC-fuzzer-nextgen S2: opt OUT of the default discounted-UCB1
      ## operator bandit (`nelli/bandit.nim`) and fall back to the pre-S2
      ## uniform `mod pickMax` mutator pick — reproduces the pre-S2 default
      ## trajectory byte-for-byte (same RNG consumption, same mutation/
      ## admission sequence). Mirrors `uniformSchedule`'s polarity: the
      ## adaptive strategy is the unconditional default (bandit-weighted
      ## operator selection, biased toward whichever of the five IR
      ## mutators — six with `GuidanceConfig.enableI2S` — has yielded the
      ## most admissions recently), and this is the opt-out for a
      ## caller/test that needs the old uniform trajectory or wants Track
      ## S's ablation-harness uniform baseline (RFC §Evaluation), the same
      ## convention `uniformSchedule` established for S1.
    uniformHavoc*: bool
      ## RFC-fuzzer-nextgen S3: opt OUT of havoc stacking + the widened
      ## operator space (the interesting-value table and, under
      ## `GuidanceConfig.enableI2S`, the standalone dictionary-insertion
      ## arm) and fall back to the pre-S3 loop: exactly ONE mutation
      ## operator applied per iteration, chosen from exactly the pre-S3 arm
      ## set (5 ops, or 6 with `enableI2S`) — reproduces the pre-S3 default
      ## trajectory byte-for-byte, including RNG consumption (the geometric
      ## stack-count draw itself is skipped entirely, not just forced to
      ## 1, so no extra `rng.next` call is made). Mirrors
      ## `uniformSchedule`/`uniformOperators`'s polarity: the richer
      ## behavior — a geometric-count (1..`maxHavocStackOps`) stack of
      ## operators per iteration, each independently chosen via the same
      ## `uniformOperators`-governed selection policy, plus two new always-
      ## reachable-when-on arms (`mutateIRInterestingValue` unconditionally,
      ## `mutateIRDictInsert` under `enableI2S`) — is the unconditional
      ## default; this is the opt-out for a caller/test that needs the old
      ## single-op trajectory or Track S's ablation-harness baseline (RFC
      ## §Evaluation).
    cullCadence*: int
      ## RFC-fuzzer-nextgen S4: cull the in-memory corpus (see
      ## `favoredIndices`) every this many iterations. `0` (the default)
      ## resolves to `defaultCullCadence` inside the loop when culling is
      ## active — this is purely the "how often" knob, independent of
      ## WHETHER culling happens at all (see `uniformCorpus`).
    uniformCorpus*: bool
      ## RFC-fuzzer-nextgen S4: opt OUT of periodic in-campaign corpus
      ## culling (the AFL-style favored-set/domination test, `favoredIndices`)
      ## and reproduce the pre-S4 default trajectory byte-for-byte — the
      ## in-memory corpus only ever GROWS mid-run, exactly as before (this
      ## flag touches no `rng` state, so RNG consumption is identical
      ## either way; only which indices remain in `corpus` can differ, which
      ## is exactly what changes the mutation/admission sequence when
      ## culling is on). `minimizeCorpus`'s end-of-run one-shot set cover is
      ## unaffected either way — it always runs (if enabled) over whatever
      ## the corpus is at that point. Mirrors `uniformSchedule`/
      ## `uniformOperators`/`uniformHavoc`'s polarity: periodic culling is
      ## the unconditional default, this is the opt-out for a caller/test
      ## that needs the old ever-growing-corpus trajectory or Track S's
      ## ablation-harness baseline (RFC §Evaluation).
      ##
      ## S4 also governs the PERSISTED corpus (RFC-fuzzer-nextgen S4): see
      ## the module note above `favoredIndices` for the chosen disk-eviction
      ## scope-cut (db.nim's `saveCorpus`/`dedupPrepend` stays recency-only
      ## and untouched; this loop re-persists the still-favored set at each
      ## cull tick so a coverage-valuable entry keeps winning that recency
      ## cap). That re-persistence is gated by this SAME flag — `true`
      ## disables it too, so the disk trajectory is also byte-for-byte
      ## pre-S4 when opted out.
    checkpointCadence*: int
      ## RFC-fuzzer-nextgen S6: persist a `LearnedState` checkpoint (S1
      ## `FrontierStats` + S2 `OperatorBandit` weights + G5's harvested
      ## `Dictionary` -- see `nelli/learnedstate`) every this many
      ## iterations, AND resume from a compatible one at campaign start.
      ## `0` (the default) disables checkpointing ENTIRELY -- no load, no
      ## save, `FuzzSettings.database`'s `saveSchedImpl`/`loadSchedImpl` are
      ## never even called -- matching the same additive-knob convention
      ## `GuidanceConfig.enableI2S` uses, and, per this
      ## slice's own determinism requirement, guaranteeing every pre-S6
      ## caller's trajectory is untouched: this flag consumes no `rng`
      ## state either way, so the only thing it can ever change is which
      ## learned-state VALUES the schedule starts from, never the
      ## RNG-driven mutation/admission sequence itself for a given starting
      ## state. A resumed bandit is only restored when its persisted arm
      ## count matches THIS run's `arms.len` (arm index is
      ## positional/meaningful -- see `restoreOperatorBandit`'s doc); a
      ## mismatch (settings changed since the checkpoint, e.g.
      ## `GuidanceConfig.enableI2S`) is treated the same as no checkpoint
      ## for the bandit specifically, while frontier stats and the
      ## dictionary (settings-independent) still resume normally. Needs
      ## `FuzzSettings.database` set with `saveSchedImpl`/`loadSchedImpl`
      ## wired (every built-in backend has them); a bare/hand-built
      ## `ExampleDatabase` missing them degrades to "checkpointing inert",
      ## the same `!= nil` gating `loadCorpusActive`/`saveCorpusActive` use.

  FuzzSettings* = object
    ## Configuration for the coverage-guided fuzz runner. Deliberately
    ## distinct from PBT `Settings` per the M12 partitioning: a PBT user
    ## should never see fuzz fields, and a fuzz user shouldn't pay for
    ## PBT-only fields they don't need.
    ##
    ## RFC-fuzzer-nextgen ADR-0031 (configuration-surface rule): every
    ## per-track knob added since Track E/G/S lives on the matching
    ## `executor`/`guidance`/`scheduling` sub-object below, never as a flat
    ## field here — see `ExecutorConfig`/`GuidanceConfig`/`SchedulingConfig`.
    ## The fields ABOVE those three are core loop control that predates (or
    ## sits outside) the per-track knob growth the ADR governs, so they stay
    ## flat: a caller writing `FuzzSettings(maxIterations: 10000)` should
    ## never need to learn the group structure to reach them.
    maxIterations*: int
      ## Hard cap on `fuzzOnce` calls. `0` = no cap (controlled by
      ## `timeBudget` alone).
    timeBudget*: Duration
      ## Wall-clock budget. The loop exits when this is exceeded or
      ## when `maxIterations` is hit, whichever first. `0` (the default
      ## via `initDuration()`) means no wall-clock cap.
    seed*: uint64
      ## Master seed for the fuzzer's own RNG (drives random initial
      ## seeds and mutation choices). Deterministic in this seed when
      ## the SUT is deterministic.
    initialIRCorpus*: seq[seq[ChoiceNode]]
      ## Seed IR sequences — e.g. persisted from a previous fuzz run,
      ## hand-crafted regression seeds, or an external AFL/libFuzzer byte
      ## corpus decoded via `importCorpusDirAsIR` (RFC-fuzzer-nextgen U3
      ## folded byte-mode fuzzing into that decode-to-IR interop, so this
      ## is the one seed surface now — no parallel byte-seed field).
      ## Empty seeds itself by generating one random input through the
      ## strategy.
    integerBias*: IntegerBiasConfig
      ## Distribution bias for `drawInteger` in the IR runner's seed
      ## input (#103 follow-up). Narrow effect by design: the byte-mode
      ## adapter draws via `bytesMode` (bias-irrelevant) and corpus
      ## entries after the seed come from IR mutators (which use their
      ## own log-scaled perturbation kernel, also bias-irrelevant).
      ## So this field only affects the one fresh-RNG seed input that
      ## `fuzzWith` generates when `initialIRCorpus` is empty.
      ## RFC-0010: carries `IntegerBiasConfig`'s declared field defaults, so
      ## `FuzzSettings()` is no longer all-zero in this one field. Behaviour
      ## is unchanged end-to-end -- the retired `resolved()` sentinel produced
      ## the same values at the point of use -- but the structural claim that
      ## every FuzzSettings default is the zero value now has this exception,
      ## and tfuzzconfigdefaults.nim pins it.
    keepAllCrashes*: bool
      ## By default the loop de-dups crashes by `crashKey` (keep-first), so the
      ## same bug reached many ways is reported once (FUZZ_PLAN 6a). Set this to
      ## record every `vInteresting`/`vTimedOut` run, dupes included.
    crashKey*: proc(cov: Coverage; message: string): string {.closure.}
      ## Crash-identity fingerprint for de-dup. `nil` (the default) keys on the
      ## coverage edge-set plus the crash message — input-representation
      ## independent, so it is stable under shrinking. Override to key on, e.g.,
      ## a sanitizer stack hash parsed from the message.
    database*: ExampleDatabase
      ## Optional corpus persistence (FUZZ_PLAN 6b). When set (a non-nil backend),
      ## the loop loads any prior corpus as seeds on start and saves every
      ## new-coverage input, keyed by `fuzzCorpusKey(persistKey, frontier.targetId)`.
      ## Folding the `targetId` into the key means a changed binary re-keys cleanly:
      ## the stale corpus (tied to a now-invalid coverage map) is simply missed.
      ## Persists via `saveCorpus`/`loadCorpus` (F1, RFC-chapulin-hardening) — a
      ## dedicated, never-pruned DB section, so the corpus survives even a run
      ## that shares its testId with a `forAll` regression suite (`dbReusePhase`
      ## only ever reads/prunes the `primary` section).
    persistKey*: string
      ## User half of the persistence key — names the campaign (e.g. "nim-parser").
    corpusLimit*: int
      ## Cap on persisted corpus entries (keep-most-recent). `0` → 256.
    minimizeCorpus*: bool
      ## Opt-in (FUZZ_PLAN 6c): after the run, reduce the reported/persisted corpus
      ## to a minimal subset whose per-entry coverage still spans the same edges
      ## (greedy set cover). The frontier and `coverageHits` are unaffected.
    stopOnFirstCrash*: bool
      ## Opt-in (F4, RFC-chapulin-hardening): halt the loop as soon as the first
      ## NEW crash is recorded — i.e. the first `vInteresting`/`vTimedOut` run whose
      ## `crashKey` is not already known to the loop's `CrashRecorder`
      ## (fuzzcrash.nim; a duplicate of an
      ## already-seen crash is not a new finding and does not trigger the stop; see
      ## `keepAllCrashes`/`crashKey` above for the de-dup this keys off of). The
      ## report then contains exactly that one crash and `iterations` reflects the
      ## early exit rather than `maxIterations`. Post-loop bookkeeping (corpus
      ## `minimizeCorpus`, `result.coverageHits`) still runs against whatever the
      ## loop admitted before stopping, so the report stays well-formed. Default
      ## `false`: the loop always runs its full iteration/time budget, unchanged.
    executor*: ExecutorConfig
      ## RFC-fuzzer-nextgen ADR-0031: Track E knobs. Zero-value default —
      ## see `ExecutorConfig`.
    guidance*: GuidanceConfig
      ## RFC-fuzzer-nextgen ADR-0031: Track G knobs. Zero-value default —
      ## see `GuidanceConfig`.
    scheduling*: SchedulingConfig
      ## RFC-fuzzer-nextgen ADR-0031: Track S knobs. Zero-value default —
      ## see `SchedulingConfig`.

  Provenance* = enum
    ## RFC-fuzzer-nextgen E1: which mechanism produced an admitted input.
    ## Threads through `Orchestrator.admit` so a later ablation harness can
    ## attribute corpus growth per-mechanism. At E1 the fuzz loop drives only
    ## `pvMutation` — the other three are wired by their owning tracks (G2
    ## concolic, G5 I2S, corpus-import interop).
    ##
    ## `pvConcolicRetained` (RFC-0016 HRV-13e item 4): a solver flip kept as a
    ## seed WITHOUT earning coverage (`caoRetained`). `pvConcolic` stays
    ## "coverage the solver earned"; the counts still sum to corpus additions.
    ## Provenance is in-memory attribution only (`saveCorpus` persists
    ## choices, not provenance), so the on-disk form is unaffected.
    pvMutation, pvConcolic, pvI2S, pvImported, pvConcolicRetained

  CampaignStats* = object
    ## RFC-fuzzer-nextgen S5 (a+b): an AFL-`fuzzer_stats`-equivalent,
    ## READ-ONLY campaign observability surface. Populated once, at the very
    ## end of the `fuzz[T]` coverage-guided loop, entirely from state the
    ## loop/`Orchestrator` already track — or track cheaply at the one
    ## admit/iteration site each new counter needs (`cullCount`,
    ## `sinceLastCrashIters`, and S5b's `provenanceCounts`/`concolicYield`
    ## are the only NEW bookkeeping this slice adds; everything else already
    ## existed and is just read back out). Purely additive: nothing here
    ## feeds back into scheduling/mutation/admission, so populating it
    ## cannot change a campaign's trajectory. The single-run helpers
    ## (`fuzzOnce`/`fuzzOnceIR`), which build no `Orchestrator`/
    ## `CoverageFrontier`, leave this at its zero-value default —
    ## `fuzz[T]`/`fuzzWith` are the only producers. (Pre-U3 this doc also
    ## carved out `fuzzWithBytes`, a byte-mutation kernel with its own ad
    ## hoc bookkeeping; RFC-fuzzer-nextgen U3 removed it.)
    execs*: int
      ## Total `orchestrator.run` calls this campaign performed — mirrors
      ## `FuzzReport.iterations`.
    elapsed*: Duration
      ## Wall-clock time from loop start to loop exit (`MonoTime`, the same
      ## clock S1 already uses for per-run `Observation.runResult.durationNs`).
    execsPerSec*: float
      ## `execs / elapsed` in seconds; `0.0` (not a divide-by-zero) when
      ## `elapsed` reads as zero nanoseconds.
    corpusSize*: int
      ## Final in-memory corpus entry count (post any S4 culling) — mirrors
      ## `FuzzReport.corpus.irEntries.len`.
    coverageEdges*: int
      ## Distinct frontier edges/slots hit — mirrors `FuzzReport.coverageHits`.
    respawnCount*: int
      ## RFC-fuzzer-nextgen E3a/E-cleanup: how many times the `Orchestrator`
      ## replaced its current `Worker` (`spawnFreshWorker`) over the
      ## campaign — every count-based recycle AND every crash-forced/storm
      ## recycle counts here (`Orchestrator.run`, the one site this is
      ## incremented). Always `0` through the `fuzz()`/`fuzzWith()` entry
      ## points, which never wire `spawnFreshWorker` (that's Track E's
      ## worker-pool/external-process path, driven by its own loop, not this
      ## one) — a real value needs a caller constructing its own
      ## `Orchestrator` directly, same as `stormTripped` below.
    stormTripped*: bool
    stormBackoffLevel*: int
      ## Mirrors `Orchestrator.stormTripped`/`.stormBackoffLevel`
      ## (E-cleanup) — per-worker health, read-only. See `respawnCount`'s
      ## note: always `false`/`0` through `fuzz()`/`fuzzWith()`.
    sinceLastCoverageAdmits*: int
      ## RFC-fuzzer-nextgen S1: admits since the frontier's coverage last
      ## improved at all — `coverage.nim`'s `staleness(frontier.stats)`,
      ## read once at loop exit. Advances by 1 on every admit that finds no
      ## new edge; resets to 0 the moment one does. A sequence-number
      ## reading (S1's own `lastImprovedSeq` convention), not a wall-clock
      ## one, so this field is deterministic and never flaky under test.
    sinceLastCrashIters*: int
      ## Loop iterations since the last `vInteresting`/`vTimedOut`
      ## observation (any crash signal, dup or new) — tracked directly by
      ## the loop at `recordCrashIfInteresting` (the one site every crash
      ## observation already passes through, mutation- or concolic-sourced
      ## alike), mirroring `sinceLastCoverageAdmits`'s sequence-number
      ## convention. Equals the total iteration count when no crash was
      ## ever observed.
    crashCount*: int
      ## Total retained crashes — mirrors `FuzzReport.irCrashes.len`.
    totalMutationOps*: int
      ## Mirrors `FuzzReport.totalMutationOps` (S3) — included here so a
      ## caller reading only `CampaignStats` still sees havoc-stacking
      ## activity.
    cullCount*: int
      ## RFC-fuzzer-nextgen S4: how many times periodic in-campaign culling
      ## actually compacted the corpus (its `anyKept` fold fired) — `0`
      ## under `uniformCorpus: true`, or a campaign too short to ever hit
      ## `cullCadence`.
    operatorPulls*: seq[float]
      ## RFC-fuzzer-nextgen S2: each mutation arm's current discounted pull
      ## count (`bandit.pullsOf`), in the loop's own `arms` order — the
      ## bandit's own weighting, exposed read-only.
    provenanceCounts*: array[Provenance, int]
      ## RFC-fuzzer-nextgen S5b: corpus-growth attribution — how many
      ## admitted entries each `Provenance` mechanism produced this
      ## campaign, incremented at `recordCorpusGrowth` (the one site both
      ## the mutation-admit and concolic-bridge-admit paths funnel through).
      ## `pvImported` stays `0`: no corpus-import interop caller exists yet
      ## (pre-existing E1 scope, not added by this slice).
      ## `pvConcolicRetained` counts solver flips kept as seeds that earned
      ## no coverage (HRV-13e item 4); `pvConcolic` is earned coverage only.
    concolicYield*: ConcolicYield
      ## RFC-fuzzer-nextgen S5b/R28: G2's concolic-yield taxonomy
      ## (`ConcolicFlipCounters`/`ConcolicYieldCounters`, keyed by
      ## `WalkerConstructKind` — `smt/concolictaxonomy.nim`), summed across
      ## every `concolicBridge` attempt this campaign made — attempted, not
      ## just admitted, so this answers "how is the solver doing"
      ## independent of whether an attempt also earned a corpus slot.
      ## All-zero unless a concolic bridge was wired AND the campaign
      ## actually stalled into invoking it. The flat `solvedExact`/
      ## `intendedCovered`/etc. accessors (`smt/concolictaxonomy.nim`) keep
      ## pre-R28 callers reading `report.stats.concolicYield.solvedExact`
      ## compiling unchanged; `byConstruct` is the new per-construct
      ## breakdown.

  FuzzReport* = object
    iterations*: int
      ## Number of `fuzzOnce` / `fuzzOnceIR` calls performed before exit.
    coverageHits*: int
      ## Distinct edges discovered across the whole run. Approximates
      ## "what fraction of the SUT did we explore."
    corpus*: FuzzCorpus
      ## Inputs that found new coverage; persistent across runs. Always
      ## `kind: fckIR` post-U3 — see `FuzzCorpus`.
    irCrashes*: seq[tuple[choices: seq[ChoiceNode], message: string]]
      ## Falsifying inputs, carried as their choice sequence. (Pre-U3 this
      ## had a byte-mode sibling field, `crashes`; RFC-fuzzer-nextgen U3
      ## removed it along with the byte-mutation kernel that was its only
      ## producer.)
    timedOut*: bool
      ## True iff the loop exited because `timeBudget` was hit (vs.
      ## `maxIterations`).
    droppedSeeds*: int
      ## F7 (RFC-chapulin-hardening ~line 638): count of *preloaded* seeds
      ## (`FuzzSettings.initialIRCorpus` entries, plus any resumed from the
      ## `ExampleDatabase`'s `loadCorpus`) that `captureIR` could not replay
      ## against `s` (`ok: false`) and were therefore dropped before the
      ## corpus was assembled — see `lists`' "2N+1" draw-order doc
      ## (`strategy.nim`) for exactly what makes a seed replay succeed vs.
      ## get dropped. A nonzero count tells a caller loading an external or
      ## stale corpus how many of its seeds were misaligned with the current
      ## strategy shape and silently discarded, rather than that being
      ## invisible. Scoped to preloaded seeds only: it does *not* count the
      ## single generated fallback seed `fuzz` adds when no seeds were
      ## preloaded (that seed is always well-formed by construction, never
      ## "dropped"), and it does *not* count mutants rejected mid-loop
      ## (`fuzz.nim`'s main loop `captureIR` call) — those are mutation
      ## outcomes, not seed-loading outcomes.
    initialDrawExhausted*: bool
      ## RFC-0016 114t. True iff no seed was preloaded and the generated
      ## fallback seed could not be produced because every attempt was
      ## rejected (`filter`/`assume`) past `Settings.maxRejections`. The run
      ## then has no corpus and does zero iterations; this flag is the
      ## health signal that says why, instead of a silent zero.
    dictionary*: Dictionary
      ## RFC-fuzzer-nextgen G5 deliverable 3: the auto-dictionary harvested
      ## from every non-rejected run's cmp log over the campaign — empty
      ## unless `FuzzSettings.enableI2S` is set (see that field's doc).
    totalMutationOps*: int
      ## RFC-fuzzer-nextgen S3: the sum, over every iteration, of how many
      ## mutation operators were APPLIED (not just admitted) that
      ## iteration. Equals `iterations` exactly when `uniformHavoc: true`
      ## (always exactly one op per iteration, the pre-S3 contract);
      ## exceeds `iterations` whenever havoc stacking draws a count > 1 for
      ## at least one iteration — the direct, campaign-level observable for
      ## "stacking happened" that a caller/test can check without needing
      ## per-iteration introspection.
    undefinedFindings*: seq[ConcolicUndefined]
      ## RFC-0016 K10a-concolic. Operations of a branch condition the
      ## concolic bridge's solver can drive into undefined behaviour (kind,
      ## site, and the witnessing input), one per distinct (kind, site).
      ## Empty without an assist. A finding about the property, not a
      ## crash: the witness is never run as a seed, so it is verdict-neutral
      ## and never in `irCrashes`. `formatUndefinedFindings` renders it.
    annotationViolations*: seq[AnnotationViolation]
      ## RFC-0016 K8-0 (INT-33). False user-annotation claims
      ## (`{.symexTransparent.}` on a call whose result is used or whose
      ## argument is not inert) the concolic assist found in the property,
      ## one per distinct site. Empty without an assist. A defect in the
      ## annotated code, not a crash: verdict-neutral, never in `irCrashes`.
      ## They are parse-time facts, so they appear once the bridge has run
      ## once (it runs when the frontier stalls). RFC-0016 K8a reads this as
      ## its second findings source.
    dbErrorsOmitted*: int
      ## R2-3. How many errors `dbErrors` does not hold: every repeat of a
      ## message it has, and every new one past its cap.
    dbErrors*: seq[string]
      ## R2-3: each DISTINCT message once, first occurrence first, at most
      ## `errorLogCap` (256) of them; `dbErrorsOmitted` counts the rest.
      ## CR4-M1: after those, the symex cache errors the property's own
      ## executions made (in-process, and from each isolated child).
      ## Wiring audit C-9. The `DbError`s the campaign's database use raised
      ## (corpus load and save, and the orchestrator's `requestSave`,
      ## `requestRemove` and `requestSaveSecondary` funnel), one entry each,
      ## in order, as `Report.dbErrors` reports a `forAll` run's. A failing
      ## database ends no campaign: the entry is lost to the disk, not to the
      ## run.
    symexFindings*: seq[SymexFinding]
      ## CR4-M1. What `assertCoveredBy` found inside the campaign's property
      ## executions, one per call site and target, as `Report.symexFindings`
      ## reports a `forAll` run's. A campaign owns its executions' findings
      ## as a run does: it opens an engine frame around the loop. With
      ## `processIsolation` the property runs in a child, whose findings
      ## cannot cross the pipe whole: only their count does
      ## (`isolatedSymexFindings`).
    isolatedSymexFindings*: int
      ## CR4-M1. Under `processIsolation`, the sum over executions of the
      ## distinct findings each child execution made (a child's frame is
      ## per execution, so the same finding in two executions counts twice).
      ## Zero in-process.
    droppedSymexFindings*: int
      ## Wiring audit C-9; `Report.droppedSymexFindings`. How far the
      ## process's count of dropped symex findings moved during the campaign.
      ## Since CR4-M1 a property on the campaign's own thread is not a drop
      ## (the campaign's frame owns it); this counts only findings made off
      ## any frame, such as on a thread the property started.
    droppedSymexDbErrors*: int
      ## Wiring audit C-9; `Report.droppedSymexDbErrors`. The same for symex
      ## cache errors made off any frame on a thread that is not the main
      ## one. Errors made on the campaign's own thread are in `dbErrors`.
    stats*: CampaignStats
      ## RFC-fuzzer-nextgen S5 (a+b): the read-only campaign observability
      ## surface — see `CampaignStats`'s own doc for the full field list and
      ## sourcing. Zero-value default outside `fuzz[T]`/`fuzzWith*`.

  Verdict* = enum
    ## What the oracle made of one run (FUZZ_PLAN D14). Generic over in-process
    ## and external targets; an external `Oracle` maps exit/signal/stderr to it.
    vOk               ## ran, nothing of interest
    vRejected         ## the input was malformed/filtered — drop from corpus
    vInteresting      ## a finding (crash / sanitizer report / differential mismatch)
    vTimedOut         ## a hang — a first-class finding, not a drop
    vResourceExceeded ## RFC-fuzzer-nextgen E1: a resource-limit kill (memory/CPU/
                       ## wall-clock). Distinct from `vInteresting` so an unbounded-
                       ## allocation non-bug doesn't flood the crash corpus. Not yet
                       ## produced anywhere at E1 — fleshed out at E2/E4 (Track E).
    vCrashed          ## RFC-fuzzer-nextgen E1: a worker-level crash (process death
                       ## the oracle never got to judge, e.g. the child died before
                       ## reporting). Distinct from `vInteresting` (an oracle-judged
                       ## finding); wiring lands with the Track E worker pool.

  RespawnStormError* = object of CatchableError
    ## RFC-fuzzer-nextgen E-cleanup: raised by `run` when the steady-state
    ## respawn-storm breaker trips in its default (abort) mode — see
    ## `OrchestratorPolicy.stormWindow`/`stormBackoff`. Distinct from the (E4a
    ## C2) bootstrap circuit-breaker's diagnostic: THIS one means "a worker
    ## that booted fine keeps dying the SAME way on every recycle" (an
    ## environment fault), not "no worker of the pool could ever start."

  BootstrapBreakerError* = object of CatchableError
    ## RFC-fuzzer-nextgen E4a C2: raised by `run` when the bootstrap
    ## circuit-breaker trips (`OrchestratorPolicy.bootstrapWindow` consecutive
    ## dead-before-first-read spawns — a freshly (re)spawned worker's VERY
    ## FIRST submit came back as a genuine process death, not an ordinary
    ## in-process crash the worker was still alive to report). Always
    ## aborts — unlike `RespawnStormError` there is no backoff mode: a
    ## worker that cannot even complete its first read proves reconstruction
    ## itself is broken (the `§Open-items` "construction-not-reentrant"
    ## diagnostic), not a transient/environment fault a paced respawn could
    ## ride out. `workerproto.BootstrapBreaker` is the same fold exercised
    ## standalone (`tests/tfuzzworkerproto.nim`) — re-inlined here rather
    ## than imported because `workerproto.nim` itself imports `./fuzz` for
    ## `Observation`/`CrashInfo`/`ResourceLimits`, so the reverse import
    ## would cycle; the threshold/reset semantics and diagnostic wording are
    ## kept in lockstep by hand.

  ConcolicAssistError* = object of CatchableError
    ## RFC-z3-optional: raised by `fuzz*[T]` when the supplied
    ## `ConcolicAssist` names an activation policy (`stallRounds > 0`) but
    ## carries no `bridge` — the mirror image of `processIsolation: true`
    ## without `spawnFreshWorker`, and treated the same way: a
    ## MISCONFIGURATION, raised before the campaign starts, naming
    ## `concolicAssist` as the fix.
    ##
    ## Only reachable through a hand-written `ConcolicAssist(...)` literal;
    ## `nelli/concolic`'s `concolicAssist` macro cannot emit this state.
    ## Coercing instead would silently run an assist-less campaign the
    ## caller explicitly configured for assist — the original auto-wiring
    ## bug through a different field. The converse (a bridge with an
    ## explicitly written `stallRounds: 0`) has no failure to report, only
    ## intent to infer, so it is coerced to `1` — "off" is spelled by not
    ## passing an assist, not by a contradictory record.

  ProcessIsolationError* = object of CatchableError
    ## RFC-fuzzer-nextgen E-review: raised by `fuzz*[T]` when
    ## `FuzzSettings.processIsolation` is `true` but no `spawnFreshWorker`
    ## was supplied (`fuzzWith`, or a direct `fuzz*[T]` call — see
    ## `FuzzSettings.processIsolation`'s doc for why an arbitrary closure
    ## cannot support this). Distinct from `RespawnStormError`/
    ## `BootstrapBreakerError` — both of those are RUNTIME campaign
    ## failures a caller that already opted in correctly can still hit;
    ## this one is a MISCONFIGURATION, raised before the campaign ever
    ## starts, naming the `fuzz(...)` macro as the fix.

  RunResult* = object
    ## The raw mechanical result of one external run — the oracle's input (D14).
    ## Defined here (ahead of the execution contract) so `Observation` can carry it,
    ## which is what lets `differentialTarget` compose `Target`s on their raw results.
    exitCode*: int
    signal*: int            ## 0 == exited normally; else the terminating signal
    stdout*, stderr*: seq[byte]
    timedOut*: bool
    durationNs*: int64
    resourceExceeded*: bool
      ## RFC-fuzzer-nextgen E4c C3: true iff a Windows Job Object memory/CPU
      ## limit killed this run (Windows `runChild` only — POSIX's `runChild`
      ## never sets this; default `false` is a complete no-op for every
      ## existing POSIX caller). Distinct from `timedOut`/`signal`/`exitCode`
      ## so `externalTarget`'s decode (below) can map it to `vResourceExceeded`
      ## + `ckWinException` BEFORE the ordinary oracle/crash decode runs,
      ## exactly like the persistent-worker tier's `hadJobLimit` check
      ## (`fuzzworker.nim`'s `newProcessWorker`) takes precedence there.
    resourceExceededCode*: uint32
      ## Meaningful only when `resourceExceeded`. The SAME `CrashInfo.code`
      ## value `workerproto.verdictForJobLimit` would produce for the
      ## matching `JobLimitKind` (`0` = memory, `1` = CPU — that enum's own
      ## fixed ordinal convention, reproduced here directly since `fuzz.nim`
      ## cannot import `workerproto` — see the Windows `runChild`/
      ## `checkJobLimitCode` doc comments for why).

  Observation*[T] = object
    ## The result of executing one value via a `Target` (D3): the verdict, the
    ## run's coverage, a message for crash retention, and (for external targets)
    ## the raw `RunResult` so composers like `differentialTarget` can compare children.
    verdict*: Verdict
    coverage*: Coverage
    message*: string
      ## Human-rendered crash text. Kept for backward compatibility (existing
      ## `crashKey`/report consumers read this) — DERIVED from `crash.get.message`
      ## when `crash.isSome`, never the other way around (RFC-fuzzer-nextgen E1 C1).
    crash*: Option[CrashInfo]
      ## Typed crash identity (E1 C1) — `none` for `vOk`/`vRejected` runs and for
      ## any `vInteresting`/`vTimedOut` a `Target` doesn't (yet) classify. Dedup
      ## and oracle logic should prefer this over parsing `message`.
    runResult*: RunResult
    nativeValue*: Option[seq[ConcolicScalar]]
      ## RFC-0016 HRV-13h. The value the property received, flattened to the
      ## concrete form (`flattenConcolic`), for an in-process worker that was
      ## asked to capture it (`captureNativeValue`); `none` for a process
      ## worker, a value with no flat form, or a run that never generated.
    symexDbErrors*: seq[string]
      ## CR4-M1. The symex DB errors the property made during this run, for a
      ## producer that ran it out of process (an isolated worker child sends
      ## them back in its result frame). Empty for every in-process path:
      ## the campaign's own engine frame owns those.
    symexFindingCount*: int
      ## CR4-M1. The distinct symex findings the property made during this
      ## run, out of process only (as `symexDbErrors`).
    cmpLog*: Option[seq[CmpLogEntry]]
      ## RFC-fuzzer-nextgen R12 (code review): this run's captured comparison-
      ## operand log, for a producer that captured it OUT-OF-PROCESS and so
      ## cannot rely on the fuzz loop reading it back off the in-process
      ## `currentCmpLog()` threadvar the way `captureCmpLog` does for
      ## `newInProcessWorker`/`inProcessTarget` — a process `Worker[T]`
      ## (`fuzzworker.nim`'s `newProcessWorker`, both platforms) reading its
      ## child's `$NELLI_CMP_SHM` publish back via `shmReadCmpLog`, or
      ## `externalTarget` reading an instrumented external binary's own
      ## publish the same way. `none` — the zero-value default `crash` above
      ## already establishes the same idiom for — is what every in-process
      ## path leaves this at (neither ever assigns it); `captureCmpLog` reads
      ## `currentCmpLog()` in that case, unchanged pre-R12 behavior.
      ## `some(@[])` is a DISTINCT, meaningful value from `none`: the
      ## producer captured the channel but this particular run logged no
      ## comparisons — collapsing that into `none` would make
      ## `captureCmpLog` fall through to `currentCmpLog()`, which for an
      ## out-of-process run may hold STALE data left in this OS thread by an
      ## earlier in-process `fuzz()` call sharing it (a real hazard: nelli's
      ## own test binaries run many `fuzz()` calls back to back in one
      ## thread) rather than genuinely-empty-this-run.

  Target*[T] = object
    ## Execute-and-observe as one round trip (D3). `inProcessTarget` runs a `prop`;
    ## `externalTarget`/`differentialTarget` (Phase 5) run a child. Closed under
    ## composition, so the `fuzz` loop is target-agnostic.
    run*: proc(x: T): Observation[T] {.closure.}

  ChoiceSeq* = seq[ChoiceNode]
    ## RFC-fuzzer-nextgen E1: alias for the choice-sequence IR a `Worker`
    ## submits/replays (Appendix C). Identical to the type the fuzz loop has
    ## always mutated (`fuzzir.nim`'s `mutateIR*` family, `captureIR` below) —
    ## named so the Worker/Orchestrator seam reads the same in prose and code.

  WorkerHandle*[T] = object
    ## RFC-fuzzer-nextgen E1 (C2): an in-flight ticket returned by
    ## `submitAsync`, carrying the input it was submitted with — so a caller
    ## (eventually the Orchestrator's completion loop) can match a later
    ## completion back to its input without a side table. E1's single-worker
    ## reference impl resolves synchronously (see `submitAsync`); a real async
    ## dispatch is Track E's worker-pool follow-on, not precluded here.
    input*: ChoiceSeq

  Worker*[T] = ref object
    ## RFC-fuzzer-nextgen E1 (C2): a dumb execute-and-observe seam — 1:1 with a
    ## process wrapper in the full design (Appendix C). At E1 the only
    ## implementation is `newInProcessWorker`, which wraps a `(Strategy[T],
    ## Target[T])` pair: `submit` replays a `ChoiceSeq` through the strategy to
    ## a value, then runs it through the target. This IS the load-bearing
    ## execution path the hot `fuzz` loop drives (via the `Orchestrator` seam,
    ## C3) — `ChoiceSeq` is the Worker's currency (Appendix C), not a
    ## materialized value, so E2a can swap in a real process worker without
    ## rewiring the loop.
    submitImpl: proc(input: ChoiceSeq): Observation[T] {.closure.}

  ConcolicBridgeResult* = object
    ## RFC-fuzzer-nextgen G3: what a `ConcolicBridgeEntry` call hands back
    ## to the orchestrator — just enough to attempt admission and surface
    ## the yield taxonomy. `flip` is the walker's own `ConcolicFlipResult`
    ## (`smt/concolictaxonomy.nim`), used DIRECTLY rather than translated
    ## into a hand-mirrored fuzz.nim-local shape (R29b) — every field in
    ## that type is already plain data (no Z3 type ever escapes
    ## `smt/runtime.nim`), so fuzz.nim stays Z3-free just by importing the
    ## leaf module instead of `./smt/runtime`/`./symex`.
    flip*: ConcolicFlipResult
    construct*: WalkerConstructKind
      ## R28: which walker construct `flip` describes — see
      ## `WalkerConstructKind`'s doc. Zero-value default `wckIf` is correct
      ## for every existing bridge (the only construct a flip-solve can
      ## target today); a caller building a bridge for a future
      ## flip-targetable construct sets this explicitly.

  ConcolicBridgeEntry* = proc(trace: seq[ChoiceNode];
                              targetBranchIndex: int): ConcolicBridgeResult {.closure.}
    ## RFC-fuzzer-nextgen G3 (design-gate finding): the call-site's
    ## concolic bridge. `fuzz(...)` (fuzzmacro.nim) is the ONLY place that
    ## has a walkable typed proc symbol for the property (the same "macro
    ## captures the AST at the call site" contract E1 uses for worker
    ## re-entry) — so, exactly like `WorkerEntry`, the macro builds this
    ## closure once per call site, closing over the captured property
    ## symbol, and hands it to the `Orchestrator` (here, as a constructor
    ## parameter — no cross-process registry/lookup needed, unlike
    ## `WorkerEntry`: the concolic bridge only ever runs inside the SAME
    ## long-lived orchestrator process that already holds the closure, so
    ## there's no argv-style "find myself by id" problem to solve). `nil`
    ## (the default) makes the bridge entirely inert — see
    ## `ConcolicAssist.stallRounds`.
    ## Not generic over T: `ChoiceNode`/`ConcolicBridgeResult` never
    ## mention it, so one non-generic type serves every `Orchestrator[T]`.

  ConcolicAssist* = object
    ## RFC-z3-optional (round-2 refinement): the reified concolic assist —
    ## a bridge PLUS the activation policy that makes it fire, as one
    ## value. Z3-free by construction (every field is a plain type this
    ## module already owns), so `fuzz.nim` and its whole `import nelli`
    ## closure stay Z3-free; the only producer of a non-nil `bridge` is
    ## `nelli/concolic`'s `concolicAssist` macro, which is where the walker
    ## import lives.
    ##
    ## Why the policy travels WITH the bridge: before this type, bridge
    ## presence carried no user intent (core auto-wired one for every
    ## caller), so a second key — `GuidanceConfig.stallRounds` — had to.
    ## That split made either-key omission a silent no-op, and the RFC's
    ## own headline sugar was inert at its own defaults. Passing an assist
    ## IS the per-call-site request; there is no second key to forget.
    ##
    ## The zero value (`ConcolicAssist()`, `bridge == nil`) is "no assist",
    ## byte-for-byte the pre-Track-G loop.
    bridge*: ConcolicBridgeEntry
      ## `nil` ⇒ no assist. Built by `nelli/concolic`'s `concolicAssist`,
      ## or hand-written for the advanced/raw path.
    stallRounds*: int
      ## Invoke `bridge` once the shared frontier has gone this many
      ## admits with no coverage improvement. A non-nil `bridge` with
      ## `stallRounds <= 0` resolves to `1` at the mapping site rather
      ## than being inert — assist present ⇒ assist active.
    queryMemo*: FlipQueryMemo
      ## The bridge's flip-query memo (set by `concolicAssist`; `nil` for a
      ## hand-written assist). Its tallies are what a test reads to pin that
      ## no flip query was solved twice.
    maxBranchAttempts*: int
      ## Bounded recorded-branch-index attempts per stall round. Any value
      ## `<= 0` resolves to `8`, matching `tryConcolicBridge`'s own default.

proc formatCampaignSummary*(s: CampaignStats): string =
  ## #163 review round 11, Finding L1(a). `CampaignStats` had no renderer
  ## anywhere in the library — `report.stats.<field>` assertions in tests
  ## were the only reader of ANY field here, not just `concolicYield`'s two
  ## round-10 counters. This covers the whole struct for that reason: the
  ## defect was the struct being unusable, not those two fields being
  ## under-served relative to the rest.
  ##
  ## A named proc rather than a `$` overload — `engine/render.nim`'s
  ## `renderReport`/`repro` set the precedent for a big, composite,
  ## report-shaped type (this module's own `key=value`/`\n`-joined idiom,
  ## reused verbatim below), where `smt/abstraction.nim`'s `` `$`(Interval) ``
  ## is the precedent for a small single-value type. `CampaignStats` is the
  ## former shape.
  ##
  ## Deliberately never called from `fuzz`/`fuzzWith`'s own loop: this is a
  ## library, and deciding to print a campaign summary on the caller's
  ## behalf is the caller's call, not this module's. Providing the renderer
  ## is the fix; invoking it is optional.
  ##
  ## #163 review round 12, Finding Q2: round 11 hand-listed all sixteen
  ## `CampaignStats` fields here, the SAME hazard `foldFlipResult`
  ## (`smt/concolictaxonomy.nim`) had just been fixed for one layer down —
  ## a future field silently absent from this renderer unless a human
  ## remembers to add it. Driven by `fieldPairs` now, with the same
  ## `{.error.}` compile-time escape for a field type this proc does not
  ## know how to format. Field order is `CampaignStats`' own declaration
  ## order (what `fieldPairs` walks in), which happens to already match
  ## the order this proc printed by hand, so the rendered text is
  ## unchanged. Only `execsPerSec`/`operatorPulls`/`provenanceCounts`/
  ## `concolicYield` need bespoke formatting and so are matched by NAME
  ## (not type — `execsPerSec` is the only `float` field here today, but
  ## matching it by type would silently absorb a future differently-
  ## formatted `float` field the same way Q5 found `foldFlipResult` doing
  ## for a `Table` field); every other field is a plain
  ## `int`/`bool`/`Duration` rendered generically via `$`.
  ##
  ## #163 review round 13, Finding R13-4: `operatorPulls`/`provenanceCounts`
  ## delegate to `smt/concolictaxonomy.nim`'s `renderFloatSeq`/
  ## `renderEnumCounts` rather than each hand-rolling its own "format every
  ## element, join with a separator" loop -- the SAME per-field special-case
  ## knowledge (which separator, whether zeros are skipped) this proc's
  ## `toJson` sibling needs, previously kept in sync only by inspection.
  var lines: seq[string] = @[]
  for name, v in fieldPairs(s):
    when name == "execsPerSec":
      lines.add("execsPerSec=" & v.formatFloat(ffDecimal, 2))
    elif name == "operatorPulls":
      lines.add("operatorPulls=[" & renderFloatSeq(v, 3, rsText) & "]")
    elif name == "provenanceCounts":
      lines.add("provenanceCounts={" & renderEnumCounts(v, rsText, skipZero = false) & "}")
    elif name == "concolicYield":
      lines.add("concolicYield:")
      for l in ($v).splitLines(): lines.add("  " & l)
    elif v is int or v is bool or v is Duration:
      lines.add(name & "=" & $v)
    else:
      {.error: "CampaignStats gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach formatCampaignSummary how to render it".}
  result = lines.join("\n")

proc toJson*(s: CampaignStats): string =
  ## #163 review round 12, Finding Q2: the structured sibling
  ## `formatCampaignSummary` claimed as precedent but never actually
  ## built — `engine/render.nim`'s `renderReport` is an `OutputFormat` enum
  ## with a real `ofJson` arm (`renderJson`), not the fixed text shape
  ## round 11's doc comment described. Follows `renderJson`'s own
  ## convention (hand-built `"key":value` string concatenation, not
  ## `std/json`'s `JsonNode` — the ONE JSON style already in this repo, not
  ## a second one). Unlike `Report[T]`, nothing in `CampaignStats` (or the
  ## `ConcolicYield` it nests) is free-text: every leaf is an
  ## int/float/bool/`Duration` or an enum name, so there is no `jsonEscape`
  ## call to make here — see `toJson(ConcolicYield)`'s own doc
  ## (`smt/concolictaxonomy.nim`) for why importing `engine/render` for its
  ## private escaper isn't worth it. `elapsed` renders as total
  ## nanoseconds (an int64, not `$Duration`'s human string) since a JSON
  ## consumer (a metrics sink, a log line) wants a number, not prose to
  ## reparse. Driven by `fieldPairs` with the same `{.error.}` escape and
  ## name-based matching as `formatCampaignSummary` for which fields they
  ## cover, so the two renderers cannot silently drift on FIELD COVERAGE
  ## (a field neither renderer's `when` chain names and whose type isn't in
  ## its generic bucket fails the build in both). That guarantee does NOT
  ## extend to FORMATTING: nothing stops the two from choosing different
  ## precision or shape for the same field's value, which is exactly why
  ## `execsPerSec` (below) is matched by NAME rather than folded into a
  ## generic `v is float` bucket -- #163 review round 13, Finding R13-3.
  ## A generic float bucket here would silently absorb a future
  ## differently-formatted `float` field the same way Q5 found
  ## `foldFlipResult` doing for a `Table` field, and `formatCampaignSummary`
  ## already proves within `CampaignStats` itself that float precision is
  ## meaning-dependent (`execsPerSec` at 2 decimals, `operatorPulls`
  ## elements at 3) -- there is no single "the" float format to fall back
  ## to generically.
  var parts: seq[string] = @[]
  for name, v in fieldPairs(s):
    when name == "elapsed":
      parts.add("\"elapsed\":" & $v.inNanoseconds)
    elif name == "execsPerSec":
      parts.add("\"execsPerSec\":" & v.formatFloat(ffDecimal, 2))
    elif name == "operatorPulls":
      parts.add("\"operatorPulls\":[" & renderFloatSeq(v, 3, rsJson) & "]")
    elif name == "provenanceCounts":
      parts.add("\"provenanceCounts\":{" & renderEnumCounts(v, rsJson, skipZero = false) & "}")
    elif name == "concolicYield":
      parts.add("\"concolicYield\":" & toJson(v))
    elif v is int:
      parts.add("\"" & name & "\":" & $v)
    elif v is bool:
      parts.add("\"" & name & "\":" & (if v: "true" else: "false"))
    else:
      {.error: "CampaignStats gained a field of type " & $typeof(v) &
               " (" & name & ") -- teach toJson(CampaignStats) how to render it".}
  result = "{" & parts.join(",") & "}"

proc resolveAssist*(assist: ConcolicAssist): tuple[stallRounds, maxBranchAttempts: int]
                    {.raises: [ConcolicAssistError].} =
  ## RFC-z3-optional, the resolution rule, in one place: assist present ⇒
  ## assist active. A policy with no bridge is a caller who asked for
  ## assist and would silently get none — the exact failure mode the
  ## reified assist exists to close, so it is refused (via
  ## `ConcolicAssistError`) before the campaign starts rather than coerced
  ## away. Otherwise, a non-nil `bridge` with a zeroed `stallRounds`
  ## resolves to `1` here instead of mapping to an inert policy — the
  ## two-key silent no-op is unrepresentable through this path, not merely
  ## diagnosed. `maxBranchAttempts` resolves independently: `0` maps to
  ## `8`, matching `tryConcolicBridge`'s own default.
  ##
  ## Callers: `fuzz*[T]` calls this once, at campaign start, and threads
  ## the result into `orchestratorPolicy`. NOT consulted by the loop-body
  ## concolic-bridge gate (`assist.bridge != nil`) — that gate keys on
  ## `bridge` alone by design; see the comment there.
  if assist.bridge == nil and assist.stallRounds > 0:
    raise newException(ConcolicAssistError,
      "ConcolicAssist names an activation policy (stallRounds = " &
      $assist.stallRounds & ") but carries no bridge, so the campaign " &
      "would run with no concolic assist at all -- build the assist with " &
      "nelli/concolic's concolicAssist(strategyExpr, propExpr), or call " &
      "fuzzConcolic(...), which does it for you. To run WITHOUT assist, " &
      "pass no assist at all (the zero value), not a bridge-less policy")
  result.stallRounds =
    if assist.bridge == nil: 0
    elif assist.stallRounds > 0: assist.stallRounds
    else: 1
  result.maxBranchAttempts =
    if assist.maxBranchAttempts > 0: assist.maxBranchAttempts else: 8

type
  FindingId* = distinct int
    ## RFC-fuzzer-nextgen E1: a handle into the orchestrator-owned finding
    ## record (Appendix C). `AdmitResult.findingId` is set once admission and
    ## crash-finding tracking unify — RFC-fuzzer-nextgen E3a (C1) is that:
    ## `reportFinding`/`reproRate`/`divergentReproduction` read/write the
    ## record a `FindingId` handle points at.

  AdmitResult* = object
    ## RFC-fuzzer-nextgen E1 (C3): returned ONCE by `admit` — no async fields
    ## here (round-3 fix: `reproRate`/`divergentReproduction` live on the
    ## orchestrator-owned finding record, read back by `FindingId`, never
    ## smuggled onto this one-shot return).
    admitted*: bool
    findingId*: Option[FindingId]  ## set iff a finding/corpus record was opened
    provenance*: Provenance

  FindingRecord[T] = ref object
    ## RFC-fuzzer-nextgen E3a (C1): the orchestrator-owned finding record
    ## Appendix C's `reproRate`/`divergentReproduction` read back by
    ## `FindingId` handle — never smuggled onto `admit`'s one-shot
    ## `AdmitResult` (round-3 design fix). `primary` is fixed at
    ## `reportFinding` time and NEVER rewritten (round-2 depth fix: the
    ## first report is immutable); a re-verify or reproRate sample whose
    ## `CrashInfo.kind` differs is recorded into `variants` instead.
    id: FindingId
    primary: CrashInfo
    variants: seq[CrashInfo]      ## divergentReproduction: distinct kinds only
    reproHits: int                ## N
    reproTotal: int               ## M-so-far (bounded by `OrchestratorPolicy.reproSamples`)

  OrchestratorPolicy* = object
    ## RFC-fuzzer-nextgen ADR-0031 (configuration-surface rule): the slot
    ## budgets and freshness-machinery knobs for a directly-constructed
    ## `Orchestrator` -- the RFC's "slot budgets that are Orchestrator
    ## policy live on an OrchestratorPolicy sub-object" rule. These are
    ## `newOrchestrator`-only knobs: no `fuzz()`/`FuzzSettings` caller
    ## threads any of them through today (see `ExecutorConfig`'s doc) --
    ## only a caller building its own `Orchestrator` directly (every test
    ## in `tfuzzreverify`/`tfuzzrespawnstorm`/`tfuzzbootstrapbreaker`/
    ## `tfuzzcampaignstats`, and `fuzz*[T]`'s own process-isolation wiring)
    ## reaches them.
    ##
    ## Write the object literal. Three of these fields (`reVerifyBudget`,
    ## `reproSamples`, `concolicMaxBranchAttempts`) have non-zero defaults,
    ## and this comment used to warn that a bare literal would silently
    ## understate them -- diagnosing RFC-0010's defect exactly, and then
    ## answering it with a constructor that duplicates every default in a
    ## second location and leaves the poisoned literal legal beside it.
    ##
    ## The defaults are declared on the fields now, so `OrchestratorPolicy()`
    ## IS `orchestratorPolicy()` and a partial literal changes only what it
    ## lists. The constructor remains, deprecated, because it is still called
    ## as a default parameter value; it will go at the next major.
    reVerify*: bool
      ## RFC-fuzzer-nextgen E3a (C2): when true (and `spawnFreshWorker` is
      ## set), `admit` re-executes `input` in a freshly spawned worker before
      ## admitting — the candidate observation becomes a cheap pre-filter
      ## only. Default `false`: `admit` keeps its exact E1/E2 direct-fold
      ## behavior, so every existing caller (including `fuzz()` itself) is
      ## byte-for-byte unchanged unless it opts in.
    reVerifyBudget*: int = 8
      ## RFC-fuzzer-nextgen E3a (C2/C1): bounded slot budget (round-3, "like
      ## shrink") shared by every fresh-worker spawn this orchestrator does
      ## for VERIFICATION purposes — both admission re-verify and reproRate
      ## sampling draw from it. Decremented per spawn; at 0, `admit`
      ## degrades to the cheap direct fold and `sampleReproduction` is a
      ## no-op, rather than either ever blocking on an unbounded spawn
      ## queue. A single-threaded orchestrator has exactly one such budget
      ## to share between the two mechanisms. Defaults to 8
      ## (`orchestratorPolicy`'s own default), matching pre-ADR-0031
      ## `newOrchestrator`.
    reproSamples*: int = 5
      ## RFC-fuzzer-nextgen E3a (C1): M, the per-finding cap on
      ## `sampleReproduction` calls (Appendix C precondition-1: "bounded,
      ## asynchronous N-of-M sample"). Defaults to 5, matching pre-ADR-0031
      ## `newOrchestrator`.
    recycleAfterInputs*: int
      ## RFC-fuzzer-nextgen E3a (C4): retire the current worker (replace it
      ## via `spawnFreshWorker`) after it has served this many inputs — `0`
      ## (the default) never auto-recycles on a count, matching pre-E3a
      ## behavior. A worker is ALSO always retired immediately after any
      ## `vCrashed` observation, regardless of this count (bounds the
      ## contamination window on the crash side unconditionally).
    stormWindow*: int
      ## RFC-fuzzer-nextgen E-cleanup: the steady-state respawn-storm
      ## breaker, distinct from the (E4a) BOOTSTRAP circuit-breaker (which
      ## only catches dead-before-first-read). `0` (the default) disables
      ## it entirely — byte-for-byte pre-E-cleanup behavior. When > 0,
      ## tracks the `CrashInfo.kind` of the most recent `stormWindow`
      ## crash-triggered recycles (`Orchestrator.recentCrashKinds`, a
      ## sliding window of CRASH EVENTS specifically, not every input —
      ## count-based rather than wall-clock, so the breaker stays fully
      ## deterministic/testable over a fabricated sequence, matching E3a's
      ## "pure algebra, not raced processes" precedent). Once that window
      ## is full AND every kind in it is IDENTICAL — crashes that are NOT
      ## diversifying, the environment-fault signature — the breaker trips:
      ## the desirable "found a good crash lineage" case has VARIED/new
      ## kinds and must never trip it.
    stormBackoff*: bool
      ## RFC-fuzzer-nextgen E-cleanup: the trip ACTION. `false` (default):
      ## `run` raises `RespawnStormError` (a distinct diagnostic) the
      ## moment the breaker trips — the campaign aborts rather than burn
      ## process-creation cost respawning into the same fault forever.
      ## `true`: `run` does NOT raise — it still recycles (the campaign
      ## continues, degraded) and instead only sets `stormTripped`/bumps
      ## `stormBackoffLevel`, for a caller/driver to read back and pace its
      ## own respawn loop (e.g. sleep an increasing backoff between `run`
      ## calls) — this layer never sleeps itself, keeping it deterministic.
    bootstrapWindow*: int
      ## RFC-fuzzer-nextgen E4a C2: the orchestrator-side wiring of
      ## `workerproto.BootstrapBreaker`'s policy — see `BootstrapBreakerError`
      ## for why the fold is re-inlined here instead of shared by reference.
      ## `0` (the default) disables it entirely, byte-for-byte pre-E4a
      ## behavior — the same additive-knob convention as `stormWindow`.
      ## Distinct from `stormWindow`: this ONLY watches a freshly (re)spawned
      ## worker's FIRST submit since that spawn — a worker that answers at
      ## least once (any verdict, including an ordinary in-process
      ## `vCrashed`/`ckException`) has proven reconstruction IS reentrant, so
      ## its LATER crashes (even a same-kind streak) are `stormWindow`'s
      ## concern, not this one's.
    stallRounds*: int
      ## RFC-fuzzer-nextgen G3: K — invoke the concolic bridge once the
      ## shared frontier has gone `stallRounds` admits with no coverage
      ## improvement (`CoverageFrontier.stalled`). `0` (the default)
      ## disables stall detection entirely, independent of whether
      ## `Orchestrator.concolicBridge` is set — so a caller can wire the
      ## bridge without yet opting into automatic invocation.
    concolicMaxBranchAttempts*: int = 8
      ## RFC-fuzzer-nextgen G3: bounded number of recorded branch-trace
      ## indices `tryConcolicBridge` will offer the bridge per stall
      ## round (0, 1, 2, ... in encounter order) before giving up for this
      ## round — mirrors G2's own `maxRelaxationAttempts` bounding
      ## philosophy (a fixed, deterministic attempt count, never an
      ## unbounded/exhaustive search). Defaults to 8, matching
      ## pre-ADR-0031 `newOrchestrator`.

  Orchestrator*[T] = ref object
    ## RFC-fuzzer-nextgen E1 (C3) / E3a: the singleton that owns the one
    ## frontier/corpus/dedup/scheduler in the full design (Appendix C) — "the
    ## worker pool is the `seq[Worker[T]]` it owns," not the Orchestrator
    ## itself. It drives execution through its current `Worker` (`run` is
    ## `worker.submit`, currency `ChoiceSeq` — Appendix C) and owns the
    ## coverage-admission decision (`admit`), hiding both the `Worker` and
    ## the `CoverageFrontier` behind this one seam so the fuzz loop stays
    ## execution-agnostic.
    worker: Worker[T]
    frontier: ptr CoverageFrontier
      ## Raw pointer, not a captured `var` (Nim forbids capturing a `var`
      ## param in a closure — memory-safety check). `newOrchestrator` takes
      ## `frontier` by `var` from its caller (matching `fuzz`'s own `var
      ## CoverageFrontier` parameter) and this points AT that same storage —
      ## `admit` below mutates the caller's frontier directly, not a copy.
      ## Sound as long as the `Orchestrator` doesn't outlive its caller's
      ## stack frame, true for every E1 use (constructed and consumed within
      ## one `fuzz()` call, or a test's own local `frontier`).
    spawnFreshWorker: proc(): Worker[T] {.closure.}
      ## RFC-fuzzer-nextgen E3a: the "get me a freshly spawned worker" seam —
      ## shared by admission re-verify (C2), the reproRate sampler (C1/C3),
      ## and worker recycling (C4). `nil` (the default) makes all three
      ## inert: `admit` falls back to its E1/E2 direct in-memory fold,
      ## `sampleReproduction` is a no-op, and `run` never recycles the
      ## current worker. This is the enable/disable knob's mechanism — see
      ## `policy.reVerify` for the admission-gating half of it.
    policy: OrchestratorPolicy
      ## RFC-fuzzer-nextgen ADR-0031: the grouped slot-budget/freshness-
      ## machinery knobs — see `OrchestratorPolicy`'s own doc. Set once at
      ## construction (`newOrchestrator`'s `policy` parameter); every read
      ## site below goes through `policy.<field>`.
    workerInputsServed: int
      ## RFC-fuzzer-nextgen E3a (C4): inputs served by the CURRENT worker
      ## since it was (re)spawned.
    recentCrashKinds: seq[CrashKind]
      ## RFC-fuzzer-nextgen E-cleanup: the sliding window `stormWindow`
      ## bounds — oldest evicted as new crashes arrive.
    stormTripped: bool
      ## RFC-fuzzer-nextgen E-cleanup: true iff the CURRENT window (once
      ## full) is non-diversifying. Continuously recomputed on every
      ## crash — a later diversifying crash slides a non-diversifying
      ## entry out and un-trips it (self-correcting, matching "steady
      ## state": this is about the campaign's CURRENT crash character, not
      ## a one-shot latch).
    stormDiagnostic: string
      ## RFC-fuzzer-nextgen E-cleanup: set alongside `stormTripped`; empty
      ## when not tripped. The distinct diagnostic text (also `raise`'s
      ## message in abort mode).
    stormBackoffLevel: int
      ## RFC-fuzzer-nextgen E-cleanup: incremented each time `run` observes
      ## the breaker tripped in `stormBackoff` mode — a caller/driver's
      ## signal to pace/backoff progressively rather than respawn in a
      ## tight loop. Never read or acted on by this layer itself.
    bootstrapBreaker: BootstrapBreaker
      ## RFC-fuzzer-nextgen E4a C2 / R29a: the shared pure fold
      ## (`./bootstrapbreaker.nim`) — `run` folds every spawn's first-submit
      ## outcome into this via `recordDeadBeforeFirstRead`/
      ## `recordFirstReadSucceeded` and raises `BootstrapBreakerError` off
      ## its `tripped`/`diagnostic`, rather than re-implementing the
      ## increment/threshold/reset logic inline (the R29a fix — see that
      ## module's doc for why it couldn't simply be imported before).
      ## `.threshold` is set once, at construction, from
      ## `policy.bootstrapWindow`. Read back via `bootstrapTripped*`/
      ## `bootstrapDiagnostic*`.
    respawnCount: int
      ## RFC-fuzzer-nextgen S5a: how many times `run` has replaced the
      ## current `Worker` via `spawnFreshWorker` — every count-based
      ## (`recycleAfterInputs`) recycle AND every crash-forced/storm recycle
      ## increments this, at the SAME site `run` already does the
      ## replacement (no second bookkeeping pass). Read back via
      ## `respawnCount*` for `CampaignStats`.
    concolicPaths: seq[uint64]
      ## RFC-0016 HRV-13e item 4. The paths (`ConcolicFlipResult.replayPath`)
      ## of the flips this campaign retained as seeds, at most
      ## `concolicRetainedSeedCap`.
    concolicYield: ConcolicYield
      ## RFC-fuzzer-nextgen S5b/R28: campaign-cumulative concolic-yield
      ## tally, keyed by `WalkerConstructKind` — every `concolicBridge` call
      ## `tryConcolicBridge` makes (solved or not) folds its own
      ## `ConcolicBridgeResult.flip` in here via `foldFlipResult`, and every
      ## admission decision via `recordAdmitOutcome`, at those same two call
      ## sites. Read back via `concolicYield*` for `CampaignStats.concolicYield`.
    dbErrors: ErrorLog
      ## Wiring audit C-9 (bounded, R2-3). The `DbError`s the funnel (`requestSave`,
      ## `requestRemove`, `requestSaveSecondary`) and the campaign's corpus
      ## calls caught, read back via `dbErrors*` for `FuzzReport.dbErrors`.
    workerDbErrors: ErrorLog
      ## CR4-M1. The symex DB errors isolated children reported
      ## (`Observation.symexDbErrors`), in submit order.
    workerFindings: int
      ## CR4-M1. The sum of `Observation.symexFindingCount` over submits.
    annotationViolations: seq[AnnotationViolation]
      ## RFC-0016 K8-0 (INT-33). Every distinct false-annotation claim any
      ## `concolicBridge` call reported (`ConcolicFlipResult.annotationViolations`),
      ## de-duplicated on `(pragma, kind, callee, site)`: the walker re-parses
      ## the property on every flip, so the same site is reported once per
      ## attempt. Read back via `annotationViolations*` for
      ## `FuzzReport.annotationViolations`.
    undefinedFindings: seq[ConcolicUndefined]
      ## RFC-0016 K10a-concolic. Every distinct (kind, site) any
      ## `concolicBridge` call reported in `ConcolicFlipResult.undefinedReached`,
      ## first witness kept. Read back via `undefinedFindings*` for
      ## `FuzzReport.undefinedFindings`.
    concolicBridge: ConcolicBridgeEntry
      ## RFC-fuzzer-nextgen G3: the call-site concolic bridge (see
      ## `ConcolicBridgeEntry`'s doc) — `nil` (the default) makes
      ## `tryConcolicBridge` an inert no-op, matching every other
      ## additive-knob convention here.
    findings: seq[FindingRecord[T]]
    findingByKind: Table[CrashKind, FindingId]
      ## RFC-fuzzer-nextgen E3a (C1): dedup index — a finding is opened once
      ## per distinct primary `CrashKind`; a later `reportFinding` call for
      ## an already-open kind returns the existing handle.
    db: ExampleDatabase
      ## RFC-fuzzer-nextgen E3b (C4): the orchestrator's single `.bin`
      ## write funnel (F-1 invariant). `saveCorpus`/`loadCorpus` already
      ## bypass this — the corpus delta log (`db.nim`) is its own
      ## single-writer transport, split out precisely so it never shares a
      ## rewrite target with `.bin`. What's left racing on `.bin`
      ## (primary+secondary) is >1 *shrink* slot RMW-ing the same file
      ## concurrently (E0-findings mandate item 4) — closed the same way:
      ## a shrink job never constructs its own `ExampleDatabase` or calls
      ## `save`/`remove`/`saveSecondary` directly, it calls
      ## `requestSave`/`requestRemove`/`requestSaveSecondary` below, which
      ## apply through this ONE handle the orchestrator was constructed
      ## with. Zero value (`db.saveImpl == nil`) makes every funnel proc a
      ## no-op — the default, byte-for-byte pre-E3b behavior for a caller
      ## that never opts in.

func orchestratorPolicy*(reVerify = false; reVerifyBudget = 8; reproSamples = 5;
                         recycleAfterInputs = 0; stormWindow = 0;
                         stormBackoff = false; bootstrapWindow = 0;
                         stallRounds = 0;
                         concolicMaxBranchAttempts = 8): OrchestratorPolicy
                         {.deprecated:
    "RFC-0010: OrchestratorPolicy declares its own field defaults, so write " &
    "the object literal -- OrchestratorPolicy() is this, and a partial literal " &
    "changes only what it lists. Removed at the next major.".} =
  ## RFC-fuzzer-nextgen ADR-0031: the `OrchestratorPolicy` constructor —
  ## named defaults, not a bare object literal (see the type's doc for why).
  ## `orchestratorPolicy()` — every argument at its default — is
  ## byte-for-byte the pre-ADR-0031 `newOrchestrator` default: every
  ## mechanism this groups (re-verify, storm/bootstrap breakers, recycling,
  ## stall-triggered concolic) stays inert.
  OrchestratorPolicy(reVerify: reVerify, reVerifyBudget: reVerifyBudget,
                     reproSamples: reproSamples,
                     recycleAfterInputs: recycleAfterInputs,
                     stormWindow: stormWindow, stormBackoff: stormBackoff,
                     bootstrapWindow: bootstrapWindow, stallRounds: stallRounds,
                     concolicMaxBranchAttempts: concolicMaxBranchAttempts)

proc `==`*(a, b: FindingId): bool {.borrow.}
  ## RFC-fuzzer-nextgen E3a (C1): equality on the handle — needed the moment
  ## a caller wants to compare two `reportFinding`/`AdmitResult.findingId`
  ## results (e.g. to confirm dedup-by-kind returned the SAME handle).

proc generatorCrashMessage(e: ref Exception): string =
  ## RFC-0016 114q. The one rendering of an exception raised by STRATEGY code
  ## (a `map` lambda, a `doAssert` in a combinator), distinct from a property
  ## raise ("crashed: ..."), so every path reports it the same way.
  "generator crashed: " & $e.name & ": " & e.msg

proc generatorCrashObservation[T](e: ref Exception): Observation[T] =
  ## RFC-0016 114q follow-up: the one `Observation` for a strategy-raised
  ## exception, built by the loop worker and by every preload/initial-draw
  ## site, so all of them reach `recordCrashIfInteresting` with one identity.
  let msg = generatorCrashMessage(e)
  Observation[T](verdict: vInteresting, message: msg,
    crash: some(CrashInfo(kind: ckException, defect: $e.name, message: msg)))

proc captureIR[T](s: Strategy[T], choices: seq[ChoiceNode]):
    tuple[ok: bool, choices: seq[ChoiceNode], spans: seq[Span],
          crashed: bool, obs: Observation[T]] =
  ## Replay `choices` through `s` to recover the structural spans the
  ## strategy emits. Used during corpus promotion: a mutator hands us a
  ## new choice sequence; before the loop can splice/delete against it
  ## later, it needs the spans the strategy *would* draw under those
  ## choices. Falls back to `(false, ...)` on misalignment (the mutant
  ## is structurally invalid for this strategy and gets dropped).
  ## RFC-0016 114q: an exception the strategy ITSELF raises (not a
  ## `Rejection`/`Overrun`) is a finding, not a misalignment: `crashed` is
  ## set with the prefix drawn so far in `choices`, and the caller reports it.
  var ds = newReplaySource(choices)
  try:
    discard s.generate(ds)
  except Rejection, Overrun:
    return (ok: false, choices: choices, spans: @[], crashed: false,
            obs: Observation[T]())
  except CatchableError, Defect:
    return (ok: false, choices: ds.recorded, spans: @[], crashed: true,
            obs: generatorCrashObservation[T](getCurrentException()))
  (ok: true, choices: ds.recorded, spans: ds.spans, crashed: false,
   obs: Observation[T]())

proc observeInProcess[T](prop: proc(x: T); probe: CoverageProbe; x: T): Observation[T] =
  ## Shared execute-and-observe body (RFC-fuzzer-nextgen E1 C1/C2): reset the
  ## {.cover.} bitmap (per-run isolation — the probe is `resetsPerRun`, D8), run
  ## `prop`, map the same exceptions `fuzzOnce` does to a `Verdict` AND a typed
  ## `CrashInfo` (`kind: ckException` — the in-process taxonomy, C1), snapshot
  ## the bitmap, and restore the prior coverage mode. Used by both
  ## `inProcessTarget` (value-level) and the in-process `Worker` (C2,
  ## choice-sequence-level) so the exception→Verdict/CrashInfo mapping lives
  ## in exactly one place.
  let prior = currentCoverageMode()
  setCoverageMode(cmRecording)
  resetCoverage()
  # RFC-fuzzer-nextgen G4: the cmp-log's OWN recording gate, toggled at the
  # SAME per-run boundary as coverage's — a `{.covercmp.}`'d property only
  # ever gets `logCmp` calls injected in the first place, so enabling this
  # unconditionally (mirroring `coverageMode`) costs nothing for the common
  # case of a property that never used the pragma (its body has no `logCmp`
  # calls to gate at all).
  let priorCmp = currentCmpLogMode()
  setCmpLogMode(clRecording)
  resetCmpLog()
  var verdict = vOk
  var msg = ""
  var crash = none(CrashInfo)
  # RFC-fuzzer-nextgen S1: real wall-clock timing around the run — this is
  # the ONLY execution-cost signal S1's `entropicEnergy` gets for the
  # in-process path (the overwhelming majority of `fuzz()` callers), so
  # measuring it here (rather than leaving `runResult.durationNs` at its
  # external-target-only zero default) is what makes the exec-cost term
  # real rather than dead for the common case.
  let startedAt = getMonoTime()
  try:
    prop(x)
  except Rejection:
    verdict = vRejected
  except FalsifiedError as e:
    verdict = vInteresting; msg = e.msg
    crash = some(CrashInfo(kind: ckException, defect: $e.name, message: msg))
  except CatchableError as e:
    verdict = vInteresting; msg = $e.name & ": " & e.msg
    crash = some(CrashInfo(kind: ckException, defect: $e.name, message: msg))
  except Defect as e:
    verdict = vInteresting; msg = "crashed: " & $e.name & ": " & e.msg
    crash = some(CrashInfo(kind: ckException, defect: $e.name, message: msg))
  let elapsedNs = (getMonoTime() - startedAt).inNanoseconds
  let cov = probe.read()
  setCoverageMode(prior)
  setCmpLogMode(priorCmp)
  Observation[T](verdict: verdict, coverage: cov, message: msg, crash: crash,
                 runResult: RunResult(durationNs: elapsedNs))

proc inProcessTarget*[T](prop: proc(x: T)): Target[T] =
  ## A `Target` over an in-process property (FUZZ_PLAN D3). The default target
  ## for `fuzz`, preserving the in-process behavior of the shipped `fuzzWith`
  ## loop. See `observeInProcess` for the per-run mechanics.
  let probe = inProcessProbe()
  Target[T](run: proc(x: T): Observation[T] = observeInProcess(prop, probe, x))

proc submit*[T](w: Worker[T]; input: ChoiceSeq): Observation[T] =
  ## Blocking convenience wrapper (Appendix C) over `submitAsync` — E1's
  ## single-worker reference impl; `forAll`'s future Pool-of-1 (U0) use is the
  ## other sanctioned caller of this synchronous form.
  w.submitImpl(input)

proc submitAsync*[T](w: Worker[T]; input: ChoiceSeq): WorkerHandle[T] =
  ## RFC-fuzzer-nextgen E1 (C2): NOT a real async dispatch yet — no worker
  ## pool exists to dispatch to. Records the input as an in-flight ticket;
  ## `submit` above resolves it synchronously. A future multi-worker
  ## Orchestrator replaces this body with a real non-blocking submit and
  ## drives completions via `poll`; the signature is shaped so that swap
  ## doesn't touch call sites.
  WorkerHandle[T](input: input)

proc newWorker*[T](submitImpl: proc(input: ChoiceSeq): Observation[T] {.closure.}): Worker[T] =
  ## RFC-fuzzer-nextgen E2a (C4): the general `Worker[T]` constructor over a
  ## raw submit closure. `submitImpl` stays a private field of `Worker[T]` —
  ## a module OUTSIDE fuzz.nim (e.g. `fuzzworker.nim`'s real process
  ## `newProcessWorker`) cannot construct `Worker[T](submitImpl: ...)`
  ## directly, so a public constructor is the seam. `newInProcessWorker`
  ## below is this module's own use of it.
  Worker[T](submitImpl: submitImpl)

var captureNativeValue {.threadvar.}: bool
  ## RFC-0016 HRV-13h. Set by `tryConcolicBridge` around the native run of a
  ## materialized seed, so the in-process worker flattens the value it
  ## generated (an ordinary run pays nothing).

# RFC-0016 S8ck-r (INF-04): this module's per-thread state goes back to
# default on `releaseSymexThreadState` (src/nelli/thread_state.nim). A
# threadvar added to this module is named here, or
# tsymex_0016_s8ckr_threadstate_audit fails.
import ./thread_state

proc releaseThreadState() {.nimcall, gcsafe, raises: [].} =
  releaseToDefault(captureNativeValue)

registerThreadStateRelease(releaseThreadState)

proc choiceSeqTargetWorker[T](s: Strategy[T]; target: Target[T]): Worker[T] =
  ## RFC-fuzzer-nextgen E1/E5: the shared ChoiceSeq->value->`Target.run`
  ## bridge — a `Worker[T]` over ANY `Target[T]`, in-process (E1) or an
  ## out-of-process `externalTarget` (E5). `submit` replays `input` — a
  ## `ChoiceSeq`, the Worker's currency per Appendix C — through `s` to a
  ## value, then runs it via `target.run`. An `Overrun`/`Rejection` raised by
  ## `s.generate` (too-short or filtered choices — generation-time rejection)
  ## is caught HERE and mapped to a `vRejected` `Observation` rather than
  ## escaping `submit`; this is behavior-identical to the fuzz loop's
  ## pre-refactor `if not generated: continue` skip, now folded into the same
  ## `verdict == vRejected` check the loop already used for a target-level
  ## rejection. Wrapping whatever `target` the caller supplies (rather than a
  ## raw `prop`) is what lets a stub/custom `Target[T]` — or `externalTarget`
  ## itself — keep working once routed through the Worker.
  newWorker(proc(input: ChoiceSeq): Observation[T] =
    var ds = newReplaySource(input)
    var x: T
    try:
      x = s.generate(ds)
    except Rejection, Overrun:
      return Observation[T](verdict: vRejected)
    except CatchableError, Defect:
      # RFC-0016 114q: strategy code raised on a value the generator can
      # legally reach. A finding, reported like a property raise (the shrinker
      # already counts it as a falsification), never an escape from `fuzz`.
      return generatorCrashObservation[T](getCurrentException())
    var flat: seq[ConcolicScalar]
    let haveFlat = captureNativeValue and flattenConcolic(x, flat)
    result = target.run(x)
    if haveFlat: result.nativeValue = some(flat))

proc newInProcessWorker*[T](s: Strategy[T]; target: Target[T]): Worker[T] =
  ## The in-process `Worker` (C2): `choiceSeqTargetWorker` over an in-process
  ## `Target[T]` (typically `inProcessTarget`, but any `Target[T]` composes).
  choiceSeqTargetWorker(s, target)

proc newOrchestrator*[T](worker: Worker[T]; frontier: var CoverageFrontier;
                         policy = OrchestratorPolicy();
                         spawnFreshWorker: proc(): Worker[T] {.closure.} = nil;
                         db: ExampleDatabase = ExampleDatabase();
                         concolicBridge: ConcolicBridgeEntry = nil): Orchestrator[T] =
  ## RFC-fuzzer-nextgen E2a (C4) / E3a / ADR-0031: the general `Orchestrator`
  ## constructor over an ARBITRARY `Worker[T]` — E1's in-process worker and
  ## E2a's real `newProcessWorker` (fuzzworker.nim) drive identically through
  ## here; the `(s, target, frontier)` overload below is sugar over this for
  ## the in-process case. `admit` mutates the exact `CoverageFrontier` passed
  ## in, the same one a caller reads back via `frontier.coveredEdges`.
  ##
  ## `policy` (ADR-0031) groups every E3a/E-cleanup/E4a/G3 slot-budget and
  ## freshness-machinery knob — see `OrchestratorPolicy`. `orchestratorPolicy()`
  ## (the default) reproduces the pre-ADR-0031 `newOrchestrator` defaults
  ## exactly, so an existing call site naming only `(worker, frontier)` is
  ## byte-for-byte unchanged. Opting into re-verify requires supplying
  ## `spawnFreshWorker` AND `policy.reVerify: true` (or calling
  ## `sampleReproduction`/relying on recycling) explicitly.
  ##
  ## `spawnFreshWorker` is the "get me a freshly spawned worker" seam `policy`
  ## draws on — `nil` (the default) makes every `policy` freshness mechanism
  ## inert regardless of `policy`'s own values.
  ##
  ## `db` (E3b C4, default the zero-value `ExampleDatabase()` — every
  ## closure field `nil`) is the F-1 single-writer `.bin` handle:
  ## constructed ONCE here, by whichever caller owns the orchestrator, and
  ## never re-constructed by a worker slot or shrink job. See
  ## `requestSave`/`requestRemove`/`requestSaveSecondary`.
  Orchestrator[T](worker: worker, frontier: addr frontier,
                  spawnFreshWorker: spawnFreshWorker, policy: policy, db: db,
                  concolicBridge: concolicBridge,
                  bootstrapBreaker: newBootstrapBreaker(policy.bootstrapWindow))

proc newOrchestrator*[T](s: Strategy[T]; target: Target[T]; frontier: var CoverageFrontier;
                         policy = OrchestratorPolicy();
                         spawnFreshWorker: proc(): Worker[T] {.closure.} = nil;
                         db: ExampleDatabase = ExampleDatabase();
                         concolicBridge: ConcolicBridgeEntry = nil): Orchestrator[T] =
  ## RFC-fuzzer-nextgen E1 (C3) / E3a: a single-worker reference `Orchestrator`
  ## owning one in-process `Worker` built from `(s, target)` for execution.
  ## `worker` stands in for a `seq[Worker[T]]` pool; it is the one execution
  ## path routed through here — the fuzz loop never calls `target.run`
  ## directly once routed through the `Orchestrator` (E1 stage-1 fix: the
  ## Worker seam is the load-bearing path, not a dead parallel one). See the
  ## `(worker, frontier)` overload above for `policy`/`db`.
  newOrchestrator(newInProcessWorker(s, target), frontier, policy,
                  spawnFreshWorker, db, concolicBridge)

proc stormTripped*[T](o: Orchestrator[T]): bool =
  ## RFC-fuzzer-nextgen E-cleanup: true iff the steady-state respawn-storm
  ## breaker currently sees a full, non-diversifying crash-kind window. Only
  ## ever meaningful (can only ever be true) when `stormWindow > 0` and
  ## `stormBackoff == true` — in abort mode `run` raises instead of
  ## returning, so a caller wouldn't observe this flag at the trip moment.
  o.stormTripped

proc stormDiagnostic*[T](o: Orchestrator[T]): string =
  ## RFC-fuzzer-nextgen E-cleanup: the distinct diagnostic text set
  ## alongside `stormTripped` (also `RespawnStormError.msg` in abort mode).
  ## Empty when not tripped.
  o.stormDiagnostic

proc stormBackoffLevel*[T](o: Orchestrator[T]): int =
  ## RFC-fuzzer-nextgen E-cleanup: how many times `run` has observed the
  ## breaker tripped while in `stormBackoff` mode — a caller/driver's own
  ## signal to pace an increasing backoff between respawns. This layer
  ## never sleeps itself; it only counts.
  o.stormBackoffLevel

proc bootstrapTripped*[T](o: Orchestrator[T]): bool =
  ## RFC-fuzzer-nextgen E4a C2: true iff the bootstrap circuit-breaker's
  ## consecutive dead-before-first-read count has reached `bootstrapWindow`.
  ## `run` raises `BootstrapBreakerError` in the SAME call that trips this
  ## (there is no backoff mode), so a caller observes it via this accessor
  ## only after catching that exception off the SAME orchestrator, not by
  ## polling `run`'s return value.
  o.bootstrapBreaker.tripped

proc bootstrapDiagnostic*[T](o: Orchestrator[T]): string =
  ## RFC-fuzzer-nextgen E4a C2: the distinct "construction-not-reentrant"
  ## diagnostic set alongside `bootstrapTripped` (also
  ## `BootstrapBreakerError.msg`). Empty when not tripped.
  o.bootstrapBreaker.diagnostic

proc respawnCount*[T](o: Orchestrator[T]): int =
  ## RFC-fuzzer-nextgen S5a: how many times `run` has replaced the current
  ## `Worker` over this orchestrator's lifetime — `0` when `spawnFreshWorker`
  ## was never configured (recycling is then entirely inert).
  o.respawnCount

proc concolicYield*[T](o: Orchestrator[T]): ConcolicYield =
  ## RFC-fuzzer-nextgen S5b/R28: the campaign-cumulative concolic-yield
  ## tally — see `Orchestrator.concolicYield`'s doc.
  o.concolicYield

proc annotationViolations*[T](o: Orchestrator[T]): seq[AnnotationViolation] =
  ## RFC-0016 K8-0: the de-duplicated annotation violations the concolic
  ## bridge reported over this orchestrator's lifetime, in first-seen order.
  o.annotationViolations

proc recordAnnotationViolations[T](o: Orchestrator[T];
                                   found: seq[AnnotationViolation]) =
  ## RFC-0016 K8-0: fold one flip's violations into the campaign set.
  for av in found:
    var seen = false
    for have in o.annotationViolations:
      if have.pragma == av.pragma and have.kind == av.kind and
         have.callee == av.callee and have.site == av.site:
        seen = true
        break
    if not seen: o.annotationViolations.add av

proc undefinedFindings*[T](o: Orchestrator[T]): seq[ConcolicUndefined] =
  ## RFC-0016 K10a-concolic: the de-duplicated undefined-behaviour findings
  ## the concolic bridge reported over this orchestrator's lifetime, in
  ## first-seen order.
  o.undefinedFindings

proc recordUndefinedFindings[T](o: Orchestrator[T];
                                found: seq[ConcolicUndefined]) =
  ## RFC-0016 K10a-concolic: fold one flip's findings into the campaign set.
  for u in found:
    var seen = false
    for have in o.undefinedFindings:
      if have.kind == u.kind and have.site == u.site:
        seen = true
        break
    if not seen: o.undefinedFindings.add u

proc recordSpawnOutcome[T](o: Orchestrator[T]; obs: Observation[T];
                           firstSubmitSinceSpawn: bool) =
  ## RFC-fuzzer-nextgen R41: fold ONE worker submission's outcome into the
  ## bootstrap/storm breaker accounting — the shared fold `run` (below) uses
  ## for the campaign's live worker, and now ALSO `admit`'s re-verify spawn
  ## and `sampleReproduction`'s spawn (E-review finding: before this, only
  ## `run`'s call site fed the breakers, so a systematically broken worker
  ## environment reached ONLY through re-verify or reproduction sampling —
  ## both spawn fresh workers via the identical `o.spawnFreshWorker`
  ## callback — could under-trip both breakers). A caller passes
  ## `firstSubmitSinceSpawn = true` whenever `obs` is a freshly spawned
  ## worker's first (bootstrap-relevant) submit: always true for `admit`/
  ## `sampleReproduction`'s one-shot verification spawns, by construction;
  ## `run` computes it from `workerInputsServed`.
  ##
  ## Deliberately excludes `run`'s worker-RECYCLE bookkeeping
  ## (`workerInputsServed`/`respawnCount`/replacing `o.worker`): those track
  ## the CURRENT, long-lived worker's own lifecycle (S5a's doc), which a
  ## throwaway verification/reproduction spawn never becomes part of — it is
  ## submitted to once and discarded, never assigned to `o.worker`.
  let crashed = obs.verdict == vCrashed
  if firstSubmitSinceSpawn and o.policy.bootstrapWindow > 0:
    let deadBeforeFirstRead = crashed and obs.crash.isSome and
      obs.crash.get.kind in {ckSignal, ckExitCode, ckWinException}
    if deadBeforeFirstRead:
      recordDeadBeforeFirstRead(o.bootstrapBreaker)
      if o.bootstrapBreaker.tripped:
        raise newException(BootstrapBreakerError, o.bootstrapBreaker.diagnostic)
    else:
      recordFirstReadSucceeded(o.bootstrapBreaker)
  if crashed and o.policy.stormWindow > 0 and obs.crash.isSome:
    o.recentCrashKinds.add obs.crash.get.kind
    if o.recentCrashKinds.len > o.policy.stormWindow:
      o.recentCrashKinds = o.recentCrashKinds[1 .. ^1]
    if o.recentCrashKinds.len == o.policy.stormWindow:
      var nonDiversifying = true
      for k in o.recentCrashKinds:
        if k != o.recentCrashKinds[0]:
          nonDiversifying = false
          break
      if nonDiversifying:
        o.stormTripped = true
        o.stormDiagnostic = "respawn-storm: " & $o.policy.stormWindow &
          " consecutive " & $o.recentCrashKinds[0] &
          " crashes with no diversification (environment fault suspected, not a crash-finding campaign)"
        if o.policy.stormBackoff:
          inc o.stormBackoffLevel
        else:
          raise newException(RespawnStormError, o.stormDiagnostic)
      else:
        o.stormTripped = false
        o.stormDiagnostic = ""

proc run*[T](o: Orchestrator[T]; input: ChoiceSeq): Observation[T] =
  ## Execute `input` — a replayable `ChoiceSeq`, the Worker's currency
  ## (Appendix C) — on the orchestrator's CURRENT Worker. The
  ## execution-agnostic entry point the fuzz loop uses instead of replaying
  ## `input` itself and calling `target.run` directly. Generation-time
  ## rejection is already folded into `vRejected` by `worker.submit`, so
  ## callers only need the one `verdict == vRejected` check.
  ##
  ## RFC-fuzzer-nextgen E3a (C4): worker recycling. When `spawnFreshWorker`
  ## is configured, the current worker is retired (replaced via
  ## `spawnFreshWorker`) immediately after ANY `vCrashed` observation, or
  ## once it has served `recycleAfterInputs` inputs (if that count is > 0) —
  ## bounding the contamination window a long-lived worker can accumulate.
  ## `spawnFreshWorker == nil` (the default) leaves this proc's behavior
  ## byte-for-byte pre-E3a: the same worker serves every `run` call.
  ##
  ## RFC-fuzzer-nextgen E-cleanup: the steady-state respawn-storm breaker.
  ## Distinct from the E4a C2 BOOTSTRAP circuit-breaker below, which only
  ## catches dead-before-first-read — this one catches a worker that boots
  ## fine and then dies SYSTEMICALLY on every recycle. Every crash-triggered
  ## recycle's `CrashInfo.kind` slides into a `stormWindow`-sized window;
  ## once that window is full and every kind in it is IDENTICAL (not
  ## diversifying — an environment fault, not a productive crash-finding
  ## campaign, which has varied/new kinds), the breaker trips:
  ## `stormBackoff == false` (default) raises `RespawnStormError`;
  ## `stormBackoff == true` degrades instead — `run` keeps returning
  ## normally and the campaign continues, with `stormTripped`/
  ## `stormBackoffLevel` set for a caller/driver to pace its own respawn
  ## loop. `stormWindow == 0` (the default) leaves this whole block inert.
  ##
  ## RFC-fuzzer-nextgen E4a C2: the bootstrap circuit-breaker. Watches ONLY
  ## a freshly (re)spawned worker's FIRST submit since that spawn
  ## (`workerInputsServed == 0` on entry) — if that first submit comes back
  ## a genuine process death (`CrashInfo.kind` in `{ckSignal, ckExitCode,
  ## ckWinException}`; `ckException` means the worker was still alive to
  ## report, so it does NOT count), that spawn never got far enough to prove
  ## reconstruction works at all. `bootstrapWindow` consecutive such deaths
  ## raises `BootstrapBreakerError` (no backoff mode — always aborts); any
  ## first submit that DOES get answered (any verdict) resets the streak.
  ## `bootstrapWindow == 0` (the default) leaves this whole block inert.
  result = o.worker.submit(input)
  o.workerDbErrors.add result.symexDbErrors   # CR4-M1, R2-3
  o.workerFindings += result.symexFindingCount
  if o.spawnFreshWorker != nil:
    let firstSubmitSinceSpawn = o.workerInputsServed == 0
    inc o.workerInputsServed
    recordSpawnOutcome(o, result, firstSubmitSinceSpawn)
    let crashed = result.verdict == vCrashed
    let mustRecycle = crashed or
      (o.policy.recycleAfterInputs > 0 and o.workerInputsServed >= o.policy.recycleAfterInputs)
    if mustRecycle:
      o.worker = o.spawnFreshWorker()
      o.workerInputsServed = 0
      inc o.respawnCount   # RFC-fuzzer-nextgen S5a: the one recycle site

# --- .bin single-writer funnel (E3b C4) ---------------------------------------
#
# F-1 invariant (E0-findings): `directoryBasedDatabase(path)`'s constructor
# sweeps stray `.tmp.*` files on startup, so two CONCURRENT constructions
# against the same directory race on that sweep (one's in-flight tmp file can
# get deleted out from under it). The centralized orchestrator already
# implies a single long-lived handle — `db` above is constructed exactly
# once, by whoever builds the `Orchestrator` (never by a worker slot) — and
# these three procs are the ONLY sanctioned way anything downstream (a shrink
# job's `save`/`remove`/`saveSecondary`) touches `.bin`. Corpus writes never
# go through here: `saveCorpus`/`loadCorpus` are already single-writer via
# the corpus delta log (`db.nim`, E3b C1-C3), which is a different file
# entirely and was split out precisely so it never shares a rewrite target
# with `.bin`. What's left racing on `.bin` (primary+secondary) is >1 shrink
# slot RMW-ing it concurrently (E0-findings mandate item 4) — funneling every
# shrink write through this one already-constructed handle closes it the same
# way the corpus split closed race (a): one writer per file, no new lock.
#
# A zero-value `db` (every closure field `nil`, the default from
# `newOrchestrator`) makes all three of these silent no-ops — a caller that
# never opts in sees no behavior change.

proc dbErrors*[T](o: Orchestrator[T]): seq[string] =
  ## Wiring audit C-9. The `DbError`s this orchestrator's funnel and its
  ## campaign's corpus calls caught, oldest first (`FuzzReport.dbErrors`).
  o.dbErrors.entries

proc dbErrorsOmitted*[T](o: Orchestrator[T]): int =
  ## R2-3. The funnel errors `dbErrors` does not hold (repeats, over the cap).
  o.dbErrors.omitted

template guardDb[T](o: Orchestrator[T]; what: string; body: untyped) =
  ## Runs a database call; a `DbError` is recorded on `o` (named by `what`),
  ## never raised, so a failing backend cannot end a campaign or a job.
  try: body
  except DbError as e: o.dbErrors.add what & ": " & e.msg

proc requestSave*[T](o: Orchestrator[T]; testId: string; choices: ChoiceSeq;
                     maxEntries = 16) =
  ## A shrink job's `.bin` write, funneled through the orchestrator's one
  ## `db` handle instead of the caller constructing (or reaching for) its
  ## own `ExampleDatabase` on the shared directory. A `DbError` is recorded
  ## (`dbErrors`), not raised.
  if o.db.saveImpl != nil:
    guardDb(o, "save"): o.db.save(testId, choices, maxEntries)

proc requestRemove*[T](o: Orchestrator[T]; testId: string; choices: ChoiceSeq) =
  if o.db.removeImpl != nil:
    guardDb(o, "remove"): o.db.remove(testId, choices)

proc requestSaveSecondary*[T](o: Orchestrator[T]; testId: string;
                              entries: openArray[ScoredEntry]; maxEntries = 16) =
  if o.db.saveSecondaryImpl != nil:
    guardDb(o, "saveSecondary"):
      o.db.saveSecondary(testId, entries, maxEntries)

proc hasDb*[T](o: Orchestrator[T]): bool =
  ## Whether this orchestrator was constructed with a real `db` (vs. the
  ## zero-value default) — lets a caller tell "funnel is wired" from "no
  ## database configured" without probing closure fields itself.
  o.db.saveImpl != nil

proc reportFinding*[T](o: Orchestrator[T]; crash: CrashInfo): FindingId =
  ## RFC-fuzzer-nextgen E3a (C1): open (or return the existing) finding
  ## record for `crash.kind` — crash REPORTING is never gated by re-verify
  ## (§0 precondition 1): this is the un-gated "first observation" hook a
  ## caller (the fuzz loop, or `admit`'s re-verify path below) uses the
  ## moment it sees a crashing `Observation`, independent of whether that
  ## input ever earns a corpus slot. Dedup is by `CrashKind` — a second call
  ## for an already-open kind returns the SAME handle, `reportFinding` is
  ## idempotent per kind so a caller need not pre-check. The primary
  ## `CrashInfo` is fixed at open time and NEVER rewritten afterward (round-2
  ## depth fix: the first report is immutable) — a later divergent kind is
  ## recorded via `recordDivergentReproduction` instead, never by mutating
  ## `primary`. Seeds `reproTotal`/`reproHits` at 1/1: the observation that
  ## opened the finding IS its first successful reproduction sample, so a
  ## freshly opened finding's `reproRate` reads `1.0` ("always") until a
  ## flaky `sampleReproduction` call lowers it.
  if crash.kind in o.findingByKind:
    return o.findingByKind[crash.kind]
  let id = FindingId(o.findings.len)
  o.findings.add FindingRecord[T](id: id, primary: crash, reproHits: 1, reproTotal: 1)
  o.findingByKind[crash.kind] = id
  id

proc recordDivergentReproduction*[T](o: Orchestrator[T]; id: FindingId; variant: CrashInfo) =
  ## RFC-fuzzer-nextgen E3a (C1/C2): record a re-verify or reproRate-sample
  ## observation whose `CrashInfo.kind` differs from the finding's immutable
  ## `primary` — never overwrites `primary` (round-2 depth fix), and is
  ## idempotent per distinct variant kind (round-3: the dedup index is a SET
  ## of observed variants, not a growing duplicate log).
  let rec = o.findings[int(id)]
  for v in rec.variants:
    if v.kind == variant.kind: return
  rec.variants.add variant

proc reproRate*[T](o: Orchestrator[T]; id: FindingId): float =
  ## RFC-fuzzer-nextgen E3a (C1) / Appendix C: N/M bounded reproduction
  ## sample rate for a finding; `1.0` == always reproduced. A finding with no
  ## samples at all (`reproTotal == 0`; unreachable via `reportFinding`,
  ## which always seeds 1/1, but defensive) reads `1.0`.
  let rec = o.findings[int(id)]
  if rec.reproTotal == 0: return 1.0
  rec.reproHits.float / rec.reproTotal.float

proc divergentReproduction*[T](o: Orchestrator[T]; id: FindingId): seq[CrashInfo] =
  ## RFC-fuzzer-nextgen E3a (C1) / Appendix C: the observed variant
  ## `CrashInfo` set for a finding — empty until a re-verify or reproRate
  ## sample diverges from the primary kind.
  o.findings[int(id)].variants

proc sampleReproduction*[T](o: Orchestrator[T]; id: FindingId; input: ChoiceSeq): bool =
  ## RFC-fuzzer-nextgen E3a (C1/C3) / Appendix C precondition-1 (round-2
  ## depth fix): one bounded, off-the-hot-path reproduction sample — spawns a
  ## FRESH worker (never the campaign's live worker), re-executes `input`,
  ## and folds the outcome into the finding's N/M `reproRate`. This is a
  ## DISTINCT mechanism from `admit`'s admission re-verify (C2): "N-of-M
  ## fresh replays is not a by-product of the single admission re-verify; it
  ## is an explicit sampler" (RFC §0). Bounded two ways: `reproSamples` caps
  ## M PER FINDING, and every spawn also draws from the orchestrator's
  ## shared `reVerifyBudget` slot count — the same bounded resource
  ## admission re-verify draws from (both are "spawn one fresh worker to
  ## verify," and a single-threaded orchestrator has exactly one budget to
  ## share). RFC-fuzzer-nextgen R41: the spawn's outcome also feeds the
  ## bootstrap/storm breaker accounting (`recordSpawnOutcome`, shared with
  ## `run`/`admit`) — opt-in via `policy.bootstrapWindow`/`stormWindow`, so
  ## this can raise `BootstrapBreakerError`/`RespawnStormError` when either
  ## is configured and trips. Returns `false` (a no-op — never blocks or
  ## stalls) when the finding id is unknown, `M` is already reached,
  ## `spawnFreshWorker` isn't configured, or the shared budget is exhausted.
  if int(id) < 0 or int(id) >= o.findings.len: return false
  let rec = o.findings[int(id)]
  if rec.reproTotal >= o.policy.reproSamples: return false
  if o.spawnFreshWorker == nil: return false
  if o.policy.reVerifyBudget <= 0: return false
  dec o.policy.reVerifyBudget
  let w = o.spawnFreshWorker()
  let obs = w.submit(input)
  # RFC-fuzzer-nextgen R41: this spawn's one submit feeds the SAME
  # bootstrap/storm breaker accounting `run` uses for the live worker — see
  # `recordSpawnOutcome`'s doc. Always `firstSubmitSinceSpawn = true`: `w`
  # is a fresh, one-shot worker, never reused.
  recordSpawnOutcome(o, obs, firstSubmitSinceSpawn = true)
  inc rec.reproTotal
  if obs.crash.isSome and obs.crash.get.kind == rec.primary.kind:
    inc rec.reproHits
  elif obs.crash.isSome:
    recordDivergentReproduction(o, id, obs.crash.get)
  true

proc admit*[T](o: Orchestrator[T]; input: ChoiceSeq; candidate: Observation[T];
               provenance = pvMutation): AdmitResult =
  ## RFC-fuzzer-nextgen E1 (C3) / E3a (C2): admission decision for `input`.
  ##
  ## Default (`reVerify == false`, or no `spawnFreshWorker` configured): a
  ## direct in-memory frontier fold over the CANDIDATE's own coverage —
  ## byte-for-byte the E1/E2 behavior, so `fuzz()` and every existing caller
  ## that doesn't opt in are unchanged.
  ##
  ## Opted in (`reVerify == true` AND `spawnFreshWorker` set): re-verify
  ## GATES ADMISSION, never REPORTING (RFC §0 precondition 1) — a crash is
  ## already reported by the caller off the CANDIDATE observation the moment
  ## it's seen, independent of this call's outcome. This proc only decides
  ## whether `input` earns a corpus/frontier slot, and that decision is
  ## AUTHORITATIVE from a freshly spawned worker's re-execution of `input`
  ## (§0 precondition 2) — a contaminated candidate that claimed
  ## `vInteresting`/new coverage is silently discarded here if the fresh
  ## worker doesn't confirm it. The candidate's own coverage is used ONLY as
  ## a cheap pre-filter (`score`, non-mutating) so an ordinary, boring run
  ## never pays for a fresh spawn. A kind-mismatch between the candidate's
  ## crash and the fresh re-verify's is recorded as a `divergentReproduction`
  ## variant on the finding, never overwriting the immutable primary
  ## (`reportFinding`/`recordDivergentReproduction`, round-2 depth fix).
  ##
  ## `provenance` (RFC-fuzzer-nextgen G3): which mechanism produced `input`
  ## — defaults to `pvMutation` (byte-for-byte unchanged for every existing
  ## caller); the concolic bridge (`tryConcolicBridge`) passes `pvConcolic`
  ## so a re-verified concolic seed's `AdmitResult`/corpus entry carries
  ## that attribution through to the SAME frontier-fold/energy machinery
  ## every other admission uses.
  if not o.policy.reVerify or o.spawnFreshWorker == nil:
    let a = o.frontier[].admit(candidate.coverage)
    return AdmitResult(admitted: a.interesting, findingId: none(FindingId), provenance: provenance)
  let candidateLooksInteresting =
    score(o.frontier[], candidate.coverage) > 0 or
    candidate.verdict in {vInteresting, vTimedOut, vCrashed}
  if not candidateLooksInteresting:
    return AdmitResult(admitted: false, findingId: none(FindingId), provenance: provenance)
  if o.policy.reVerifyBudget <= 0:
    # Bounded slot budget exhausted (round-3): never stall on an unbounded
    # spawn queue — degrade to the cheap direct fold instead.
    let a = o.frontier[].admit(candidate.coverage)
    return AdmitResult(admitted: a.interesting, findingId: none(FindingId), provenance: provenance)
  dec o.policy.reVerifyBudget
  let freshWorker = o.spawnFreshWorker()
  let freshObs = freshWorker.submit(input)
  # RFC-fuzzer-nextgen R41: this spawn's one submit feeds the SAME
  # bootstrap/storm breaker accounting `run` uses for the live worker — see
  # `recordSpawnOutcome`'s doc. Always `firstSubmitSinceSpawn = true`:
  # `freshWorker` is a fresh, one-shot worker, never reused. May raise
  # `BootstrapBreakerError`/`RespawnStormError` if that breaker is
  # configured (`policy.bootstrapWindow`/`stormWindow` > 0) and trips here —
  # both are opt-in, so `admit` stays exception-free under every setting
  # this cycle predates.
  recordSpawnOutcome(o, freshObs, firstSubmitSinceSpawn = true)
  # The fresh observation is authoritative for everything persisted — the
  # candidate's coverage is NEVER folded into the frontier on this path.
  let a = o.frontier[].admit(freshObs.coverage)
  var findingId = none(FindingId)
  if candidate.crash.isSome:
    let fid = reportFinding(o, candidate.crash.get)
    findingId = some(fid)
    if freshObs.crash.isSome and freshObs.crash.get.kind != candidate.crash.get.kind:
      recordDivergentReproduction(o, fid, freshObs.crash.get)
  AdmitResult(admitted: a.interesting, findingId: findingId, provenance: provenance)

const concolicRetainedSeedCap* = 16
  ## RFC-0016 HRV-13e item 4. The most seeds one campaign keeps for a flip
  ## that reached a new path without new coverage.

proc concolicSeedsRetained*[T](o: Orchestrator[T]): int =
  ## How many flips this campaign kept as seeds without a coverage gain.
  o.concolicPaths.len

proc retentionConfirmed[T](o: Orchestrator[T]; input: ChoiceSeq;
                           candidate: Observation[T]): bool =
  ## RFC-0016 HRV-13e item 4. Retention honors the re-verify policy `admit`
  ## applies: with `reVerify` on, a fresh worker must replay `input` to the
  ## coverage the candidate claimed (retention has no coverage gain for the
  ## fold to confirm, so reproduction is the check). A budget-exhausted
  ## campaign degrades to the candidate's own observation, as `admit` does.
  if not o.policy.reVerify or o.spawnFreshWorker == nil: return true
  if o.policy.reVerifyBudget <= 0: return true
  dec o.policy.reVerifyBudget
  let freshObs = o.spawnFreshWorker().submit(input)
  recordSpawnOutcome(o, freshObs, firstSubmitSinceSpawn = true)
  freshObs.verdict != vRejected and
    freshObs.coverage.counters == candidate.coverage.counters

proc tryConcolicBridge*[T](o: Orchestrator[T]; trace: ChoiceSeq
                           ): tuple[ar: AdmitResult, choices: ChoiceSeq, obs: Observation[T],
                                    retained: bool] =
  ## RFC-fuzzer-nextgen G3 (deliverables 2/3): on a shared-frontier stall,
  ## hand `trace` — a border corpus entry the caller selected — to the
  ## call-site's concolic bridge, admitting the first materialized seed
  ## that earns a corpus slot.
  ##
  ## Inert (returns a not-admitted `AdmitResult` without ever touching the
  ## bridge or the frontier) unless BOTH `concolicBridge` is configured
  ## AND `stallRounds > 0` AND the shared frontier is currently stalled
  ## (`CoverageFrontier.stalled`, reading the ONE orchestrator-wide
  ## `FrontierStats` — never a per-worker view, per G3's round-2 depth
  ## fix). This is the "select a border input, invoke the bridge, feed
  ## results back through re-verification into the corpus" mechanism
  ## (RFC §G-concolic step order): the walker's own trace identifies which
  ## recorded branch to flip, not the frontier/coverage map (bitmap
  ## collisions have no adjacency concept) — so this tries a bounded
  ## sequence of recorded branch-trace indices (0, 1, 2, ..., up to
  ## `concolicMaxBranchAttempts`, mirroring G2's own bounded-attempt
  ## philosophy) and takes the first one whose materialized seed
  ## RE-VERIFIES as admissible.
  ##
  ## Every admitted seed is fed through the EXACT SAME `orchestrator.run`
  ## + `admit(..., provenance = pvConcolic)` path a mutation-admitted
  ## candidate uses — so it earns real S1 Entropic energy the moment its
  ## caller folds it into the corpus bookkeeping the same way (no separate
  ## G3b placeholder-energy path exists to need rewiring later).
  ##
  ## R28: every attempt's admission outcome is also recorded
  ## (`recordAdmitOutcome`) — `caoRejectedAtReplay` when the materialized
  ## seed's own replay rejects it (never reaches `admit`), `caoAdmitted` on
  ## the winning attempt, and `caoSupersededByRace` for a solved,
  ## cleanly-replayed seed that STILL earns no corpus slot: `admit`'s
  ## `interesting` fold says no, which — since this attempt was only ever
  ## reached because the frontier looked stalled — means some other
  ## admission (ordinary mutation, or an earlier concolic attempt this same
  ## call or an earlier stall round) already covers whatever this seed
  ## covers. Without this bucket that non-admission is indistinguishable
  ## from "the solver is bad here," which is precisely the ambiguity R28
  ## closes.
  result.ar = AdmitResult(admitted: false, findingId: none(FindingId), provenance: pvConcolic)
  if o.concolicBridge == nil or o.policy.stallRounds <= 0: return
  if not stalled(o.frontier[], o.policy.stallRounds): return
  var lastAttempt = false
  for branchIdx in 0 ..< o.policy.concolicMaxBranchAttempts:
    # RFC-0016 FX-13d: the previous attempt reported no later decision on
    # this trace, so every remaining index is `cfoUnmodelable`; each would
    # still re-collect the whole trace (a campaign over a two-decision
    # property spent three quarters of its collects there).
    if lastAttempt: break
    let bridged = o.concolicBridge(trace, branchIdx)
    lastAttempt = bridged.flip.noLaterDecision
    # RFC-fuzzer-nextgen S5b/R28: accumulate EVERY attempt's yield tally
    # here — the one site `tryConcolicBridge` already calls the bridge —
    # whether or not this attempt goes on to solve/admit, so
    # `CampaignStats.concolicYield` answers "how is the solver doing"
    # independent of admission outcome.
    # RFC-0016 HRV-13h, HRV-114ab6: every claim is native-confirmed, so the native run comes
    # BEFORE the fold. A solved seed the native run rejects (`filter`/`assume`
    # discarding it) never took the arm the solver aimed at, whatever the
    # walker's re-collect says: demote `ccoIntendedCovered` to
    # `ccoUnrelatedCoverage` in the flip's own counters, before the fold and
    # before retention. Every other count (outcomes, admission) is unchanged.
    var flip = bridged.flip
    let solved = flip.outcome in {cfoSolvedExact, cfoSolvedOptimistic} and
                 flip.materialized.len > 0
    var obs: Observation[T]
    if solved:
      captureNativeValue = true
      try: obs = o.run(flip.materialized)
      finally: captureNativeValue = false
      # HRV-114ab6: the claim needs the native run's own evidence. The walker's
      # re-collect reads the seed through the same layout the solve used, so
      # a layout that misstates how the strategy turns draws into a value (a
      # `map` assisted as its source, a `var` reassigned after its
      # initializer) confirms itself there. The value the native run handed
      # the property must BE the value the binding stated for the seed;
      # immutability makes a binding stable, not its layout correct. No
      # stated value, no native value, or a different value is no claim.
      # Slice 114ab6r: judged over the cells the solve bound exactly; an
      # assumed component's cell is never evidence (`boundEvidenced`).
      # Slice 114ab8: the value is evidence about the INPUT, not the BRANCH.
      # A walker model of the condition that is wrong while the binding is
      # right hands the property the bound value and runs the other arm, so
      # a claim on a `{.cover.}`-instrumented arm also needs that arm's own
      # native edge counter hit in this run. An uninstrumented arm
      # (`aimedEdge == -1`) has no native ground truth; value evidence stands.
      let aimedHit = flip.aimedEdge < 0 or
                     (flip.aimedEdge < obs.coverage.counters.len and
                      obs.coverage.counters[flip.aimedEdge] > 0'u8)
      let confirmed = flip.boundKnown and obs.nativeValue.isSome and
                      boundEvidenced(flip.boundValue, flip.boundAssumed,
                                     obs.nativeValue.get) and aimedHit
      if (obs.verdict == vRejected or not confirmed) and
         flip.coverage == ccoIntendedCovered:
        flip.coverage = ccoUnrelatedCoverage
        dec flip.flipCounters.byCoverage[ccoIntendedCovered]
        inc flip.flipCounters.byCoverage[ccoUnrelatedCoverage]
    foldFlipResult(o.concolicYield, flip, bridged.construct)
    recordAnnotationViolations(o, flip.annotationViolations)
    recordUndefinedFindings(o, flip.undefinedReached)
    if not solved: continue
    if obs.verdict == vRejected:
      recordAdmitOutcome(o.concolicYield, caoRejectedAtReplay, bridged.construct)
      continue
    let ar = admit(o, bridged.flip.materialized, obs, provenance = pvConcolic)
    if ar.admitted:
      recordAdmitOutcome(o.concolicYield, caoAdmitted, bridged.construct)
      return (ar: ar, choices: bridged.flip.materialized, obs: obs, retained: false)
    else:
      recordAdmitOutcome(o.concolicYield, caoSupersededByRace, bridged.construct)
      # RFC-0016 HRV-13e item 4. A solver-only decision's flip takes the arm
      # the campaign had never taken, yet an arm that adds no coverage (the
      # gate is the next decision: `p[0] == 77777 and p[1] == 33333` flips
      # the first, and only the second reaches the gate) would be dropped,
      # and the second decision would never be offered a trace that passes
      # the first. Generational search (SAGE: every child of an expansion is
      # kept, ranked by gain) and path-novelty retention (KLEE keeps a test
      # per distinct path; Driller imports a solved input only if its path
      # is new) agree on the criterion used here: a flip the solver verified
      # (`ccoIntendedCovered`: the replay took the other arm at the target)
      # whose path no retained flip has taken. SAGE's unbounded worklist is
      # bounded by `concolicRetainedSeedCap`, so the corpus cannot grow
      # without limit; a flip whose seed already earned a slot never gets
      # here, and a seed whose replay was rejected never gets here either.
      #
      # Retention is its own outcome: `ar` stays the admission verdict (not
      # admitted, superseded-by-race above) and `retained` carries the keep.
      #
      # HRV-114ab6: a solved seed whose native run is a finding (a generator
      # crash raises before the property sees a value, so it has no native
      # evidence and is no claim) is kept all the same: the finding is the
      # evidence, and the caller records it from the retained observation.
      if (flip.coverage == ccoIntendedCovered or obs.verdict == vInteresting) and
         o.concolicPaths.len < concolicRetainedSeedCap and
         bridged.flip.replayPath notin o.concolicPaths and
         retentionConfirmed(o, bridged.flip.materialized, obs):
        o.concolicPaths.add bridged.flip.replayPath
        recordAdmitOutcome(o.concolicYield, caoRetained, bridged.construct)
        return (ar: ar, choices: bridged.flip.materialized, obs: obs, retained: true)

proc coverageFingerprint*(c: Coverage): string =
  ## A stable key over the SET of covered slots — the default `crashKey` (D11): two
  ## crashes reaching the same novel edges are likely one bug.
  var h = 2166136261'u32
  for i in 0 ..< c.counters.len:
    if c.counters[i] > 0'u8:
      h = (h xor uint32(i and 0xffff)) * 16777619'u32
      h = (h xor uint32((i shr 16) and 0xffff)) * 16777619'u32
  $h

proc defaultCrashKey(cov: Coverage; message: string): string =
  ## Crash identity (FUZZ_PLAN 6a) when the user supplies no `crashKey`: the
  ## coverage edge-set fingerprint plus the message. The message carries the
  ## crash signal/exit for external targets and the exception text in-process, so
  ## two genuinely different bugs at the same site (or with no coverage at all)
  ## still separate. Keyed on observable behavior, not input bytes → shrinker-safe.
  coverageFingerprint(cov) & "\x00" & message

proc defaultCrashKey(cov: Coverage; message: string; crash: Option[CrashInfo]): string =
  ## RFC-fuzzer-nextgen E1 (C1): the loop-internal default key, folding
  ## `crash.kind` in on top of `defaultCrashKey(cov, message)` so two crashes
  ## with the same coverage+message but a different `CrashKind` (e.g. a
  ## `ckSignal` and a `ckExitCode` that happen to render the same message)
  ## don't collide. Additive-only: an `Observation` with no `crash` (every
  ## pre-C1 caller, and any stub `Target` that never sets the field) produces
  ## the EXACT same string as the two-argument overload above, so existing
  ## `crashKey`/dedup pins (`tfuzzdedup`, `tfuzzstopcrash`) are untouched. The
  ## user-facing `FuzzSettings.crashKey` override keeps the plain
  ## `(cov, message)` signature — this overload is internal, used only when
  ## no override is supplied.
  result = defaultCrashKey(cov, message)
  if crash.isSome:
    result.add "\x00" & $crash.get.kind

# RFC-fuzzer-nextgen R27: the energy-weighted parent-selection formula that
# used to live here as `energyWeightedIndex` now lives on `FuzzCorpusStore`
# (fuzzcorpus.nim, `pickParent`) — same formula, verbatim — since the corpus
# store is what owns the per-entry `energy` array it reads.

const
  defaultCullCadence* = 50
    ## RFC-fuzzer-nextgen S4: `FuzzSettings.cullCadence`'s "0 -> default"
    ## resolution, mirroring `corpusLimit`'s "0 -> 256" convention.

proc favoredIndices*(coveredSlots: seq[seq[int]]; sizeChoices: seq[int];
                     execNanos: seq[int64]; stats: FrontierStats): seq[bool] =
  ## RFC-fuzzer-nextgen S4 (deliverable 1): the periodic in-campaign
  ## favored-set/domination test, AFL-style — promotes `minimalCovering`'s
  ## one-shot end-of-run greedy set cover to something the live loop can
  ## afford to run every `cullCadence` iterations, and (unlike
  ## `minimalCovering`'s plain max-gain greedy) explicitly prefers
  ## smaller/faster/rarer-edge entries via S1's own `entropicEnergy`, per
  ## the RFC's "using S1 rarity/size" instruction.
  ##
  ## For every covered slot (index into `coveredSlots[i]`), the covering
  ## entry with the HIGHEST `entropicEnergy` becomes that slot's CHAMPION
  ## (ties break to the lowest index — deterministic). `result[i]` is the
  ## union-membership test: true iff entry `i` is champion for at least one
  ## slot. An entry that is champion for NO slot is DOMINATED — every edge
  ## it covers is also covered, at least as well (by this same energy
  ## metric), by some favored entry, so it contributes nothing unique to
  ## the corpus's coverage (the RFC's domination test verbatim) — this is
  ## the "cull" decision; the caller removes `false` entries.
  ##
  ## An entry that covers a slot NO OTHER entry covers is, by construction,
  ## the ONLY candidate for that slot and therefore always its champion —
  ## a unique-edge entry can never be dominated. An entry covering nothing
  ## (an unrun seed, empty `coveredSlots[i]`) is never a champion of
  ## anything and is always excluded, same as `minimalCovering`.
  let n = coveredSlots.len
  result = newSeq[bool](n)
  if n == 0: return
  var champion = initTable[int, int]()        # slot -> current best entry idx
  var championEnergy = initTable[int, float]() # slot -> that entry's energy
  for i in 0 ..< n:
    let nanos = if i < execNanos.len: execNanos[i] else: 0'i64
    let size = if i < sizeChoices.len: sizeChoices[i] else: 0
    let e = entropicEnergy(coveredSlots[i], stats, size, nanos)
    for slot in coveredSlots[i]:
      if slot notin championEnergy or e > championEnergy[slot]:
        championEnergy[slot] = e
        champion[slot] = i
  for slot, idx in champion:
    result[idx] = true

proc minimalCovering*(entries: seq[seq[ChoiceNode]]; covs: seq[Coverage]): seq[seq[ChoiceNode]] =
  ## Greedy set cover (6c corpus minimization): the fewest entries whose covered
  ## edges still union to the whole corpus's edge set. Entries covering nothing
  ## (e.g. unrun seeds) drop out. Deterministic: ties break to the lowest index.
  ##
  ## F3 (RFC-chapulin-hardening): exported so callers can minimize an external
  ## corpus offline (entry choice-IRs + their observed `Coverage`) without
  ## driving a full `fuzz` run — the same greedy set-cover the in-loop
  ## `minimizeCorpus` path uses.
  var remaining = initHashSet[int]()
  for c in covs:
    for i in 0 ..< c.counters.len:
      if c.counters[i] > 0'u8: remaining.incl i
  var used = newSeq[bool](entries.len)
  while remaining.len > 0:
    var best = -1
    var bestGain = 0
    for k in 0 ..< entries.len:
      if used[k]: continue
      var gain = 0
      for i in 0 ..< covs[k].counters.len:
        if covs[k].counters[i] > 0'u8 and i in remaining: inc gain
      if gain > bestGain: bestGain = gain; best = k
    if best < 0: break
    used[best] = true
    result.add entries[best]
    for i in 0 ..< covs[best].counters.len:
      if covs[best].counters[i] > 0'u8: remaining.excl i

proc fuzzCorpusKey*(persistKey, targetId: string): string =
  ## The `ExampleDatabase` testId the fuzz loop persists its corpus under (6b):
  ## the campaign `persistKey` folded with the target's `targetId`. A changed
  ## binary carries a new `targetId`, so it misses the stale corpus and re-keys
  ## cleanly. Public so a caller can pre-seed (or inspect) the persisted corpus.
  ##
  ## Post-0.3.0 (chapulin soakrunner finding): an EMPTY `targetId` — what the
  ## in-process `fuzzWith` path always produces (its frontier is constructed
  ## without one) — used to yield the dangling-separator key
  ## `"<persistKey>#"`, which the directory backend's `safeKey` escapes into
  ## a SURPRISE SIBLING FILE (`…%23.bin`) instead of the persistKey's own
  ## corpus section. This was a load-bearing reason chapulin hand-rolled its
  ## `.soak-corpus` persistence. An empty `targetId` now folds to the bare
  ## `persistKey`, so the corpus lands in the SAME testId file's dedicated
  ## (never-pruned, F1) corpus section — safely co-resident with a
  ## `fuzzProperty` regression channel of the same name. The resume path
  ## reads the legacy dangling key once (see `fuzz`) so an existing
  ## campaign's corpus migrates instead of being orphaned.
  if targetId.len == 0: persistKey
  else: persistKey & "#" & targetId

const
  processIsolationBootstrapWindow = 3
    ## RFC-fuzzer-nextgen E-review: `OrchestratorPolicy.bootstrapWindow` when
    ## `FuzzSettings.processIsolation` is on. Three consecutive dead-
    ## before-first-read spawns is enough to distinguish "this exact
    ## capture is fundamentally unreentrant" (the fault
    ## `BootstrapBreakerError` exists to catch — see its doc) from an
    ## unlucky one-off (a transient fork/exec hiccup), without burning an
    ## unbounded number of real process spawns on a genuinely broken
    ## capture before giving up. Nonzero on purpose: a `0` here would
    ## leave the breaker merely REACHABLE (a caller could pass one in
    ## directly, as the bare `Orchestrator` tests already do) rather than
    ## LIVE the moment `processIsolation` is on, which is the whole point
    ## of wiring it here instead of leaving it to yet another knob nobody
    ## sets.
  processIsolationStormWindow = 5
    ## RFC-fuzzer-nextgen E-review: `OrchestratorPolicy.stormWindow` when
    ## `FuzzSettings.processIsolation` is on — the sibling steady-state
    ## breaker (a worker that boots fine and then dies the SAME way on
    ## every recycle). Also named in the review's consequences list
    ## (`CampaignStats.stormTripped` "structurally always false" through
    ## every `fuzz`/`fuzzWith` entry point) alongside `respawnCount`, so
    ## closing this finding means giving it a live, non-zero window too,
    ## not just the two knobs the review's own fix-list named explicitly.
    ## Paired with `stormBackoff = true` below: a caller that opts into
    ## process isolation should not have an ordinary campaign die outright
    ## the moment its environment is flaky — it degrades and keeps
    ## reporting via `CampaignStats` instead, matching Track E's
    ## resilience mandate ("crash-isolated," not "abort-on-first-storm").
  processIsolationRecycleAfterInputs = 256
    ## RFC-fuzzer-nextgen E-review: `OrchestratorPolicy.recycleAfterInputs` when
    ## `FuzzSettings.processIsolation` is on. `newProcessWorker` already
    ## spawns a genuinely fresh OS PROCESS on every single submit (E2a's
    ## shipped N=1 policy) — the `Worker[T]` OBJECT this recycles on top of
    ## that is a thin wrapper, cheap to replace, so this is not a resource-
    ## exhaustion bound (there is none to hit at this layer). It exists so
    ## `CampaignStats.respawnCount` keeps moving over any campaign long
    ## enough to matter WITHOUT relying on a crash ever happening (an
    ## all-`vOk` campaign would otherwise never touch `spawnFreshWorker` at
    ## all) — 256 mirrors `corpusLimit`'s own default magnitude elsewhere
    ## in this file, chosen for the same reason: frequent enough to be
    ## live, infrequent enough not to add a second timescale a caller has
    ## to reason about.

proc fuzz*[T](s: Strategy[T]; target: Target[T]; frontier: var CoverageFrontier;
              settings: FuzzSettings; assist: ConcolicAssist = ConcolicAssist();
              spawnFreshWorker: proc(): Worker[T] {.closure.} = nil): FuzzReport =
  ## CR4-M1: the campaign owns an engine frame, and each in-process execution
  ## runs in its own frame nested in it. So `note`, `target` and `event` are
  ## accepted in a fuzz property and last one execution; a symex finding or
  ## DB error the execution makes reaches the report (`symexFindings`,
  ## `dbErrors`).
  ##
  ## The coverage-guided fuzz loop, generalized over an arbitrary `Target` and a
  ## `CoverageFrontier` (FUZZ_PLAN D10). The corpus is choice-IR; each iteration
  ## mutates a parent, replays it to a value (split from the run, so any `Target`
  ## can execute it), runs the target, ADMITS the input iff its coverage raised a
  ## new edge bucket, and retains `vInteresting` findings. `fuzzWith*` is this loop
  ## with `inProcessTarget`; `externalTarget` (Phase 5) drives a child process.
  ## The `target`/`frontier` signature is UNCHANGED (RFC-fuzzer-nextgen E1
  ## C3): internally the loop builds a single-worker `Orchestrator` — owning
  ## an in-process `Worker` over `(s, target)` — and drives execution/
  ## admission through it, so it never touches `target` or `frontier`
  ## directly below this point — but no caller sees that seam.
  ##
  ## `assist` (RFC-z3-optional, default the zero value): the concolic
  ## assist — a bridge plus the activation policy that fires it, as one
  ## value. See `ConcolicAssist`. Build it with `nelli/concolic`'s
  ## `concolicAssist(strat, prop)`, or reach for `fuzzConcolic`, which
  ## names the strategy and property once and is the documented default
  ## form. The zero value means "no assist" and is byte-for-byte the
  ## pre-Track-G loop.
  ##
  ## Resolution rule: assist present ⇒ assist active. A non-nil
  ## `assist.bridge` with `stallRounds <= 0` resolves to `1` here rather
  ## than being inert; a policy with no bridge raises
  ## `ConcolicAssistError` before the campaign starts.
  ##
  ## `spawnFreshWorker` (RFC-fuzzer-nextgen E-review, default `nil`): the
  ## process-isolation worker constructor — see `FuzzSettings.
  ## processIsolation`'s doc for the full contract. `fuzz(...)`
  ## (fuzzmacro.nim) is the only caller that ever supplies a REAL one (built
  ## from `newProcessWorker` over the same call-site id its worker-mode
  ## registration already uses) — mirrors `assist`'s own "only a
  ## construction-capturing macro can build one for real" convention
  ## immediately above. Threaded
  ## into the `Orchestrator` ONLY when `settings.executor.processIsolation` is `true`
  ## (see below): a caller that leaves `processIsolation` at its default
  ## `false` sees byte-for-byte unchanged behavior regardless of whether it
  ## also happens to pass a `spawnFreshWorker` — this parameter exists so the
  ## macro has a stable seam to pass one through, not as an independent
  ## opt-in of its own.
  if settings.executor.processIsolation and spawnFreshWorker == nil:
    raise newException(ProcessIsolationError,
      "FuzzSettings.processIsolation requires the fuzz(...) macro: an " &
      "arbitrary proc(x: T) closure (as fuzzWith supplies, or a direct " &
      "fuzz*[T] call made without a spawnFreshWorker) cannot be " &
      "reconstructed from scratch in a freshly spawned worker process -- " &
      "call the property through fuzz(strategyExpr, propExpr, settings) " &
      "instead, which captures the construction expressions worker " &
      "re-entry needs")
  # RFC-z3-optional: resolve the activation policy (and raise
  # `ConcolicAssistError` for a bridge-less policy) before the campaign
  # starts — see `resolveAssist`'s doc for the rule. Must run before
  # `initialWorker`/`newOrchestrator` below, so a raise never leaves a
  # worker/orchestrator constructed.
  let resolvedAssist = resolveAssist(assist)
  # RFC-fuzzer-nextgen E1 (C3, corrected in the stage-1 follow-up): the loop
  # is rerouted through a single-worker `Orchestrator`, whose `Worker` is the
  # load-bearing execution seam — `orchestrator.run` now takes the `ChoiceSeq`
  # directly (the Worker's currency per Appendix C) and does the
  # replay-to-value + target.run internally, instead of the loop generating a
  # value itself and handing it to `target.run`. `orchestrator` wraps the
  # exact `s`/`target`/`frontier` this call was given, so behavior (including
  # what the caller reads back via `frontier.coveredEdges`) is unchanged.
  #
  # RFC-fuzzer-nextgen E-review: when `processIsolation` is on, the INITIAL
  # worker must ALSO be a process worker (via `spawnFreshWorker()`), not
  # `newInProcessWorker(s, target)` — otherwise the very first submit would
  # still run in-process, only later ones (after a recycle) would isolate.
  # `target` itself goes entirely unused at runtime on this path (every
  # submit is routed through `spawnFreshWorker`'s `Worker`, never
  # `target.run` directly — matching the E1 note above); it stays a required
  # parameter purely to carry `T` and preserve one signature for both modes.
  let isolated = settings.executor.processIsolation
  var campaignDbErrors: ErrorLog   # R2-3
  let initialWorker =
    if isolated: spawnFreshWorker()
    else:
      # CR4-M1: each in-process execution runs in its own frame, nested in
      # the campaign's. Popping it merges its findings and DB errors up and
      # drops its `note`/`target`/`event` state, so the campaign frame holds
      # only what the report reads however many executions run. (An isolated
      # child gets the same from `dispatchOwned`.)
      newInProcessWorker(s, Target[T](run: proc(x: T): Observation[T] =
        pushEngineFrame()
        try: target.run(x)
        finally:
          popEngineFrame()
          # R2-3: the pop merged this execution's errors into the campaign
          # frame; move them to the bounded log so the frame stays empty.
          campaignDbErrors.add engineStack[^1].dbErrors
          engineStack[^1].dbErrors.setLen 0))
  let orchestrator = newOrchestrator(initialWorker, frontier,
    policy = OrchestratorPolicy(
      bootstrapWindow: (if isolated: processIsolationBootstrapWindow else: 0),
      recycleAfterInputs: (if isolated: processIsolationRecycleAfterInputs else: 0),
      stormWindow: (if isolated: processIsolationStormWindow else: 0),
      stormBackoff: isolated,
      # RFC-z3-optional: the resolved policy from `resolveAssist` above.
      stallRounds: resolvedAssist.stallRounds,
      concolicMaxBranchAttempts: resolvedAssist.maxBranchAttempts),
    spawnFreshWorker = (if isolated: spawnFreshWorker else: nil),
    concolicBridge = assist.bridge)
  let droppedBefore = droppedSymexFindings()     # wiring audit C-9
  let droppedDbBefore = droppedSymexDbErrors()
  # CR4-M1: the campaign owns what its property executions produce, as a
  # `forAll` run owns its own. The frame is popped just before the report is filled
  # (and on any exit path by the defer).
  pushEngineFrame()
  var frameOpen = true
  defer:
    if frameOpen: popEngineFrame()
  var rng = initSplitMix64(settings.seed)
  # R4 (code review): gate corpus load/save on their OWN closure fields, not
  # `saveImpl` — a hand-built `ExampleDatabase` can populate `saveImpl` /
  # `loadPrimaryImpl` while leaving the newer `saveCorpusImpl` /
  # `loadCorpusImpl` fields nil (db.nim's documented "unset section degrades
  # to empty" philosophy), and dispatching through a nil closure crashes.
  let loadCorpusActive = settings.database.loadCorpusImpl != nil
  let saveCorpusActive = settings.database.saveCorpusImpl != nil
  let testId = fuzzCorpusKey(settings.persistKey, frontier.targetId)
  let corpusLimit = if settings.corpusLimit > 0: settings.corpusLimit else: 256
  # RFC-fuzzer-nextgen S6 / R27: checkpoint/resume, delegated to
  # `CheckpointManager` (fuzzcheckpoint.nim) — it owns the
  # cadence/`!= nil` gating (`checkpointCadence == 0`, the default, is the
  # determinism gate — see that field's doc) and the decoded state, so this
  # loop no longer threads `checkpointActive`/`checkpointLoaded`/
  # `checkpointState` through itself by hand. Decoded ONCE, up front:
  # `checkpointMgr.resumedState` feeds two separate restore sites below
  # (frontier stats + dictionary here, before the F2 preload-replay pass
  # folds its own admits on top; the bandit later, once `arms`/`opBandit`
  # exist, since bandit restore needs the arm-count check).
  var checkpointMgr = newCheckpointManager(settings.scheduling.checkpointCadence,
    loadImpl = (if settings.database.loadSchedImpl != nil:
                  (proc(): seq[byte] = settings.database.loadSched(testId))
                else: nil),
    saveImpl = (if settings.database.saveSchedImpl != nil:
                  (proc(data: seq[byte]) = settings.database.saveSched(testId, data))
                else: nil))
  tryResume(checkpointMgr)
  # RFC-fuzzer-nextgen R27: the corpus and its S1/S4 per-entry bookkeeping
  # (coverage, exec-cost timing, covered-slot lists, cmp logs, Entropic
  # energy) are owned by `FuzzCorpusStore` (fuzzcorpus.nim) — one collaborator
  # that keeps what used to be five hand-synchronized parallel `seq`s (plus
  # `energy`) atomically in lockstep. `addSeed` is the not-yet-run-seed
  # shape (placeholder coverage/timing/cmpLog — see that proc's doc); the F2
  # preload-replay pass below backfills real observations via `setObserved`.
  # RFC-fuzzer-nextgen R27: crash de-dup (6a) + F4's stop-on-first-crash
  # decision + S5a's `lastCrashIter` bookkeeping, owned by `CrashRecorder`
  # (fuzzcrash.nim) — see that module's doc for why it takes a
  # pre-computed key rather than `Coverage`/`Observation[T]` directly.
  var crashRec = newCrashRecorder(settings.keepAllCrashes, settings.stopOnFirstCrash)
  var iter = 0
  # RFC-0016 114q follow-up: declared before the preload loops so a generator
  # crash at ANY site (preload, initial draw, loop) is identified, deduped and
  # recorded here and nowhere else. Per-campaign state (a local of `fuzz`).
  proc recordCrashIfInteresting(choices: seq[ChoiceNode]; obs: Observation[T];
                                report: var FuzzReport): bool =
    ## Returns true iff the loop should stop (`stopOnFirstCrash` and this
    ## crash is new). Shared by the mutation and concolic-bridge paths —
    ## a concolic-materialized seed that happens to falsify the property
    ## is exactly as reportable as a mutation-found one.
    if obs.verdict notin {vInteresting, vTimedOut}: return false
    let key = if settings.crashKey != nil: settings.crashKey(obs.coverage, obs.message)
              else: defaultCrashKey(obs.coverage, obs.message, obs.crash)
    let decision = observe(crashRec, iter, key)
    if decision.recordable:
      report.irCrashes.add (choices: choices, message: obs.message)
    decision.shouldStop

  # RFC-0016 114qf2: a crash at a preload or initial-draw site that
  # `recordCrashIfInteresting` says should stop the campaign
  # (`stopOnFirstCrash`) ends it there: no later preload entry runs and the
  # main loop does zero iterations. The report is then assembled by the
  # same post-loop code as a main-loop stop.
  var stopNow = false
  var corpus = FuzzCorpusStore()
  for seed in settings.initialIRCorpus:
    if stopNow: break
    let cap = captureIR(s, seed)
    if cap.ok: addSeed(corpus, cap.choices, cap.spans)
    elif cap.crashed:
      if recordCrashIfInteresting(cap.choices, cap.obs, result): stopNow = true
    else: inc result.droppedSeeds   # F7: misaligned seed, dropped before assembly
  if loadCorpusActive and not stopNow:                           # resume: persisted corpus as seeds (6b)
    # F1: the fuzz corpus lives in the DB's dedicated `corpus` section, not
    # `primary` — `primary` is the regression-replay channel `dbReusePhase`
    # prunes on pass/reject, which is the wrong lifecycle for coverage seeds
    # that keep earning their keep even once they stop crashing.
    var resumed: seq[seq[ChoiceNode]]
    guardDb(orchestrator, "loadCorpus"):
      resumed = settings.database.loadCorpus(testId)
    for choices in resumed:
      if stopNow: break
      let cap = captureIR(s, choices)
      if cap.ok: addSeed(corpus, cap.choices, cap.spans)
      elif cap.crashed:
        if recordCrashIfInteresting(cap.choices, cap.obs, result): stopNow = true
      else: inc result.droppedSeeds   # F7: same, for DB-resumed seeds
    # Legacy-key migration (see `fuzzCorpusKey`): campaigns persisted before
    # the dangling-`#` fix live under `"<persistKey>#"`. Read them once and
    # fold in; saves go to the new key only, so the legacy file simply goes
    # stale rather than being rewritten forever.
    if not stopNow and frontier.targetId.len == 0 and settings.persistKey.len > 0:
      var legacy: seq[seq[ChoiceNode]]
      guardDb(orchestrator, "loadCorpus"):
        legacy = settings.database.loadCorpus(settings.persistKey & "#")
      for choices in legacy:
        if stopNow: break
        let cap = captureIR(s, choices)
        if cap.ok: addSeed(corpus, cap.choices, cap.spans)
        elif cap.crashed:
          if recordCrashIfInteresting(cap.choices, cap.obs, result): stopNow = true
        else: inc result.droppedSeeds
  let preloadedCount = corpus.len   # F2: entries above are real seeds (user- or
                                     # DB-supplied); the fallback single random
                                     # entry added just below is not — it keeps
                                     # its pre-F2 "empty = unrun" coverage so the
                                     # no-preloaded-seeds trajectory is untouched.
  if corpus.len == 0 and not stopNow:
    # RFC-0016 114t: a `filter`/`assume` rejection on the first draw retries
    # with fresh randomness, bounded by the property runner's own rejection
    # budget (`Settings.maxRejections`), as `forAll`'s random phase does.
    # Past it the run has no seed, which `initialDrawExhausted` reports.
    let maxAttempts = Settings().maxRejections + 1
    var attempts = 0
    var seeded = false
    while attempts < maxAttempts and not seeded:
      inc attempts
      var ds = newDataSource(initSplitMix64(rng.next))
      ds.integerBias = settings.integerBias
      try:
        discard s.generate(ds)
        addSeed(corpus, ds.recorded, ds.spans)
        seeded = true
      except Rejection, Overrun:
        discard
      except CatchableError, Defect:
        # RFC-0016 114q: strategy code raised on the first draw. A finding
        # with the prefix drawn so far, not a silent drop.
        if recordCrashIfInteresting(ds.recorded,
            generatorCrashObservation[T](getCurrentException()), result):
          stopNow = true
        seeded = true   # a finding, not a rejection: do not retry
    if not seeded: result.initialDrawExhausted = true
  result.corpus = FuzzCorpus(kind: fckIR, irEntries: @[])
  for choices in allChoices(corpus): result.corpus.irEntries.add choices

  var dictionary: Dictionary
    ## RFC-fuzzer-nextgen G5 deliverable 3: the per-campaign auto-dictionary,
    ## folded via `captureCmpLog` at the same sites the corpus store's own
    ## per-entry cmp logs are (`addSeed`+`setObserved`/`add`).

  # RFC-fuzzer-nextgen S6: restore the frontier's S1 rarity/energy stats and
  # G5's dictionary from the checkpoint decoded above, BEFORE the F2
  # preload-replay pass just below folds its own admits in — so those
  # admits land ON TOP of the restored baseline (consistent with `admit`'s
  # own order-independent, monotonic-bucket fold) rather than being
  # silently discarded by a later overwrite. The bandit restores separately,
  # once `arms`/`opBandit` exist (see the arm-count-matching note on
  # `checkpointCadence`'s doc).
  if resumed(checkpointMgr):
    let checkpointState = resumedState(checkpointMgr)
    frontier.stats = restoreFrontierStats(checkpointState.frontierHitCounts,
      checkpointState.frontierLastImprovedSeq, checkpointState.frontierTotalAdmitted,
      checkpointState.frontierLastGlobalImprovedSeq)
    dictionary = checkpointState.dictionary

  proc captureCmpLog(obs: Observation[T]): seq[CmpLogEntry] =
    ## The ONE site a run's cmp log is captured from (RFC-fuzzer-nextgen G5;
    ## widened by R12 to accept an out-of-process producer's own carried
    ## log) — called immediately after an `orchestrator.run`/
    ## `tryConcolicBridge` call whose `Observation.verdict != vRejected` (a
    ## rejected in-process run may never have reached `observeInProcess`'s
    ## reset/record, in which case the thread-local buffer would still hold
    ## a PRIOR run's stale log — callers must only invoke this right after a
    ## confirmed non-rejected run). A no-op returning `@[]` when
    ## `settings.guidance.enableI2S` is off, so an opted-out campaign never even
    ## parses the log or touches `dictionary`.
    ##
    ## RFC-fuzzer-nextgen R12: prefers `obs.cmpLog` — the log a WORKER
    ## captured directly (a process `Worker[T]` reading its child's shm
    ## publish, or `externalTarget` reading an instrumented binary's own
    ## publish) — over the in-process `currentCmpLog()` threadvar, whenever
    ## `obs.cmpLog.isSome`. The signal is `.isSome`, not `.len > 0`: an
    ## out-of-process run that genuinely logged zero comparisons must not
    ## fall through to `currentCmpLog()`, which could hold STALE data left
    ## in this OS thread by an earlier in-process `fuzz()` call (see
    ## `Observation.cmpLog`'s own doc). Falls back to the pre-R12
    ## `currentCmpLog()` read only when `obs.cmpLog` is `none` — the
    ## in-process path, which has never populated this field and keeps its
    ## exact prior behavior/trajectory.
    if not settings.guidance.enableI2S: return @[]
    result = if obs.cmpLog.isSome: obs.cmpLog.get
             else: parseCmpLog(currentCmpLog())
    harvestDictionary(dictionary, result)

  # F2 (RFC-chapulin-hardening ~line 632): up-front coverage-replay pass over
  # preloaded seeds. Without this, `corpusCov[i]` for a seed stays empty until
  # (if ever) it's picked as a mutation parent and its *mutant* gets run — the
  # seed's OWN coverage is never captured, so `minimalCovering` (6c) can't tell
  # which seeds cover which edges and can't minimize a preloaded/external
  # corpus losslessly. Fix: replay each preloaded seed through the exact same
  # replay→generate→run path the mutation loop uses per iteration — now just
  # `orchestrator.run(choices)`, which internally does the
  # `newReplaySource` + `s.generate` + `target.run` sequence behind the
  # Worker seam (RFC-fuzzer-nextgen E1 stage-1 fix: `ChoiceSeq` in, not a
  # materialized value) — and record the result.
  #
  # Also admit each seed's coverage into the frontier, matching what the loop
  # would do had that seed's coverage been observed via mutation — this isn't
  # optional bookkeeping: `admit` is what the loop's `newEdge` admission check
  # (`admit(orchestrator, ...).admitted`) is keyed on.
  # Leaving seeds un-admitted means a mutant that only reproduces its parent
  # seed's already-known edges would misreport as "new coverage" simply
  # because the frontier had never seen the seed run — i.e. skipping this
  # would both under-report `coverageHits` for a resumed/external corpus AND
  # bias early admission toward non-novel mutants. `admit` is order-independent
  # (coverage.nim: a bucket only ever rises), so folding seeds in before the
  # loop starts is safe and matches admitting them "in mutation order" would
  # have produced.
  #
  # Scope: coverage only, not crash detection — a preloaded seed that itself
  # falsifies isn't reported as a crash here (F2 is `minimizeCorpus`-focused
  # per the RFC; crash surfacing for preloaded seeds is out of scope).
  # Deliberately excludes the single random fallback seed added just above
  # (index >= preloadedCount) — that path is unchanged from pre-F2, so a run
  # with no preloaded corpus keeps its exact prior trajectory/determinism.
  for i in 0 ..< preloadedCount:
    let obs = orchestrator.run(corpus[i].choices)
    if obs.verdict == vRejected: continue
    setObserved(corpus, i, obs.coverage, obs.runResult.durationNs, captureCmpLog(obs))
    discard admit(orchestrator, corpus[i].choices, obs)

  let started = getMonoTime()
  let hasDeadline = settings.timeBudget.inNanoseconds > 0
  var cullCount = 0
    ## RFC-fuzzer-nextgen S5a: how many times the S4 cull block below
    ## actually compacted the corpus this campaign — see `CampaignStats.cullCount`.
  var provenanceCounts: array[Provenance, int]
    ## RFC-fuzzer-nextgen S5b: corpus-growth attribution — incremented in
    ## `recordCorpusGrowth` below, the one site both the mutation-admit and
    ## concolic-bridge-admit paths funnel through — see
    ## `CampaignStats.provenanceCounts`.

  # RFC-fuzzer-nextgen S2/S3 / R27: one bandit arm per mutation operator,
  # owned by `OperatorSelector` (fuzzoperator.nim) — see that module's doc
  # for the exact arm-construction order this reproduces byte-for-byte.
  var opSel = newOperatorSelector(settings.guidance.enableI2S,
                                  settings.scheduling.uniformHavoc)
  # RFC-fuzzer-nextgen S6: restore the bandit's per-arm state ONLY when the
  # checkpoint's arm count matches THIS run's arm count — arm index is
  # positional (arm 0 always means `maPerturbInt`, etc., in `OperatorSelector`'s
  # construction order), so a checkpoint saved under different settings (e.g.
  # `enableI2S` toggled, changing which arms exist and how many) would
  # silently misattribute one operator's learned reward to a completely
  # different one if restored positionally regardless. A mismatch is
  # treated exactly like "no checkpoint" for the bandit only — frontier
  # stats and the dictionary (both settings-independent) already restored
  # above regardless.
  if resumed(checkpointMgr) and resumedState(checkpointMgr).banditPulls.len == opSel.len:
    let checkpointState = resumedState(checkpointMgr)
    restore(opSel, checkpointState.banditPulls,
           checkpointState.banditRewardSum, checkpointState.banditTotalPulls)

  proc recordCorpusGrowth(choices: seq[ChoiceNode]; obs: Observation[T]; report: var FuzzReport;
                          cmpLog: seq[CmpLogEntry] = @[]; provenance = pvMutation) =
    ## Shared by the mutation-admit path and G3's concolic-bridge path
    ## (RFC-fuzzer-nextgen G3): fold one newly-admitted entry into the
    ## SAME corpus bookkeeping — `corpusSlots`/`corpusNanos` feed S1's
    ## `entropicEnergy` at the top of the NEXT iteration regardless of
    ## which mechanism produced the entry, so a concolic-admitted seed
    ## earns real Entropic energy with no separate G3b path.
    ##
    ## `cmpLog` (RFC-fuzzer-nextgen G5, default `@[]`): the SAME run's cmp
    ## log, already captured by the caller via `captureCmpLog()` — never
    ## re-read here, since by the time this runs another `orchestrator.run`
    ## may already have overwritten the thread-local buffer.
    ##
    ## `provenance` (RFC-fuzzer-nextgen S5b, default `pvMutation`): which
    ## mechanism produced `choices` — the caller already knows (the ordinary
    ## mutation path passes whatever `admit` was itself called with; the
    ## concolic-bridge path always passes `pvConcolic`) — folded into
    ## `provenanceCounts`, the campaign-growth attribution `CampaignStats`
    ## surfaces.
    let cap = captureIR(s, choices)
    if cap.ok:
      add(corpus, cap.choices, cap.spans, obs.coverage, obs.runResult.durationNs, cmpLog)
      report.corpus.irEntries.add cap.choices
      inc provenanceCounts[provenance]
      if saveCorpusActive:
        guardDb(orchestrator, "saveCorpus"):
          settings.database.saveCorpus(testId, cap.choices, corpusLimit)

  while corpus.len > 0 and not stopNow:
    if settings.maxIterations > 0 and iter >= settings.maxIterations: break
    if hasDeadline:
      let elapsed = getMonoTime() - started
      if elapsed.inNanoseconds > settings.timeBudget.inNanoseconds:
        result.timedOut = true
        break
    inc iter
    # RFC-fuzzer-nextgen S6: periodic checkpoint. Inert whenever `checkpointMgr`
    # is not `active` (the `checkpointCadence: 0` default — see that field's doc) — a
    # pure side effect (persistence only), touches no `rng`/corpus/frontier
    # state, so it can never perturb the mutation/admission trajectory either
    # way. A final save also happens once more at loop exit (below), so the
    # very last iteration's learned state is captured even between cadence ticks.
    if dueAt(checkpointMgr, iter):
      save(checkpointMgr, frontier.stats, bandit(opSel), dictionary)
    # RFC-fuzzer-nextgen S4: periodic in-campaign corpus culling. `uniformCorpus`
    # is the determinism-gating opt-out (mirrors uniformSchedule/uniformOperators/
    # uniformHavoc's polarity) — `true` skips this block entirely, so a pre-S4
    # caller's ever-growing in-memory corpus (and everything downstream of its
    # size/contents: parent-selection index space, RNG-consumption mapping) is
    # byte-for-byte unchanged. This block never itself touches `rng`.
    if not settings.scheduling.uniformCorpus:
      let cadence = if settings.scheduling.cullCadence > 0: settings.scheduling.cullCadence
                    else: defaultCullCadence
      if iter mod cadence == 0:
        let keep = favoredIndices(slotsOf(corpus), sizesChoices(corpus), nanosOf(corpus),
                                  frontier.stats)
        var anyKept = false
        for k in keep:
          if k: anyKept = true; break
        # A favored set that comes back all-false only happens when nothing in
        # the corpus has any recorded coverage yet (e.g. an unrun fallback
        # seed with no preloaded seeds) — skip culling rather than empty the
        # live corpus (`while corpus.len > 0` would otherwise exit the loop
        # early, silently truncating the campaign).
        if anyKept:
          inc cullCount   # RFC-fuzzer-nextgen S5a
          cull(corpus, keep)
          # RFC-fuzzer-nextgen S4 deliverable 2 (disk-eviction scope-cut — see
          # this proc's module-level S4 note near `favoredIndices`): db.nim's
          # `saveCorpus`/`dedupPrepend` stays recency-only and untouched; this
          # loop instead re-persists the still-favored (coverage-valuable) set
          # at each cull tick, ORDERED least-to-most-valuable by entropicEnergy
          # so `dedupPrepend`'s documented move-to-front-on-resave contract
          # (db.nim ~352) lands the MOST valuable entries frontmost — the
          # safest position under `corpusLimit`'s recency-only cap — even when
          # the favored set itself exceeds `corpusLimit` and not everything can
          # survive. `uniformCorpus` (this block's own gate) also disables this
          # re-persistence, so the disk trajectory is pre-S4-identical too.
          if saveCorpusActive:
            refreshEnergy(corpus, frontier.stats)
            let energies = energyOf(corpus)
            var order = newSeq[int](corpus.len)
            for i in 0 ..< order.len: order[i] = i
            order.sort(proc(a, b: int): int =
              if energies[a] < energies[b]: -1
              elif energies[a] > energies[b]: 1
              else: 0)
            for i in order:
              guardDb(orchestrator, "saveCorpus"):
                settings.database.saveCorpus(testId, corpus[i].choices,
                                             corpusLimit)
    # RFC-fuzzer-nextgen S1: energy is recomputed fresh from the frontier's
    # LIVE stats every tick, not maintained incrementally — a slot's rarity
    # denominator (`totalAdmitted`) moves every admit, so a cached energy
    # value would silently go stale. `uniformSchedule` skips this entirely
    # (perf-neutral fallback: the old default path never touched `energy`).
    if not settings.scheduling.uniformSchedule:
      refreshEnergy(corpus, frontier.stats)
    let parentIdx = pickParent(corpus, rng, settings.scheduling.uniformSchedule)
    let parent = corpus[parentIdx]

    # RFC-fuzzer-nextgen G3 (deliverables 2/3): on a shared-frontier stall,
    # hand the ALREADY energy-selected `parent` — the entry the schedule
    # itself judges most informative right now, i.e. the closest thing to
    # a "border" entry this loop tracks — to the call-site concolic bridge
    # before this round's ordinary mutation. Inert (see
    # `tryConcolicBridge`'s doc) unless a bridge is wired AND
    # `stallRounds > 0` AND the frontier is actually stalled, so a
    # pre-G3/non-opted-in campaign's trajectory (RNG consumption included:
    # this touches no `rng` state) is byte-for-byte unchanged. Additive to
    # this round's mutation, never a replacement — a stalled campaign still
    # gets its ordinary mutation shot this same iteration.
    #
    # RFC-z3-optional TRAP: this gate keys on `assist.bridge` ONLY. Reading
    # `assist.stallRounds` here too — "mirroring" the resolution rule —
    # would consult the UNRESOLVED value and short-circuit the loop before
    # the mapping site's coercion applies, silently reintroducing the exact
    # no-op that rule exists to close. The resolved policy already lives on
    # the orchestrator, and `tryConcolicBridge` reads it there.
    if assist.bridge != nil:
      let bridged = tryConcolicBridge(orchestrator, parent.choices)
      if bridged.ar.admitted or bridged.retained:
        # A retained seed earned no coverage, so it is attributed to
        # `pvConcolicRetained`, never `pvConcolic` (earned coverage only).
        # With a mismatched (pre-built) assist, path novelty is judged on the
        # assist's property, so retained seeds there are bounded pollution
        # (cap `concolicRetainedSeedCap` = 16): the same "bounded, not
        # unsound" residual `tfuzzconcolicmismatch` pins.
        recordCorpusGrowth(bridged.choices, bridged.obs, result, captureCmpLog(bridged.obs),
                          provenance = (if bridged.ar.admitted: pvConcolic
                                        else: pvConcolicRetained))
        if recordCrashIfInteresting(bridged.choices, bridged.obs, result): break

    # RFC-fuzzer-nextgen S3 deliverable 1: havoc stacking. `uniformHavoc`
    # (the determinism-gating opt-out) pins the stack count at exactly 1 and
    # skips the geometric draw entirely — no extra `rng.next` call — so the
    # pre-S3 trajectory is reproduced byte-for-byte; otherwise a geometric
    # count in `[1, maxHavocStackOps]` is drawn once per iteration and that
    # many operators are applied in SEQUENCE to the evolving mutant, each
    # picked independently via S2's bandit (or its `uniformOperators`
    # uniform fallback — orthogonal to this flag).
    let stackCount = if settings.scheduling.uniformHavoc: 1 else: drawHavocStackCount(rng)
    var mutant = parent.choices
    var picks: seq[int]
    for step in 0 ..< stackCount:
      # RFC-fuzzer-nextgen S2 / R27: pick the mutation operator via
      # `OperatorSelector` — the discounted-UCB1 bandit, weighted toward
      # whichever operator has recently yielded admissions, unless
      # `uniformOperators` opts out, in which case the pick is the pre-S2
      # uniform `mod pickMax`, byte-for-byte the old trajectory (same
      # convention `uniformSchedule` uses for S1).
      let opPick = pick(opSel, rng, settings.scheduling.uniformOperators)
      picks.add opPick
      case armAt(opSel, opPick)
      of maPerturbInt: mutant = mutateIRPerturbInteger(rng, mutant)
      of maKindBoundary: mutant = mutateIRKindBoundary(rng, mutant)
      of maSpanSplice:
        let donor = corpus[int(rng.next mod uint64(corpus.len))]
        mutant = mutateIRSpanSplice(rng, mutant, donor.choices,
                                    parent.spans, donor.spans)
      of maSpanDelete: mutant = mutateIRSpanDelete(rng, mutant, parent.spans)
      of maSpanDuplicate: mutant = mutateIRSpanDuplicate(rng, mutant, parent.spans)
      of maI2SReplace:
        mutant = mutateIRI2SReplace(rng, mutant, cmpLogAt(corpus, parentIdx), dictionary)
      of maInterestingValue: mutant = mutateIRInterestingValue(rng, mutant)
      of maDictInsert: mutant = mutateIRDictInsert(rng, mutant, dictionary)
    result.totalMutationOps += stackCount

    # RFC-fuzzer-nextgen S5b: attribute this mutant's admission to `pvI2S`
    # when G5's I2S-replace operator touched it anywhere in the stack (the
    # same "did this arm contribute" test S2's credit-the-whole-stack logic
    # already uses below), `pvMutation` otherwise — the pre-S5b default for
    # every other arm. Pure lookup over `picks`/`opSel`'s arm space, no
    # `rng` consumed, so it changes no trajectory.
    var mutantProvenance = pvMutation
    for pick in picks:
      if armAt(opSel, pick) == maI2SReplace: mutantProvenance = pvI2S; break

    let obs = orchestrator.run(mutant)           # replay + run behind the Worker seam
    if obs.verdict == vRejected: continue
    let mutCmpLog = captureCmpLog(obs)
    let admitted = admit(orchestrator, mutant, obs, provenance = mutantProvenance).admitted
    if admitted:
      recordCorpusGrowth(mutant, obs, result, mutCmpLog, provenance = mutantProvenance)
    # RFC-fuzzer-nextgen S2 deliverable 2 / S3: credit EVERY operator that
    # contributed to this iteration's stack on the SAME admission/
    # interesting outcome the loop already computes here — `admitted` (new
    # coverage) or a `vInteresting`/`vTimedOut` finding, the exact "recent
    # admission yield" signal the bandit's doc names. Crediting the whole
    # stack (not just the last op) is the RFC-left-to-implementer choice
    # here: a stacked candidate's yield is a joint product of every op that
    # touched it, and crediting all of them lets the bandit converge toward
    # operators that co-occur with productive stacks, not just whichever
    # happened to apply last. A rejected/no-yield stack is simply never
    # credited (equivalent to a reward of 0 for every arm pulled — `credit`
    # is additive, so omitting the call is the same as calling it with
    # `0.0`); inert when `uniformOperators` is set since the bandit
    # (`opSel`, `OperatorSelector`) is then never consulted for selection either.
    if not settings.scheduling.uniformOperators:
      if admitted or obs.verdict in {vInteresting, vTimedOut}:
        credit(opSel, picks, 1.0)
    if recordCrashIfInteresting(mutant, obs, result): break
  block:
    # RFC-fuzzer-nextgen S4: rebuild the reported corpus from the FINAL live
    # `corpus` (not the raw incremental-append history built up above), so a
    # mid-run cull is reflected in what's reported/persisted — a culled entry
    # never lingers in `result.corpus.irEntries` just because it was appended
    # there before it was later culled. A no-op whenever culling never fired
    # (`uniformCorpus: true`, or it just never hit its cadence): the live
    # `corpus` and the incremental-append history are then identical, since
    # nothing but this block and admission ever changes either.
    let choices = allChoices(corpus)
    if settings.minimizeCorpus:                  # 6c: reduce to a minimal covering subset
      result.corpus.irEntries = minimalCovering(choices, allCov(corpus))
    else:
      result.corpus.irEntries = choices
  result.iterations = iter
  result.coverageHits = frontier.coveredEdges
  result.dictionary = dictionary

  # RFC-fuzzer-nextgen S6: one final checkpoint at campaign end, so a
  # graceful stop (maxIterations/timeBudget exhausted, stopOnFirstCrash)
  # always leaves the freshest learned state on disk even between cadence
  # ticks — a hard kill mid-run still only recovers up to the last
  # periodic tick above, exactly as documented (this is a best-effort
  # cache, not a durability guarantee).
  save(checkpointMgr, frontier.stats, bandit(opSel), dictionary)

  # RFC-fuzzer-nextgen S5 (a+b): populate the read-only observability
  # surface, once, from state this loop/orchestrator already tracked above —
  # see `CampaignStats`'s doc for the full per-field sourcing.
  let elapsedDur = getMonoTime() - started
  result.annotationViolations = orchestrator.annotationViolations
  var finalErrs = orchestrator.dbErrors   # wiring audit C-9
  finalErrs.merge orchestrator.workerDbErrors   # CR4-M1
  result.isolatedSymexFindings = orchestrator.workerFindings
  campaignDbErrors.add engineStack[^1].dbErrors
  finalErrs.merge campaignDbErrors
  result.dbErrors = finalErrs.entries
  # An enclosing run owns what this campaign saw: hand the bounded set up in
  # the frame, whose pop merges it (the per-execution drain left it empty).
  engineStack[^1].dbErrors = finalErrs.entries
  result.dbErrorsOmitted = finalErrs.omitted
  for f in engineStack[^1].symexFindings.values: result.symexFindings.add f
  frameOpen = false
  popEngineFrame()
  result.droppedSymexFindings = droppedSymexFindings() - droppedBefore
  result.droppedSymexDbErrors = droppedSymexDbErrors() - droppedDbBefore
  result.undefinedFindings = orchestrator.undefinedFindings
  result.stats = CampaignStats(
    execs: iter,
    elapsed: elapsedDur,
    execsPerSec: (if elapsedDur.inNanoseconds > 0:
                    iter.float / (elapsedDur.inNanoseconds.float / 1_000_000_000.0)
                  else: 0.0),
    corpusSize: result.corpus.irEntries.len,
    coverageEdges: frontier.coveredEdges,
    respawnCount: orchestrator.respawnCount,
    stormTripped: orchestrator.stormTripped,
    stormBackoffLevel: orchestrator.stormBackoffLevel,
    sinceLastCoverageAdmits: staleness(frontier.stats),
    sinceLastCrashIters: iter - lastCrashIter(crashRec),
    crashCount: result.irCrashes.len,
    totalMutationOps: result.totalMutationOps,
    cullCount: cullCount,
    provenanceCounts: provenanceCounts,
    concolicYield: orchestrator.concolicYield,
  )
  for i in 0 ..< opSel.len:
    result.stats.operatorPulls.add pullsOf(opSel, i)

proc fuzzWith*[T](s: Strategy[T], prop: proc(x: T),
                  settings: FuzzSettings): FuzzReport =
  ## Coverage-guided fuzz loop over an in-process property — the IR mutation
  ## kernel, #110's architectural payoff. `inProcessTarget(prop)` run through
  ## a fresh in-process `CoverageFrontier`. Admission on a new edge bucket (in
  ## the 0/1 {.cover.} bitmap a new slot is exactly a new distinct edge) is
  ## equivalent to the pre-#110 `covAfter > covBefore` scalar — the shipped
  ## fuzz/coverage suites pin it.
  ##
  ## RFC-fuzzer-nextgen U3: this used to dispatch on `settings.mutationMode`
  ## between this IR kernel and `fuzzWithBytes`, a byte-mutation kernel with
  ## its own ad hoc corpus/admission bookkeeping OUTSIDE `fuzz`'s
  ## `Orchestrator`/`CoverageFrontier` machinery — a parallel, weaker
  ## admission path (no crash de-dup, no Pareto/Entropic scheduling, no havoc
  ## stacking, none of Tracks S/G). U3 removed it: IR is the one fuzzing
  ## corpus representation and mutation kernel now. An external byte corpus
  ## still gets in — via `importCorpusDirAsIR`, which decodes bytes through
  ## this same strategy into IR seeds for `settings.initialIRCorpus` — but no
  ## longer drives its own parallel fuzzing loop.
  ##
  ## `settings.executor.processIsolation: true` raises `ProcessIsolationError` here —
  ## `prop` is an arbitrary runtime closure this call cannot hand to a fresh
  ## worker process for reconstruction. Use the `fuzz(...)` macro instead
  ## (see `FuzzSettings.processIsolation`'s doc).
  ##
  ## The fuzz runner uses `recordEdge` calls from `{.cover.}`'d code,
  ## so for coverage signal to fire, the SUT must be instrumented.
  ## An uninstrumented SUT degrades gracefully to "random fuzzing".
  ## Saves and restores the caller's `CoverageMode` so the recording
  ## state is scoped to this call (via `observeInProcess`, per-run).
  var frontier = newCoverageFrontier()
  fuzz(s, inProcessTarget(prop), frontier, settings)


# --- external coverage probe: parse a dumped sancov map (FUZZ_PLAN D5/D9) ----

proc covLe32(s: string; off: int): uint32 {.inline.} =
  uint32(s[off].byte) or (uint32(s[off+1].byte) shl 8) or
  (uint32(s[off+2].byte) shl 16) or (uint32(s[off+3].byte) shl 24)

proc parseCoverageMap*(raw: string): Coverage =
  ## Parse the nelli_cov dump (docs/fuzz/INTERFACE.md wire format). Raises
  ## `ValueError` on any mismatch (bad magic / version / length / checksum) — a
  ## present-but-invalid map is NEVER returned as coverage (D5), so a torn write or
  ## a crash-poisoned counter section cannot be mistaken for a real observation.
  if raw.len < 20 or raw[0..3] != "PCOV":
    raise newException(ValueError, "coverage map: bad magic")
  let version = covLe32(raw, 4)
  if version != 1'u32:
    raise newException(ValueError, "coverage map: unsupported version " & $version)
  let length = int(covLe32(raw, 12))
  if raw.len != 16 + length + 4:
    raise newException(ValueError, "coverage map: truncated (length mismatch)")
  var counters = newSeq[uint8](length)
  var sum = 0'u32
  for i in 0 ..< length:
    counters[i] = raw[16 + i].byte
    sum += uint32(counters[i])
  if sum != covLe32(raw, 16 + length):
    raise newException(ValueError, "coverage map: checksum mismatch")
  Coverage(counters: counters)

proc sancovFileProbe*(path: string): CoverageProbe =
  ## A `CoverageProbe` reading a child's dumped sancov map from `path`. An ABSENT
  ## file → empty `Coverage` (no-coverage; D7 — absent is never stale); a
  ## present-but-invalid file raises (D5). `resetsPerRun = false`: each dump is a
  ## fresh-exec absolute snapshot (D2 [INV-fresh-exec]).
  CoverageProbe(
    read: proc(): Coverage =
      if not fileExists(path): Coverage(counters: @[])
      else: parseCoverageMap(readFile(path)),
    resetsPerRun: false)

# --- external-execution contract: delivery, oracle, limits (FUZZ_PLAN D13/D14/D16) ---
#
# Pure descriptions of how an input reaches a child and how its result is judged.
# `externalTarget` (Phase 5) executes them against a real subprocess; here they are
# data + closures, testable with no child.

type
  InputPlan* = object
    ## A complete, pure description of one external run: the argv to exec, stdin to
    ## feed, env to set, files to write before and clean after. Produced by an
    ## `InputDelivery` from (input bytes, base argv, a per-run dir).
    argv*: seq[string]
    stdin*: seq[byte]
    env*: seq[(string, string)]
    filesToWrite*: seq[tuple[path: string; content: seq[byte]]]
    filesToClean*: seq[string]

  InputDelivery* = object
    plan*: proc(bytes: seq[byte]; baseArgv: seq[string]; runDir: string): InputPlan {.closure.}

  Oracle*[T] = object
    judge*: proc(r: RunResult; x: T): Verdict {.closure.}

  ResourceLimits* = object  ## per-run caps (D16), applied by externalTarget via setrlimit
    perRunTimeout*: Duration ## drives SIGTERM → grace → SIGKILL (D7); 0 == none
    addressSpaceBytes*: int  ## 0 == unset
    cpuSeconds*: int         ## 0 == unset
    stdoutBytes*: int        ## 0 == unset. **NOT ENFORCED** — declared by
      ## D16 and described in `docs/FUZZ_PLAN.md` as applied via `setrlimit`,
      ## but no enforcement path exists: unlike `addressSpaceBytes` and
      ## `cpuSeconds`, nothing reads this field. Setting it does nothing and
      ## reports no error. Found by RFC-0010's stage-4 review while
      ## inventorying config surfaces; left declared rather than removed
      ## because the D16 capability is still wanted, but do not rely on it.

proc bytesToStr(b: seq[byte]): string =
  result = newString(b.len)
  for i in 0 ..< b.len: result[i] = char(b[i])

proc strToBytes(s: string): seq[byte] =
  result = newSeq[byte](s.len)
  for i in 0 ..< s.len: result[i] = byte(s[i])

# --- input delivery built-ins (D13) ---
proc stdinDelivery*(): InputDelivery =
  ## Feed the input on the child's stdin; argv unchanged (filters, codecs, jq...).
  InputDelivery(plan: proc(bytes: seq[byte]; baseArgv: seq[string]; runDir: string): InputPlan =
    InputPlan(argv: baseArgv, stdin: bytes))

proc argvFileDelivery*(suffix = ""): InputDelivery =
  ## Write the input to a temp file in `runDir` and substitute it for the `@@`
  ## placeholder in argv (libFuzzer/AFL convention; hunt's "write a .nim, pass its
  ## path" is this with `suffix = ".nim"`). The file is listed for cleanup.
  InputDelivery(plan: proc(bytes: seq[byte]; baseArgv: seq[string]; runDir: string): InputPlan =
    let path = runDir / ("ptinput" & suffix)
    var argv = baseArgv
    for i in 0 ..< argv.len:
      if argv[i] == "@@": argv[i] = path
    InputPlan(argv: argv, filesToWrite: @[(path, bytes)], filesToClean: @[path]))

proc envVarDelivery*(name: string): InputDelivery =
  ## Pass the input as the value of env var `name` (small configs).
  InputDelivery(plan: proc(bytes: seq[byte]; baseArgv: seq[string]; runDir: string): InputPlan =
    InputPlan(argv: baseArgv, env: @[(name, bytesToStr(bytes))]))

# --- oracle built-ins (D14) ---
proc signalOracle*[T](): Oracle[T] =
  ## The default crash oracle: a terminating signal or non-zero exit is a finding,
  ## a timeout is a hang. (An expected non-zero exit is NOT a bug for tools that
  ## use it as a status — those want `exitCodeOracle`.)
  Oracle[T](judge: proc(r: RunResult; x: T): Verdict =
    if r.timedOut: vTimedOut
    elif r.signal != 0 or r.exitCode != 0: vInteresting
    else: vOk)

proc sanitizerOracle*[T](): Oracle[T] =
  ## A finding iff stderr carries a sanitizer report (ASan/UBSan), regardless of
  ## exit code — sanitizers often exit 0 with the report on stderr (hunt's O2).
  Oracle[T](judge: proc(r: RunResult; x: T): Verdict =
    if r.timedOut: return vTimedOut
    let err = bytesToStr(r.stderr)
    if "==ERROR:" in err or "runtime error:" in err or "AddressSanitizer" in err: vInteresting
    else: vOk)

proc exitCodeOracle*[T](bugCodes: set[uint8]): Oracle[T] =
  ## A finding on a signal or an exit code in `bugCodes` — for tools where only
  ## *some* non-zero exits mean a bug.
  Oracle[T](judge: proc(r: RunResult; x: T): Verdict =
    if r.timedOut: vTimedOut
    elif r.signal != 0: vInteresting
    elif r.exitCode in 0..255 and uint8(r.exitCode) in bugCodes: vInteresting
    else: vOk)

proc stderrPatternOracle*[T](pattern: string): Oracle[T] =
  ## A finding iff `pattern` appears in stderr.
  Oracle[T](judge: proc(r: RunResult; x: T): Verdict =
    if r.timedOut: vTimedOut
    elif pattern in bytesToStr(r.stderr): vInteresting
    else: vOk)

# --- corpus interop: AFL/libFuzzer-style directories of one-file-per-input (6d) ---
proc importCorpusDir*(dir: string): seq[seq[byte]] =
  ## Read every regular file in `dir` as one raw byte input — the on-disk format
  ## AFL and libFuzzer use. A missing directory yields no inputs. To seed an
  ## actual fuzz run (`fuzzWith`/`fuzzBinary`), decode the result into IR
  ## choice sequences via `importCorpusDirAsIR` and pass those as
  ## `FuzzSettings.initialIRCorpus` — RFC-fuzzer-nextgen U3 folded byte-mode
  ## fuzzing into that decode; there is no more direct raw-bytes seed field.
  if not dirExists(dir): return
  for kind, path in walkDir(dir):
    if kind == pcFile: result.add strToBytes(readFile(path))

proc exportCorpusDir*(dir: string; inputs: seq[seq[byte]]) =
  ## Write each input as its own file under `dir` (created if absent), so an
  ## external fuzzer can pick up where a nelli run left off. Names are
  ## zero-padded indices for stable ordering.
  createDir(dir)
  for i, inp in inputs:
    writeFile(dir / ("input-" & align($i, 6, '0')), bytesToStr(inp))

proc importCorpusDirAsIR*[T](s: Strategy[T]; dir: string): seq[seq[ChoiceNode]] =
  ## RFC-fuzzer-nextgen U3: the byte-corpus-in route now that byte-mutation is
  ## no longer a first-class fuzzing mode. Reads `dir` exactly like
  ## `importCorpusDir` (one raw byte input per file, AFL/libFuzzer layout),
  ## then decodes each entry through `s`'s byte-mode `DataSource` — the same
  ## fixed-width decode `fuzzOnce(s, prop, bytes)` uses — into an IR choice
  ## sequence, the shape `FuzzSettings.initialIRCorpus` expects. An entry too
  ## short (or otherwise rejected) for `s` to produce a value is silently
  ## dropped, the same `foRejected` convention `fuzzOnce` uses for the same
  ## bytes.
  for bytes in importCorpusDir(dir):
    var ds = newReplaySourceFromBytes(bytes)
    try:
      discard s.generate(ds)
      result.add ds.recorded
    except Rejection, Overrun:
      discard
    except CatchableError, Defect:
      discard

proc replayInput*[T](s: Strategy[T]; choices: seq[ChoiceNode]): Option[T] =
  ## Re-materialize the value a recorded choice-sequence produces. Used to turn a
  ## report's IR-mode crash back into its concrete input for repro/export.
  var ds = newReplaySource(choices)
  try: some(s.generate(ds))
  except CatchableError, Defect: none(T)

proc formatUndefinedFindings*(r: FuzzReport): string =
  ## RFC-0016 K10a-concolic: the human summary of `r.undefinedFindings`, one
  ## line per finding (`kind at site: input`), empty when there are none. Like
  ## `formatCampaignSummary`, the caller decides whether to print it.
  var lines: seq[string] = @[]
  for f in r.undefinedFindings:
    var vals: seq[string] = @[]
    for n in f.input: vals.add $n
    lines.add("undefined behaviour reachable: " & $f.kind & " at " & f.site &
              ", input [" & vals.join(", ") & "]")
  result = lines.join("\n")

proc exportCrashes*(dir: string; report: FuzzReport; s: Strategy[seq[byte]]) =
  ## Write each retained crash's bytes to `dir` (created if absent) for repro.
  ## Crashes are stored as choice-IR; replaying through `s` recovers the exact
  ## input that was delivered to the target.
  createDir(dir)
  for i, cr in report.irCrashes:
    let inp = replayInput(s, cr.choices)
    if inp.isSome:
      writeFile(dir / ("crash-" & align($i, 6, '0')), bytesToStr(inp.get))

# --- differential / N-target oracle (FUZZ_PLAN D15) ---
proc differentialTarget*[T](targets: seq[Target[T]];
                            compare: proc(rs: seq[RunResult]; x: T): Verdict): Target[T] =
  ## Fan one input across N child `Target`s and reduce their `RunResult`s to a single
  ## verdict via `compare` (D15) — the generic output-equivalence / differential oracle
  ## (two parsers, gcc-vs-clang, encode→decode round-trip). Still a `Target[T]`, so the
  ## `fuzz` loop is unchanged and this composes with everything. Corpus coverage is the
  ## children's maps concatenated in order, so each child's edges stay distinct frontier
  ## slots; a child's width is pinned on its first non-empty map so a later crash (absent
  ## map → zeros) keeps the joint vector aligned.
  var widths = newSeq[int](targets.len)
  Target[T](run: proc(x: T): Observation[T] =
    var rrs = newSeq[RunResult](targets.len)
    var covs = newSeq[Coverage](targets.len)
    for i, t in targets:
      let obs = t.run(x)
      rrs[i] = obs.runResult
      covs[i] = obs.coverage
    for i in 0 ..< covs.len:
      if widths[i] == 0 and covs[i].counters.len > 0: widths[i] = covs[i].counters.len
    var joint: seq[byte]
    for i in 0 ..< covs.len:
      let base = joint.len
      joint.setLen(base + widths[i])
      for j in 0 ..< min(widths[i], covs[i].counters.len): joint[base + j] = covs[i].counters[j]
    let verdict = compare(rrs, x)
    var msg = ""
    if verdict in {vInteresting, vTimedOut}:
      for i, rr in rrs: msg.add "child " & $i & " exit=" & $rr.exitCode & " sig=" & $rr.signal & "\n"
    Observation[T](verdict: verdict, coverage: Coverage(counters: joint), message: msg))

# --- external target: run an instrumented child process (FUZZ_PLAN D3/D5/D7/D16) ---
when defined(posix):
  import std/posix

  let
    PT_RLIMIT_AS {.importc: "RLIMIT_AS", header: "<sys/resource.h>".}: cint
    PT_RLIMIT_CPU {.importc: "RLIMIT_CPU", header: "<sys/resource.h>".}: cint
    PT_RLIMIT_CORE {.importc: "RLIMIT_CORE", header: "<sys/resource.h>".}: cint

  proc ptSetLimit(res: cint; cap: int) =
    var rl = RLimit(rlim_cur: cap, rlim_max: cap)
    discard setrlimit(res, rl)

  var ptChildCtr = 0
  proc runChild*(argv: seq[string]; env: seq[(string, string)]; stdin: seq[byte];
                 limits: ResourceLimits): RunResult =
    ## fork/exec `argv` with `stdin` fed from a temp file and stdout/stderr captured to
    ## temp files, under `limits`. On timeout: SIGTERM → ~200ms grace → SIGKILL, so a
    ## sancov-instrumented child still dumps its map (D7). Precise signal vs exit code.
    inc ptChildCtr
    let stem = getTempDir() / ("ptfz_" & $getCurrentProcessId() & "_" & $ptChildCtr)
    let inPath = stem & ".in"
    let outPath = stem & ".out"
    let errPath = stem & ".err"
    writeFile(inPath, bytesToStr(stdin))
    var envv: seq[string]
    for k, v in envPairs(): envv.add k & "=" & v
    for kv in env: envv.add kv[0] & "=" & kv[1]
    let ca = allocCStringArray(argv)              # alloc before fork (no malloc in the child)
    let ce = allocCStringArray(envv)
    let timeoutMs = int(limits.perRunTimeout.inMilliseconds)
    let t0 = epochTime()
    let pid = fork()
    if pid < 0:
      deallocCStringArray(ca); deallocCStringArray(ce)
      raiseOSError(osLastError(), "fork failed")
    if pid == 0:
      ptSetLimit(PT_RLIMIT_CORE, 0)
      if limits.addressSpaceBytes > 0: ptSetLimit(PT_RLIMIT_AS, limits.addressSpaceBytes)
      if limits.cpuSeconds > 0: ptSetLimit(PT_RLIMIT_CPU, limits.cpuSeconds)
      let ifd = posix.open(inPath.cstring, O_RDONLY)
      let ofd = posix.open(outPath.cstring, O_WRONLY or O_CREAT or O_TRUNC, 0o644)
      let efd = posix.open(errPath.cstring, O_WRONLY or O_CREAT or O_TRUNC, 0o644)
      discard dup2(ifd, 0); discard dup2(ofd, 1); discard dup2(efd, 2)
      discard close(ifd); discard close(ofd); discard close(efd)
      discard execvpe(argv[0].cstring, ca, ce)
      exitnow(127)                                # exec failed
    var status: cint = 0
    if timeoutMs <= 0:
      discard waitpid(pid, status, cint(0))
    else:
      let deadline = t0 + timeoutMs.float / 1000.0
      var reaped = false
      while not reaped:
        if waitpid(pid, status, WNOHANG) == pid:
          reaped = true
        elif epochTime() >= deadline:
          discard kill(pid, SIGTERM)              # let nelli_cov.c dump
          let graceEnd = epochTime() + 0.2
          while epochTime() < graceEnd:
            if waitpid(pid, status, WNOHANG) == pid: reaped = true; break
            sleep(5)
          if not reaped:
            discard kill(pid, SIGKILL)
            discard waitpid(pid, status, cint(0))
            reaped = true
          result.timedOut = true
        else:
          sleep(5)
    deallocCStringArray(ca); deallocCStringArray(ce)
    result.durationNs = int64((epochTime() - t0) * 1e9)
    if WIFSIGNALED(status):
      result.signal = int(WTERMSIG(status))
      result.exitCode = -1
    else:
      result.exitCode = int(WEXITSTATUS(status))
    result.stdout = strToBytes(if fileExists(outPath): readFile(outPath) else: "")
    result.stderr = strToBytes(if fileExists(errPath): readFile(errPath) else: "")
    removeFile(inPath); removeFile(outPath); removeFile(errPath)

when defined(windows):
  # RFC-fuzzer-nextgen R48: `runChild` (below) spawns via a raw
  # `CreateProcess` call rather than `std/osproc`'s `startProcess` — see
  # that proc's own doc comment for why (`CREATE_NEW_PROCESS_GROUP`, which
  # `startProcess` gives no way to request). `osproc`/`strtabs`/`streams`
  # accordingly are no longer needed anywhere in this module; `widestrs`
  # is now imported explicitly for `newWideCString` rather than relying on
  # it being pulled in transitively (matching `fuzzworker.nim`'s Windows
  # arm, which has always imported it explicitly for the same reason).
  import std/[winlean, widestrs]

  # --- Job Object plumbing (RFC-fuzzer-nextgen E4c C1/C3) ---------------------
  #
  # Lives HERE, not in `fuzzworker.nim` or `workerproto.nim`, because `fuzz.nim`
  # sits at the BOTTOM of this trio's import graph (`workerproto` imports
  # `./fuzz`; `fuzzworker` imports `./fuzz` AND `./workerproto`) — this is the
  # only placement that lets BOTH the persistent-worker tier and this one-shot
  # external tier reuse the exact same `CreateJobObject`/
  # `SetInformationJobObject`/completion-port apparatus without a circular
  # import. `fuzzworker.nim`'s own job creation (originally landed whole in
  # E4c C1) is now a thin wrapper over `newLimitJob` below; its behavior is
  # UNCHANGED (`tests/tfuzzwinjoblimits.nim`, `tests/tfuzzwinworker.nim`,
  # `tests/tfuzzwinshm.nim` all still exercise it end to end).
  type
    JOBOBJECT_BASIC_LIMIT_INFORMATION = object
      perProcessUserTimeLimit: int64
      perJobUserTimeLimit: int64
      limitFlags: int32
      minimumWorkingSetSize: uint
      maximumWorkingSetSize: uint
      activeProcessLimit: int32
      affinity: uint
      priorityClass: int32
      schedulingClass: int32

    IO_COUNTERS = object
      readOperationCount, writeOperationCount, otherOperationCount: uint64
      readTransferCount, writeTransferCount, otherTransferCount: uint64

    JOBOBJECT_EXTENDED_LIMIT_INFORMATION = object
      basicLimitInformation: JOBOBJECT_BASIC_LIMIT_INFORMATION
      ioInfo: IO_COUNTERS
      processMemoryLimit: uint
      jobMemoryLimit: uint
      peakProcessMemoryUsed: uint
      peakJobMemoryUsed: uint

    JOBOBJECT_ASSOCIATE_COMPLETION_PORT = object
      completionKey: pointer
      completionPort: Handle

  const
    JOB_OBJECT_LIMIT_PROCESS_TIME = 0x00000002'i32
    JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x00000100'i32
    JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x00002000'i32
    jicAssociateCompletionPort = 7'i32
    jicExtendedLimit = 9'i32
    JOB_OBJECT_MSG_END_OF_PROCESS_TIME = 2'i32
    JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT = 9'i32
    FILETIME_TICKS_PER_SECOND = 10_000_000'i64
      ## `PerProcessUserTimeLimit` is a `LARGE_INTEGER` of 100-nanosecond
      ## ticks (the same unit as a `FILETIME`), not seconds.
    jlkCodeMemory* = 0'u32
    jlkCodeCpu* = 1'u32
      ## The SAME ordinal values `workerproto.JobLimitKind`'s
      ## `jlkMemory`/`jlkCpu` enum members carry (that enum is declared
      ## `jlkMemory, jlkCpu, jlkWallClock` — fixed Nim enum ordinals 0/1/2).
      ## `workerproto.verdictForJobLimit` embeds `uint32(ord(kind))` directly
      ## into `CrashInfo.code`; a caller here (which cannot import
      ## `workerproto` — it imports `./fuzz`, the reverse direction)
      ## reproduces the IDENTICAL code value via the enum's own fixed
      ## convention directly, not a coincidence — see `RunResult.
      ## resourceExceededCode`'s doc comment.
    jobLimitGraceMs* = 200'i32
      ## Milliseconds `checkJobLimitCode` waits, after a process is confirmed
      ## dead, for its Job Object's completion port to deliver a
      ## limit-violation message — the OS queues that notification
      ## asynchronously, so it can trail the process's own termination
      ## slightly. Shared by `runChild` (below) and `fuzzworker.nim`'s
      ## `reapWorkerWithLimits` (the persistent-tier twin of this exact
      ## drain) — one magic number, not two.

  proc createJobObjectW(lpJobAttributes: pointer; lpName: WideCString): Handle
    {.stdcall, dynlib: "kernel32", importc: "CreateJobObjectW".}
  proc setInformationJobObject(hJob: Handle; jobInfoClass: int32;
                                lpJobObjectInfo: pointer; cbJobObjectInfoLength: int32): WINBOOL
    {.stdcall, dynlib: "kernel32", importc: "SetInformationJobObject".}
  proc assignProcessToJobObject*(hJob, hProcess: Handle): WINBOOL
    {.stdcall, dynlib: "kernel32", importc: "AssignProcessToJobObject".}
  proc terminateJobObject*(hJob: Handle; uExitCode: int32): WINBOOL
    {.stdcall, dynlib: "kernel32", importc: "TerminateJobObject".}
    ## Exported (unlike the other three Job Object FFI declarations above,
    ## which stay private — fully encapsulated inside `newLimitJob`) because
    ## `fuzzworker.nim`'s `spawnWorkerProcess`/`killWorkerJob`/
    ## `reapWorkerWithLimits` call these two DIRECTLY, on a job they hold
    ## onto past `newLimitJob`'s own return — one declaration each, reused,
    ## not redeclared.

  proc newLimitJob*(memoryBytes, cpuSeconds: int): tuple[job, port: Handle] =
    ## Create a fresh Job Object + a dedicated I/O completion port associated
    ## with it 1:1, and apply memory/CPU thresholds (E4c: consumes E4a C1's
    ## already-tested `workerproto.JobLimitPolicy` fields, passed through as
    ## plain ints rather than that type itself — see the module-doc note on
    ## why `fuzz.nim` cannot import `workerproto`). `KILL_ON_JOB_CLOSE` is
    ## always set; the memory/CPU limits are set only when their argument is
    ## non-zero (mirroring `ResourceLimits`'s own 0-means-unset convention).
    ##
    ## Both `SetInformationJobObject` calls now `doAssert` their return value
    ## (E4c C3 fix-up: CI push 33017017592 showed a memory-limited worker was
    ## never actually killed — with the call's result silently discarded, a
    ## real Windows API failure here would look IDENTICAL to "no limit was
    ## ever going to fire", the exact ambiguity that CI run's failure could
    ## not be diagnosed past). Struct sizes/offsets/constants have been
    ## independently verified byte-for-byte against a real `<windows.h>`
    ## (`_Static_assert` probes compiled through the mingw cross toolchain —
    ## every one passed), so this is not that; a loud failure here on the
    ## NEXT push localizes the problem precisely instead of manifesting as a
    ## silent, hard-to-place verdict mismatch three call frames away.
    let job = createJobObjectW(nil, nil)
    doAssert job != 0, "CreateJobObject failed"
    let port = createIoCompletionPort(INVALID_HANDLE_VALUE, 0, ULONG_PTR(0), 1)
    doAssert port != 0, "CreateIoCompletionPort (job) failed"
    var assoc = JOBOBJECT_ASSOCIATE_COMPLETION_PORT(completionKey: nil, completionPort: port)
    let assocOk = setInformationJobObject(job, jicAssociateCompletionPort,
                                           addr assoc, int32(sizeof(assoc)))
    doAssert assocOk != 0,
      "SetInformationJobObject (associate completion port) failed, GetLastError=" & $osLastError()
    var info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION
    var flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
    if memoryBytes > 0:
      flags = flags or JOB_OBJECT_LIMIT_PROCESS_MEMORY
      info.processMemoryLimit = uint(memoryBytes)
    if cpuSeconds > 0:
      flags = flags or JOB_OBJECT_LIMIT_PROCESS_TIME
      info.basicLimitInformation.perProcessUserTimeLimit =
        int64(cpuSeconds) * FILETIME_TICKS_PER_SECOND
    info.basicLimitInformation.limitFlags = flags
    let limitOk = setInformationJobObject(job, jicExtendedLimit, addr info, int32(sizeof(info)))
    doAssert limitOk != 0,
      "SetInformationJobObject (extended limit info) failed, GetLastError=" & $osLastError()
    (job, port)

  proc checkJobLimitCode*(port: Handle; graceMs: int32): tuple[hit: bool; code: uint32] =
    ## Drain `port` for a per-process memory/CPU job-limit notification —
    ## the OS's own documented mechanism for this
    ## (`JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT`/`JOB_OBJECT_MSG_END_OF_PROCESS_TIME`),
    ## shared verbatim by `fuzzworker.nim`'s `reapWorkerWithLimits` (the
    ## persistent-tier twin of this exact drain) and this module's own
    ## `runChild` below.
    ##
    ## RFC-fuzzer-nextgen E4c C3 round 2 fix-up: a job associated with a
    ## completion port ALSO receives `JOB_OBJECT_MSG_NEW_PROCESS` (6) the
    ## instant `AssignProcessToJobObject` succeeds, and
    ## `JOB_OBJECT_MSG_EXIT_PROCESS` (7) / `JOB_OBJECT_MSG_ABNORMAL_EXIT_
    ## PROCESS` (8) when the process later exits — BOTH queued independently
    ## of, and chronologically straddling, any limit-violation message for
    ## the SAME process (post order: NEW_PROCESS at assignment, the limit
    ## message if any at the violation, EXIT/ABNORMAL_EXIT_PROCESS at actual
    ## termination). A SINGLE `GetQueuedCompletionStatus` call — this proc's
    ## original shape — dequeues FIFO-first, so it silently returned
    ## `NEW_PROCESS` and reported "no limit" even when a limit message was
    ## sitting right behind it (`tests/tfuzzwinjoblimits.nim`'s CI failure,
    ## run 33019262657: `vCrashed`/`observationForDeath`'s generic
    ## died-without-frame decode won over an ACTUALLY-armed, ACTUALLY-posted
    ## limit message this proc never looked past the first entry to find).
    ## Now loops, draining every message currently (or shortly) queued,
    ## classifying each — a limit message wins immediately wherever it sits;
    ## an empty queue (checked with a short poll after the first, real
    ## message — everything else queued for an already-exited process
    ## should already be sitting there too) ends the loop. Bounded to 8
    ## iterations as defensive headroom (never actually unbounded — 3
    ## messages is the realistic maximum for one process).
    var bytes: DWORD
    var key: ULONG_PTR
    var ov: POVERLAPPED
    var timeoutMs = graceMs
    for _ in 0 ..< 8:
      if getQueuedCompletionStatus(port, addr bytes, addr key, addr ov, timeoutMs) == 0:
        break   # queue drained (or the first wait genuinely timed out) -- no limit message was ever posted
      case bytes
      of JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT: return (true, jlkCodeMemory)
      of JOB_OBJECT_MSG_END_OF_PROCESS_TIME: return (true, jlkCodeCpu)
      else: discard   # JOB_OBJECT_MSG_NEW_PROCESS / _EXIT_PROCESS / _ABNORMAL_EXIT_PROCESS / etc. -- not a limit
      timeoutMs = 20'i32   # subsequent messages, if any, should already be queued -- short poll, not the full grace window
    (false, 0'u32)

  const
    PROCESS_TERMINATE = 0x0001'i32
    PROCESS_SET_QUOTA = 0x0100'i32
    PROCESS_QUERY_INFORMATION = 0x0400'i32
      ## `AssignProcessToJobObject` requires `PROCESS_SET_QUOTA` +
      ## `PROCESS_TERMINATE` on the process handle (MSDN); `PROCESS_
      ## QUERY_INFORMATION` is included for the (unused here, but cheap and
      ## conventional) ability to query the handle later without a second
      ## `OpenProcess`.

  const
    CREATE_NEW_PROCESS_GROUP = 0x00000200'i32
      ## RFC-fuzzer-nextgen R48: makes the spawned child the ROOT of its OWN
      ## console process group (its PID becomes the group ID), rather than
      ## sharing the orchestrator's own group. Required for the graceful
      ## pre-kill below: `GenerateConsoleCtrlEvent(CTRL_BREAK_EVENT, pid)`
      ## only succeeds against a group other than the caller's own when that
      ## group's root was created with this flag (documented Windows
      ## behavior) — see `docs/rfc/0003-fuzzer-nextgen.handoff.md`'s R6/R48
      ## entries and this proc's own doc comment for the full blocker
      ## history. Does NOT
      ## detach the child from the orchestrator's console (that needs
      ## `CREATE_NEW_CONSOLE`/`DETACHED_PROCESS`, neither of which is set
      ## here) — `GenerateConsoleCtrlEvent` requires the target group to
      ## share the caller's console, so staying attached is load-bearing,
      ## not an oversight.
    CTRL_BREAK_EVENT = 1'i32

  proc generateConsoleCtrlEvent(dwCtrlEvent, dwProcessGroupId: DWORD): WINBOOL
    {.stdcall, dynlib: "kernel32", importc: "GenerateConsoleCtrlEvent".}

  proc setHandleInformation(hObject: Handle; dwMask, dwFlags: int32): WINBOOL
    {.stdcall, dynlib: "kernel32", importc: "SetHandleInformation".}
    ## `winlean` has no wrapper for this (same gap `fuzzworker.nim`'s Windows
    ## arm already documents and fills for its own pipes) — declared here
    ## too rather than shared, since `fuzz.nim` cannot import `fuzzworker`
    ## (see the module doc above `newLimitJob` for why).

  proc ptWinWriteAll(h: Handle; data: seq[byte]): bool =
    ## `runChild`'s stdin-feed helper: write every byte of `data` to pipe
    ## handle `h`, retrying on a short write. `false` on a hard failure (the
    ## child closed its read end without consuming all of stdin —
    ## `ERROR_BROKEN_PIPE`/any other `WriteFile` failure) — mirrors
    ## `fuzzworker.nim`'s identically-shaped `writeAll` for its own worker
    ## pipes (that proc cannot be imported here — `fuzzworker` imports
    ## `./fuzz`, not the reverse — so this is a small, deliberate duplicate
    ## of the same established pattern, not a new style).
    if data.len == 0: return true
    var off = 0
    while off < data.len:
      var wrote: int32 = 0
      let ok = writeFile(h, unsafeAddr data[off], int32(data.len - off), addr wrote, nil)
      if ok == 0 or wrote == 0:
        return false
      off += int(wrote)
    true

  proc ptWinReadAll(h: Handle): seq[byte] =
    ## `runChild`'s stdout/stderr-drain helper: read pipe handle `h` to
    ## exhaustion. Called only AFTER the child has already exited (mirrors
    ## the POSIX side's read-the-whole-temp-file-at-the-end shape) — a
    ## `ReadFile` failure (`ok == 0`, e.g. `ERROR_BROKEN_PIPE` once the
    ## child's own write end is long gone) or a zero-byte read both mean
    ## "no more data", the same EOF convention `fuzzworker.nim`'s `readN`
    ## uses for this pipe transport.
    var chunk = newSeq[byte](65536)
    while true:
      var got: int32 = 0
      let ok = readFile(h, addr chunk[0], int32(chunk.len), addr got, nil)
      if ok == 0 or got == 0: break
      let base = result.len
      result.setLen(base + int(got))
      copyMem(addr result[base], addr chunk[0], int(got))

  proc runChild*(argv: seq[string]; env: seq[(string, string)]; stdin: seq[byte];
                 limits: ResourceLimits): RunResult =
    ## RFC-fuzzer-nextgen E4c: the Windows counterpart to the POSIX
    ## `runChild` above — un-gates the external tier (`externalTarget`/
    ## `newExternalWorker`/`fuzzBinary`, below, now compiled under `when
    ## defined(posix) or defined(windows)` rather than posix-only) to
    ## Windows. Matches the POSIX side's return contract: `signal` is always
    ## 0 (Windows has no signal taxonomy — an abnormal termination surfaces
    ## only via `exitCode`, an NTSTATUS on a crash).
    ##
    ## RFC-fuzzer-nextgen R48: spawns via a raw `CreateProcessW` call — three
    ## anonymous inheritable pipes (stdin/stdout/stderr) plus
    ## `CREATE_NEW_PROCESS_GROUP` — rather than `std/osproc`'s `startProcess`
    ## (used through E4c/E4c-C3). `startProcess` was fine for the SPAWN
    ## itself, but its Windows arm hardcodes `flags = NORMAL_PRIORITY_CLASS
    ## or CREATE_UNICODE_ENVIRONMENT` with no `Options` member reaching
    ## `CREATE_NEW_PROCESS_GROUP` (verified against this repo's own vendored
    ## toolchain, `/opt/nim/2.2.10-patched/lib/pure/osproc.nim`) — and
    ## without that flag, the child shares the orchestrator's OWN console
    ## process group, so `GenerateConsoleCtrlEvent(CTRL_BREAK_EVENT, pid)`
    ## has no group of its own to target and simply fails, while
    ## `CTRL_C_EVENT` can only ever broadcast to group 0 (the caller's own —
    ## hitting the orchestrator too, unacceptable). This was the R6 HIGH
    ## blocker (see `docs/rfc/0003-fuzzer-nextgen.handoff.md`'s R6/R18/R48
    ## entries): every Windows
    ## external-target timeout hit `p.kill()`/`TerminateProcess` with no
    ## graceful step before it, so a sancov-instrumented child never got a
    ## chance to publish its coverage map, unlike the POSIX arm's
    ## `SIGTERM` → grace → `SIGKILL` sequence. `CREATE_NEW_PROCESS_GROUP`
    ## makes the child the ROOT of its own group (its PID doubles as the
    ## group ID), which is what makes the graceful pre-kill below possible
    ## at all. The `CreatePipe`/`SetHandleInformation`(clear-inherit-on-the-
    ## PARENT's-own-retained-end)/`CreateProcessW`/close-everything-on-every-
    ## failure-path discipline follows `fuzzworker.nim`'s `spawnWorkerProcess`
    ## exactly (that proc cannot be imported here — `fuzz` sits at the bottom
    ## of the `fuzz`/`workerproto`/`fuzzworker` import graph, see the module
    ## doc above `newLimitJob` — so `ptWinWriteAll`/`ptWinReadAll` above are
    ## small, deliberate duplicates of that proc's own `writeAll`/`readN`
    ## shape, not a new style). Where this proc DIFFERS from
    ## `spawnWorkerProcess` on purpose: the actual stdio wiring uses
    ## `STARTF_USESTDHANDLES` + `si.hStdInput`/`hStdOutput`/`hStdError` (three
    ## split pipes, since — unlike `spawnWorkerProcess`'s merged in/out pair —
    ## this proc keeps stdout and stderr separate, its pre-R48 `RunResult`
    ## contract), matching `osproc.nim`'s OWN Windows `startProcess` (the
    ## mechanism this proc already relied on before R48) rather than
    ## `spawnWorkerProcess`'s env-var-passed side-channel handles
    ## (`NELLI_WORKER_IN_HANDLE`/`_OUT_HANDLE`) — that side channel is right
    ## for `spawnWorkerProcess`'s cooperating Nim worker, which knows to look
    ## for it, but wrong here: an arbitrary external fuzz target (the
    ## `probeTarget` in `tests/tfuzzexternal.nim`, e.g.) reads its OWN real
    ## stdin/stdout/stderr and has no idea a nelli-specific env var exists.
    ##
    ## RFC-fuzzer-nextgen E4c C3: memory/CPU limits ARE applied, via the SAME
    ## `newLimitJob`/`checkJobLimitCode` apparatus C1 built for the
    ## persistent-worker tier (see the module doc above this proc for why
    ## that code lives here). This raw spawn has no `CREATE_SUSPENDED` step
    ## (unlike `spawnWorkerProcess`'s), so the job is created and
    ## `AssignProcessToJobObject`'d AFTER the child is ALREADY RUNNING, via
    ## `OpenProcess` on its PID — there is a genuine, honestly-stated
    ## ASSIGNMENT-RACE window between process creation and job assignment
    ## that E4a/C1's suspended-spawn avoids and this cannot (unchanged by
    ## R48 — adding `CREATE_SUSPENDED` here is a separate, not-yet-justified
    ## change). The window is bounded and low-risk in practice: assignment
    ## happens BEFORE `stdin` is written (below), so the child has not yet
    ## received its fuzzed input and can only be running ordinary,
    ## non-attacker-controlled C-runtime startup — an unbounded allocation or
    ## runaway loop driven by the FUZZED INPUT (the case this mechanism
    ## exists to catch) cannot happen before that input has even been
    ## delivered. A failed `OpenProcess`/`AssignProcessToJobObject` (the
    ## child exited even faster than that) is treated as best-effort miss,
    ## not a hard error — `jobAssigned` gates the later limit-decode so a
    ## lost race is never misreported as "no limit was ever going to apply"
    ## vs. silently wrong.
    ##
    ## Limit decode: mapped to the SAME `vResourceExceeded`/`ckWinException`
    ## shape the persistent tier uses, via `RunResult.resourceExceeded`/
    ## `resourceExceededCode` (`externalTarget`'s decode, below, is where
    ## that becomes an `Observation`) — the completion-port drain
    ## (`checkJobLimitCode`) fits this one-shot shape cleanly (it is already
    ## a "wait once, check once" operation, no different in shape here than
    ## in the persistent tier's per-submit reap), so there was no need to
    ## fall back to exit-status-only evidence.
    ##
    ## `limits.perRunTimeout` (wall clock) is enforced via a poll loop
    ## (`waitForSingleObject(..., 0)`/`sleep`, the `osproc` analog of
    ## `waitpid(WNOHANG)`/`sleep`). On timeout: `GenerateConsoleCtrlEvent(
    ## CTRL_BREAK_EVENT, pid)` → up to ~200ms (a literal, unnamed constant
    ## below, mirroring the POSIX arm's own hardcoded `0.2` grace window
    ## exactly rather than introducing a named constant that side lacks too)
    ## polling for exit → `TerminateProcess`
    ## hard-kill fallback if the child ignored the event or was never able to
    ## receive it (e.g. no console attached — see that const's own doc). A
    ## child that ignores the graceful step is STILL always killed; this
    ## never turns a timeout into a hang. If OUR OWN timeout fired the
    ## process, the job-limit port is not consulted (mirrors
    ## `reapWorkerWithLimits`'s identical precedence).
    ##
    ## CI-PROVEN-ONLY: there is no local Windows run channel for this
    ## codebase (`scripts/dt-crosswin.sh` cross-compiles and links only, it
    ## cannot execute the result) — this mechanism is exercised for real only
    ## by the Windows CI legs (`tests/tfuzzexternal.nim`'s timeout test,
    ## below). The publish side (`nelli_cov.c`'s `SetConsoleCtrlHandler`
    ## routine) already shipped CI-green on both Windows toolchains before
    ## this change.
    ##
    ## KNOWN CAVEAT, stated rather than silent (carried over unchanged from
    ## before R48): unlike the POSIX side (which redirects stdin/stdout/
    ## stderr through real temp FILES, so writer and reader never contend for
    ## a fixed-size pipe buffer), this writes `stdin` to the child's pipe
    ## BEFORE draining its output — a target that both consumes a very large
    ## input AND produces very large output before ever reading all of its
    ## stdin could deadlock on the OS pipe buffer filling (`osproc.
    ## waitForExit`'s own doc comment names this exact hazard; the raw
    ## `CreatePipe` calls below default to the same OS pipe buffer size
    ## `osproc.startProcess` always used, `nSize = 0`, so this is not a
    ## regression). Every target this tier is exercised against in this
    ## codebase (and the realistic fuzzing case generally: small generated
    ## inputs, bounded diagnostic output) is far under that threshold; a
    ## future slice could lift this the same way the POSIX side already
    ## does, by redirecting through real files instead of pipes.
    let t0 = epochTime()
    var envMap = initTable[string, string]()
    for k, v in envPairs(): envMap[k] = v
    for kv in env: envMap[kv[0]] = kv[1]
    var envBlock = ""
    for k, v in envMap:
      envBlock.add(k); envBlock.add('='); envBlock.add(v); envBlock.add('\0')
    envBlock.add('\0')
    let cmdLine = quoteShellCommand(argv)

    var sa = SECURITY_ATTRIBUTES(nLength: int32(sizeof(SECURITY_ATTRIBUTES)),
                                  lpSecurityDescriptor: nil, bInheritHandle: 1'i32)
    var inRead, inWrite, outRead, outWrite, errRead, errWrite: Handle
    var pi: PROCESS_INFORMATION
    try:
      if createPipe(inRead, inWrite, sa, 0'i32) == 0:
        raiseOSError(osLastError(), "CreatePipe (runChild stdin) failed")
      if createPipe(outRead, outWrite, sa, 0'i32) == 0:
        let err = osLastError()
        discard closeHandle(inRead); discard closeHandle(inWrite)
        raiseOSError(err, "CreatePipe (runChild stdout) failed")
      if createPipe(errRead, errWrite, sa, 0'i32) == 0:
        let err = osLastError()
        discard closeHandle(inRead); discard closeHandle(inWrite)
        discard closeHandle(outRead); discard closeHandle(outWrite)
        raiseOSError(err, "CreatePipe (runChild stderr) failed")
      # Only the three ends handed to the CHILD (inRead/outWrite/errWrite)
      # stay inheritable -- the PARENT's own retained ends must never be,
      # mirroring `fuzzworker.nim`'s `spawnWorkerProcess` discipline exactly.
      discard setHandleInformation(inWrite, HANDLE_FLAG_INHERIT, 0'i32)
      discard setHandleInformation(outRead, HANDLE_FLAG_INHERIT, 0'i32)
      discard setHandleInformation(errRead, HANDLE_FLAG_INHERIT, 0'i32)

      var si: STARTUPINFO
      si.cb = int32(sizeof(STARTUPINFO))
      si.dwFlags = STARTF_USESTDHANDLES
      si.hStdInput = inRead
      si.hStdOutput = outWrite
      si.hStdError = errWrite

      let flags = NORMAL_PRIORITY_CLASS or CREATE_UNICODE_ENVIRONMENT or CREATE_NEW_PROCESS_GROUP
      let ok = createProcessW(nil, newWideCString(cmdLine), nil, nil, 1'i32, flags,
                               newWideCString(envBlock), nil, si, pi)
      let lastErr = osLastError()
      # The child-owned ends were duplicated into the child by inheritance;
      # the parent's own copy must close regardless of outcome, so the
      # child's eventual close of ITS copy is observable as EOF, and so a
      # failed spawn doesn't leak them.
      discard closeHandle(inRead)
      discard closeHandle(outWrite)
      discard closeHandle(errWrite)
      if ok == 0:
        discard closeHandle(inWrite); discard closeHandle(outRead); discard closeHandle(errRead)
        raiseOSError(lastErr, argv[0])
    except OSError as e:
      return RunResult(exitCode: 127, signal: 0, timedOut: false,
                        durationNs: int64((epochTime() - t0) * 1e9),
                        stdout: @[], stderr: strToBytes(e.msg))

    let (job, port) = newLimitJob(limits.addressSpaceBytes, limits.cpuSeconds)
    var jobAssigned = false
    let childHandle = openProcess(PROCESS_TERMINATE or PROCESS_SET_QUOTA or PROCESS_QUERY_INFORMATION,
                                   0'i32, DWORD(pi.dwProcessId))
    if childHandle != 0:
      jobAssigned = assignProcessToJobObject(job, childHandle) != 0
      discard closeHandle(childHandle)   # job membership persists independent of this handle's lifetime

    discard ptWinWriteAll(inWrite, stdin)
    discard closeHandle(inWrite)   # EOF signal to the child, mirrors osproc's inputStream.close()

    let timeoutMs = int(limits.perRunTimeout.inMilliseconds)
    var timedOut = false
    if timeoutMs > 0:
      let deadline = t0 + timeoutMs.float / 1000.0
      while waitForSingleObject(pi.hProcess, 0'i32) == WAIT_TIMEOUT:
        if epochTime() >= deadline:
          timedOut = true
          # RFC-fuzzer-nextgen R48: the graceful pre-kill R6 needed —
          # `CTRL_BREAK_EVENT` reaches the child's OWN process group (see
          # `CREATE_NEW_PROCESS_GROUP`'s doc above), where `nelli_cov.c`'s
          # `pt_win_ctrl_handler` publishes coverage before Windows' default
          # handler terminates the process (that handler returns FALSE
          # deliberately -- it layers a publish onto the default action,
          # never replaces it; see that proc's own doc comment). Bounded
          # grace window mirrors the POSIX arm's SIGTERM -> ~200ms -> SIGKILL
          # sequence exactly; a child that ignores the event (no console
          # attached, or genuinely wedged) still gets hard-killed below --
          # this can never turn a timeout into a hang.
          discard generateConsoleCtrlEvent(DWORD(CTRL_BREAK_EVENT), DWORD(pi.dwProcessId))
          let graceEnd = epochTime() + 0.2
          var exited = false
          while epochTime() < graceEnd:
            if waitForSingleObject(pi.hProcess, 0'i32) != WAIT_TIMEOUT:
              exited = true
              break
            sleep(5)
          if not exited:
            discard terminateProcess(pi.hProcess, 1)
            discard waitForSingleObject(pi.hProcess, INFINITE)
          break
        sleep(5)
    else:
      discard waitForSingleObject(pi.hProcess, INFINITE)

    var exitCode32: int32 = 0
    discard getExitCodeProcess(pi.hProcess, exitCode32)
    result.durationNs = int64((epochTime() - t0) * 1e9)
    result.timedOut = timedOut
    result.exitCode = int(exitCode32)
    result.signal = 0
    result.stdout = ptWinReadAll(outRead)
    result.stderr = ptWinReadAll(errRead)

    if not timedOut and jobAssigned:
      let (hit, code) = checkJobLimitCode(port, jobLimitGraceMs)
      result.resourceExceeded = hit
      result.resourceExceededCode = code
    discard closeHandle(port)
    discard closeHandle(job)   # KILL_ON_JOB_CLOSE: harmless no-op here -- the process is already gone
    discard closeHandle(outRead)
    discard closeHandle(errRead)
    discard closeHandle(pi.hThread)
    discard closeHandle(pi.hProcess)

when defined(posix) or defined(windows):
  var ptRunCtr = 0
  proc externalTarget*[T](argv: seq[string]; delivery: InputDelivery; oracle: Oracle[T];
                          limits = ResourceLimits();
                          encode: proc(x: T): seq[byte]): Target[T] =
    ## A `Target` over an instrumented external binary (D3). Per input: encode → `delivery`
    ## plans the run → write its files + set a per-run `$NELLI_COV_FILE` → `runChild` under
    ## `limits` → `oracle` judges the `RunResult` → read the dumped sancov map (absent or
    ## torn/poisoned → empty, advisory; D7) → clean up.
    ##
    ## RFC-fuzzer-nextgen R12 (code review): also sets `$NELLI_CMP_SHM` — the
    ## RFC's own named G4-C3 use case for the cmp-log transport (cross-
    ## process cmp-guidance for an EXTERNAL target, exactly where in-process
    ## `{.covercmp.}` instrumentation cannot reach). `nelli_cov.c`'s
    ## trace-cmp hooks (clang `-fsanitize-coverage=...,trace-cmp` builds
    ## only — the honest scope this mechanism has always had, see that
    ## file's own G4 C3 doc) publish to this channel at exit exactly like
    ## `$NELLI_COV_FILE`'s coverage dump; a target NOT built with trace-cmp
    ## simply never touches the channel, so `shmReadCmpLog` reads back
    ## empty — absent, never stale, the same D7 discipline as an absent
    ## coverage map.
    ##
    ## `cmpShmName` is a FRESH, per-run-unique segment (keyed off the SAME
    ## `ptRunCtr` `covFile`'s own per-run-unique path already uses) — NOT
    ## one segment reused across every run this `Target[T]` drives.
    ## `nelli_shm.c`'s `generation` word only ever INCREMENTS once a channel
    ## has published at least once (its per-input `reset` — which THIS tier
    ## never even calls — only ever clears the STAGING half, never
    ## `published`/`generation`), so a reused segment would let a run whose
    ## target is NOT trace-cmp-instrumented (or logs zero comparisons this
    ## run) read back an EARLIER run's STALE entries instead of genuinely
    ## empty — proven by an earlier draft of this fix's own test suite
    ## (`tests/tfuzzcbuild.nim`'s "target NOT built with trace-cmp" case)
    ## failing exactly this way against a shared name. `shmHoldCmpLog` is
    ## called BEFORE each run's child ever spawns, from inside this closure
    ## — see that proc's own doc for why a reader must pre-attach before its
    ## producer exists rather than after (the Windows named-mapping-lifetime
    ## race `tests/tfuzzcbuild.nim`'s G4 C3 suite already documents and
    ## avoids the same way). RECLAIMED via `shmUnlinkCmpLog` (coverage.nim,
    ## POSIX-only — `when defined(posix)`, since Windows needs no
    ## counterpart, see that proc's doc) right after this run's
    ## `shmReadCmpLog` completes — so a long external-tier campaign does NOT
    ## accumulate one segment per iteration in `/dev/shm`; a hard-killed
    ## campaign's leftovers still fall back to `db.nim`'s
    ## `sweepStaleShmSegments` startup backstop.
    Target[T](run: proc(x: T): Observation[T] =
      inc ptRunCtr
      let runDir = getTempDir() / ("ptrun_" & $getCurrentProcessId() & "_" & $ptRunCtr)
      createDir(runDir)
      let covFile = runDir / "cov.bin"
      let cmpShmName = "/nelli_ext_cmp_" & $getCurrentProcessId() & "_" & $ptRunCtr
      shmHoldCmpLog(cmpShmName)
      let plan = delivery.plan(encode(x), argv, runDir)
      for fw in plan.filesToWrite: writeFile(fw.path, bytesToStr(fw.content))
      var env = plan.env
      env.add ("NELLI_COV_FILE", covFile)
      env.add ("NELLI_CMP_SHM", cmpShmName)
      let rr = runChild(plan.argv, env, plan.stdin, limits)
      let cmpLog = shmReadCmpLog(cmpShmName)
      when defined(posix):
        shmUnlinkCmpLog(cmpShmName)   # R12 follow-up: reclaim now that the read is done
      var cov = Coverage(counters: @[])
      if fileExists(covFile):
        try: cov = parseCoverageMap(readFile(covFile))
        except ValueError: discard            # crash-poisoned / torn → advisory empty (D7)
      var msg = ""
      var crash = none(CrashInfo)
      var verdict: Verdict
      if rr.resourceExceeded:
        # RFC-fuzzer-nextgen E4c C3: a Windows Job Object memory/CPU limit
        # killed this run (`runChild`'s Windows arm only — POSIX's `rr.
        # resourceExceeded` is always false). Decided BEFORE the oracle runs
        # at all: an oracle built for "signal/exit-code means a bug"
        # semantics (e.g. `signalOracle`) has no way to know an NTSTATUS
        # exit code here came from a RESOURCE cap, not the target's own
        # logic, and would misclassify it as `vInteresting` — the same
        # precedence the persistent-worker tier's `hadJobLimit` check has
        # over its own ordinary crash decode (`fuzzworker.nim`'s
        # `newProcessWorker`). Mapped to the identical `vResourceExceeded`/
        # `ckWinException` shape that tier uses.
        verdict = vResourceExceeded
        msg = "job object limit exceeded (code=0x" & toHex(rr.resourceExceededCode) & ")"
        crash = some(CrashInfo(kind: ckWinException, code: rr.resourceExceededCode, message: msg))
      else:
        verdict = oracle.judge(rr, x)
        if verdict in {vInteresting, vTimedOut}:
          # Lead with the crash descriptor so a bare signal (no stderr, no coverage)
          # still keys distinctly per crash type for de-dup (6a).
          msg = "exit=" & $rr.exitCode & " signal=" & $rr.signal &
                (if rr.timedOut: " timedout" else: "") & "\n" & bytesToStr(rr.stderr)
          # RFC-fuzzer-nextgen E1 (C1): typed crash identity for the external path.
          # A signal takes precedence (it's what actually killed the child, including
          # the SIGTERM/SIGKILL `runChild` sends on a timeout); an exit-code-only
          # finding (e.g. `exitCodeOracle`'s bug-code set) falls back to `ckExitCode`.
          # `rr.signal == 0 and rr.exitCode == 0` (a pure hang the oracle called
          # `vTimedOut` before the child could be reaped with a nonzero status) leaves
          # `crash` unset — `CrashKind` has no "hang" case; the `Verdict` already says so.
          if rr.signal != 0:
            crash = some(CrashInfo(kind: ckSignal, signal: rr.signal, message: msg))
          elif rr.exitCode != 0:
            # RFC-fuzzer-nextgen E4c C3: on Windows, `rr.signal` is ALWAYS 0
            # (no signal taxonomy), so every exit-code-only finding used to
            # fall into `ckExitCode` unconditionally — indistinguishable from
            # an ORDINARY small deliberate exit code (`exitCodeOracle`'s
            # whole premise) even for a genuine unhandled structured
            # exception (an access violation, ...), which `nelli_cov.c`'s
            # Windows `SetUnhandledExceptionFilter` arm lets propagate as
            # the process's raw NTSTATUS exit status. Every NTSTATUS
            # "error"/"warning" severity code has its top bit set, so it
            # reads NEGATIVE as a signed `int32` (`waitForExit`'s own
            # sign-extending `int32 -> int` conversion preserves that) —
            # distinct from an ordinary small positive exit code. `ckWinException`
            # mirrors `fuzzworker.nim`'s `observationForDeath`'s identical
            # Windows NTSTATUS decode for the persistent-worker tier; an
            # ordinary small exit code stays `ckExitCode`, matching the
            # POSIX convention unchanged.
            when defined(windows):
              if rr.exitCode < 0:
                crash = some(CrashInfo(kind: ckWinException, code: cast[uint32](int32(rr.exitCode)), message: msg))
              else:
                crash = some(CrashInfo(kind: ckExitCode, exitCode: rr.exitCode, message: msg))
            else:
              crash = some(CrashInfo(kind: ckExitCode, exitCode: rr.exitCode, message: msg))
      try: removeDir(runDir)
      except CatchableError: discard
      Observation[T](verdict: verdict, coverage: cov, message: msg, crash: crash, runResult: rr,
                     cmpLog: some(cmpLog)))

  proc newExternalWorker*[T](s: Strategy[T]; argv: seq[string]; delivery: InputDelivery;
                             oracle: Oracle[T]; limits = ResourceLimits();
                             encode: proc(x: T): seq[byte]): Worker[T] =
    ## RFC-fuzzer-nextgen E5: the external (out-of-process, instrumented-binary)
    ## tier as a `Worker[T]`, so an `Orchestrator[T]` drives it identically to
    ## the in-process (E1) and persistent-process (E2a) workers — one seam for
    ## all three execution modes. `submit` does exactly what `externalTarget.run`
    ## does today (encode the replayed value, run the child via `runChild`,
    ## judge via `oracle`, read the sancov file-dump coverage, compose the
    ## `Observation` with typed `CrashInfo` and signal precedence) — routed
    ## through `choiceSeqTargetWorker`'s ChoiceSeq->value bridge (the same one
    ## `newInProcessWorker` uses), since `externalTarget` is already an
    ## ordinary `Target[T]` and needs no bridging logic of its own.
    ##
    ## RFC-fuzzer-nextgen E4c: now compiled `when defined(posix) or
    ## defined(windows)` (`runChild`, above, has a Windows `CreateProcess`-based
    ## implementation) — an ordinary ONE-SHOT Windows `main()` target works
    ## through this proc exactly like a POSIX one, spawn-per-input via the
    ## file-dump coverage path (`externalTarget`'s `$NELLI_COV_FILE`
    ## wiring), since a fresh process per submitted input never needed
    ## `fork` in the first place.
    ##
    ## STATED SCOPE CUT (matching the RFC's own E5 wording — a documented
    ## throughput asymmetry, not an equivalence, not silence): Windows
    ## N-inputs-PER-WORKER (a single process recycled across many submits,
    ## the way `fuzzworker.nim`'s persistent-worker tier works) is NOT what
    ## this proc gives you on either platform — `newExternalWorker` has
    ## ALWAYS been spawn-per-submit (one fresh `runChild` per `submit`,
    ## POSIX included; there is no persistent-mode external-target loop on
    ## ANY platform yet). Genuine N-inputs-per-worker for an external target
    ## would require the target binary to expose a libFuzzer-driver-style
    ## persistent loop this tier drives repeatedly instead of re-spawning —
    ## follow-on work, tracked by the RFC's own E5 bullet, not something E4c
    ## un-gating Windows changes either way.
    choiceSeqTargetWorker(s, externalTarget[T](argv, delivery, oracle, limits, encode))

  proc fuzzBinary*(s: Strategy[seq[byte]]; argv: seq[string];
                   settings = FuzzSettings(); limits = ResourceLimits()): FuzzReport =
    ## The 1-line happy path: fuzz `argv`, feeding each generated input on stdin, treating a
    ## crash / non-zero exit as a finding. For a structured target, build an `externalTarget`
    ## with a custom delivery / oracle / encode instead.
    var frontier = newCoverageFrontier()
    let target = externalTarget[seq[byte]](argv, stdinDelivery(), signalOracle[seq[byte]](),
                                           limits, proc(x: seq[byte]): seq[byte] = x)
    fuzz(s, target, frontier, settings)
