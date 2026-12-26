# INT-43 slice 2 design: own-context solvers from an explicit tactic (2026-12-25)

Design only; no source change. Base `474dcd8a` (`wip/w7-int43`, slice 1
landed: the per-thread context leak is fixed, `s8by_remainder` lines 219 and
290 are exact on Z3 5.1; on 4.13.4 line 290 still reads 5,992,405 against
the pin 786,490; the 7.6x is the HANG-1 `seqSearchUnitWeight` = 16 charge on
347,061 raw sequence-search units, not a memory regime and not the leak: the
pin predates HANG-1 (dacf81aa), eos A/B i43g-prehang1 passes 786,490,
i43g-hang1 gives 5,992,405; the pipeline's figure is 5,875,054).
Decision taken by the operator's delegate, overriding S8cj conclusion 2:
every own-context solver is built from an explicit tactic with no `memory`
condition and no `try_for`, so a unit count is a function of the query and
the Z3 version alone. This document says which tactic, where, and how the
change is measured and pinned.

Z3 sources read at the tags `z3-4.13.4` and `z3-5.1.0`
(`github.com/Z3Prover/z3`); line numbers are 5.1.0's unless marked, with
the 4.13.4 line given where the two differ.

## 1. What `Z3_mk_solver` builds, and where memory and time enter

### 1.1 The default solver is a combined solver

- `Z3_mk_solver` (`src/api/api_solver.cpp:195-199`) allocates a
  `Z3_solver_ref` on `mk_smt_strategic_solver_factory()`.
  `Z3_mk_simple_solver` (`:183-187`) uses `mk_smt_solver_factory()` (the
  smt core alone, incremental, no tactic). `Z3_mk_solver_from_tactic`
  (`:227-231`) uses `mk_tactic2solver_factory(t)`.
- `smt_strategic_solver_factory::operator()`
  (`src/tactic/portfolio/smt_strategic_solver.cpp:158-189`; 4.13.4
  `:155-186`, identical text, the 5.1 diff adds only `translate`
  overrides) returns
  `mk_combined_solver(mk_tactic2solver(m, mk_tactic_for_logic(m, p, logic)),
  mk_solver_for_logic(m, p, logic), p)`. With no logic set (nelli never
  sets one) `mk_tactic_for_logic` (`:67-120`) falls to its last arm,
  `mk_default_tactic`, and `mk_solver_for_logic` (`:140-151`) to
  `mk_smt2_solver` -> `mk_smt_solver`: the smt core.
- The combined solver routes each check (`src/solver/combined_solver.cpp:
  210-253`, same in 4.13.4 but for `TRACE` spelling): with assumptions, or
  with `ignore_solver1`, solver 2 (the smt core) is used; in incremental
  mode (after a `push`, or an assertion made after a check) solver 2 is
  used and, if it answers unknown on a quantifier-free goal, solver 1 is
  run after it (`solver2_unknown = 1`, `combined_solver_params.pyg`);
  otherwise solver 1, the tactic, is used. `solver2_timeout` defaults to
  `UINT_MAX`, so no wall clock enters here.
- `tactic2solver::check_sat_core2` (`src/solver/tactic2solver.cpp:222-300`)
  builds a fresh goal from every assertion and assumption and applies the
  whole tactic to it on every check; an unsat core is only the goal's
  dependency tracking (`:292-296`), which is why `ownContextCheck` reads an
  UNSAT under assumptions on a tactic solver as undecided (`walk_solve.nim:
  4586-4587`). The `rlimit` is applied by the API around the check
  (`api_solver.cpp:663-672`, `scoped_rlimit` on the context's limit from
  the solver's `rlimit` param), and `Z3_solver_get_statistics` (`:800-808`)
  adds the context's `rlimit count` (`get_rlimit_statistics`), so the
  `spentIn` reading in `ownContextCheck` (`walk_solve.nim:4578-4581`) is the
  same quantity for a tactic solver as for the combined one. The fmod arm
  (`fmodPipeline`, `walk_solve.nim:4351-4354`) already relies on both.

Consequence for nelli today: an `ownContextCheck` without assumptions runs
the default tactic (solver 1); with assumptions (S8k step 2, sequence
queries) it runs the smt core directly; and the S8ci second share
(`walk_solve.nim:4588-4597`: `setParams(rest)` then `solveBounded` on the
same solver, no push, no new assertion) runs solver 1 again from scratch
on the whole goal, not a continuation. None of that changes under an
explicit tactic (section 3).

### 1.2 The default tactic and its per-logic arms

`mk_default_tactic` (`src/tactic/portfolio/default_tactic.cpp:36-55`; 4.13.4
`:36-55`, the diff only threads `p` into the arms):

```
simplify;
cond(is-propositional and not produce-proofs, fd,
cond(is-qfbv,    qfbv,     cond(is-qfaufbv, qfaufbv,
cond(is-qflia,   qflia,    cond(is-qfauflia, qfauflia,
cond(is-qflra,   qflra,    cond(is-qfnra,  qfnra,
cond(is-qfnia,   qfnia,    cond(is-lira,   lira,
cond(is-nra,     nra,      cond(is-qffp,   qffp,
cond(is-qffplra, qffplra,  and_then(preamble, smt))))))))))))))
```

The probes are functions of the goal (`src/tactic/probe.cpp`); the only
process-dependent probe is `memory` (`probe.cpp:28-37`:
`memory::get_allocation_size()` in MB, the process-wide count over every
live context), and the `max_memory` parameter every tactic accepts is
checked against the same counter.

Where memory and wall clock occur (grep of `mk_memory_probe`, `max_memory`,
`try_for` over the tactic sources of both tags):

| Arm | Site (5.1 / 4.13.4) | Condition | Effect |
|---|---|---|---|
| `qfnia` | `qfnia_tactic.cpp:72-73,91` / same | `max_memory = 20` on `cofactor-term-ite` inside `skip_if_failed` | above 20 MB the preamble's last step is skipped (S8by's 72,162 vs 72,126, the first-solve 36 units) |
| `qfnia` | `:46-48,55-56` / same | `max_memory = 100`, `max_conflicts = 500` on `bit-blast` and `sat` in `mk_qfnia_bv_solver`, under `skip_if_failed` then `fail-if-undecided` (`:103-104`) | above 100 MB the nla2bv bit-blasting arm is skipped and the `or_else` (`:130-133`) falls through: this is the 72k -> 876k / 5.85M flip |
| `qfnia` | `:131` / `:121` and `:114` / `:104` | `try_for(simplify(som); smt, 2000 ms)`, then `try_for(nlsat, 3000 ms)`, then `smt` unbounded | wall-clock staging |
| `qfbv` | `qfbv_tactic.cpp:35,112` / `:35,110` | `when(memory < 300, simplify; solve-eqs; aig)` between `bit-blast` and `sat` | the sat path itself is unconditional; only this simplification is gated |
| `qflia` | `qflia_tactic.cpp:160-165` / `:159-164` (`ilp-model-finder`), `:175-177` / `:174-176` (`bounded`) | `try_for` 2000/5000/5000/10000 and 5000/5000/15000 ms | two of the five `or_else` arms (`:231-237`) are wall-clock staged; `pb`, `quasi-pb -> lia2sat` and `smt` are not |
| `qfnra` | `qfnra_tactic.cpp:298-320` / same | `cond(memory < 30 / 80 / 300 / 600)` selects a whole sub-solver; `try_for` throughout | not reached by nelli (no Real sorts in `src/`, grep `Z3_mk_real_sort` = 0) |
| `qflra`, `nra` | `qflra_tactic.cpp:66`, `nra_tactic.cpp:44-45` | `try_for` | not reached (no reals) |
| `qfauflia`, `qfaufbv`, `qfufbv`, `qffp`, `fd`, the `preamble; smt` arm | none | | goal-selected only |

The INT-43 row's "20 / 100 / 300 MB `cond(memory)` thresholds" is therefore
imprecise: 20 and 100 are `max_memory` parameters inside `qfnia`, 300 is
`qfbv`'s `when(memory)`, and 30/80/300/600 are `qfnra`'s `cond(memory)`.
The mechanism the findings and S8cj measured (the fifth scratch thread,
82-104 MB) is `qfnia`'s 100 MB sat stage.

### 1.3 Which arms nelli's queries reach

`src/nelli/smt` builds Int (`toZ3Int`), BV (the BV64 lowering), Bool,
sequence/string sorts (the byte-faithful string model), arrays
(`heap_model.nim:1186`, `Z3_mk_array_sort`) and fp (`fmodBits`, 29 fp
sites); no quantifiers (`Z3_mk_forall`/`exists`: 0 hits) and no reals. So:

- a query mentioning a sequence sort, or mixing Int with BV, or Int with
  arrays and BV: no `is-qf*` probe fires, the else arm `preamble; smt`
  runs. No memory or time condition: these counts already depend on the
  query and the version alone, and must not move under the new pipeline.
- Int only, nonlinear (factoring, `x * y`): `qfnia`, the gated arm.
- Int only, linear: `qflia`, two wall-clock-gated arms out of five.
- BV only (the lowered shapes with no Int term): `qfbv`, gated only in
  the 300 MB simplification.
- arrays + Int: `qfauflia`; arrays + BV: `qfaufbv`; both ungated.
- pure Bool: `fd` (ungated). fp with no fmod circuit: `qffp` (ungated);
  with an fmod circuit and no sequence term: `fmodPipeline`, already
  explicit.

### 1.4 Version differences that matter

- `qfnia_tactic.cpp`: 5.1 adds `solve-eqs` to the preamble (`:85`) and
  limits `lia2card` to 0-1 variables (`:78-80,89`); 4.13.4 has neither.
- `qfbv_tactic.cpp:67`: 5.1 adds `bv-divrem-bounds` to the preamble; it is
  a C++-internal tactic with no `ADD_TACTIC` name in 5.1, so it cannot be
  built through the API.
- `qflia_tactic.cpp`: 5.1 adds the `lia2card` limits to `mk_preamble_tactic`
  (`:195-199,207`) and to `main_p` (`:217-218`).
- `default_tactic.cpp`, `smt_strategic_solver.cpp`, `combined_solver.cpp`,
  `qfauflia_tactic.cpp`: no behavioural difference.

## 2. The explicit pipeline

Rule, stated before the data: keep every stage of the default whose
selection is a function of the goal (a probe over the goal, a
`fail-if-undecided`, an `or_else` fallthrough on a goal-decided failure);
delete every stage whose selection or termination reads `memory`,
`max_memory` or a wall clock; where a deleted stage was an alternative of
an `or_else`, the next goal-selected alternative runs. This reproduces the
branch the default takes in a process above every threshold (the regime a
real walk is in: one walk context alone is 17 MB empty and far above 100 MB
loaded, S8cj mode 17), with the wall-clock hedges removed; under `rlimit`
the smt core is bounded anyway.

### 2.1 `nelliDefaultPipeline(ctx, seqTheory)`

All names are registered tactic/probe names on both tags (`ADD_TACTIC` /
`ADD_PROBE` grep over the 4.13.4 tree: `simplify`, `propagate-values`,
`ctx-simplify`, `solve-eqs`, `elim-uncnstr`, `lia2card`, `card2bv`,
`max-bv-sharing`, `bit-blast`, `bv1-blast`, `bv-size-reduction`,
`ackermannize_bv`, `sat`, `smt`, `fail-if-undecided`, `qffd`, `qffp`,
`qfauflia`, `qfaufbv`; probes `is-propositional`, `is-qfbv`, `is-qfbv-eq`,
`is-qfaufbv`, `is-qflia`, `is-qfauflia`, `is-qfnia`, `is-qffp`,
`produce-proofs`).

```
PREAMBLE  (= mk_preamble_tactic, qflia_tactic.cpp:182-209, 5.1 form)
  = simplify;
    propagate-values;
    ctx-simplify            [max_depth = 30, max_steps = 5000000];
    simplify                [pull_cheap_ite, push_ite_arith = false, local_ctx,
                             local_ctx_limit = 10000000, hoist_ite];
    solve-eqs;
    lia2card                [lia2card.max_range = 1, lia2card.max_ite_nesting = 1];
    elim-uncnstr

SMT(seqTheory)
  = smt   [string_solver = none  when not seqTheory]   (see 2.3)

QFBV'  (qfbv_tactic.cpp:37-123 minus the when(memory < 300) at :112-116)
  = using_params [elim_and, push_ite_bv, blast_distinct] (
      simplify [flat_and_or = false]; propagate-values [flat_and_or = false];
      solve-eqs [solve_eqs_max_occs = 2]; elim-uncnstr;
      bv-size-reduction;
      simplify [som, pull_cheap_ite, push_ite_bv = false, local_ctx,
                local_ctx_limit = 10000000, flat, hoist_mul = false,
                flat_and_or = false];
      simplify [hoist_mul, som = false, flat_and_or = false];
      max-bv-sharing; ackermannize_bv;
      cond(is-qfbv-eq, bv1-blast; smt [preprocess = false],
           cond(is-qfbv, bit-blast; sat, SMT)))

QFNIA' (qfnia_tactic.cpp:61-134 minus :72-73,91 (max_memory 20), minus
        :35-59,94-105 (max_memory 100 arm), minus the try_for at :114,:131)
  = simplify; propagate-values; solve-eqs;
    ctx-simplify [max_depth = 30, max_steps = 5000000];
    simplify [pull_cheap_ite, local_ctx, local_ctx_limit = 10000000];
    elim-uncnstr;
    lia2card [lia2card.max_range = 1, lia2card.max_ite_nesting = 1]; card2bv;
    simplify [som];
    SMT

QFLIA' (qflia_tactic.cpp:211-240 minus the two try_for arms :231 and :236)
  = using_params [elim_and, som, blast_distinct, blast_distinct_threshold = 128,
                  lia2card.max_range = 1, lia2card.max_ite_nesting = 1] (
      PREAMBLE; simplify [arith_lhs]; SMT)
    -- stage B (section 2.4) may put the goal-selected `pb` and
       `quasi-pb -> lia2sat` arms back in front of SMT.

nelliDefaultPipeline
  = simplify;
    cond(is-propositional and not produce-proofs, qffd,
    cond(is-qfbv,    QFBV',
    cond(is-qfaufbv, qfaufbv,
    cond(is-qflia,   QFLIA',
    cond(is-qfauflia, qfauflia,
    cond(is-qfnia,   QFNIA',
    cond(is-qffp,    qffp,
         PREAMBLE; SMT)))))))
```

Justification per arm, against the source:

- else arm: `and_then(mk_preamble_tactic(m), mk_smt_tactic(m, p))` at
  `default_tactic.cpp:52` is reproduced verbatim (PREAMBLE is
  `mk_preamble_tactic` line by line), so sequence-mentioning and mixed
  queries keep their counts; this is the acceptance test of the
  reproduction (section 4.2).
- `qfauflia`, `qfaufbv`, `qffp`, `qffd` have no memory or time site, so the
  registered tactics are used as they are.
- QFBV': the `when(memory < 300, ...)` is the only gate; above 300 MB the
  default runs `bit-blast; sat` directly, which is what QFBV' does. The
  `sat` stage is `mk_psat_tactic` in the default (`qfbv_tactic.cpp:129`),
  which is `sat` unless `parallel.enable`, never set by nelli.
  `bv-divrem-bounds` (5.1 only) has no API name and is omitted: a
  goal-selected simplification lost on 5.1, cheap and measured in 4.2.
- QFNIA': above 20 MB `cofactor-term-ite` is skipped and above 100 MB the
  bit-blasting arm is skipped (`skip_if_failed` swallows the `max_memory`
  failure, `fail-if-undecided` then fails the arm), so the default runs
  the preamble without its last step and then `try_for(smt, 2 s)`. Minus
  wall clock, the first alternative that is not time-bounded is the last
  `mk_qfnia_smt_solver` (`:118-124`): `simplify [som]; smt`. The `nlsat`
  alternative (`:107-116`) is wall-clock bounded and goes with the rule;
  what that loses is section 6, fork 1.
- QFLIA': `ilp-model-finder` and `bounded` are wall-clock staged and go;
  `pb` and `quasi-pb -> lia2sat` are goal-selected and ungated and may stay,
  but they need `fail_if` / `fail_if_not` on probes (`is-pb`, `is-quasi-pb`,
  `is-unbounded`, `is-qfbv`), which nim-z3 does not bind (section 2.2).
  Stage A ships QFLIA' without them and measures; stage B adds them only
  if a pinned linear-Int verdict is lost (section 2.4).
- One pipeline for both Z3 versions, the 5.1 form (fork 2): the pins are
  recorded per version already (`z351` branches), and a single nelli-owned
  pipeline is the thing being pinned; mirroring each version's preamble
  would make nelli's unit counts depend on a per-version table nelli
  maintains, for no verdict it can show.

### 2.2 nim-z3 API

Everything stage A needs exists in the vendored nim-z3 (`_deps/z3/src/z3`,
which `readlink` resolves to the milpa CAS entry the lock names):

- `mkTactic(ctx, name)` (`tactic.nim:185`), `andThen` (`:206`), `orElse`
  (`:211`), `withParams(t, p)` (`:228`, `Z3_tactic_using_params`),
  `newSolverFromTactic(ctx, t)` (`:329`), `tacticSkip`/`tacticFail`
  (`:193,198`);
- `mkProbe(ctx, name)` (`probe.nim:68`), `mkProbeConst`, `and`/`or`/`not`
  on probes (`:115-124`), `cond(probe, t1, t2)` (`:150`), `tacticWhen`
  (`:159`);
- `newParams`/`set` for the bracketed parameters; `fmodPipeline` is the
  in-tree precedent (`walk_solve.nim:4351-4354`).

Stage B only (the LIA SAT arms) needs `Z3_tactic_fail_if(c, p)` and
`Z3_tactic_fail_if_not_decided` is already reachable as the named tactic
`fail-if-undecided`. `Z3_tactic_fail_if` is not in `ffi.nim` (grep: only
`Z3_tactic_cond`/`Z3_tactic_when`). To add it, per the memory rule: in
nim-z3 `src/z3/ffi.nim` beside `Z3_tactic_when` (`:1017`) add
`proc Z3_tactic_fail_if(c: RawZ3Context, p: RawZ3Probe): RawZ3Tactic
{.cdecl, header: "z3.h".}`; in `src/z3/probe.nim` beside `tacticWhen`
add `proc failIf*(p: Z3Probe): Z3Tactic` (wrap with `wrapTactic(p.ctx,
...)`) and `proc failIfNot*(p: Z3Probe): Z3Tactic = failIf(not p)`; push
nim-z3, then bump nelli's `milpa.lock` to the new ref and check
`readlink -f _deps/z3` matches (deps-symlink-drift memory). Not needed for
stage A.

### 2.3 Sequence theory off, and the simple solver

`seqTheory = false` stays a configuration, as a parameter of the `smt`
stage, not a solver kind: `SMT(false)` is `withParams(mkTactic("smt"),
{string_solver = none})`. Two spellings exist in Z3's own tactics
(`qflia_tactic.cpp:65` sets `smt.logic` prefixed, `:66` sets
`arith.branch_cut_ratio` unprefixed), and S8r found that the 4.13.4
combined solver ignored the prefixed solver-level setting while the simple
solver honoured it. So the slice pins it rather than assuming it: the
existing probe shape (`theoryFreeSimple`, `walk_solve.nim:4136-4158`:
`str.len(x) < 0` is UNSAT only under the sequence theory) is run against
`SMT(false)` with the unprefixed and the prefixed spelling on both Z3s,
and the spelling that answers SAT on both is the one built in; if neither
does on 4.13.4, `SMT(false)` on 4.13.4 falls back to `newSimpleSolver`
exactly as `querySolver` does today (`:4375`), and the pin records that.
With the spelling pinned, `theoryFreeNeedsSimple` (`:4130`, a threadvar
in the D3 include census) and `theoryFreeSimple` are deleted, and the
export at `walk_solve.nim:8537` with them.

The simple solver is otherwise not needed: its one role (S8r) was to
honour `string_solver = none` where the combined solver's tactic arm did
not, which the explicit `smt` stage now settles; and the smt core the
`smt` tactic runs is the same `smt::kernel` the simple solver is
(`smt_tactic_core.cpp:139`), differing only in the preamble that precedes
it. The 4.13.4 theory-free counts move with that preamble (section 4.3).

### 2.4 Stages

- Stage A: the pipeline of 2.1 without the LIA SAT arms. Ships with the
  memory-invariance pin (slice 2a), the version bump and the re-pins.
- Stage B: only if the corpus (section 4) shows a pinned linear-Int
  verdict decided today and undecided under stage A, add the goal-selected
  `pb` / `quasi-pb -> lia2sat` arms with the nim-z3 `failIf` addition of
  2.2. If the corpus shows no such loss, stage B is not done and the row
  records that the arms were dropped by measurement.

## 3. Construction sites in `src/` and the change at each

There is exactly one solver constructor in `src/`: `querySolver`
(`src/nelli/smt/walk_solve.nim:4356-4388`). Every other site reaches it.

| Site | Today | Change |
|---|---|---|
| `walk_solve.nim:4374-4376` `querySolver` | `fmod -> newSolverFromTactic(fmodPipeline)`; `not seqTheory and theoryFreeSimple() -> newSimpleSolver`; else `newSolver` | `fmod` arm unchanged; else `newSolverFromTactic(ctx, nelliDefaultPipeline(ctx, seqTheory))`. The `rlimit`, `timeout`, `random_seed` params (`:4377-4387`) stay as solver params (the API applies `rlimit` and `timeout` around any solver kind, 1.1); `smt.string_solver` moves into the pipeline per 2.3 |
| `walk_solve.nim:4130-4158` `theoryFreeNeedsSimple`, `theoryFreeSimple` | per-thread probe on `newSolver` | deleted once 2.3's pin lands; the D3 include census (`tests/tsymex_0016_d3_include_census.nim`) and the export list (`:8537`) updated |
| `walk_solve.nim:4351-4354` `fmodPipeline` | explicit, ungated | unchanged |
| `walk_solve.nim:4457-4521` `ownContextSolver` | calls `querySolver(own, inOwn, bound, seqTheory, fmod)` at `:4508` | code unchanged; the doc comment's "the units follow the process's Z3 memory too, RFC-0016 S8cj" (`:4471-4472`) is removed, and `concreteScratchCheck`'s and `tsymex_rfc0005_s8by_remainder`'s headers go back to "a function of the query and the Z3 version" |
| `walk_solve.nim:4531-4603` `ownContextCheck` | second-share re-solve on the same solver | unchanged: on a tactic solver `setParams(rest)` then `check` re-applies the pipeline to the whole goal (`tactic2solver.cpp:222-240`), which is what the combined solver did too (no push, no new assertion: solver 1 again, 1.1). The `meta.fmod` no-core rule (`:4586-4587`) generalises to every tactic solver: rename the flag to `tacticSolver` and set it for the new pipeline too, since `tactic2solver` gives no core either; the only assumption check (S8k step 2) is on sequence queries, so no verdict moves from this |
| `walk_expr.nim:2013` | `ownContextCheck(ownContextSolver(ctx, folded, rlimit))` | unchanged |
| the 27 `ownContextSolver` calls in `walk_solve.nim` (5829-7200) | | unchanged |
| `src/nelli/smt/runtime.nim` | re-exports `walk_solve.querySolver` (`:85`); no solver is built there | unchanged. The brief's "runtime.nim around 13988" is not a construction site in this tree (`:13975-14005` is `annotationViolations`/`parseErrors` field docs); `grep newSolver src/nelli/smt/runtime.nim` is empty |
| `probeContext()` users | only `theoryFreeSimple` builds a solver on it | none after its deletion |
| new: `src/nelli/smt/pipeline.nim` (or a section of `walk_solve.nim`) | | `nelliDefaultPipeline(ctx, seqTheory): Z3Tactic`, with `PREAMBLE`, `QFBV'`, `QFNIA'`, `QFLIA'` as named procs so a test can build and print each |

No raw Z3 handle is added (every call is through nim-z3 wrappers), so the
CRH-07 rawhold census needs no allowlist entry; it is run anyway (standing
rule).

## 4. Measurement plan

### 4.1 The corpus

S8ci's 54 (suite, Z3) cells are 27 heaviest solver-bound `tsymex_*`
suites on Z3 5.1 and 4.13.4, decided by a rule stated before the data
(RFC-0016 table row PRC-31: least Z3 units; no cell worse than +25% and
+1M). The cell list lived in `jobs/s8ci.md`, which is not in this tree
(`find -name 's8ci*'` is empty; the handoff names no list). First step of
the implementing slice: recover it (`git log --all -S s8ci.md`, or the
`rfc-0016-s8ci` branch); failing that, reconstitute it as the 11 suites
the RFC text names (`s8by_remainder`, `s8bp_isolation`, `r4_strip`,
`s8bb_replace_d`, `s8bb_remainder_b`, `s8cn_views_e`, `s8cn_step1d`,
`s8aq_remainder`, `b10_integration`, `ti_tuple`, `configdefaults_b`) plus
the next suites by `ownContextUnits` from one `-d:symexQueryStats` sweep
on 5.1 until 27, and commit the list as `docs/rfc/0016-research/int43/
corpus.txt` so the next slice does not reconstitute it again.

Runs: eos only (`eosrun.sh`, two labels per Z3: `int43-base-<z3>` at
`474dcd8a`, `int43-tac-<z3>` at the slice sha), c backend for all 27, cpp
for the suites with cpp-specific pins (`s8bm_stability`, `s8by_remainder`,
INT-44's history). `-d:symexQueryStats` on, so units are in the log
whether or not a check fails (`unittest` prints checkpoints only on
failure). Record per cell: verdict counts (`sxSat`/`sxUnsat`/`sxUnknown`
per `pinFind`), `ownContextUnits`, `ownContextRawUnits`, wall time, and
`Z3_get_estimated_alloc_size` at the heaviest solve (the findings' slice 4
stamp, `allocMB=` in `N45STATS`, is worth doing first since it is the
regime witness).

Acceptance (pre-registered): (i) no verdict decided at base is undecided
under the tactic on either Z3 except where section 6 says so by name;
(ii) every cell of the else arm (sequence-mentioning or mixed queries)
has identical units at base and under the tactic on the same Z3, which
proves the PREAMBLE reproduction; (iii) the memory-invariance pin (slice
2a) is green on both Z3s and both backends. Unit totals are reported but
are not a gate: the regime is changing by decision.

### 4.2 Pins that may move

Inventory (grep of `units`, `rlimitDelta`, `rawDelta`, `z3Version()` /
`z351` over `tests/t*.nim`; counts are hits per file):

| Test | units | rlimitDelta | rawDelta | version branch | Expected |
|---|---|---|---|---|---|
| `tsymex_rfc0005_s8by_remainder` | 11 | 2 | 0 | `z351` | `:289-290` exact `3_062_336` / `786_490` move; `lastNl` is a sequence query that takes the `preamble; smt` arm in both pipelines, so the move is 2b's, not a QFNIA/else mix (re-pinned `3_057_125` / `5_875_054`, session 5); `:219` stays exact |
| `tsymex_rfc0005_s8bm_stability` | 4 | 5 | 2 | yes | moves (Int queries) |
| `tsymex_rfc0005_s8bp_isolation` | 6 | 3 | 0 | | moves |
| `tsymex_rfc0005_s8ba_remainder_c` | 2 | 1 | 2 | yes | may move |
| `tsymex_rfc0005_s8ay_remainder_d` | 2 | 2 | 0 | | may move |
| `tsymex_rfc0005_s1c_verdict` | 2 | | | | may move |
| `tsymex_r6_n36_raise_degrade`, `_d` | 2, 2 | | | | may move |
| `tsymex_0016_int59_fpinterval` | 2 | 1 | | | fp: `qffp` unchanged, likely stays |
| `tsymex_rfc0005_s8cn_step1d`, `_b` | 1, 1 | | | | `grow_stale_dead` verdict (known-red `nightly-cpp-known-red.txt:9`, `nightly-z3-4.13.4-known-red.txt:7`): re-measured, see fork 1 |
| `tsymex_rfc0005_s8ag_indexsplit_b` | 1 | | | | may move |
| `tsymex_0016_int74_renderslice`, `int57_strlenstall` | 1, 1 | 1, 1 | | | sequence queries: else arm, must not move |
| `tsymex_rfc0005_s8cf_point`, `_b` | | | 2, 2 | | may move |
| `tsymex_rfc0005_s8au_remainder_c` | | | | yes | may move |
| `tsymex_rfc0005_s8aj_remainder_c`, `s8ad_remainder`, `s8ac_remainder`, `_b` | | 1, 2, 3, 1 | 2, 2, 2, 0 | | may move |
| `tsymex_0016_w41n_floatarms`, `w41m_floatunits` | | 2, 1 | | | fp arms: likely stay |
| `tsymex_0016_int62_packcost`, `int61_strlenbound` | | 1, 2 | 0, 2 | | sequence: must not move |
| `tsymex_0016_s8ci_eqsplit` | | | | | the seven-eighths share was chosen on the default; its tied-lengths pin is re-run, the share is not re-tuned in this row |
| `tsymex_0016_int43_ctxleak` | | | | | the one-context footprint (17,304,048 B) is measured in-run, so it self-adjusts; re-run both Z3s |

The only exact `==` numeral unit pins in the tree are `s8by_remainder:
289-290`; every other unit pin is relational or a delta, and moves only
if its query changes arm or regime.

### 4.3 Re-sourcing a moved pin

A pin that moves is re-pinned by name with the new measurement and its
source (eos label, Z3 version, backend, sha), in the same test, with the
old figure kept in the comment as history (`s8by_remainder:281-283` is
the form). Never loosened: no `>=` where there was `==`, no widened
tolerance, no raised budget constant in `budget.nim`. A verdict that was
decided and is now `sxUnknown` is not absorbed: it is pinned by name as
the current behaviour (`pinFind` with the `sxUnknown` recorded and the
decided twin kept as the target) and a remainder row is opened with both
measured figures. The 4.13.4 theory-free counts (section 2.3) and
`lastNl`'s 4.13.4 count (`:290`) are the two re-pins known in advance;
the latter is re-recorded as the pipeline's deterministic figure. The
786,490 against 5,992,405 question is closed by the HANG-1 A/B (the 16x
charge on 347,061 raw units), not by a regime: 786,490 is a pre-HANG-1
count that HANG-1 left stale on 4.13.4.

## 5. Slices (TDD, at most 2-3 modules each)

1. **2a RED: memory invariance.** New `tests/tsymex_0016_int43_memregime.nim`
   (one module; registered in `nelli.nimble` beside `s8by_remainder`,
   `:1671`). S8by's scratch query (`x > 1, y > 1, x < 2000, y < 2000,
   x * y == 1022117`, SAT) through `concreteBranchOutcome` and its UNSAT
   twin (a prime product in the same bounds); solve once; then hold
   ballast that Z3's counter sees (eight live `newContext()`s each with
   3000 Int constants, S8cj mode 17, about 150 MB; `malloc` ballast does
   not count, mode 19); solve again; `check units2 == units1` and
   `outcome2 == outcome1` for both twins; release the ballast. RED today
   on 5.1 (72k -> 876k) and 4.13.4 (26.6k -> 24.9k). Second test in the
   same file, static: `src/nelli/smt` builds no `tryFor` and no
   `mkProbe("memory")` (the `$simplify(` static pin is the precedent).
   Floor pin `parseInt(symexWalkerVersion) >= 1032`.
2. **2b GREEN: the pipeline.** `src/nelli/smt/pipeline.nim` (new) with
   `nelliDefaultPipeline` and its named parts; `walk_solve.nim:4374-4376`
   switched; `string_solver` spelling pinned per 2.3 in a third test of
   the 2a file (`str.len(x) < 0` SAT under `SMT(false)` on this Z3);
   `theoryFreeSimple` deleted with its threadvar and export; D3 include
   census updated. `symexWalkerVersion` `994 -> 1032` in
   `canonicalize.nim:2791` with the lineage bullet `RFC-0016 INT-43
   (994->1032; base = the walker at your branch point)`; CR2 pin
   (`tests/tsymex_phase15_CR2_cachekey.nim:2103`) replaced by `"1032"`
   with its doc line. Local c build of the 2a file only; mutation check:
   revert `querySolver` to `newSolver` and confirm 2a's first test fails.
3. **2c re-pins.** Corpus runs per 4.1 on eos (both Z3s, c; cpp where
   named). Re-pin by name per 4.3: `s8by_remainder:289-290`, the 4.13.4
   theory-free counts, and whatever 4.2 shows; update the two known-red
   files for `s8cn_step1d`; correct the three doc comments of section 3.
   Tests only, plus doc comments.
4. **2d stage B (conditional).** Only on a lost linear-Int verdict in 2c:
   nim-z3 `failIf` (2.2), lock bump, the `pb` / `quasi-pb -> lia2sat` arms
   in `QFLIA'`, re-run the LIA cells. Two repos, one module each.
5. **2e bookkeeping.** `docs/rfc-data/0016-worklist.toml`: INT-43's title
   corrected (section 1.2's thresholds; the 1.66x is closed by the
   findings), state per the result; remainder rows for any named verdict
   loss (fork 1) and for the `bv-divrem-bounds` omission if 4.2 shows it
   matters; handoff entry at the bottom of
   `0016-native-parity-hardening.handoff.md`; `scripts/check-worklist.sh
   write`; then universe, crh07 census and d3 census on eos.

## 6. Forks

1. **What the rule deletes may have decided something.** Three arms go:
   `qfnia`'s nla2bv bit-blasting (72k on factoring; only ever available
   under 100 MB, so no real walk had it: not a loss to a consumer, a loss
   to the small-test figures), `qfnia`'s 3-second `nlsat` stage (a
   nonlinear query the smt core's `nla` cannot decide under its `rlimit`
   but `nlsat` decides in 3 s is now `sxUnknown`; on 5.1 `nlsat` is also
   the site of the `mk_unique` VERIFY failure, S8cj item 2, so on 5.1 that
   arm mostly returned unknown anyway), and `qflia`'s no-cut and `lia2sat`
   wall-clock stages (bounded ILP models found by SAT within a window).
   `grow_stale_dead` (`s8cn_step1d`) is the named candidate: an UNSAT the
   default reaches only past seven eighths of 20M units, under
   `seqQueryRLimit`; whether QFNIA'/else decides it is a measurement, and
   if not it stays a precision row with the figure, never a raised bound.
   If the corpus shows that no explicit tactic decides what the default
   decided, what is lost is those verdicts on those queries, and the
   gain is that every remaining verdict means the same thing in a test
   process, a CI shard and a consumer's walk. The decision already taken
   accepts that trade; this fork only asks that the loss be named per
   query in 2c.
2. **One pipeline or one per Z3 version.** Recommended one (5.1's
   preamble on both), section 2.1. The alternative mirrors 4.13.4's
   preamble (no `solve-eqs`, unlimited `lia2card`) when `z3Version()` is
   4.13.4, keeping 4.13.4 closer to its own default at the cost of a
   version table in nelli.
3. **`bv-divrem-bounds` cannot be built on 5.1 through the API.** QFBV'
   omits it on both versions; a BV-only cell whose units or verdict move
   for that reason is recorded, not worked around.
4. **The S8ci share.** `eqsSplitShare` (seven eighths) was tuned against
   the default's search; under the new pipeline the first share runs a
   different preamble. This design does not re-tune it (a separate
   measured change); 2c reports whether `s8aq_rfind_before_piece` and
   `grow_stale_dead` still hold at seven eighths.
