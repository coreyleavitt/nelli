+++
type    = "rfc"
id      = "0016"
title   = "RFC — native-parity hardening: the walker agrees with the compiled program, or declines"
state   = "in-progress"
wiring  = "proven"
review  = "floor"
profile = "rfc-flow@6"
blocked_by = ["0005"]
size = "l"
value = "high"

[[item]]
id       = "exit-criterion"
title    = "What exit criterion closes an open-ended RFC tracked by findings rate?"
question = "Should RFC-0016 close on §3.3's proposal (work list empty, 500 fuzzer CPU-hours with no new soundness finding in the last 250, and a release cycle with no consumer soundness finding), or on a different criterion?"
state    = "resolved"
owner    = "corey"
kind     = "design"
reversible = "reversible"
recommendation = "exit-criterion.A"
lean     = "A gives a stated, measurable bar that shrinks only when search stops finding things; the figures are a starting point and can be revised without changing the shape."
choice = "exit-criterion.B"
reason = "Corey 2026-11-06: close on an empty work list only; no fuzzer-hours or quiet-cycle bar"

[[option]]
id    = "exit-criterion.A"
of    = "exit-criterion"
title = "§3.3's proposal: empty work list, 500 fuzzer CPU-hours with none new in the last 250, one quiet release cycle"
cost  = "About two weeks of the 12-core worker per window, and it waits on the fuzzer (slice D1) existing."

[[option]]
id    = "exit-criterion.B"
of    = "exit-criterion"
title = "Work list empty only"
cost  = "Cheap and familiar, but it is the RFC-0005 bar, whose list grew by remainders and never shrank."

[[item]]
id       = "upstream-reports"
title    = "File the three upstream reports in §5.6?"
question = "Should the Nim raise-path destroy, the Z3 mk_unique check and the Z3 spacer pob_queue::reset invalid read be filed upstream now, or held?"
state    = "resolved"
owner    = "corey"
kind     = "risk"
reversible = "one-way"
recommendation = "upstream-reports.B"
lean     = "File the Nim and spacer reports, which have reductions; hold mk_unique until S8cj reduces it, since the sort did not reproduce it at e497dcf."
choice = "upstream-reports.B"
reason = "Corey 2026-11-06: file the Nim raise-path destroy (UPS-01) and the Z3 spacer pob_queue::reset invalid read (UPS-03); hold mk_unique (UPS-02) until S8cj reduces it"

[[option]]
id    = "upstream-reports.A"
of    = "upstream-reports"
title = "File all three now"
cost  = "The mk_unique report has no reduction yet and may not reproduce."

[[option]]
id    = "upstream-reports.B"
of    = "upstream-reports"
title = "File the two with reductions; hold mk_unique for S8cj"
cost  = "A second decision later for mk_unique."

[[option]]
id    = "upstream-reports.C"
of    = "upstream-reports"
title = "Hold all three"
cost  = "Upstream fixes, which nelli and nim-z3 both work around today, do not start."

[[item]]
id       = "fork-c-clean-replay"
title    = "RFC-0005's fork (c): a gated clean replay as a safety net for clean-path sxSat (INF-02)"
question = "Should a clean-path sxSat also be replayed natively, gated by a setting, so that a false sxSat on a clean path is caught at verdict time?"
state    = "resolved"
owner    = "corey"
kind     = "design"
reversible = "reversible"
recommendation = "fork-c-clean-replay.A"
lean     = "The blockers were trusted verdicts on clean paths; a replay gate would have refuted the false sxSat half of them, at a run-time cost a setting can switch off."
choice = "fork-c-clean-replay.B"
reason = "Corey 2026-11-06: no clean-path replay setting; rely on native pins and the differential fuzzer"

[[option]]
id    = "fork-c-clean-replay.A"
of    = "fork-c-clean-replay"
title = "Add it, off by default, on in nelli's own suites and the differential fuzzer"
cost  = "Replay runs the SUT at verdict time on clean paths too: effects and wall time for whoever turns it on."

[[option]]
id    = "fork-c-clean-replay.B"
of    = "fork-c-clean-replay"
title = "Do not add it; rely on native pins and the fuzzer"
cost  = "A false sxSat on a clean path reaches a consumer unless a pin or the fuzzer finds the shape first."

[[item]]
id       = "fromcache-field"
title    = "Remove the always-false SymexResult.fromCache, or keep it?"
question = "SymexResult.fromCache is never true, because symexFind has no cache (WA-11). Should 0.10.0 remove the field, a breaking change, or keep it documented as always false until a symexFind cache exists?"
state    = "resolved"
owner    = "corey"
kind     = "design"
reversible = "one-way"
recommendation = "fromcache-field.A"
lean     = "Removing it breaks every caller that reads it and gives no user anything, since it already reads false; keep it until a symexFind cache gives it a producer, or remove it then if that cache never comes."
choice = "fromcache-field.B"
reason = "Corey 2026-11-06: remove SymexResult.fromCache in 0.10.0 with a migration note; the release breaks the API anyway and the field has no producer"

[[option]]
id    = "fromcache-field.A"
of    = "fromcache-field"
title = "Keep it, documented as always false, until a symexFind cache exists"
cost  = "A field with no producer stays in the public type, which the zero-tech-debt rule counts as dormant substrate; its doc must stay accurate."

[[option]]
id    = "fromcache-field.B"
of    = "fromcache-field"
title = "Remove it in the next minor (0.10.0), with a migration note"
cost  = "A compile break for every reader of the field, for no change in what any program observes."

[[claim]]
id    = "fromcache-field.c1"
of    = "fromcache-field"
text  = "No code path sets SymexResult.fromCache to true; its doc says it is always false because symexFind takes no ExampleDatabase."
basis = "read"
ev    = ["src/nelli/smt/types.nim#/fromCache\\*: +bool/", "src/nelli/symex.nim#/macro symexFind\\*/"]

[[claim]]
id    = "fromcache-field.c2"
of    = "fromcache-field.A"
text  = "The cache-hit flag users can read is SymexFinding.fromCache, which symexFindAllWitnesses sets on a hit, so keeping the SymexResult field costs no user a signal."
basis = "read"
ev    = ["src/nelli/engine/types.nim#/fromCache\\*/"]

[[decision]]
id       = "D-0016-1"
state    = "settled"
title    = "RFC-0016 closes when the §5 work list is empty: every item fixed with native pins, or its decline recorded with the reason it stays. No fuzzer-hours window and no quiet-release-cycle bar"
resolves = ["exit-criterion"]

[[decision]]
id       = "D-0016-2"
state    = "settled"
title    = "No gated clean-path replay. A false sxSat on a clean path is caught by native pins and the differential fuzzer (D1), not at verdict time"
resolves = ["fork-c-clean-replay"]

[[decision]]
id       = "D-0016-3"
state    = "settled"
title    = "File UPS-01 (Nim raise-path destroy) and UPS-03 (Z3 spacer pob_queue::reset invalid read), the two with reductions; hold UPS-02 (mk_unique) until S8cj reduces it"
resolves = ["upstream-reports"]

[[decision]]
id       = "D-0016-4"
state    = "settled"
title    = "Remove SymexResult.fromCache in 0.10.0 with a migration note (INT-39). That release breaks the API anyway, and the field has no producer"
resolves = ["fromcache-field"]

[[decision]]
id       = "D-0016-5"
state    = "settled"
title    = "Wave 1 (the seven clean false verdicts of §5.0) ships as 0.9.2, after the /architect rounds on §8-§13"

[[decision]]
id       = "D-0016-6"
state    = "settled"
title    = "Tracking is about twenty quipu rows plus the generated universe ledger (§8.2), not one row per cell"

[[decision]]
id       = "D-0016-7"
state    = "settled"
title    = "--mm:refc is refused by name at symexFind macro time (admitBuild, §8.3), not modelled"

[[decision]]
id       = "D-0016-8"
state    = "settled"
title    = "Int-offset soundness (N24, #166, #169) is owned by RFC-0014; RFC-0016 carries a pointer row only"

[[decision]]
id       = "D-0016-9"
state    = "settled"
title    = "No signed-wrap setting: C undefined behaviour is an outcome the build profile defines (K10, §9)"

[[slice]]
id    = "D1"
title = "Differential fuzzing harness (§4, §10): K8a skeleton with one family in Wave 2, families from the admission tables in Wave 4"
state = "in-progress"

[[slice]]
id    = "W1"
title = "Wave 1 / 0.9.2 (§11): INF-05 and the 0.9.1 baselines, K9a, W1-c3, W1-a, W1-c1a/b, W1-c2, W1-p, W1-b/e/g/f, W1-d1a/b/c, W1-d3, W1-d2 (round), K1-0, W1-m, W1-z (20 rows): the seven false verdicts of §5.0 end to end, plus W-20/21/26/31/33/52, the walker on MSVC, the release gate"
state = "done"

[[slice]]
id    = "W2"
title = "Wave 2 (§11): K5a build profile first, CI-A1/A2/A3 and CI-B legs incl. symex-msvc, K9b, ADM-1, K2-s census, K1a-cells/ids/last/ci ledger over the TOML work list, K7a/b Survivors and CapKind, K2-0 probe batch, K9d-0, K8-0, K8a-gen/job/sink, S8cj, W2-z"
state = "done"

[[slice]]
id    = "W3"
title = "Wave 3 / 0.10.0 with Wave 2 (§11): admission tables K2a-c, K3a-c (type class, memory, pragma), K4a-table/dispatch/guard, K4b/c, K5b refusals, K6a-c, K10a-target/axis/float/concolic, K10b (round), K10c/d, PRC-01/02, W3-z"
state = "done"

[[slice]]
id    = "W4"
title = "Wave 4 (§11): K8b fuzzer and metamorphic families with pairwise floor, K8c sanitizer job, K7c, K9c, K9d, K9e pin strength, K2a-fail, H1 hygiene, precision rows, W4-z allowlists emptied and §12 checked"
state = "in-progress"

[[slice]]
id    = "S8cg"
title = "Batch-7 integration findings (items 2, 3, 4, 5, 7, 8): var openArray view copied at the call, read-only later arguments, ti_tuple and bb_rep_sym_empty_hit exact again, index call through a proc value, timing"
state = "pending"

[[slice]]
id    = "S8ch"
title = "S8cc's remainder: address of a global in a walked callee, unsafeAddr of a by-value array formal"
state = "pending"

[[slice]]
id    = "S8ci"
title = "S8by's item 3 reopened: a term order that earns its cost, r4_strip back to S8bm, wide factoring decided again"
state = "pending"

[[slice]]
id    = "S8cj"
title = "S8by's process-level findings: thread-history spend; Z3 5.1's mk_unique check on wide factoring"
state = "pending"

[[slice]]
id    = "S8ck-r"
title = "S8ck after item 1: nim-z3 leaks, Z3Ast hooks, nim-z3 suite on Z3 5.1, leak gate that fails on invalid access, examples in nim-z3 CI, spacer reduction, generated hooks on the raise path"
state = "pending"

[[slice]]
id    = "S8co"
title = "S8cf's remainder: auto-possession, ignore_skip_arg, detect_repeat on the JIT, SKIP:NAME counts, (*ANY) under the JIT scan, replace and count gaps, unbounded refutation past the safe length"
state = "pending"

[[slice]]
id    = "S8cp-r"
title = "S8cp items 4-8: rc=139 of p7, n42 on cpp, stack size off Linux, declined shapes, declined magics"
state = "pending"
[[slice]]
id    = "rv0005-lows"
title = "The RFC-0005 code review's open Lows (INT-28 to INT-38 less INT-31 and INT-33): replay child hardening, cache-key coverage, replay and settle policy, fuzzer-path liveness, design cleanups, exit-group guards, finding-collector edges, precision probes, cache hygiene"
state = "pending"

[[audit]]
id = "review-1"
closes = "review"
verdict = "pending"
at = "c53ea0f89f8cfba7c89dd6f88a9277e36ffeb393"
owner = "corey"
date = 2026-11-07
reason = "0.9.2 code review opened over e769b87d..d9086529: round 1 found SC2 (High, fixed), D1 (High, open), M2-M6 and N1 (fixed); ledger 0016-review"
ledger = "0016-review"

[[audit]]
id = "wiring-1"
closes = "wiring"
verdict = "proven"
at = "785c4a6a2f952115445555e4efedf814cf8552c2"
owner = "corey"
date = 2026-11-07
reason = "Wave 1 wiring audit (two lenses at c0f59ca6): S1-S4 soundness and P1-P4 fixed with RED/GREEN pins (af8de076, 96165e3a, d9086529); F3-F5, F7, F10-F12 fixed (06ac34b9); K1-0 join green on c, cpp and z3-4.13.4 at d9086529, on c and cpp in CI; mingw/MSVC joins and rowOf deferred to Wave 2 (K1a-ci, K5a)"

[[audit]]
id = "review-2"
closes = "review"
verdict = "floor"
at = "205e20e50ee6b1ef2564a4bf00571b86386a8d53"
owner = "corey"
date = 2026-11-07
reason = "round 2, 0 C/H/M at 6a242791; round 1 fixed SC2, D1, M2-M6, N1; open Lows filed as INT-42"
ledger = "0016-review"

[[audit]]
id = "review-3"
closes = "review"
verdict = "pending"
at = "a72c7334f5218f208f7f04402647b4b8f7b0b4ba"
owner = "corey"
date = 2026-11-11
reason = "0.10.0 code review opened over 882a6f73..a72c7334 (Waves 2-3, W3-z landed at a72c7334); prior floor was the 0.9.2 Wave 1 surface e769b87d..d9086529"
ledger = "0016-review"

[[audit]]
id = "review-4"
closes = "review"
verdict = "floor"
at = "ce1b4c38a46a3bdd54877700feb0f05ab9fcb85e"
owner = "corey"
date = 2026-11-16
reason = "round 9, 0 C/H/M at f9315911; release head ce1b4c38 (two test-only CI fixes), CI 5/5 green, sweep vs 3418bd15 no unexplained regression"
ledger = "0016-review"

[[audit]]
id = "review-5"
closes = "review"
verdict = "pending"
at = "5ae4e19f525ace72f0ee27a407f9dbc9f8e6c71e"
owner = "corey"
date = 2026-11-20
reason = "0.11.0 code review opened over 36e6e6a5..5ae4e19f (Wave 4: INT-34 module split, int6 check-push regions and opaque scan, K9e pin strength 92.9, wiring fixes A1-A5/B1-B10/C1-C9); prior floor review-4 was the 0.10.0 surface 882a6f73..a72c7334"
ledger = "0016-review"

[[audit]]
id = "review-6"
closes = "review"
verdict = "floor"
at = "b5ef85bd7c1078bda75f6ffb8cc90e90c017d4e3"
owner = "corey"
date = 2026-11-27
reason = "round 13, 0 C/H/M at b5ef85bd (walker 508); rounds 1-13 over 36e6e6a5..b5ef85bd incl. toolchain patch 0010 and the check-option resolver; round-4 checkpoint chose the structural fail-closed resolver; round 11 F1/F3 fixed at 32828075"
ledger = "0016-review"

[[audit]]
id = "wiring-2"
closes = "wiring"
verdict = "proven"
at = "b5ef85bd7c1078bda75f6ffb8cc90e90c017d4e3"
owner = "corey"
date = 2026-11-27
reason = "Wave 4 wiring audit over 36e6e6a5..5ae4e19f: A1-A5, B1-B10, C1-C9 fixed at f2583af2/5ae4e19f; the check-option resolver is reached from every symex check through routineChecks (text scan live on the published toolchain, pinned by the _scan twins in CI); the getCheckOptions path runs end to end on the patched toolchain (tsymex_0016_w4_getcheckopts green locally) and goes live in CI when toolchain patch 0010 publishes (fork Actions currently disabled)"
+++

# RFC — native-parity hardening: the walker agrees with the compiled program, or declines

- **Status:** in-progress — opened 2026-11-02 when Corey split RFC-0005.
  RFC-0005 ends at the 0.9.0 tag, once every open soundness item that is
  worse than `main` (6cbfe8f) is fixed. Everything else moves here: soundness
  items with the same severity as `main`, precision gaps, crashes and hangs
  that match `main`, CI and test-time work, and the exact models behind the
  declines RFC-0005 added. Nothing was dropped. This RFC is open-ended: it has
  no fixed slice list, and it is tracked by the rate of new findings (§3). The
  exit criterion is §3.3: the work list empty (Corey, 2026-11-06, item
  `exit-criterion`), measured as §12 defines it. **Revised 2026-11-06 by
  `/architect` round 1:** a read-and-probe of the whole walker surface found
  seven clean false verdicts no row named (§5.0), so §8-§13 add a closure
  design (one admission mechanism, a generated universe ledger, undefined
  behaviour as an outcome) and a slice order; round 2 the same day reshaped
  admission into per-axis verbs, corrected §9 (shifts are defined), split
  Wave 1 into slices with RED specs, and reconciled §5 against head; round 3
took test and tracking metadata out of the admission rows, fixed the
undefined-behaviour sink to decide at the op, made `-d:nelliFwrapv` produce
the flag, added MSVC, the 4.13.4 tooling and publication to the 0.9.2 gate,
and gave every finish-line item and intake sink a producing slice; round 4
(2026-11-07) named the property the RFC lives on and runs it end to end in
Wave 1 (K1-0), added the trust base (§2.5), made admission a proof the IR
demands, moved the work list to TOML, split the build profile by when it is
known, routed undefined behaviour through the crash channel with an eager
check and the `Degrade` token, reordered Wave 1 (INF-05 and the release-asset
baselines first), split every slice that crossed three modules, and added
cost, docs, metamorphic and mutation figures to the finish line.
- Category: symex
- Size: L
- Value: high
- **Depends on:**
  - RFC-0005 (branch-scoped-degrade / soundness channels) — hard. Every item
    here is defined against RFC-0005's soundness channels, its decline
    lattice and its replay, and most of the moved slices are based on its
    channel branch. Work may start before the tag (S8cm is already running);
    an item that lands before the tag keeps its RFC-0005 row and is closed
    here by a native re-pin at the tag head.

**Path convention.** As in RFC-0005: bare `runtime.nim`, `types.nim`,
`canonicalize.nim`, `dsl_parser.nim` mean `src/nelli/smt/…`.

**Sources.** Every item names where it came from: an RFC-0005 slice and item
(for example "S8cd item 6"), a row of the release-blocker sort ("sort S3",
"sort U4"; the sort compared `main` 6cbfe8f with the channel at e497dcf), or a
worker report (`origin/worker-sls2:worker-reports/<name>.md`). Job files are on
`origin/worker-jobs:jobs/<slice>.md`.

## §0 — Motivation

RFC-0005 set out to separate over-approximation from under-approximation, so
that a decline caused by one did not throw away a verdict the other had
earned. It did that. It also lifted a large number of declines, slice by
slice, into definite verdicts, and that is where its release blockers came
from.

The blockers the 2026-11-02 sort found (B1–B26, plus W1 and W2) were not
twenty-eight different bugs. Almost all of them had one cause: **the model
treated a value as a private copy where Nim shares memory, or evaluated in an
order Nim does not use.** A by-value argument that Nim passes by address and
the callee then writes through a global (B3–B6). A pointer stored to a global
the path had only read (B1). A call inside an lvalue evaluated twice by the
model and once by the program (B7, B8). A set operand built eagerly or late
depending on its size (B2). A `setLen` that read the seq before its length
argument wrote it (B9). A destructor, an opaque routine or an `{.emit.}` that
writes a global the walker assumed unchanged (B22–B26). In each case `main`
declined, often by accident (a walker fault, an unregistered magic), and the
channel gave a clean, trusted, wrong verdict.

The pattern is that declines were lifted faster than aliasing was proved. A
decline is safe by construction. A definite verdict is safe only if the model
agrees with what the compiled program does, and the slices that lifted the
declines checked the shapes they were written for, not the neighbouring shapes
that share memory differently.

Hence the rule this RFC is built on:

> **A definite verdict that replaces a decline is a soundness risk until it is
> proven against native execution.**

Proving means a native run of the same SUT, on the same build, that reaches
(or provably cannot reach) the label, pinned in a test. A verdict that only
agrees with the model's own reading of the code is not proven.

## §1 — Scope

In scope:

- soundness items whose severity on the channel is the same as on `main` (the
  sort's SAME rows and anything later classified the same way);
- precision: every decline RFC-0005 added or widened, and every older decline
  a consumer can reach, gets an exact model or a recorded reason it stays;
- crashes, compile stops and hangs that `main` shares;
- CI and test-time work: the 60 s per-file convention, shard budgets, backend
  and Z3-version coverage;
- infrastructure: the differential fuzzer (§4), the findings ledger (§3),
  nim-z3 work, and upstream reports.

Out of scope: any soundness item worse than `main`. Those are RFC-0005 tag
blockers and stay there. If a finding here turns out to be worse than the last
release, it becomes a release blocker under §2.4, not a precision item.

## §2 — Rules carried over from RFC-0005

### §2.1 Fail-closed allowlists

The walker decides only what is proved and declines anything it does not
know. Concretely, a model is admitted by an allowlist of shapes it has been
checked on, not by a denylist of shapes known to be wrong. S8cq's by-value
fix is the model: an allowlist of types where Nim copies, or a callee proved
not to write; everything else declines. A new shape, a new type, a new build
setting or a new library version starts out declined. Lifting a decline is a
change to the allowlist, with its native pins in the same commit.

### §2.2 Native pins on the same build

Every row in this RFC, and every verdict a slice here changes, is pinned
against a native run of the same SUT on the same build: the same backend (c
or cpp), the same Z3 build, the same PCRE build, the same compile options.
"Same build" matters: RFC-0005 found verdicts that differ by memory manager
(`ll_*`, `lg_*` in S8cn), by set size (S8cd item 4), by PCRE build (S8bt,
S8cf) and by check options (S8cu). A pin that ran natively on one build says
nothing about another. A `sat` pin records the native hit; an `unsat` pin
records the native search that did not hit and says whether it was
exhaustive.

### §2.3 Walker version discipline

Every walker semantics change bumps `symexWalkerVersion` (`canonicalize.nim`),
updates the `==` pin in `tests/tsymex_phase15_CR2_cachekey.nim`, and adds a
`>=` floor pin in the slice's own test file. Parallel slices take provisional
numbers and the integrator assigns one number above every floor, as RFC-0005's
batches did (§7 there). A change that alters no verdict says so and leaves the
number alone.

### §2.4 The release rule

An open soundness item that is **worse than the last release** blocks a tag.
An open soundness item with the **same severity** as the last release may ship,
listed as a known gap in the release's migration note. "Worse" is decided by a
three-way table (last release, head, native) on the same build, as the
2026-11-02 sort did; a compile stop or a decline on the release against a false
verdict on the head counts as worse, and so does a false verdict on the
release against a process kill on the head (sort W1, W2). Once 0.9.0 is
tagged, "the last release" for this RFC is 0.9.0.

### §2.5 The trust base

What a trusted verdict rests on without being checked by this RFC, and what
mitigates each:

| trusted | mitigation |
|---|---|
| Z3's `unsat` | the Z3 4.13.4 and 5.1 rows run the same queries (CI-B); exhaustive native domains refute a wrong `unsat` where the domain is small; nothing refutes it outside the domain (§13) |
| nim-z3's FFI and the cache codec | ASan job (K8c); the codec's static pin and CR2 |
| the patched Nim 2.2.10 and its macro VM (the parser runs in it) | `nimVersion`/`patchset` rendered on every finding; a stock-Nim row pinned by K5b on a corpus slice, and refused if it differs; `vm_alias_guard` over a sampled slice in CI-B (the "parser VM" cell) |
| the C compiler behind native pins | native pins run on the same build (§2.2); sanitized rows (§10) |
| C flags `querySetting` cannot see (`-ffast-math`, `-ffp-contract=fast`, `-fno-strict-aliasing`, `-ftrapv`, `-fsanitize=*`) | `BuildProvenance.assumedAbsent` rendered on findings and in `docs/symex/README.md`; a `never(unobservable)` cell; K10c pins the Linux x86-64 row without contraction |

## §3 — Tracking

### §3.1 Open-ended, closed by a measured list

RFC-0005 was tracked by a slice list that grew by remainders: each slice
reported what it found and did not fix, and that became the next slice. The
list never shrank. This RFC does not close on a findings rate (D-0016-1): it
closes when §12's test says the list is empty. Findings are still recorded
with their source (slice, consumer, review, fuzzer) in the handoff's F
ledger, so that a quiet week with nobody looking is not read as progress;
the weekly rate report INF-03 proposed is dropped.

### §3.2 How a finding is recorded

Each finding gets a row in the findings ledger, kept in this RFC's handoff
(`0016-native-parity-hardening.handoff.md`, created with the first finding
recorded after this document), newest at the bottom:

| Field | Content |
|---|---|
| `F-NNNN` | sequential id |
| date | when it was observed |
| class | `soundness`, `precision`, `crash`, `hang` or `ci` (below) |
| severity vs release | `worse`, `same`, `better`, or `n/a` for precision and CI |
| source | fuzzer seed and generator version, slice, consumer, review |
| shape | the smallest SUT that shows it, or a probe path |
| release / head / native | the three-way table, with backend, Z3 and PCRE build |
| fix | slice and sha, or the reason it stays |
| state | `open`, `fixed`, `declined` (sound decline, exact model pending), `refuted` |

Classes:

- **soundness**: a trusted verdict that native execution contradicts: `sxSat`
  whose witness does not reach the label, `sxUnsat` for a label native
  execution reaches, `sxRaised` for an exception the program does not raise,
  or the reverse.
- **precision**: a decline where an exact model is possible, or a verdict
  that costs more than its budget.
- **crash**: the walker, the compiler under `symexFind`'s macro, or the
  process dies, or stops the compile on valid input.
- **hang**: a run that does not finish within its stated budget.
- **ci**: a test or leg that is slow, flaky, nondeterministic or not run.

A soundness finding that is `worse` goes to the release-blocker list of
whatever RFC owns the next tag; it does not wait in this RFC's precision queue.

### §3.3 What "done" means — **decided 2026-11-06: the work list alone**

Corey chose option B of item `exit-criterion` (decision D-0016-1): the RFC
closes when item 1 below holds. "Empty" is measured by §12: a test result,
not a reading of this list. Items 2 and 3 were the proposal and are not
part of the exit criterion; they stay here as the record of what was weighed,
and the differential fuzzer (§4) still runs as the search that feeds the work
list. The proposal was:

1. **The work list is empty**: each item in §5 is fixed with native pins, or
   its decline is recorded with the reason it stays (cannot be expressed in the
   theory, or measured as out of budget, with the number).
2. **The differential fuzzer has run 500 CPU-hours** on the full generator
   (§4) across c and cpp, Z3 5.1 and 4.13.4, Linux and at least one Windows
   leg, **with no new soundness finding in the last 250 of them**, and no new
   crash or hang in the last 100.
3. **No soundness finding from a consumer** across one full release cycle after
   the fuzzer's last soundness finding.

The figures are a starting point to argue with, not a measurement. 500 hours
is about two weeks of the 12-core worker. If the generator grows a new shape
family, the 250-hour window restarts for that family only.

## §4 — Differential fuzzing proposal

### §4.1 Why

Every blocker in the sort was found by hand: a person, or an agent, guessing a
neighbouring shape and running it natively. S8cq's report found that S8cn's
by-value decline still missed many types and routes; the next guess found more.
Hand search finds what the searcher thinks of. The rule in §0 needs a search
that does not depend on that.

### §4.2 Design

Use nelli itself. A nelli property generates SUT shapes from a small grammar,
emits each as Nim source, compiles it with `symexFind` over its labels and
with a native harness, and compares.

- **Generator.** A strategy over a typed Nim subset aimed at the defect class:
  module-level `var`s, by-value, `var`, `lent` and `openArray` parameters,
  closures and their captures, `ref`, `ptr`, `addr` and `unsafeAddr`, seq,
  string, Table, HashSet and small and large `set`s, tuples and case objects,
  `=destroy` / `=copy` / `=sink` hooks, calls inside lvalues and arguments,
  `inc` / `swap` / `setLen` / `+=`, opaque routines, and check-option pragmas.
  Each SUT has a few integer inputs and several labels.
- **Exhaustive small domains.** Inputs are drawn from small ranges (for
  example `0..7`) and declared to the walker with `symexAssume`. The native
  harness then enumerates every input, so "no native input reaches the label"
  is a proof, not a sample. This is what makes an `sxUnsat` checkable.
- **Oracle.** For each label: `sxSat` must have a witness that reaches the
  label natively; `sxUnsat` must have no input in the domain that reaches it;
  `sxRaised` must raise that exception type natively on its witness; a decline
  is never a soundness finding, and is counted for the precision rate.
- **Triage.** A disagreement is re-run on the last release. The pair gives the
  §2.4 severity automatically, so the fuzzer files `worse` and `same` findings
  separately.
- **Shrinking.** nelli's choice-sequence shrinking reduces the generated SUT,
  so the ledger records a small program, not a generated one.
- **Cost.** Compiling a one-SUT suite costs about 24 s on c (S8ca item 9), so
  each generated module carries many SUTs, and one compile serves all of them.
  The run cost is in the walk and the solver; the native enumeration is cheap.
- **Builds.** The same seed runs on c and cpp, and on both Z3 versions; a
  finding records the build. The PCRE differential leg S8co item 2 asks for is
  the same idea applied to regex, and should share the harness.
- **Where it runs.** A scheduled CI job on a Linux runner (§11, K8a),
  rotating one build row per night; it does not run on every push. (The
  first draft named the `sls2` worker, which has been offline since
  2026-11-03.) §10 revises the domain and the oracle.

### §4.3 What it is not

It does not replace native pins in slices: it finds shapes, and the slice that
fixes one still pins it. It does not test replay against real effects (quit,
foreign threads, files); the generator keeps SUTs effect-free except for
memory, unless a generator family for effects is added deliberately.

## §5 — Work list

### §5.0 Found by the 2026-11-06 research round

Six read-and-probe lenses over `83c1d304` (reports and the merged list,
W-01 to W-69 with its corrections to §5.1-§5.8, are in
`docs/rfc/0016-research/`; `MERGED-worklist.md` is the backlog this section
summarises). Seven clean false verdicts, each on the default or a documented
build; evidence V = re-run by the coordinator on one build, P = the lens ran
walker and native on one build. Every mechanism predates RFC-0005, so each is
expected to be `same` as `main`; each still gets its three-way row in W1-z.

<!-- worklist:begin 5.0 -->
| ID | Item | Evidence | Cause | Slice | State |
|---|---|---|---|---|---|
| W-01 | `except T as e:`: handler label false `sxUnsat`, raise target false `sxRaised` | V | `dsl_parser.nim:20460-20461` stores the `repr` as the type id | W1-a | closed `c0e8bd44` (2026-11-07) |
| W-02 | explicit `{.cursor.}` on a local: false `sxUnsat` and `sxSat` (c/orc, c/arc release, cpp) | V | `dsl_parser.nim:19771-19792` drops every local pragma but `noinit` | W1-b | closed `2b5a1f8e` (2026-11-07) |
| W-03 | `--panics:on`: a label after a Defect is a clean `sxSat`; natively the process dies | V | the walker never reads `nimPanics` (only `symex.nim:2343`) | W1-c2 | closed `6d40f03c` (2026-11-07) |
| W-04 | `float32` ↔ `float64` conversions, hidden ones included: false clean verdicts | P | transparent `else: parseExpr(operand)` at `dsl_parser.nim:10658`, `:10845` | W1-e | closed `86536fa9` (2026-11-07) |
| W-05 | `low(int) mod -1`, literal divisor: false `sxUnsat` (gcc folds to 0) | P | `runtime.nim:8862-8870` traps regardless of divisor or target | W1-d1a | closed `e044a290` (2026-11-07) |
| W-06 | unsigned `div`/`mod` by zero: `sxRaised DivByZeroDefect`, natively SIGFPE | P | `dsl_parser.nim:4023-4025` lists unsigned beside signed | W1-d1b | closed `682de5a4` (2026-11-07) |
| W-07 | checks-off signed overflow modelled as wrap: `v + 1 > v` clean `sxSat` at `high(int)` | P | `runtime.nim:24500-24502` consumes the marker with no token; the settings route (`:8881-8897`, `:19032`) is the same model | W1-d2 | closed `0aa6b3bb` (2026-11-07) |

<!-- worklist:end 5.0 -->

Round 2 applied the reconciliation lens's edits to §5.1-§5.8
(`E-reconcile.md`: 16 rows closable at the tag head, 4 closing as a recorded
decline, 14 duplicates, 11 with stale evidence, 3 misclassified); round 3
corrected the ones that lens had read from an older tree. Row ids are stable.
Each row's last column is its state: a row is open unless it starts with
`closed`, `merged`, `moved`, `never` or an owning RFC. K1a-ids moved these
tables into `docs/rfc-data/0016-worklist.toml` with a `cells` field per row and
renders them back here (§8.2): the tables between the `worklist:begin` and
`worklist:end` markers are generated, so edit the TOML and run
`scripts/check-worklist.sh write`; `scripts/check-worklist.sh` (CI's `pins`
job) fails when they differ. F-0001 to F-0007 are the aliases of W-01 to W-07;
the duplicate PRC-36 and PRC-37 of the moved-slices table are PRC-39 and
PRC-40.

Owners are left empty: the coordinator assigns them. "Moved slice" means a
job file on `origin/worker-jobs` written under RFC-0005; it keeps its id and
its scope, minus anything named as staying with RFC-0005.

### §5.1 Soundness, same severity as `main`

All are false verdicts on `main` 6cbfe8f and on the channel at e497dcf (sort,
"Same on both"). Several have a fix that landed in RFC-0005 batch 10 or is due
in batch 11; for those the item is to re-pin natively at the tag head and close
it, or reopen it if the fix did not hold.

Rows were reconciled against head `83c1d304` in `/architect` round 2 (2026-11-06); a closed row keeps its id.

<!-- worklist:begin 5.1 -->
| ID | Item | Source | Evidence | Owner |
|---|---|---|---|---|
| SND-01 | Direct var-returning actual: `rab(t["a"], t, "a")` | sort S1; S8cq item 2 | Closed as a decline at head: `tests/tsymex_rfc0005_s8cq_varret.nim:84,158-159` pins `rab(t["a"], t, "a")` (`p01_r50` native hit, walker `sxUnknown`); `tests/tsymex_rfc0005_s8cq_byvalue.nim:126,162-163` (`vc_rx1`). S8cq landed in batch 11 (`47e3363e`). Exact model: PRC-36. | closed (decline; exact model PRC-36) |
| SND-02 | `$` of a negative int: `$x == "-5"`, `($x).len == 2`, `$x == ""`, `repr(x)` | sort S2; S8cb | `tests/tsymex_rfc0005_s8cb_tostr.nim:37-41` native values; `:62-63` (`negs`/`negsu`), `:74-80` (char), `:81-99` (enum, string-named enum), `:116-118` (`repr`). S8cb merged `72b2c2b8`. | closed |
| SND-03 | `$` of a char: `$a == "a"` false `sxUnsat`, `$a == "97"` false `sxSat` | sort S3; S8cb | `tests/tsymex_rfc0005_s8cb_tostr.nim:37-41` native values; `:62-63` (`negs`/`negsu`), `:74-80` (char), `:81-99` (enum, string-named enum), `:116-118` (`repr`). S8cb merged `72b2c2b8`. | closed |
| SND-04 | `$` of an enum, including a string-named enum | sort S4; S8cb | `tests/tsymex_rfc0005_s8cb_tostr.nim:37-41` native values; `:62-63` (`negs`/`negsu`), `:74-80` (char), `:81-99` (enum, string-named enum), `:116-118` (`repr`). S8cb merged `72b2c2b8`. | closed |
| SND-05 | `ensureMove` of an int: `b == 0 and x != -1` false `sxSat` | sort S5; S8cb | `tests/tsymex_rfc0005_s8cl_magics.nim:208-218`: `nativeHits(sutEnsureMove)` then `clean(..., "em_dead", sxUnsat)`. | closed |
| SND-06 | `procCall` zero value: `r == 4 and k != 3` false `sxSat` | sort S6; S8cl | `s8cl_magics.nim:210,220-222` `declines(sutProcCall, "pc"/"pc_dead", "ProcCall")` after the native run; also `tests/tsymex_rfc0005_b10_integration_b.nim:9-12`. | closed (decline; exact model PRC-21) |
| SND-07 | `uncheckedAssign`, the other arm's bytes differ: `o.y != v` | sort S7; S8cp item 2 | Walker pinned `sxUnknown` on `diff` (`s8cp_unchecked.nim:229-230`); the file's native run (`:199-206`) covers only the shape where the other arm's bytes coincide (`same`). The sort's shape where they differ (`p_cp ua3_diff`, native HIT) has no SUT in the corpus: port it with its native hit beside the `sxUnknown` pin, then close as a decline. Exact model: PRC-37. (2026-11-07, W1-z): `ua3_diff` is not a native HIT, because native never reaches `diff`; the decline is conservative, so this is a precision row (PRC-37), not a soundness one. (S8cp-r) Ported by W1-p: `tests/tsymex_0016_w1p_probes.nim:82-93` runs `ua3` natively over `low(int)`, -1, 0, 1, 7, `high(int)` (`same` always, `diff` never, no raise) beside `pinDecline(ua3Diff, construct:uncheckedAssign/diff, feUncheckedDiscBytes)`. | closed (decline; exact model PRC-37) |
| SND-08 | A hook write through a local ref: `DR(r: r)`, `=destroy` writes `d.r[]` | sort S8 | `tests/tsymex_rfc0005_s8cs_routes.nim:525-526,542-549` (`HeapH` `=destroy` writes `d.r[]`), native `:603`, hits `:616,622`; walker `tests/tsymex_rfc0005_s8cs_routes_c.nim:292-293` `declined(heap1, …)`. | closed (decline; exact model PRC-04) |
| SND-09 | A hook on overwrite, global written first: `gW = 0; var d = mkD(k); d = mkD(k)` | sort S9 | `s8cs_routes.nim:110-113` (`w2`), native `:590`, hits `:608,622`, `declined(w2, …)` `:642-643`. | closed (decline; exact model PRC-04) |
| SND-10 | PCRE stop code read as a match: `s.match(re"(a\|a)*[bc]")` at `a^30` | sort S10; S8cf | `tests/tsymex_rfc0005_s8cf_limits.nim:71-85`: native `std/re` first, then `status != sxUnsat` for `cf_match_hit`. S8cf merged `d08fe846`. One-sided pin; exactness is PRC-33 item 10. | closed |
| SND-11 | PCRE stop code as a witness: `not s.match(...)` at `a^30` | sort S11; S8cf | same file `:92`, `!= sxSat` for `cf_miss_long`. | closed |
| SND-12 | `let` cursor over a shared global: `gc_shared` | S8cn blocker probe 1 | No test contains `gc_shared`. Nearest pin is the local-seq cursor `sCur`/`cu_shared` (`tests/tsymex_rfc0005_s8cn_seqview_e.nim:124-128`). Probe and both-sha logs at `origin/worker-sls2:worker-reports/s8cn-blocker/`. Mechanism `letCursorDecline`, `dsl_parser.nim:16698-16706`. Port probe 1 (a `let` cursor over a shared global): native HIT + `status != sxUnsat`, expect `sxUnknown`. | closed: pinned by W1-p (REC-1, 2026-11-27): `tests/tsymex_0016_w1p_probes.nim` `SND-12 gc_shared` runs the native check (the cursor aliases the global) and `pinDecline`s the walker (`letCursor/sharedGlobal`, `sxUnknown`, never `sxUnsat`) |
| SND-13 | S8cu's known limits: macro-built pragmas, a pushing template from another module, an import under a push in a module the scan does not read | PND-11, reclassified round 2 | a missed check-off region is the false `sxRaised` class S8cu fixed: soundness risk, not pending **K2-0 probe (2026-11-08): reproduces, a soundness defect.** A push AND its pop both built by macros (`pushOffS()` / `popS()`, `fieldChecks: off`) leave nothing in the source text for the scan: native reaches the label (`fieldChecks` off), the walker answers a false `sxRaised` (`FieldDefect`). The existing S8cu fixtures (`tsymex_rfc0005_s8cu_hidden`) cover only a macro push with a visible pop, which declines. Pinned as the current behaviour with `pinExact` expecting `PinFailure`: `tests/tsymex_0016_k20_probes.nim` (`SND-13` suite). Fix: decline when the module expands any macro or template call in statement position that the scan cannot read, or read the expansion (K3c). | closed W4 `getCheckOptions` (`wip/w4-getcheckopts`, walker 501): closed where the toolchain has `macros.getCheckOptions` (patch 0010, `defined(nimHasGetCheckOptions)`): `routineChecks` takes the options the compiler recorded on the routine's symbol (`compilerPosition`), so a macro's or a template's product, and a routine between a macro-built push and pop, are walked as compiled; `tsymex_0016_k20_probes` pins `macPair` exact there, `tsymex_0016_w4_getcheckopts` pins the compiler's reading against the scan's for every shape. Without the API the text scan stays, fail-closed where it was (`scannedPosition`), and this row stays open for it: the agreement suite pins SND-13 as the one shape where the scan asserts the opposite of the compiler (`rangeChecks` on where the symbol says off). The prescribed fallback fix (decline after a module-level call whose expansion the scan does not read, with no written `{.pop.}` between) contradicts the CR4-H1 round-5 control that a plain module-level routine of an open module is read (`tsymex_0016_int6u_hostpush_open`), and a survey of `tests/` finds it would flip about 70 pins in 15 suites (every routine after a fixture-generating macro call: `k20_probes` 21, `s8ab_letaudit` 14, `s8cu_modules` 8, `int6u_hostpush_open` 8, and so on), most movable by layout. Decision pending: take the decline on the stock toolchain, or keep the blind spot there as documented and let the patched toolchain close it. **Decision taken (2026-11-27, walker 502): the sound decline, fail-closed.** Without the API, `check_options.expHiddenPushBefore` (in `moduleLevelExpansionHost`) declines a routine that follows, in its module's statement order, a statement at the module's scope in statement position (a call, a bare name, a pragma statement, a definition's macro pragma; `expOrderKinds`) whose expansion the scan does not read (a macro call, a name an open scope cannot resolve, a chain past the read depth), with no written `{.pop.}` between them that no written `{.push.}` after that statement accounts for: the hidden push is bounded in neither direction. A plain routine written before the module's first such statement stays read, which is what the round-5 control now states (`tsymex_0016_int6u_hostpush_open`, the control moved first; the same in `_prag` and `_cycle`). Flipped pins were moved by layout where a fixture macro merely preceded an unrelated routine (`k20_probes`, `s8cu_modules`, `l3_quote_do`, `k9cg_unbacked_e`/`_n`) and re-pinned behind `defined(nimHasGetCheckOptions)` where the routine genuinely follows the expansion (`k20_probes` `macPair`: `pinExact` with the API, `pinDecline` without; `w4_getcheckopts` `macPairR`). Closed on both toolchains. |
| SND-14 | Int-offset arithmetic without an overflow fork (N24, #166; W-19) and the `range[0'u64..>int64.high]` round trip (#169) | decision D-0016-8 | owned by RFC-0014; this RFC carries no work | RFC-0014 |
| SND-15 | `searchDfa` missed a verifier declining while its last state was expanded: the search ended `ok=true` with a wrong language (`skNoOcc` for `(?:a(*SKIP:x))+z|a+c(*SKIP)z|(*MARK:y)(?:b(*SKIP:y))+d|b*e` was empty, rejecting `x`, which native `std/re` finds no occurrence in), read by `find(...) == -1` | S8co (`rfc-0016-w4s8co`, `7c63099e..8003591b`), reproduced on main 316b086e | `tests/tsymex_0016_f1_searchdfa_vok.nim`: a built `skNoOcc` language must agree with native `std/re` on a 16-subject corpus (red on main: empty language, 9 subjects disagree; red again with the check removed). No wrong walker verdict was found on main: `find(...) == -1` / `not contains` over a symbolic one- and two-byte subject pinned to `x` / `xx` answer `sxSat` before and after the fix (pinned `!= sxUnsat`) | closed: fixed and landed (REC-1, 2026-11-27): `rfc-0016-w4f1hot` is an ancestor of main; `tests/tsymex_0016_f1_searchdfa_vok.nim` pins it |
| SND-16 | A SKIP:NAME without its MARK under `(*LIMIT_RECURSION=n)`: the call on a literal or pinned subject read -21 for -1 or a match and the other way round (`(*LIMIT_RECURSION=6)(?:a(*SKIP:N)c|a(*SKIP:N)b(*SKIP)x|b)+` on `acab`: -21 where native finds no match; `(*LIMIT_RECURSION=2)(a(*SKIP:N)c|ab(*SKIP)q|b)+c?` on `a`: -1 where native stops at -21), read by `find(...) == k`: wrong `sxSat` / `sxUnsat` | S8co (`rfc-0016-w4s8co`, 88f974f7: a SKIP:NAME terminal a decided item cut was dropped, so a re-run left its continuation one frame too deep), reproduced on main 3ed885e2 (walker 401) | Reach on main: 24 walker checks over six literal and pinned cases (P6 R6 `acab`, P11 R7 `acaa` / `abxa`, P10 R2 `a`, P5 R2 `a`, P6 R5 `aca`) answered the wrong verdict; main's concrete call disagreed with native 8.37 under LIMIT_RECURSION 2-7 for 11 SKIP:NAME patterns (subjects up to 4 bytes), almost all a missing -21. The hotfix (`rfc-0016-w4f2hot`, walker 401 -> 412) declined the shape in `buildNfa` (the concrete call too). S8co (PRC-33 item 4, walker 412 -> 419) models it and lifts the decline: a SKIP:NAME terminal a decided item cut stays in the agenda wherever the call counts (`keepsCut`), so `rerunCosts` lifts its continuation's depth, and `capCosts` keeps an item the re-run brings back under the match limit (`argCap` of slack). After: the concrete call against native over the 11 patterns, LIMIT_MATCH and LIMIT_RECURSION 1..13, subjects up to 4 bytes with and without a `b` prefix (889460 calls), has 0 disagreements and declines nothing, on the interpreter and the 8.37 JIT image. Pin: `tests/tsymex_0016_f2hot_skiplimit.nim`, native first, every case `pinExact` on `construct:regex/skipName/limitRecursion` (the five recursion patterns) and `construct:regex/skipName/limitMatch` (P10 M8), exact on the interpreter; on the JIT image the expected verdict is read from the JIT's native value (it ignores LIMIT_RECURSION). Mutations: the slack at 0 turns `s8co_skipworld_b2` red at P10 M8 (32 subjects, 60 of 90 languages built); `keepsCut` false turns `f2hot_skiplimit` red at `lit_p6r6_nat` (`pinExact`, the walker says `sxUnsat` where native hits). | closed |

<!-- worklist:end 5.1 -->

### §5.2 Precision

**Replay and witnesses.**

<!-- worklist:begin 5.2a -->
| ID | Item | Source | Evidence | Owner |
|---|---|---|---|---|
| PRC-01 | **First precision item.** Windows re-exec replay: marshal case-object and `ptr`/`ref` witnesses instead of declining. Windows is a consumer's main platform, so a decline there is a decline in daily use Includes INT-01 and INT-14: batch 11 (`7b2ab1e5`) widened the footprint to type symbols, result types and routine signatures, so more SUTs decline on Windows. | S8ct (coordinator ledger, 2026-11-02) | S8ct moved replay to a child process; on Windows a witness of these kinds declines with a named reason, documented in the 0.9.0 migration note and pinned on Linux by the re-exec pin | closed `rfc-0016-prc01` (2026-11-09), walker 292 |
| PRC-02 | Windows re-exec replay: proc-value, `method` and `{.global.}` witnesses decline Includes INT-13: the six hooks `hostRuntimeHook` checks (`replayproc.nim:171-176`); `setControlCHook` stays INT-15. | S8ct | same mechanism as PRC-01; after it | closed `rfc-0016-prc02` (2026-11-09), walker 310: proc values, routine `{.global.}`s and the INT-13 hooks replay; a `method` declines with a message naming its base and why (its overrides cannot be listed: probes 3 and 4 in the handoff), and `procCall m(...)` scans `m` as a plain routine; sound confirmation of a dynamic call is PRC-02b |
| PRC-02b | Toolchain oracle: patch the in-house Nim's `cgmeth.generateMethodDispatchers` to emit a per-binary (base method, receiver RTTI, override address) table so the re-exec child can confirm dispatch soundly | PRC-02 probes 3 and 4 | `tsymex_0016_prc02_reexec` pins the confirm and the runtime decline under the patched compiler, and the stock decline otherwise | `rfc-0016-prc02b` (2026-11-09): nelli side built and pinned against a locally built patched compiler (toolchain patch 0008, branch `prc02b`, `nimHasMethodDispatchTable`); a re-exec replay of a dynamic `method` call confirms when the scan read every body the table lists for the dispatcher and declines at run time naming the unread override. Stays open until the 0008 toolchain is published as the `2.2.10-<platform>` artifacts, which is what turns it on in CI; a stock Nim keeps the PRC-02 decline. `symexFind` over a method SUT is still `sxUnknown` through the route scan's own decline (`feGlobalRouteUnproved`), a compile-time analysis the table cannot answer |
| PRC-03 | Replay cannot aim a witness `ptr` at a global: S8cr's three open holes | S8cr; batch 10 integrator | the three open-hole pins give `sxUnknown` (`feGlobalHavoc`, `feReplayRefuted`), not `sxSat`; the false `sxUnsat` is closed, the precision is not | |

<!-- worklist:end 5.2a -->

**Exact models for RFC-0005's declines.**

<!-- worklist:begin 5.2b -->
| ID | Item | Source | Evidence | Owner |
|---|---|---|---|---|
| PRC-04 | Inventory every decline RFC-0005 added or widened, and give each an exact model or a recorded reason it stays. Generate the list from the code (decline sites and `SymexErrorKind` members, 6cbfe8f against the tag), not from memory. Known families to seed it: S8cq's by-value allowlist (types where Nim's copy behaviour varies); S8cs's fail-closed global write routes (hooks, opaque routines behind a local alias, `{.emit.}`); S8ct's replay declines (quit, nil deref, unbounded recursion; W1, W2); S8cu's check-option source scan; S8cl's "magic with no body declines"; S8cf's past-safe-length `zsUnknown`; S8ca's `viewFollows` "any other write declines"; S8bk's `feEvalOrderUnmodelled` late address Includes INT-10 (the seven `feGlobalRouteUnproved` pins). The inventory is generated, not written: K2a's census plus K1's `SymexErrorKind` axis (354 decline sites, 91 members, 12 with no producer). | Corey's split, 2026-11-02 | decline-before-verdict was the release fix for most blockers (ledger, 2026-11-02 entries); each decline is sound and costs precision | |
| PRC-05 | S8cn's declines, each to an exact model with native pins: a `lent` loop with a possible write, and a `let` cursor; a by-value actual reached by name, reads included (b9 `sReadOnly` now `feUnsupportedOp`); non-scalar `pairs` and array `items`; a `let` over a formal with any ptr or ref write; a `var`, parameter or computed proc value with a view and a Table (`closureTakesView`); by global name (`sqG`, `gw`); `f(s[i], s[0], s)` and `f(s[0], s[0], s)`; a pointer plus a Table call; a mutated local copy; `t.clear` and `t.pop`; `Table[string, VObj]`; a non-scalar by-value view; `nl2_other_live`, `nl2_same_dead`; two-entry `del` (hash-dependent); the ds, dt, dv forms Includes CRH-05: a pointer plus 11 Table inserts takes past 1400 s; the pin uses one insert. The 'ds, dt, dv forms' are not in `s8cn.md:186-203`: cite their source or drop them. | `worker-reports/s8cn.md` "Declines for RFC-0016" | listed by S8cn as precision; `let c = s` varies across 9 build settings (ledger), so the model must be per build or stay declined | |
| PRC-06 | The `ti_grow` Table `keys` loop that writes the Table, even with no key added: `ti_grow` at `a == 0` is now `sxUnknown`, moved from S8bl's `sxSat` | S8cn | repin accepted at batch 11 intake | |
| PRC-07 | S8cu: exact unchecked semantics — model what a routine compiled with a check off actually does (overflow, bounds, range, field, nil, float checks), instead of the source-position decline Mechanism: K10a/K5a (§9, §8.3). | S8cu | S8cu's fail-closed decline (`feCheckOption`, `feOverflowCheckOption`) closed a false `sxRaised`. (2026-11-07, W1-z): a `--rangeChecks:off` build declines every routine `feCheckOption` | closed: done (2026-11-09, rfc-0016-rangeoff, rfc-0016-prc0708): `--rangeChecks:off` and `--boundChecks:off` builds are walked as compiled (no `feCheckOption` for the build's own bit); an access Nim emits with no bound check is `ubArrayOutOfBounds` (row `index/unchecked`), the in-range witness exact; pins `tsymex_0016_rangeoff`, `tsymex_0016_boundoff`. `--objChecks:off` (`ubInvalidObjConversion`, row `conv/objDowncast`) and `--fieldChecks:off` (cpp: `ubInactiveVariantField`, row `field/inactiveBranch`; c: a wrong-branch read or write whose bytes the active arm's int/char/bool fields cover is exact, through `smt/variant_layout.nim` pinned against the native offsets; the rest declined path-locally, `fieldChecksOffLayout`) are walked as compiled, pins `tsymex_0016_objoff`, `tsymex_0016_fieldoff`. Slice B (2026-11-09): a value variant carries the union as one byte image on c (padding/tail zero, float bits, enum raw value, `{.packed.}` at alignment 1, all pinned natively) and its active member on cpp (a read through another member halts); A branch-changing discriminator write on c keeps the image and reads the new arm from it (C stores the tag alone; generated C checked), and a `range` field of foreign bytes is its raw value under `--rangeChecks:off` (`tsymex_0016_fieldrangeoff`). `field/inactiveBytes` keeps a bool, or a range with its checks on, overwritten with foreign bytes, pointer-payload arms, other layout pragmas, the else arm, multi-axis/inheritance variants; each is a pinned decline. The union bytes an object constructor naming every field leaves unwritten (the generated C zeroes only `var x: V`, `default(V)`, an omitting constructor) are indeterminate: a read of them is an indeterminate read (`ubIndeterminateRead`, the `{.noinit.}` convention). Float checks (2026-11-09, rfc-0016-prc0708): a routine with `nanChecks`/`infChecks` on at every reading is walked as compiled: each float `+ - * /` forks, after the operation, `FloatInvalidOpDefect` on a NaN result, then `FloatOverflowDefect` on `+inf` (`FloatUnderflowDefect` on `-inf`, `raiseFloatOverflow`), catchable; unary minus and conversions unchecked, as in the generated C; a compound assignment takes the build's options (system's generic `+=`, compiled under its definition's options; probed natively both ways, `--nanChecks:on` against a routine's `push nanChecks: on`, c and cpp), and a float `/=` is now lowered (it declined); pins `tsymex_0016_floatchecks`, `tsymex_rfc0005_s8cu_cl_float`. Nil checks: not applicable. Nim 2.2.10 has no `nilChecks` option: `--nilChecks:on` and `off` generate identical C, both SIGSEGV on a nil dereference, `{.push nilChecks: off.}` changes nothing (`check_options.nim`); `crashRaise` treats a nil dereference as an uncatchable crash in every build, `-d:danger` included; regression pin in `tsymex_0016_floatchecks`. `-d:danger` (PRC-08): every option reads off through the build profile and `check_options`; one pin per kind in `tsymex_0016_danger`. `math.ceilDiv` (PRC-09): lowered by name, exact inside its precondition, a path outside it declines (its asserts follow the first instantiation's options). Ref variants: the union image and its mask live in the heap (`<id>__@img`, `<id>__@msk`), pinned in `tsymex_0016_fieldref`. |
| PRC-08 | S8cu: a `-d:danger` or `--fieldChecks:off` build declines every routine Mechanism: K10a/K5a (§9, §8.3). | S8cu | follows from the source scan; depends on PRC-07 | closed: done (2026-11-09, rfc-0016-prc0708): a `-d:danger` build reads every check off (`buildSemantics.checks` empty; no routine deviates, no per-option `...On` field set; a `push nanChecks: on` still reads on) and is walked as compiled, one pin per kind in `tsymex_0016_danger` (c and cpp): a narrowing conversion exact, an array access outside the array `ubArrayOutOfBounds`, a read outside a variant's branch exact on c and `ubInactiveVariantField` on cpp, a wrong down-conversion `ubInvalidObjConversion`, a `{.noinit.}` read `ubIndeterminateRead`, float operations unchecked unless pushed on. `--fieldChecks:off` was closed by PRC-07 (`tsymex_0016_fieldoff`) |
| PRC-09 | S8cu: `math.nim`'s pushed regions now decline Mechanism: K4c `admitStdlibBody`. | S8cu | every routine in a pushed region of `std/math` declines | closed: done (2026-11-09, K4c): every routine of `std/math`'s pushed `checks: off` region (math.nim:157-1116) has a row. Walked by body with the check-option delta: `isPowerOfTwo`, `nextPowerOfTwo`, `floorDiv`, `floorMod`, `euclDiv`, `euclMod`, `sgn` (the push's unchecked arithmetic is modelled; a zero divisor or `low(int) - 1` halts as undefined). `ceilDiv` (2026-11-09, rfc-0016-prc0708): lowered by name, exact inside its precondition, a path outside it declines `feCheckOption` (its asserts follow `assertions` where the generic is first instantiated). Declined with a named reason: `divmod` (an opaque tuple-returning generic: `feOpaqueCallUnmodelled`), and the float family, which is never walked by body (a float-first call is lowered by name): `sqrt`, `floor`, `ceil`, `trunc`, `round` (ties away from zero; was banker's), `signbit`, `isNaN`, `copySign`, `classify` are modelled, every libm function and composition, `frexp`, `splitDecimal`, `degToRad`, `radToDeg`, `almostEqual`, `mod` and `round(x, places)` decline `feUnsupportedOpAborted` naming the cell. Excluded: the JS-only and `windowsCC89`-only helpers of the region (`toBitsImpl`, `jsSetSign`, `truncImpl`, `log2Impl`, `jsRound`), which no build row compiles |
| PRC-41 | The libm family and `math` composition routines have no exact model: every one declines `feUnsupportedOpAborted` naming its cell (split from PRC-09, which closed on the classification) | S8cu | the `declined` `stdlib:math.*` rows of `stdlib_rows.nim` | open: split out of PRC-09 on 2026-11-10 (W3-z E4), which had been closed while naming these 45 declined cells; `frexp`, `splitDecimal`, `degToRad`, `radToDeg`, `almostEqual`, `mod`, `round(x, places)`, `divmod` and the transcendental functions |
| PRC-42 | The stdlib generic objects `Option`, `OrderedTable`, `CountTable` and `Deque` have no exact model: each declines `feUnsupportedParamType` by its row (split from W-47, which closed on the typed decline) | B-11, HRV-62 | the four `declined` rows of `stdlib_rows.nim` | open: split out of W-47 on 2026-11-10 (W3-z E4), which had been closed while naming these four declined cells |

<!-- worklist:end 5.2b -->

**Shapes and magics.**

<!-- worklist:begin 5.2c -->
| ID | Item | Source | Evidence | Owner |
|---|---|---|---|---|
| PRC-10 | `lastIdx`: a query SAT only past the cap declines; lift the cap past 8 | S8cd item 6 (S8k) | `t.len > 10` under a cap of 8 has no model within the cap; a leaf equal to a leaf equal to a literal still takes the cap | |
| PRC-11 | `len` of a nested seq: a `seq[seq[int]]` heap field, or a proc value's result of that type | S8cd remainder | Not re-probed since 136ad60 (S8cd's base); re-probe at head before work. declines on the unsupported nested element representation; last probed at 136ad60 | |
| PRC-12 | `HashSet[string]` behind a pointer or in a heap field Includes AUD-08 (non-int64 `HashSet` elements as a parameter or local, `defaultZero` `runtime.nim:6689-6792`) and the `Table` non-string-key half. | S8cd remainder | Not re-probed since 136ad60 (S8cd's base); re-probe at head before work. declines; last probed at 136ad60 | |
| PRC-13 | `f != nil` on a proc value with no lambda the walker built | S8cd remainder | Not re-probed since 136ad60 (S8cd's base); re-probe at head before work. `ceUnsupportedHof`; last probed at 136ad60 | |
| PRC-14 | `addr o.xs` bound by a `let` | S8cd remainder | Not re-probed since 136ad60 (S8cd's base); re-probe at head before work. `heUnsafeCast`; last probed at 136ad60 | |
| PRC-15 | A case object reaching a heap cell, as a global | S8cd item 3 | no entry-value model; declines (`recvValue` reads it at its type) | |
| PRC-16 | `zeroMem` and `copyMem` on `addr x` (moved to CRH-06) | S8cl remainder | in-band: a named `feUnsupportedOp` decline (S8ax) on `addr x` since INT-83 (e8b48a20) replaced the earlier `ptrPointeeTy` fault; re-pinned by 1605bab4 (CRH-06) | moved |
| PRC-17 | `alloc0` behind a cast | S8cl remainder | `heUnsafeCast` | |
| PRC-18 | `create` | S8cl item 2; sort S12 | compile stop closed: `tests/tsymex_rfc0005_s8cl_lifetime_b.nim:96-102,193-199` `declines(sutCreate, "cr", "create")` after `nativeHits`; precision only. | |
| PRC-19 | `new(p, finalizer)` | S8cl item 1 | declines | |
| PRC-20 | `GC_ref` (and an object with a `when` member, which `GC_ref` reaches through `RefHeader`) | S8cl item 2; sort S12 | `s8cl_lifetime_b.nim:104-110,200-201` `declines(sutGcRef, "gr", "nnkCast")`, `declines(sutWhenMember, "wn", "WhenMember")`; precision only. | |
| PRC-21 | `procCall` exact model | S8cl item 1; sort S6 | declines since S8cl (empty magic body) | |
| PRC-22 | ~~A `type` section in a SUT or routine body~~ merged into PRC-34 | S8cl remainder; S8cb remainder; S8cp item 7 | declines | merged |
| PRC-23 | A nested `s[gi]` of a seq of seqs | S8cl remainder | declines | closed S8cp-r (walker 400): a seq of seqs is held leaf-split (a length array and a data array; `isTreeSeqElemTy`), an inner length read off a free outer seq is clamped at 0 (`seqElemAt`; only `pop` and similar reads that assert no well-formedness need it, pinned by `ssPopDead`), and a seq of seqs parameter, or a field of one, has a witness reader (`swrTree`, `readSeqAs`'s seq arm): reads, stores into a copy, `pop` and out-of-bounds inner reads decide, each pinned with a native run in `tsymex_0016_s8cpr_shapes`. Repinned for the drift: `tsymex_rfc0005_s5_str` (the R1 funnel probe now decides `sxUnsat`), `tsymex_rfc0005_s6b_ops` (a seq of seqs part is zero-written by a constructor; tuple `==` is walker-391 drift). Closed `rfc-0016-w4s8cpr` (2026-11-17), walker 400. The 19 suites that used `seq[seq[T]]` as their unbacked or placeholder carrier are green: every flip was the carrier becoming backed (a decline now deciding, each `sxSat` replay-confirmed), none a regression of the nested store or the clamp. Their decline, placeholder, totality and catch-all subjects keep their reason classes on one shared unbacked carrier, `seq[Table[int, int]]` (probed: a parameter is `feUnsupportedWitnessType`, a local or literal `seNestedSeqUnsupported`, a variant-arm field the field-read placeholder, a ref pointee part `heUnsupportedPointeeRead`, a `new` part `heNewFieldZeroUnsupported`); the `k9cg` seq-of-seqs probes stay as a totality check over the backed path. The Class B statement exhibit (`rfc0005_s8_scope`, `rfc0005_s3_monotonicity` F3, `tot1_totality_corpus` SND-1/1b) is now a discriminator written through a ref under `{.cast(uncheckedAssign).}` (PRC-37 owns it). `r6_n27_placeholder_read_audit` counts the reviewed `seqEqMasked` (runtime.nim 109 -> 115) and clamp (heap_model.nim 21 -> 23) marks. `r6_r1_placeholder_totality` R1-eq is removed: every unbacked element left is non-atom, so its seq `==` declines at the PRC-34 parser site before the `eqBV` placeholder guard (that site decline is pinned in `tsymex_0016_s8cpr_shapes`). Evidence: the construct cells below, `pinExact` records in `tsymex_0016_s8cpr_shapes`. |
| PRC-24 | ~~`alt_miss` precision~~ merged into PRC-33 item 10 (the integrator's native pin and larger-budget check are done: `tests/tsymex_rfc0005_b10_integration_b.nim:4-8`) | sort B14; S8co item 10 | `main` correct `sxSat`; S8cf gives `sxUnknown` (`beSolverUndef`) where e497dcf was false (worker-sls2 57899a16). The blocker is closed; the precision against `main` is this item. Batch 10's integrator was to add a native pin and check with a longer budget that it never decides `sxUnsat` | merged |
| PRC-25 | ~~Concolic scratch solves run without limit sites~~ merged into INT-33 | batch 10 integrator | guidance only so far; no verdict observed wrong | merged |
| PRC-26 | `nsc_dead` returns `beSolverUndef` | batch 10 integrator | `nsc_dead` is in no test; re-collect the SUT from the batch-10 integrator notes or drop the row. | |
| PRC-27 | `bt_limit_replace` weakened to sat-or-decline on Z3 4.13.4 | batch 8 integrator | `tests/tsymex_rfc0005_s8bt_limit_langs_b.nim:76-79` `verdict(replaceTarget, "bt_limit_replace")` with default `want = sxSat` (`:59`); closed by S8cn step 1e. The pin runs only under `pcreSearchEngine() == peInterp` (`:70`), so the JIT rows (the Windows legs) assert nothing: a JIT build-row cell, not a reopen. | closed |
| PRC-28 | S8cq item 4: `inc(gs[nextI()])`, `inc(getV())`, `swap(gs[nextI()], x)`; a read-only by-value global through a proc value (`pr`). ~~`addr` of a global in a walked callee (`wp_dead`, `heUnsafeCast`); `unsafeAddr` of a by-value array formal in a walked callee~~ (these two are PRC-30 / S8ch) | S8cq item 4 | the coordinator released it to this RFC if it would delay batch 10; the last two bullets are S8ch's items and are struck here | |
| PRC-36 | Exact model of a `var`-returning actual (`rab(t["a"], t, "a")`) | SND-01; HRV-01 | | |
| PRC-37 | `uncheckedAssign` where the other arm's bytes differ: exact model | SND-07; HRV-02 | | |

<!-- worklist:end 5.2c -->

**Moved slices (precision).** Each keeps its job file's scope; the rows below
name what moves and what stays.

<!-- worklist:begin 5.2m -->
| ID | Slice | Moves | Source | Owner |
|---|---|---|---|---|
| PRC-29 | S8cg | items 2 (copy a `var openArray` view at the call, so `fill(gArr, bumpA())` decides), 3 (a later argument that only reads a global counts as a read), 4 (`ti_tuple` exact `sxSat` under default budgets), 5 (`bb_rep_sym_empty_hit` exact on both Z3 versions), 7 (an index call through a proc value), 8 (`s8bb_constructs` 40.7 s (under 60); `tsymex_r6_b6_optionregion` is absent from `scripts/ci-suite-seconds.tsv`, so it is sharded at the median estimate (`derive-ci-suites.ps1:278`) because it is unmeasured: measure it). Items 1 and 6 were closed by S8ca and S8by | `jobs/s8cg.md`; batch 7 note | closed S8cg (`rfc-0016-w4s8cg`, walker 375, 2026-11-17). Item 2: a `var openArray` actual is read at the call (Nim passes the storage's address and length in the call expression), so `fill(gArr, bumpA())` and its slice, proc-value, seq and string forms decide and replay; a slice's bounds are checked where the argument stands and the variables they read join the frame condition (`laterLeavesView`), which closed a trusted false `sxSat` (a later call moving `gLo`; natively `gArr[1]` is written); a path on which a later call moved a bound or the storage's length declines, and so does a bound read through a dereference. Item 3: closed by RFC-0005 S8cc (`scanRead`); the view form is pinned (`ro`). Item 4: `ti_tuple` is exact `sxSat` under default budgets on Z3 5.1 and 4.13.4: a table's literal keys are enumerated as the key domain, and a multiply by a small literal set decides its overflow per literal (`mulOverflowSplit`); RED was `sxUnknown` on both. Item 5: `bb_rep_sym_empty_hit` was already `sxSat` under default budgets on both Z3 versions at `da0a4a85`; the pin is now exact. Item 7: closed by RFC-0005 S8cc/S8br (an index call through a proc value bound once, `fs_dead`). Item 8: `s8bb_constructs` stays under 60 s; `tsymex_r6_b6_optionregion` measured at 43.3 s on symex-mingw and added to `scripts/ci-suite-seconds.tsv`. The premise was wrong: on Windows it runs in the scan-tail matrix, not the corpus, so it was never sharded at the median there; the Linux deriver weights it |
| PRC-30 | S8ch | both items: the address of a global in a walked callee halts the path; `unsafeAddr` of a by-value array formal declines | `jobs/s8ch.md`; S8cc remainder | closed S8ch (`rfc-0016-w4s8ch`, walker 376): item 1 `addr g` of a module-level `var` is the global's own address cell in every frame, and a pointer that addresses it reads and writes that cell (a callee's returned `addr g` decides); item 2 a by-value array formal whose address the callee takes is the actual's location (C array decay): exact for a `var` actual, a part of one (`h.a`, `m[j]`, written back to the path) and a temporary, declined for constant data (SIGSEGV natively) and a variable another actual names |
| PRC-31 | S8ci | all six items: a term order that earns its cost or none; `r4_strip` within 10% of S8bm; a behavioural pin for the order; ~~`configdefaults_depth` under 60 s without lowering the depth~~ (met by S8cm's split (`tests/tsymex_configdefaults_b.nim:21-23`, 53.6 s), not by lowering the depth); wide factoring decided again; the skip's real saving. Also batch 9's addition: `ti_tuple`'s SAT search 79.8M to 411.8M units on 4.13.4, so `tupleBudget` 300M to 600M | `jobs/s8ci.md`; S8by remainder | closed S8ci (2026-11-17, walker 379): five of six items closed. Order: Z3's own translation order of the roots (`ownContextSolver`; `queryTermOrder` deleted, K7 charge kept per distinct term, `queryTermCount`), by a rule stated before the data: least Z3 units over 54 (suite, Z3) cells of the heaviest solver-bound suites, no cell worse than S8by's order by more than 25% and 1M. Totals 1,464.7M (Z3's) against 1,992.7M (S8by's) and 1,540.9M (creation order, which fails the per-cell test: `s8bb_remainder_b` +37%); a per-cell best-of hybrid saves only 2.6%, a seq-sort hybrid lost; behavioural pin `lastNl` 498,821 / 786,466 units (`tsymex_rfc0005_s8by_remainder`). Skip's real saving: `lastNl`-bearing `s8bp_isolation` 13.18M against 26.77M with the skip off (Z3 5.1), B1-1 none (the skip never fires there). Wide factoring: not the order (same units in every order); in every run neither Z3 printed the mk_unique message, and the only decline cause observed is Z3 canceled at the 20M bound (`beSolverUndef`); S8cj's mk_unique mechanism is not confirmed by these runs (suite header corrected). `tupleBudget`: closed by S8cg (deleted there; `ti_tuple` about 4.5M). First pass (walker 379): `r4_strip` within 10% of S8bm was not met: 118.7 s against S8bm's 86.7 s side by side (S8by's order 108.5 s); only the creation order meets it (88.5 s) and it is rejected above. Root cause (S8ci follow-up, eos, Z3 5.1.0 rebuilt RelWithDebInfo, same statistics decision for decision as the distro build): the regression is S8bp's `b0e99416` (step 3 moved into a context of its own; S8bp's `035e3a21` and the nim-z3 linkage, 3864c15d against 9a033beb, do not move it). `r4_strip` is two budget-out steps (1 and the uncapped 3, 10M units each); step 1 is identical in S8bm, S8bp and Z3's order, step 3 is not (S8bm 45 s, S8bp and Z3's order 71 s, the same search in both). Stack samples of step 3: 135 of 197 (S8bm) and 228 of 300 (S8bp) under theory_lra's `lp_bound_propagator::cheap_eq_on_nbase` -> `lar_solver::explain_fixed_in_row` -> `core_hashtable::insert`, which does not advance `rlimit`; its cost is the tableau's row lengths, so the order the query's terms were made in. The creation order is not S8bm's search either (different statistics); it is a cheaper draw of the same uncounted work. The only nelli lever is `smt.arith.propagate_eqs = false` on `querySolver`: `r4_strip` 71.4 s against S8bm's 123.8 s and Z3's order's 166.2 s (2 reps, loaded side by side), units unchanged, but over the 54 cells Z3 units +2.3% (1,527.2M to 1,562.5M), three cells past the 25%/1M gate (`s8bb_replace_d` 3.8M to 26.5M and red on both Z3s, `s8cn_views_e` +182%, `s8bb_remainder_b` +42%) and `s8cn_step1d`'s `grow_stale_dead` UNSAT lost to the budget: rejected. The cost is inside Z3 (uncharged LP equality explanation). CLOSED (S8ci follow-up, walker 384, share revised at walker 389): the uncharged work is bounded by splitting each own-context search's bound, not by turning the equality search off: `ownContextSolver` gives Z3's defaults the first share (`eqsSplitShare`, seven eighths), and only a search that share ran out on goes on, on the same solver, with `smt.arith.propagate_eqs` off, under what is left (`ownContextCheck`; both parts counted). No Z3 parameter bounds `cheap_eq_on_nbase` short of turning it off (5.1.0 and 4.13.4 expose only `arith.propagate_eqs`, `arith.propagation_mode`, `arith.bprop_on_pivoted_rows`), so a wall-faithful charge is not reachable from nelli. Decided by the same pre-registered rule over the same 54 cells: the split 1,468.7M Z3 units (no cell past 25%/1M; `s8bb_replace_d` 3.8M, green on both Z3s), against 1,527.2M without it, 1,562.5M off everywhere and 1,504.8M for the reverse split (off first; the same three cells past the gate, `s8bb_replace_d` red); `r4_strip` 77.9 s / 62.9 s against S8bm's 113.0 s / 88.4 s and the unsplit 137.2 s / 123.9 s (eos, Z3 5.1, side by side, 2 reps; units 20.50M unchanged). Share (walker 389, the least share of one half, three quarters and seven eighths that loses no pinned UNSAT): at one half, two UNSATs Z3's defaults reach only past half the bound were lost to it (`tsymex_rfc0005_s8aq_remainder`'s `s8aq_rfind_before_piece`, max. resource limit exceeded; `tsymex_rfc0005_s8cn_step1d`'s `grow_stale_dead`, canceled); at three quarters `grow_stale_dead` held and `s8aq_rfind_before_piece` was still lost; at seven eighths both hold. Seven eighths over the same cells (52 (suite, Z3) cells against S8ci's no-split baseline): 1,540.2M Z3 units against 1,527.2M unsplit and 1,468.7M at one half, no cell past the 25%/1M gate (largest moves `s8bb_replace_d` on 4.13.4 50.2M to 61.0M, +21.6%, and `b10_integration` on 5.1 1.90M to 2.66M, under 1M), no verdict count moved; `r4_strip` 82.0 s / 81.6 s against the unsplit 108.2 s / 107.5 s, one half's 51.0 s / 50.5 s and S8bm's 84.0 s / 83.8 s (eos, Z3 5.1, side by side, 2 reps; units 20.45M Z3, the same as at one half). Pinned by `tsymex_0016_s8ci_eqsplit` (its tied-lengths query is a K9 `pinExact` record on `magic:LengthStr`). |
| PRC-32 | S8cj item 1 | a fresh thread's spend on a query follows what earlier threads ran (72,124 to 5,854,994 units on Z3 5.1). **Mechanism found (S8cj, 2026-11-07):** the input is Z3's process-wide allocation count (`Z3_get_estimated_alloc_size`), read by the default solver's tactic strategy as the `memory` probe: the QF_NIA portfolio's `cofactor_term_ite` preamble step runs only under 20 MB and its `nla2bv` + SAT stage only under 100 MB (`qfnia_tactic.cpp`), above which the smt core searches instead (72,053 → 876,223 in Z3's term order, 72,124 → 5,854,994 in the own-context order; 26,622 → 23,883 and 26,693 → 911,591 on 4.13.4). Deterministic and reversible (freeing the contexts restores the figures); not threads, addresses, malloc arenas or mmap thresholds. What grew the count was each exited thread's last `newContext()` left in nim-z3's current-context threadvar (17 MB per thread), and in a run `resetSymexRunState` leaving the walk context current after the run: fixed in `runSymex` / `runConcolicCollectImpl` (restore the previous current context), pinned by `tsymex_0016_s8cj_runctx`. The "function of the query alone" claims (S8bm, S8bp, `queryTermOrder`, `ownContextSolver`, `concreteScratchCheck`, the `s8by_remainder` header) now read "the query and the process's Z3 memory". Design alternative not taken: an explicit-tactic solver (`smt` / `Z3_mk_simple_solver`) would make spend memory-independent at the price of the portfolio's bit-blasting stage (72k against 876k-5.85M on factoring) and a walker version bump. The portfolio also has wall-clock `try_for` stages (2 s, 3 s), a third process-external axis on budget precision. | `docs/rfc/0016-research/S8cj.md` ("The mechanism", "Conclusions"); `s8cj/hist-*.log` | never: a measured non-finding (REC-1, 2026-11-27): every outcome was `zsSat` in every regime, so spend history moves cost, never a verdict; cell `build:z3/spendHistory` |
| PRC-33 | S8co | items 3 (auto-possession with a property or XCLASS), 4 (kept `ignore_skip_arg` under a limit), 5 (`detect_repeat` group repeats on the JIT, 400 calls skipped), 6 (SKIP:NAME past 100, languages past 7), 7 (symbolic `(*ANY)` under the JIT scan, 72+ differences when lifted), 9 (`replace`'s unmarked SKIP:NAME, `first` in UTF, `count` of `set[char]` and overlapping counts), 10 (unbounded no-match refutation past `limitReach`'s safe length, with PRC-24). Items 1, 2 and 8 are in §5.7 Includes PRC-24 (item 10) and PND-02's remainder (a differential-only leg for older PCRE). | `jobs/s8co.md`; S8cf remainder | closed item 3 done (S8co, walker 380): `compare_opcodes`' property and XCLASS cases are ported, 24016 limited calls agree with native, `tests/tsymex_0016_s8co_possess.nim`; item 4 done (S8co, walker 380): a concrete attempt that starts with `ignore_skip_arg` set guesses which SKIP:NAMEs it covers and re-runs until each guess is verified at the front (`SkipGuess`), and a first run's limit error now stands at its re-run; 16368 limited calls agree with native, `tests/tsymex_0016_s8co_skiplimit.nim`; the automata read it too (below); item 10 done (S8co, walker 380): a `contains` / `startsWith` call that makes one attempt records its limit site only past the length where the attempt's matching runs (calls and depth, every run's depth on the interpreter) stay under the limits (`LimitReach.missSafe`, a subject-type-indexed recurrence in `missReach`), and none where that holds at every length (`missNever`, proved by `growsFrom` over the recurrence's terms); `find`, `match`, `replace` and unanchored `contains` keep their sites, `tests/tsymex_0016_s8co_missonly.nim`; item 1 done: a pinned PCRE 8.37 JIT dev image (`scripts/build-dev-image.sh pcre-8.37-jit`, sha256 in `scripts/nim-toolchain.pin`, checked by `check-toolchain-parity.sh`) is the native oracle; item 5 done (S8co, walker 380): `detect_repeat`'s OP_EXACT / OP_UPTO / OP_MINUPTO folds are read off the linear code (`pcre_jitrepeat.nim`) and counted where the JIT counts (6080 limited calls, 603 limit stops, agree with native 8.37 JIT; 460350 in `s8cf_jitlimit_b`, none skipped); a fold that starts behind OP_BRAZERO / OP_BRAMINZERO / OP_SKIPZERO is a JIT defect (native crash, or the lazy fold runs the wrong copies) and the walker declines it, `tests/tsymex_0016_s8co_jitrepeat.nim`; item 4a done (S8co, walker 380): OP_BRAMINZERO's `count_match` on `cc[1] > OP_ASSERTBACK_NOT`, read after `bracketend` has moved `cc` past the group (pcre_jit_compile.c 8.37), is modelled: the unit after the opcode that follows the group (`pcre_code.braMinZeroCounts`) decides a count where the rest is tried, first and after each iteration (`pcre_select.braMinCost`), declined only after a bitmap class, an OP_XCLASS or a link past 33023 units; 5460 limited calls (486 limit stops) agree with the native 8.37 JIT; a chain behind a mandatory copy is folded (OP_MINUPTO) and runs no OP_BRAMINZERO, `tests/tsymex_0016_s8co_braminzero.nim`; item 6 done (S8co, walker 380): a concrete call keeps pcre_exec.c's SKIP:NAME count and `ignore_skip_arg` as PCRE's own `int`s (`execArgCap`, no saturation at 100), and a re-run marks its whole chain ignored, so the automata decide a count past `argCap` within an attempt (`resolveBarrier`); the one bound left is inherent: a count an attempt leaves for the next one past `argCap` needs a start state per value, and a SKIP:NAME a repeat runs grows it with the subject (`staleWhy`), `tests/tsymex_0016_s8co_skipcount.nim`; item 7 done (S8co, walker 380): under `(*ANY)` in UTF mode the JIT's scan can stop inside a multi-byte newline (start classes `pcU1` .. `pcU3`), and the search's verifier there now starts from the search's own progress through the newline (`startNl`, a verifier per progress state) instead of declining; from a fresh state it had no reading of a final newline's remaining bytes (48 language differences when the decline is lifted without it); 3996 language runs agree with the concrete reference and the walker decides the symbolic calls, `tests/tsymex_0016_s8co_jitany.nim`; on the 8.37 JIT image the search languages S8bt's `(*ANY)` suite had expected to decline (`(*ANY)(*UTF)\xC3\xA9$` after `pcLF` and `pcOther`, `(*UTF)(*ANY)(?m)^\x{85}` after `pcLF`, `pcOther` and `pcStart`) build, and agree with the native JIT on every subject of up to five bytes over {LF CR VT FF 85 C2 E2 80 A8 A9 C3 a} and of up to four characters over {LF CR VT FF U+0085 U+2028 U+2029 U+00E9 a b, a raw 85}, after twelve start prefixes (536664 valid calls compared; 6364728 invalid-UTF-8 calls, where the concrete call returns native's error too); `tsymex_rfc0005_s8bt_utf_any_b` / `_c` now hold them exact. Found on the way and fixed, older than the lift (on main, both engines): after the CR of a final CRLF (`symR2`) `nlStepU` took a non-final U+0085 / U+2028 / U+2029 lead, so `\r\xC2\x85\n` read as a final CRLF and the marked languages (`lkMark`, `skFirst`) let `$` and `\Z` hold before it (630 marked words after the empty prefix alone); `lkNone`, `skNoOcc` and the walker's verdicts on the probed calls were right; pinned in `_b`; item 9a done (S8co, walker 387): `strutils.count` of a literal `set[char]` (`count:set:`, one byte per step) and a literal `overlapping = true` (`count:over`, a step of one byte past each occurrence's start) lower to recursive definitions with their bounds where they declined; pinned receivers decide their values exactly (agreeing with native `strutils.count`) and the symbolic reference loops find no differing receiver, `tests/tsymex_0016_s8co_count.nim`; item 9b done (S8co, walker 388): `replace`'s `first` bytes are computed in UTF mode (`replaceFacts`): an attempt starts at a character boundary, so each byte is read from the UTF-8 validator's boundary state (a byte no character starts with is not `first`) and the verifier after it from the state it leaves, with `(*ANY)`'s multi-byte newlines (`uAny`); where the JIT scan can stop inside one (`jitScanObservable`) every continuation byte is `first` (the designed `pcU1` .. `pcU3` key never reaches `replaceFacts`: `canonPc0` folds them into `pcOther`); an invalid subject is an error and kept whole, so the fact holds of every subject; 20 UTF patterns over 1111 short subjects (22220 calls), valid or not, agree with `std/re` on both images and the walker decides the symbolic calls, `tests/tsymex_0016_s8co_utffirst.nim`; item 9c done (S8co, walker 390): `replace`'s facts are computed for a pattern with a SKIP:NAME some path reaches without its MARK (`hasNeverSkip`, the interpreter): `first` over every `ignore_skip_arg` an attempt starts with (`attemptIgns`, none past the caps) and both CRLF start states, `sure` from the attempt as the search runs it (unanchored: an anchored call fails at the SKIP where the search re-runs the attempt; not with a COMMIT, a SKIP or a limit as well); an uncounted SKIP:NAME without its MARK is resolved where it stands in the agenda (`normalize`), which kept one per repeat iteration (`a+(*SKIP:x)b|a` did not terminate); 16 patterns over 1555 subjects (24880 calls), one whose attempt leaves a count for the next (dropping the counts misses 13 matches), agree with `std/re` on both images and the walker decides the symbolic calls, `tests/tsymex_0016_s8co_skipfacts.nim`; 9b's `(*UTF)(*ANY)\x{a9}b` now meets subjects (U+00A9 after U+0085, U+2028, U+2029) and each match start is checked: no match starts at a continuation byte on the 8.37 JIT (its prefix scan admits a first character only as a literal's bytes, an ASCII set or an ASCII type), so the continuation bytes are no longer `first`; item 4c done (S8co, walker 393): `detect_repeat` is read token by token off pcre_compile.c's layout of every repeat (`pcre_jitrepeat.Tok`: its copies, OP_BRAZERO / OP_BRAMINZERO, the OP_BRA wrappers of a chain, KET kinds, bracket identity), so a literal group that matches an optional copy's wrapper byte for byte folds as the JIT folds it; 3800 limited calls agree with the native 8.37 JIT, and making the chain step require a repeat's wrapper (40 differences) or dropping `absorbed` for a literal chain (40 differences) is caught, `tests/tsymex_0016_s8co_wrapfold.nim`; item 4b done (S8co, no walker change): `Possess.unknown` is gone: the reader accepts a `\p{name}` only for PCRE's names and `propType` types every one (an untyped name is a `raiseAssert`), so the JIT fold decline next to an unnamed property and the interpreter's cost decline could never fire; 3380 accepted property patterns are read in both modes with no property decline, 2880 limited calls (202 limit stops) agree with the native 8.37 JIT, and dropping the script names from `propType` is caught, `tests/tsymex_0016_s8co_propfold.nim`; item 6b closed as an evidenced impossibility (S8co, walker 397): a count an attempt leaves for the next one past `argCap` is not a regular property of the subject. pcre_exec.c 8.37: `skip_arg_count` is reset at every attempt (6934) and `ignore_skip_arg` once per call (6562); `OP_SKIP_ARG` increments the count and is a no-op while `count <= ignore_skip_arg`, else RMATCHes and returns `MATCH_SKIP_ARG` on NOMATCH (819-836); `OP_MARK` turns a `MATCH_SKIP_ARG` of its name into `MATCH_SKIP` (755-777); `MATCH_SKIP_ARG` at the top re-runs the attempt with `ignore_skip_arg = skip_arg_count` (6951-6953), and a `MATCH_SKIP` landing past the start keeps it for the next attempt (6959-6973). So for `(?:a(*SKIP:x))+z|a+c(*SKIP)z|(*MARK:y)(?:b(*SKIP:y))+d|b*e` on `a^n c b^m e` the attempt at 0 keeps n and the attempt at n+1 runs m SKIP:y under MARK:y: all no-ops iff m <= n, so the match starts at n+1 iff m <= n (native 8.37: n=7,m=8 -> 16; n=8,m=8 -> 9; n=12,m=13 -> 26; n=20,m=21 -> 42), the language `{a^n c b^m e : m <= n}` is not regular, and no DFA over the subject decides it for any finite cap; the count is not a Presburger function of the subject either (`(?:(?:a|a)*(*SKIP:x)z|a+(*SKIP)z)` on `a^k` keeps 2^(k+1)-1), so no counter lift closes it; `tests/tsymex_0016_s8co_skipsat.nim`. The concrete call is exact (`execArgCap`) and the walker reads such a call at points. Found on the way and fixed: finding 1, `searchDfa` read a verifier's decline only at the top of its state loop, so a verifier that declined while the last state was expanded gave an EMPTY `skNoOcc` language (`find(...) == -1` said `sxUnsat` where native finds nothing; reachable on main, hotfixed on `rfc-0016-w4f1hot` as SND-15); finding 2, the agenda grew with the subject (one barrier per repeat iteration, one saturated SKIP:NAME terminal per position) and the BFS crawled to `maxDfaStates`, folded by `foldsSat` in `normalize`; 1d, within an attempt the saturated count read as covered at the saturation boundary (`f.ac <= f.stl` with both at `argCap+1`), fixed by the attempt's start value `Item.cov`; and the `within[1]` tag: a `(*SKIP:NAME)` landing at the attempt's start under an event read as a jump past the start (`tagNow` 1), so the fourth tag value 3 marks an event read at the start (`atEvent` / `pastStart`), a bump as pcre_exec.c 6959-6966 has it. Item 4's automata done (S8co, walker 419): a DFA state of an attempt that starts with `ignore_skip_arg` set under a limit holds one world per assignment of the SKIP:NAME guesses still open (`World`, `stepWorlds`), a guess refuted at the front kills its worlds and the principal world (every open guess covered) decides; past `maxGuessStates` (256) the language declines by name (`guessBudgetWhy`). Two defects found on the way and fixed: `capCosts` truncated an item the re-run brings back under the match limit (slack `argCap`; `(*LIMIT_MATCH=8)(a(*SKIP:N)c|ab(*SKIP)q|b)+c?` on `aca`), and a SKIP:NAME terminal a decided item cut lost the re-run's depth lift (`keepsCut`; reachable on main as SND-16, whose hotfix decline this lifts). The agenda is bounded by sound folds and cuts, never by truncation: saturated SKIP:NAME terminals fold (`foldsSat`; run numbers are given in agenda order, so a saturated one is in no unsaturated front's chain), and an item whose calls pass the recursion limit is cut with what follows it when no re-run can lift it back under (`Item.sk`: the SKIP:NAME frames on its path a re-run may still take out, an upper bound on the lift; no barrier before it, or its deepest call at least `sk` frames past the limit) -- `(*LIMIT_RECURSION=2)a+(*SKIP:N)c|ab(*SKIP)q|ab` kept one such item per repeat iteration and no build finished; past `maxAgenda` (512 items) a language declines (`agendaBudgetWhy`). pcre_exec.c 8.37 and 8.45: the call count, `skip_arg_count` and `rdepth` are per `match()` call, and a SKIP:NAME re-run is a fresh call from the start loop (6931-6953). `tests/tsymex_0016_s8co_skipworld_a.nim` (patterns 1-5, 66 languages, 34 built before the worlds; 59 s) and `_b` (patterns 6-11, 94 languages, 42 before, 90 built, one past the guess budget and one past `argCap` per start class; 67 s; longest agenda 15 items) compare every built language with native and the concrete call over the words up to four bytes, 0 bad. Mutations: with the recursion cut gone (an item past the recursion limit kept under `hasNeverSkip`) P9 R2 runs past `maxAgenda` and declines, read as past a budget (4 for 2, 88 languages built: `s8co_skipworld_b` red in 119 s where it did not finish before); the slack at 0 turns `_b` red at P10 M8; `keepsCut` false turns `f2hot_skiplimit` red at `lit_p6r6_nat`. The walker's concolic scratch solves fold a regex call on a pinned subject to its value (`foldPinnedPoints`): on the 8.37 JIT languages of `tests/tsymex_0016_s8co_skipcount.nim` Z3 took 16 s at 18 bytes and did not end a 303-byte call within 900 s |
| PRC-34 | S8cp item 7 | declined shapes: whole-tuple `==` (`eqBV`); a local `let b = addr o.y` alias on whole assignment; a type section in a routine body (with PRC-22); a parameter pragma `x {.inject.}: int`, a compile error in `collectStringBackedByteSeqParamsImpl`, to fix first; nested `addr t[1][0]`. `s[1].b = 7` and `s[1][0] = x` only if S8bz left them declined Includes PRC-22; add whole-seq `==` (`runtime.nim:8341`, not re-verified). | `jobs/s8cp.md`; S8cb remainder | closed S8cp-r (walker 391): record `==` over atom fields and a routine-body `type` section modelled; the alias, `{.inject.}`, nested `addr t[1][0]` and `s[1].b = 7` shapes already decide (pinned with native runs). S8cp-r (walker 392): whole-seq `==` over an atom element modelled (`seqEqZ3`: equal lengths and element-wise `==`; NaN elements unequal); a seq whose element `==` may be a user's (an enum, a `distinct`, a nested seq) declines in the parser (pinned). S8cp-r (walker 394): `seqEqZ3` is quantifier free (the G4 hang lesson): a ground unroll over a sound length bound of at most 64 read off the length term (a numeral, or an `ite` of bounded arms), each conjunct guarded by `i < len`; with no such bound it declines `feUnsupportedOp` (two symbolic seqs whose lengths are only path facts: pinned declines; reading the path condition at a lowering is open precision). `==` on a record with a non-atom field walks the compiler's instance of system's `==` (`isSystemRecordEq`), whose unrolled `fields` loop carries each field's `==` as resolved through `mixin`: a nested record, a `distinct`, an enum and a named tuple field follow a user's `==` (pinned with native runs). S8cp-r (walker 399): whole-seq `==` with no length bound over a non-float element is equal lengths and equal masked data arrays (lambda term, no quantifier); a float element declines. S8cp-r (walker 400, with PRC-23): `s[i][j] = v` stores through the inner seq, the outer index checked first (pinned in and out of bounds, the out-of-bounds pins with no read-back so the store itself raises; mutations on the write-back, the inner-length clamp and the `isTreeSeqElemTy` disjunct each turn `tsymex_0016_s8cpr_shapes` red). `let t = s` then a write declines generally (`letCursorDecline`, flat seqs too: pinned `nestLet`/`flatLet`), owned by PRC-05. Closed `rfc-0016-w4s8cpr` (2026-11-17), walker 400: the 19 suites that pinned a seq of seqs as unbacked are green (see PRC-23); `tsymex_r6_n14_seqops` "two free parameters decide" is repinned to the walker-399 `sxSat` beside its native run. A float element's whole-seq `==` stays a stated decline (IEEE `==` is not term equality). Evidence: the `construct:seq/eq/whole` cell, `pinExact` records in `tsymex_0016_s8cpr_shapes`. |
| PRC-35 | S8cp item 8 | declined magics: `math.toInt`, a holey enum's invalid value, `=dup` of an object or tuple through its hook, `$float`, the remaining `repr` shapes; stop only where the theory cannot express it or the cost is measured out of budget, with the number Add `$bool` (`dsl_parser.nim:11205,11831`, not re-verified). | `jobs/s8cp.md`; S8cb item 5 remainder | closed `rfc-0016-w4prc35` (walker 414->416, 2026-11-18). Exact and pinned natively on c and cpp: `toInt`/`toBiggestInt`, `$float` on NaN, +-Inf, +-0.0 and integral values up to 2^53 (2^24 float32), `repr` of int/uint/float/char, `repr` of a string no byte of which is escaped (32..126 but `"` and `\`; the string between quotes), a holey enum's hole and past-the-end value (""), `$bool`. Declined by name (`feUnsupportedOp`): `$float` of a dyadic, measured out of budget (eos: one shared exact scaling with the fraction's digits through `str.from_int` took 53 s for one pin at k <= 1, 2.3 s without, and did not finish at k <= 13; a fork-free table lookup is untried, blocked by `iekStrSubstr` declining a BV-sorted bound); `repr` of a string holding an escaped byte, measured: under `str.replace_all` (`-d:z3WithSeqReplaceAll`) every escape query was `unknown` ("incomplete (theory seq)") even for one byte, and a joined guard per byte position (16) took 285 s for a one-byte string and returned `unknown`. `=dup` through a user hook: an explicit `` `=dup`(a) `` walks the hook and a `let`/`var` copy is the plain copy (both exact); the route proof no longer declines every read for a user `=dup` that is not the plain copy when every sink position a value of its type reaches is provably its source's last use (`dupSinkSites`: a local declared with a fresh value, never read again in the routine, in no loop, never under `addr`, reassigned, captured, or in a `defer`/`finally`), which is the move (exact); any other sink position declines (`feGlobalRouteUnproved`, naming the site). `magic:Dup` and `magic:Repr` are partial rows; `tsymex_0016_k4b_cells` pins the shape each declines on. The model of the hook at a sink position read afterwards is PRC-44 |
| PRC-43 | W4 | a build that overrides `--lib:` loses the walker's stdlib models. Repro: `ceilDiv(x, 7) == 3` for `x in 1..99`, built with `--lib:/tmp/lib2` (a copy of the toolchain's `lib/`), is `sxUnknown` (`feCheckOption` and `feOverflowCheckOption` on `ceilDiv` (math.nim:925), then `feUnsupportedStmtKind` from its walked body) where the default build is exact. `querySetting(libPath)` and the declaration files agree (`/tmp/lib2/pure/math.nim`), so `dsl_typebridge.isStdlibDecl` is right; the miss is stdlib identity by path SPELLING: `check_options.isSystemFile`/`isStdlibFile` match `/lib/system`, `/lib/pure/`, `/lib/std/` ..., as do `check_scan.isLibraryFile`, `replay_footprint.isRuntimeFile` and `dsl_parser.isStdMathProc`, so a lib directory not named `lib` makes `stdlibRoutineKey` return "" (no `parseCeilDiv`) and `routineChecks` read `math.nim`'s `push checks: off` as a user routine's deviation. Fix: resolve each of those against `querySetting(libPath)` (as `isStdlibDecl` does), keeping the spelled patterns; pin the repro with a child build under a `--lib:` copy whose directory is not named `lib` | PRC-35; `tests/tsymex_0016_int31_libkey.nim` on `rfc-0016-w4rvlows-b2`, which copies whole toolchains (compiler, `lib/`, `config/`) instead of passing `--lib:` for this reason | closed filed by PRC-35 (2026-11-18); fixed on `rfc-0016-w4prc35` (walker 414): `check_options`, `check_scan` (lib dir via `SourceEnv.libDir`), `replay_footprint` and `isStdMathProc` also match under `querySetting(libPath)`; pin `tsymex_0016_prc43_libpath` green on c and cpp |
| PRC-44 | W4 | the four declining `=dup` pins in `tsymex_0016_prc35_models` become exact (`dSinkReadAfter`, `dAddReadAfter`, `dTupleReadAfter` and `dLoop` hit at k = 1 natively) | PRC-35 remainder; `tests/tsymex_0016_prc35_models.nim` (the declining pins `dSinkReadAfter`, `dAddReadAfter`, `dTupleReadAfter`, `dLoop`) | closed closed `rfc-0016-w4prc44` (walker 416->418, 2026-11-18). A sink position a read of its source is surely reachable from runs the type's user `=dup` (exact): the parse walks the hook there. Native evidence (Nim 2.2.10, c and cpp): the compiler runs the hook at a sink position when a read of its source is reachable on its control-flow graph, so a read in a branch not taken, after an `if` holding a `return`, after a `raise` under an `if`, in a later argument of the same call, in an `except` branch, and the site itself again through a `while`/`for ..<` back edge all run it; an early `return`, a loop body ending in `break` and a `for` over an iterator that yields once (no loop once inlined) move; a tuple or object constructor passed to a non-`sink` formal borrows (no hook). Design: one classifier (`dupScan`/`dupClassify`) follows the paths forward from each site and ends every path at a construct it is not sure of (a jump, a `{.noreturn.}` call, a constant condition, a `for` over an iterator not in `dupLoopIters`, an `except` branch), so it only loses sites to the decline. The parse runs it per routine (`dupHookSites`) and at a `dcDup` site of a type whose user `=dup` is not the plain copy emits the hook's call (`parseDupSite`); a type whose hooks no probe has read sends the entry macro around once more behind the probes (`dupHookProbes`, through `entryParse`'s `again`). The route proof accepts a `dcDup` site only when the type is the hook's own and the parse ran the hook there (`ParseResult.dupModelled`, passed to `symexGlobalRoutes`); any other declines as before. Still declined (`feGlobalRouteUnproved`, pinned): no proved path to a later read (early `return`, a `for` over a one-yield iterator, an `except`-only read), a constructor element not initialising a local, a value holding the hooked type, a generic routine's site, and the entries that do not stage (`assertCoveredBy`, `symexForAll`) when no earlier probe read the type |
| PRC-45 | W4 | the PRC-44 declines become exact where the compiler's rule is deterministic: an `except`/`finally` read, an early `return`, a parameter (`var`, `sink`, plain), a generic routine's site, a value holding the hooked type, a constructor argument, `let b = a`, and the entries' order | PRC-44 remainder; `tests/tsymex_0016_prc35_models.nim` (`dEarlyReturn`) | closed closed `rfc-0016-w4prc45` (walker 418->420, 2026-11-18). The `=dup` sink positions PRC-44 left declining, each exact against native evidence (Nim 2.2.10, c and cpp, `--expandArc`). The classifier follows the compiler's `try` graph (`dfa.genTry`: a call that may raise and the body's end reach every `except` branch, no branch reaches another, `finally` after them, a `return` runs it), and a site with no reachable read and no cut path is the move. Parameters: one not `sink` (`var` too) or a `{.cursor.}` local is copied at every sink position; a `sink` one on its last read moves, and read after it is copied only when its `sink T` has a destructor (`isLastRead`/`destructiveMoveVar`), which a routine's own `sink T` has only when T's destructor is not trivial (a `string`, `seq` or `ref` in it, or a user `=destroy`): `DObj` (an `int`) is the plain copy, `DStr` (a `string`) runs the hook. A generic routine's site is classified on the compiler's instance. A value holding the hooked type runs the generated `=dup`, modelled as the copy with the hook applied per hooked field and element in order (object, tuple, nested, array); a constructor's or a call's value at a sink position is consumed. `let b = a`: the compiler's cursor inference (`varpartitions.computeCursors`) is reproduced for the shape (the B rule on `computeLiveRanges`'s clock, no reassignment, `addr`, `var` argument or constructor of either, no write that may mutate the graph within b's life): a cursor runs the hook at every sink position, else `b` owns a's value. The order of entries no longer decides a verdict (`assertCoveredBy` parses through `entryParse`, `symexForAll` through `symexFindAllWitnesses`). Still declined, pinned: a `seq` of the hooked type (its `=dup` loops over the elements; natively once per element, never for an empty seq); a `sink` parameter of a generic routine read after the site (natively an instance's `sink T` takes `tfHasAsgn` from T, so `q[T](a: sink T)` on `DObj` runs the hook where the same non-generic routine does not; the scan of an instance does not see the formal's spelling); a copy of a local whose two last reads have no node of both trees between them (`dTake2(b, a)`: natively a cursor, but the macro's typed tree and the compiler's transformed one may order them otherwise); a loop, a nested routine or a `defer` around a copy of a local (their own clocks) |
| PRC-46 | W4 | the PRC-45 declines become exact: a `seq` of the hooked type at a sink position, a generic routine's `sink` parameter read after the site, a copy of a local whose last reads are tied, and the cursor inference through a loop, a nested routine, a `defer` and a `try` | PRC-45 remainder; `tests/tsymex_0016_prc45_dupmore.nim` (`cSeq`, `aTied`) | closed closed `rfc-0016-w4prc46` (walker 420->424, 2026-11-18). The four `=dup` shapes PRC-45 left declining, each against native evidence (Nim 2.2.10, c and cpp, `--expandArc`). A `seq` of a type with its own pure user `=dup` runs it per element in index order, never for an empty seq: modelled as the walker's `map` of the hook over the seq (`dupSeqValue`), exact at a known length, also inside a tuple. A generic routine's `sink` parameter read after the site: an instance's `sink T` takes T's `tfHasAsgn` (`semtypinst`'s `propagateToOwner`; a non-generic `sink T` is made without it), which a user hook sets where it is bound and an object takes from a field whose type has it when the object is declared, so `DBox(o: DObj)` declared after DObj's hook runs it and `DEarly(o: DLate)` declared in DLate's type section, before its hook, moves (`dupInstAsgn`, by declaration position in one file); an instance is told by its formals, which keep the generic's `T` as an identifier (`dupFormalsGeneric`; before, the route proof read an instance as a non-generic routine and its scan found a move where the hook runs, so `gq[T](a: sink T)` read after `tk(a)` was a false `sxUnsat`). Tied last reads (`dTake2(b, a)`, `dTakeR(a, b)`): `computeLiveRanges` gives two bare arguments of one call the same time and rule B needs `a`'s strictly before, so `b` is a cursor in either order; `a`'s last read after `b`'s in the walk is after it in the compiler's tree too. The cursor inference through a loop (walked twice, a `while` condition a third time; a `for` over a listed iterator as its inlined `while`; `let a` in a loop is a reassignment (C), `let b` under a branch in one a conditional one), a `try` (its tree in order), a `defer` (lowered to a `try` holding the rest of its statement list, its body the `finally`, in the classifier's graph too) and a nested routine (one capturing `a` puts it in the closure environment the routine assigns: `b` owns; one capturing `b` makes it an environment field: copied at every sink position; one capturing neither has no time). A declaration now defines its local afresh on a loop's next pass in the classifier (`l1`: owned `b` declared in a loop moves). A `b` whose type holds no pointer, read into nothing that does, is its own graph: no write but its own (refused) mutates it, so `result += ...` in its life no longer declines. Still declined, pinned: a `seq` of a length the walk does not know (the walker's `map` axiom path takes only an `int -> int` closure: `ceUnsupportedHof`, in-band), a hook with an effect beyond its result over a `seq` (a global: its runs are not ordered against the walk's). Declined unpinned, fail-closed: a `seq` of a type without its own hook but holding one, a generic `sink` parameter whose T is a tuple or an array (flagged where written) or whose hook or fields are declared in another file, `except E as e`, a `for` over an unlisted iterator or one whose header names either local, a nested iterator or template naming either |
| PRC-47 | W4 | the PRC-46 declines become exact: a `seq` of unknown length, a global-writing hook, another module's hook or field, a `sink` tuple or array alias, `except E as e`, a nested iterator or template, a `for` naming no `b` over any iterator | PRC-46 remainder; `tests/tsymex_0016_prc46_dupfinal.nim` (`sSeqLen`, `sGlob`) | closed closed `rfc-0016-w4prc47` (walker 424->427, 2026-11-18). The `=dup` shapes PRC-46 left declining, each against native evidence (Nim 2.2.10, c and cpp). A `seq` of a length the walk does not know: the compiler's generated `=dup` is a loop running the element's hook in index order, never for an empty seq, written into the preamble as that loop (`dupSeqValue`), also for a type holding a hooked field. A hook writing a global runs once per element, in index order: its writes are folded in that order, and opened to the route proof only if a sink site stays unmodelled. A hook or a field declared in another module is bound before the main module's code (`dupBefore` by module). A `sink` parameter of a tuple or an array type read after the site: such a type takes `tfHasAsgn` from its components where it is made, and the compiler shares one type among the structurally equal ones written. An alias (`type TE = (D, int)`, `array[1, D]`) is made at its declaration: written before D's hook it moves, after it it runs the hook, in a generic routine's instance (whose T is the first instantiation's, read on the instance: an anonymous `(D, int)` instantiated after an early alias moves) and in a non-generic `sink` tuple alike (a `sink` tuple has no `sink` of its own: `getTypeInst` drops it, the formals keep it, `dupParamSink`); a non-generic `sink` array moves as an object does. Before, a `sink` tuple was read as a non-`sink` parameter, copied at every sink position: right for an anonymous tuple after the hook by accident, a false verdict for an alias before it (`gTE`, `gTL`). A conversion of a value made there (`TE((D(v: k), 5))`) is that value. `except E as e`: the binding is a `let` of the branch, and `newException`'s `(ref E)(...)` type node takes no time in the cursor inference (it declined both locals declared in the branch). Iterators and templates: a nested template is expanded where it is used, a nested iterator naming a local captures it as a nested routine does, and a `for` naming no `b` over any iterator is followed. Still declined, pinned with native evidence: an anonymous tuple or array type holding a hooked component (`n6t(a: sink (D, int))` written after D's hook moves when an equal `(D, int)` formal was written before the hook, runs it otherwise; a generic instance over `array[1, D]` likewise; over `(D, int)` with such a formal the compiler itself fails `injectdestructors.nim(429, 5)`, no native truth); `b` in an unlisted iterator's body, or the header naming `a` with `b` in the body (each inlined copy is classified on its own: two `yield`s give 1 copy of 2, a looping body none; the walk inlines at each `yield`, but a site's classification is keyed by where it is written). Not modelled: the walk does not bind `e` itself (the pins do not read it) |
| PRC-48 | W4 | the PRC-47 declines become exact: `b` in an unlisted inline iterator's body (two `yield`s, a looping body), the header naming `a` with `b` in the body; with them a `for` over a closure iterator | PRC-47 remainder; `tests/tsymex_0016_prc47_dupclose.nim` (`i1`, `i2`, `h1`) | closed closed `rfc-0016-w4prc48` (walker 427->429, 2026-11-18). A user `=dup` at a sink position in the loop body of a `for` over an inline iterator, each inlined copy classified on its own. Natively (Nim 2.2.10, c and cpp) `transf` inlines the iterator before the hooks are injected: its formals substituted (`putArgInto`: a symbol, a literal, a field of one) or assigned to a temporary, each `yield` the loop variable's assignment and a copy of the loop body whose locals are fresh in every copy after the first (`introduceNewLocalVars`); `varpartitions.computeCursors` and the last-read analysis then read the inlined tree. Probed (`dups` per call): two `yield`s with `let b = a` in the body 1 (copy 1 of 2: a cursor, copied; copy 2 an owner, moved), three 2, the header naming `a` 1, a looping iterator 0 (its one copy in a loop: `b` owns, the plain `=copy`), the same with `a` in the header 0, `dTake(a)` in the body 1 / looping 2, `b` before the loop sunk in the body 1 / looping 2, `a` read after the loop 2, `yield` under `if`/`else` 1 (k > 0) / 0, one `yield` then a loop 1, a loop then one 2, a nested inline iterator 1, a `break` after copy 1's site 1, a `continue` before it 0, a `while` around the `for` 2, `yield` per `case` arm 1/1/0, two `for`s over one iterator 3, a computed scalar argument 0, a generic iterator's instance (read as its instance) 1. The scan reads the routine body with each such `for` inlined as `transf` inlines it (`dupInlineAll`): a region per expansion and per copy, a local declared in one told apart by it (`DupIds`), and a site keyed by the copies it is in (`Y:<loop body>><yield>`), which the walk, inlining the body at each `yield`, pushes alike (`ParseCtx.procScoped.dupCopy`, `parseForBodyAt`); the route proof scans the same inlined tree, so it accepts exactly the copies the parse ran the hook in. A `for` over a closure iterator declared at a module's top level, its arguments reading only scalars, is a loop (`liftForLoop`: the body once; native 0), in the scan and the cursor inference. The cursor inference reads a `break` or `continue` as a node on its clock (`computeLiveRanges`' `else` arm). Read inlined: one loop variable of a scalar type, an inline iterator (a generic one's instance) not among `system`'s listed ones, every formal neither `var`, `sink`, `lent`, `openArray`, `varargs`, `static` nor `typedesc`, each argument substituted or a scalar read only of scalars, the body holding no `try`, `defer` or nested routine (an inline iterator admits no `return`). `prc35`'s `dOnceLoop` and the K4b `Dup` cell's shape (a once-yielding iterator) become exact; the cell's decline is re-pinned on a sunk loop variable of the hooked type. Still declined, pinned with native evidence (each deterministic, as the inlined tree says): a loop variable of the hooked type sunk (`y1`: 2, copied at each sink), a sink position inside the iterator's own body on a substituted formal (`takeIn`: 1; the walk reads the formal, the scan its argument, so it stays unmodelled), an iterator with a `try`, one with an `openArray` formal (each 1) |
| PRC-49 | W4 | the PRC-48 declines become exact: a sunk loop variable of the hooked type, a sink of a formal inside the iterator's body, `yield`s in a `try`, an `openArray` formal | PRC-48 remainder; `tests/tsymex_0016_prc48_dupiter.nim` (`y1`, `ti`, `tr`, `oa`) | closed closed `rfc-0016-w4prc49` (walker 429->430, 2026-11-18). The `=dup` shapes PRC-48 left declining, each against native evidence (Nim 2.2.10, c and cpp, `dups` per call). A loop variable of the hooked type: `transf.transformFor` makes it a cursor (`sfCursor`) when `isSimpleIteratorVar` holds (every `yield` yields a symbol the iterator owns, and every symbol of the call's arguments is owned by the routine), and a cursor is copied at every sink position, last read or not: two `yield x` sunk 2, one 1 (`a` not read after), a looping one 2, the loop variable read after its sink 2, over a `var` 1 (`dupSimpleIterVar`; the expansion declares it `{.cursor.}`, the scan and the walk read a loop variable at a sink position). A sink of a formal in the iterator's own body: the inlined copy substitutes the argument there (`putArgInto`), so the scan of the caller classifies it (`yield dTake(x)` over `a` read after the loop 1, not read after 0, two such `yield`s 1 / 2 read after, a looping one 2); the walk now keys the yielded expression by its `yield`, as the scan's copy holds the loop variable's assignment (`enterDupCopy`), and the route proof skips an inline iterator every `for` over which is read inlined (`dupInlinedEverywhere`: it never runs as a routine; its own scan read its formals as parameters). `yield`s in a `try`: `transformYield` has no `try` case (a `finally` 1, an `except` 1, a `finally` reading the formal 2), so a `try` is inlined as written. An `openArray` formal of a scalar element type: an array constructor is assigned to it (`paFastAsgnTakeTypeFromArg`), a local substituted (direct mapping), each 1. Still declined (sound, pinned, not modelled; not among PRC-48's four): a loop variable that owns its value (`yield` of a value made there: no cursor, moved, native 0; `let b = o` of a cursor one: `b` owns, the plain `=copy`, native 0), and `let b = a` in the body of a `for` over a listed iterator inside the inlined body (native 0), whose cursor inference `dupAliasCursor` does not follow there. The K4b `Dup` cell's decline is re-pinned on the owning loop variable (an iterator yielding a value made there). Census: PRC-48's `dupDeclares` `else: discard` returned the empty result as a tagged sentinel (its own commit, pushed to `rfc-0016-w4prc48` after rebasing PRC-48 onto PRC-47's amended e1fb8165) |
| PRC-50 | W4 | the PRC-49 declines become exact: an owning loop variable, `let b = o` of a loop variable, a listed `for` inside the inlined body | PRC-49 remainder; `tests/tsymex_0016_prc49_dupfinal2.nim` (`y3`, `y5`, `oa3`) | closed closed `rfc-0016-w4prc50` (walker 430->432, 431 taken, 2026-11-18). The `=dup` shapes PRC-49 left declining and their siblings, each against native evidence (Nim 2.2.10, c and cpp, `dups` per call; `varpartitions.nim` read at v2.2.10). An owning loop variable: every `yield` yields a value made there (`dupFreshArg`), so the loop variable owns data (`destMightOwn`), no cursor; the expansion declares it with its value at each `yield` (`dupOwningIterVar`): two `yield DObj(..)` sunk 0, of a call's result 0, read after its sink 2, `let b = o` 0, `let b = o` with `o` read after 0. `let b = o` of an inlined loop variable: a cursor one is `reassignedTo` the yielded symbol (rule D), an owning one reassigned (rule C), so `b` owns: two `yield`s 0, one 0, looping 0, `var b` 0, `o` read after 0, `a` read after 0, `b` read after its sink 2. A listed `for` inside the inlined body (`for i in 0 ..< x.len` over an `openArray` formal): `dupLiveWalk` stopped on the header, taking `len(x)` as a mutation through a pointer; the compiler calls `potentialMutationViaArg` only for a call of no magic (`m == mNone`), a `var` formal's argument in any call: 0, a `while` 0, sinking `a` itself 2. Still declined (sound, pinned in `tsymex_0016_prc50_dupresid`, not modelled): `yield x.d` of a formal's field (native 0, 2 with `w.d` read after: rule B on a field path, which the scan reads for a symbol only, as `let b = w.d` in straight-line code), `yield (x, 1)` with `dTake(t[0])` 1 (a field of a local at a sink), `system.items`/`pairs` over a `seq` of the hooked type 2/2 (`let b = o` 0) and `items` over an array 0 (the loop variable of a listed iterator is no event the scan keys), a looping `yield` of a value made there 0 (a local declared in a loop), `yield x` then a made value 0 (a mixed iterator). The K4b `Dup` cell's decline is re-pinned on `items` over a `seq` of the hooked type. `for (o, i) in` an iterator yielding a tuple fails the walker's parse (`iterVar.expectKind nnkSym`, a compile error outside the `=dup` route; not pinned). N2 audit: PRC-48's three bare routine-kind gates resolve through `resolveRoutineImpl` (`dupMayRaise` keeps a method or converter as a called routine) and its three wide routine-node lists use `nestedRoutineScanBoundary` or name the two top-level-only kinds, membership unchanged on every reachable tree (a `method` or `converter` is only allowed at top level, probed; a typed tree has no `nnkDo`); its own commit |
| PRC-51 | W4 | the PRC-50 declines become exact: a field path at rule B, a field of a local at a sink, a listed `system` iterator's loop variable, a local declared in a loop, a mixed iterator | PRC-50 remainder; `tests/tsymex_0016_prc50_dupresid.nim` (`f1`, `f2`, `t1`, `s1`-`s4`, `y3f`, `y3h`) | closed closed `rfc-0016-w4prc51` (walker 433, set by INT-75; no bump, 2026-11-18). PRC-50's nine sound declines and their siblings exact (31 pins plus 6 for generality: f10, t6, s10-s12, y4), against native (Nim 2.2.10, c and cpp agree, `=dup` calls per call; `varpartitions.nim`, `injectdestructors.nim`, `aliasanalysis.nim` and `transf.nim` read at v2.2.10). Rule 1, `let b = w.d` and a loop variable a `yield x.d` assigns: a borrow of `w` (`destMightOwn` recurses Dot/Bracket to the root and `connect`s), a cursor only when no path of `w`'s graph is written in b's live range (`computeCursors` rule A, `dangerousMutation`) and `w` is live until b is done (rule B, `srcid.aliveEnd < vid.aliveEnd` gives `preventCursor`); otherwise b owns, and `w.d` is moved at its last read path by path (`injectdestructors.sinkArg`: `isAnalysableFieldAccess` and `isLastRead`; `aliasanalysis.aliases` on literal selectors). Rule 2: a tuple local's component at a sink is moved at its last read, a later read of a disjoint path does not copy it (`dupPath`, `dupPathsOverlap`). Rule 3: `system.items` over a seq yields `lent2 T` (`lib/system/iterators.nim:247`): a cursor, copied at each sink; `pairs` over a seq (`:180`) reads the seq after the body (`assert(len(a) == L)`, under assertions), so its element is a cursor by rule B; over an array both yield `a[i]` (`:40`, `:161`), a borrow decided like rule 1 (owned, `=copy` then moved, unless the array is read after the loop). The generic instance's `getImpl` returns the untyped generic body, so the walk keys the resolved symbol (`dupSysLoop`). Rule 4: a mixed iterator (one `yield` of a value made there, `destMightOwn`'s constructor arm) makes its loop variable own, a copy in at each `yield` (`transf.transformFor`: not `isSimpleIteratorVar`, so assigned at each yield; `nelliDupOwns` in the expansion). A hidden subtype conversion of a constructor is the constructor (`yield (x, 1)` of a `(DObj, int)` iterator). PRC-50's `still declined` pins flipped exact; the K4b `Dup` cell re-pinned on the one probed shape still declining, a `sink` anonymous tuple read after the site (PRC-47: the compiler's copy depends on the first structurally equal tuple type written before the hook, which the macro does not read). INT-75: the `when not defined(cpp)` guard narrowed to m3, the destructured `mpairs`, a native C++ backend defect (plain-Nim reproducer in the test comment) |
| PRC-39 | W1-b | an exact local `{.cursor.}` model: a cursor local is a non-owning alias of its source's storage (no copy, no destroy), so `var c {.cursor.} = gs; gs[0] = 9` reads 9 through `c`; replaces `feLocalPragma` for `cursor` only, other non-allowlisted local pragmas keep the decline; native pins on c and cpp | W1-b's designed decline; three-way row in the handoff (2026-11-07, W1-z) | renumbered from PRC-36 (duplicate id), K1a-ids |
| PRC-40 | W1-e | an exact float width model: `float32(x)` rounds to binary32 (Z3 `fp.to_fp` at 8/24, round-nearest-even) and widening back is exact, so `float64(float32(x)) == x` gets a model rather than `feFloatWidth`; native pins at 0.5 (hit) and 0.1 (no hit) on every build row | W1-e's designed decline; three-way row in the handoff (2026-11-07, W1-z) | closed K2b (`rfc-0016-k2b`, walker 291, 2026-11-08); renumbered from PRC-37 (duplicate id), K1a-ids |
| PRC-38 | CR-A | an exact generic exception model: identify `G[ValueError]` by its full instantiation, with ancestry from `G`'s declared base, so `except G[ValueError]` and `except CatchableError` decide rather than decline with `eeUnknownExnType`; native pins for both | CR-A's designed decline (0.9.2 review SC2, 2026-11-07) | |

<!-- worklist:end 5.2m -->

### §5.3 Crashes, compile stops and hangs

<!-- worklist:begin 5.3 -->
| ID | Item | Source | Evidence | Owner |
|---|---|---|---|---|
| CRH-01 | Compile stops in `classifyType`: `splitLines` (INT-09) and the generic-param `.len/.add` stop (HRV-44, zero corpus coverage) | sort S13 | the `sort` stop this row first named is gone at 83c1d304: `s.sort()` and `s.sort(system.cmp[int], Descending)` compile and decline (C-06), now precision row W-36. K2c re-probe (2026-11-09): HRV-44 is gone at head (generic procs using `.len`/`.add`/index on their generic param run and are `sxSat`, pinned). The `splitLines` stop was `classifyType` on an inline-iterator formal declared by its default alone (`keepEol = false`, empty type slot); fixed (type read from the iterator's signature), and over a bounded string it declines `seUnsupportedStringOp`, pinned. RESIDUE CLOSED by K7 (2026-11-09): `for l in s.splitLines` over an UNBOUNDED symbolic string no longer runs unbounded; `budget.walkRLimit` (default 1_000_000_000 units, measured over the corpus at d5d1d563: largest decided walk 175,310,967, `label:prod12`) halts the walk as `ckWalkWork`, pinned in `tests/tsymex_0016_k7_splitlines_unbounded.nim` under an explicit 20M limit (at the default the walk was still running at the 900 s kill, so the pin keeps the override); `prod12` still decides under the default (`tests/tsymex_augmented_assign.nim`, no override). Also fixed and pinned: `openArray` parameter (replay splat bound a `var` of it), object with a `pointer` or `UncheckedArray` field. One `classifyType` row; mechanism K2a/K2c. K2c (2026-11-09): a top-level `Atomic[T]` or `owned T` parameter was a further compile stop (`emitTyAndReader` raised on the `__ownership:` placeholder); it now declines `heUnsupportedOwnership`, pinned in `tests/tsymex_0016_k2c_typeclass.nim`. | closed |
| CRH-02 | Compile stop on `create` and `GC_ref` | sort S12 | `s8cl_lifetime_b.nim:193-201`; models remain PRC-18/PRC-20. | closed |
| CRH-03 | A ref-local merge runs out of memory and is killed Includes INT-02's figures (8.36 GB under an 8 GB limit, killed at 124-135 s, same on `main`); no `iteDeep` pin in `tests/`; borders RFC-0017 P1 (path merging), which does not cite it. | S8ct | an OOM kill that matches `main`; earlier measured as a 250 s merge, and a silent exit at 300 merges under audit. Bound it to a decline within budget; that bounded decline stays here as a `declined` cell, and only the merge itself moves to RFC-0017 (MOV-01). Charge: `walkBlock` bills each live path past 1024 (`walkerLivePathFree`) 40,000 units (`walkerLivePathUnits`) per statement to `walkRLimit`; measured under `NELLI_MEM_MB=3000` (about 25 KB a live path, 408 MB at 8,192 paths, killed near 2^16): `iteDeep` itself is not in the tree, so the pin is the shape that reproduces it, `tests/tsymex_0016_crh03_refmerge.nim` (24 guards: killed before, a named decline in 59 s with the compile after). The merge itself stays RFC-0017 MOV-01 | closed: done (2026-11-27, CRH-03, walker 511): a walk whose live path set doubles per guard (a `ref` local rebuilt on a guard, nothing joined) is cut as `ckWalkWork` (`beBudgetExhaustedPrune`), not killed |
| CRH-04 | A regex literal of 2600 nested groups | S8ct | fixed in 0.9.1 (review R1-22; `c9682ebc`, `9663105d`): `tests/tsymex_rfc0005_r1_pcrelimits.nim`. Includes INT-03. | closed |
| CRH-05 | ~~A pointer plus 11 Table inserts ran past 1400 s~~ merged into PRC-05 | S8cn | liveness; the pin uses one insert | merged |
| CRH-06 | `zeroMem` and `copyMem` on `addr x`: a named decline (`feUnsupportedOp`, S8ax), not modelled. Model it | S8cl remainder; ex-PRC-16 | the only `zeroMem`/`copyMem` pins are the opaque-global form (`tests/tsymex_rfc0005_s8cs_routes2.nim:125,131,363`) and the `addr x` decline. **K2-0 probe (2026-11-08): reproduced a walker fault** (`weInternalWalkerFault: FieldDefect ... 'ptrPointeeTy' ... kind = itUninterp` on `zeroMem(addr x, sizeof(x))` and `copyMem(addr y, addr x, sizeof(int))`, both `sxUnknown`; native reaches the label). **Since INT-83 (e8b48a20) it is a named decline:** a `pointer` is held as `ptr` of its own placeholder pointee, so `addr x` passed as one is declined by name (`feUnsupportedOp`, S8ax, on `addr x` and `addr y`; `sxUnknown`, no walker fault). Re-pinned from a fault to `pinDecline` by 1605bab4. Open: model the call, then back to §5.2 as precision. Pinned: `tests/tsymex_0016_k20_probes.nim`. | closed: decline pinned (REC-1, 2026-11-27): since INT-83 (`e8b48a20`) `zeroMem`/`copyMem` on `addr x` is a named decline (`feUnsupportedOp`, S8ax), no walker fault; pinned `pinDecline` in `tests/tsymex_0016_k20_probes.nim` |
| CRH-07 | **Latent crash:** a `v == f` Int definition in `regexRecDefConds` segfaults at `byteLeafIds` `dec_ref` | sort U4; S8co item 1; S8cf remainder | **Fixed (2026-11-17, walker 372).** The cause was not in `byteLeafIds`: `checkExact` resolves each `regexRecDefConds` term against the earlier definitions with `Z3_substitute` and held the result raw, with no reference, so Z3 freed it at the next AST-returning call; the roots substituted over it read freed nodes and releasing them crashed at the next `dec_ref` (`byteLeafIds` was the first walk over them). It needs two definitions, the second naming the first: S8cf's `v == f` was `count` over a `replace` value, and the inline term it chose instead hid it. The resolved terms are now owned (`held`), as are `pointCheck`'s lifted values and substitutions (the same raw-hold class), and `count`'s value is a `regexRecDefConds` definition again, so the path is live. RED with the avoidance removed: a false `sxUnsat` on a satisfiable `s.count('a') == 2`, then SIGSEGV in `byteLeafIds`' `=destroy`. Pinned in `tests/tsymex_0016_crh07_substowned.nim`, which is in `scripts/asan-slice.sh`'s core set. **The class (2026-11-17, walker 372).** An audit of every raw handle `src/nelli` stores found more instances, each fixed by owning the term: the symbolic-length `map` built a `Z3FuncDecl` by object construction around the cached closure decl, took no reference, and released the cache's (RED, plain build: `tsymex_0016_crh07_rawholds` hung, killed at 900 s; GREEN: passes); `ensureDistinctSort` referenced `inject` only after the eject decl was made; `iteSV`'s distinct merge held its ite across the base merge; `rawAnyAstOf`'s fallback, `heapLeafRaw`, `elemTermIn` and `tabTermIn` returned the `.raw` of a destroyed temporary (now `keepRaw`, run-owned); `elemValueOf`/`tabValueOf` own their fresh select first; `checkedIte` makes no AST before `Z3_mk_ite`; `ptrTabCellOf` (dead) is gone; `seqCapKinds`, `litHolds`, `mergeMemberships` and the view `removal` key hold owned terms. The guard is `tests/tsymex_0016_crh07_rawhold_census.nim` over `tests/0016-allowlist/rawhold.txt` (228 audited sites, each with its disposition; a `.raw` of a temporary stored or an object-built term is never listable). **ASan proof (2026-11-17, libz3 5.1.0 built under ASan, `--passL:-lstdc++`, mm:orc useMalloc):** `tsymex_0016_crh07_substowned` at 4d3101a8 with the fix reversed: `heap-use-after-free` in `Z3_substitute` (`api_ast.cpp:935`, `expr::get_sort`) called from `runtime::checkExact` (`runtime.nim:11151`) via `checkCapped` and `trySolve`; at 4d3101a8 pristine it is clean (rc 0, 5 checks OK). `tsymex_0016_crh07_rawholds` at 4d3101a8 (the test added, class fix absent): `heap-use-after-free` in `ast::get_kind` under `array_decl_plugin::mk_func_decl` (`array_decl_plugin.cpp:474`) from `Z3_mk_map` (`api_array.cpp:188`) via the `mapArray` decl in `runtime::lowerHofCall` (`runtime.nim:25200`); at 1dbf9658 it is clean (rc 0, 3 checks OK). Without the ASan libz3 the same defects print stale values and exit 0, and the plain-build RED was only a 900 s hang. | closed the walker-under-sanitizers job, §11 |
| CRH-08 | The `cmpIgnoreStyle` hang | PND-12; S8cu (resumed 2026-11-02) | no `main` column yet; S8cu is producing the three-way table. **K2-0 probe (2026-11-08): reproduces.** `if cmpIgnoreStyle(a, "abc") == 0` over a string parameter: `symexFind` is still running after 25 s in a child process (the marker file shows it entered the walk; a control walk finishes in under a second). Native terminates. Pinned in `tests/tsymex_0016_k20_probes_child.nim` (child re-execution with its own budget). **HANG-1 (2026-11-27): not a non-terminating walk.** Run under `pinSettingsConst` the `cmpIgnoreStyle` walk ends at the 600 s stall backstop with `sxUnknown` (`beSolverUndef` stall + `beBudgetExhausted` maxLoopUnwind), about 11 min. The cost is Z3 time the K7 units under-charge: loop-arm prune checks over `str.to_code`/`int_to_bv`/`bvule` (toLowerAscii on a symbolic char) end `zsUnknown` after 125k units yet take 0.3 to 1.8 s each (about 0.1M units/s against the 4M units/s the walker charge is calibrated to); the paths grow about 20x per outer iteration (23 active at iteration 1). **HANG-1 closed (2026-11-27, walker 509).** The walk was not hung: sequence-theory checks (query mentions a seq term, seq theory on) ran at 4.95 us per Z3 unit against the walker's calibrated 0.254, so `walkRLimit` was under-charged 3.8x (60M budget: 59.4 s for 61.08M units, 1.03M units/s; 76 `canceled` checks at 125,000 units took 35.3 s of 39.2 s solve time; 40 sat checks 2.24 us/unit; 1870 unsat checks 0.44 us/unit). A check of that shape that spends at least `seqSearchUnitsFloor` (10,000) units is now charged `seqSearchUnitWeight` (16) times them (`ownContextCheck`), and its rlimit is held to what the walk has left over the weight, so the walk ends on `ckWalkWork` (`beBudgetExhaustedPrune`) instead of the 600 s stall. The pin runs in-process under `walkRLimit` 40M. Precision (lowering `toLowerAscii` without the `str.to_code`/`int_to_bv` bridge) remains with the STR slices, not this row. | closed |
| CRH-09 | Harvested crash and hang items with no SUT yet: N35 OOM, `cast[int32]` fault, PCRE interpreter SIGSEGV, `$simplify` hang sites, cumulative Z3 MEMOUT, `mkIntLit(0)` placeholder (HRV-06, HRV-43, HRV-45 to HRV-51); bitwise `not` on a Z3 Int (W-25); `<` on `ptr` reaching `cmpBV` (W-28) | research round, `docs/rfc/0016-research/MERGED-worklist.md` W-25, W-28, W-29 | read only: probe each, then a named decline or a fix **K2-0 probe (2026-11-08), one result per item** (`tests/tsymex_0016_k20_probes.nim` unless noted). N35 (HRV-43): `while chk(i) and i < 10` with a `while`+`continue` callee, both operand orders, does not reproduce: `sxSat` with a `beBudgetExhausted` taint, no OOM, no fault. `cast[int32]` over a helper (HRV-45): does not reproduce; a named `feUnsupportedExprKind` (`nnkCast`) decline. Bitwise `not` (W-25): does not reproduce; `(not k) + 1 == 5` agrees with native (`pinExact`). `<` on `ptr` (W-28): does not reproduce; named `feUnsupportedOp` decline (`ref/ptr comparison op bLt`). `{'0'..'9'}` `in`/`contains` (HRV-47) and `array[Enum, T]` indexing (HRV-49): both agree with native. Cumulative Z3 MEMOUT (HRV-51): 30 sequential `symexFind` calls in one binary, all `sxSat`, no MEMOUT. `mkIntLit(0)` placeholder (HRV-06): never a bare verdict; the Table and HashSet omitted-field cases decline `feUnsupportedOpHavoc`, the array, distinct and tuple cases agree with native (`tests/tsymex_0016_k20_probes_child.nim`). PCRE interpreter SIGSEGV (HRV-46): reproduces natively on Linux at 100000 subject bytes (`pinCrash`, `ceSegv`; 10000 bytes do not crash, so 8000 is a Windows PCRE 8.45 figure); no walker verdict is involved. `$simplify` literal-test hang sites (HRV-50): not probed with a SUT; the one big-term probe (1500 straight-line additions) is slow in the walk but is a cost curve (see PND-13), not a located `$simplify` print. Remaining open from this row: HRV-46's native crash (needs a decline or a documented `never`) and HRV-50 (needs a site-level probe). | |

<!-- worklist:end 5.3 -->

The two latent crashes that sat in §5.7 are settled: the `byteLeafIds`
segfault (PND-04) moved to CRH-07, and probe p7's rc=139 (PND-05) is closed,
superseded by INT-18.

### §5.4 CI and test time

<!-- worklist:begin 5.4 -->
| ID | Item | Source | Evidence | Owner |
|---|---|---|---|---|
| CI-01 | S8cm: corpus files over 60 s of compile plus run on Windows, and shard budgets (no shard's typical time above 30 of 40 minutes). **S8cm is running and may finish before the tag**; if it lands on RFC-0005, it keeps its row there and this item tracks only what it leaves (the files listed after it started: `b10_integration` 107 s, `s8cd_setorder_large` 102 s, `_small` 100 s, `s8cn_views_c` 121 s, `s8bq_remainder` 91.4 s, `s8cr_intro` 60.2 s, `s8cd_globals`) | `jobs/s8cm.md`; ledger entries for batches 9-10, S8cd, S8cn, S8cr | S8cm done (`9ebe2a46`; shard target 23 min, `d7948de5`). `scripts/ci-suite-seconds.tsv` lists 30 suites over 60 s, longest `s8ab_letaudit` 127.4 s. Includes INT-17 and INT-08. | closed: the files listed after S8cm started are all on the CI-D ceiling ratchet (`tests/0016-allowlist/ceiling-offenders-*.txt`: a regression past 2.5 times the recorded seconds, or a new offender past 150 s, fails). Shard budget: in `symex-mingw` run 44000551627 at 36e6e6a5 the slowest corpus shard (7) took 29.3 minutes, under the 30 of 40 minute bar |
| CI-02 | A permanent cpp CI leg. No leg runs cpp today; n42 and n43 broke on cpp for several batches unnoticed (sort B21). Also run Z3 4.13.4 on a schedule: until now batch gates were c on Z3 5.1 only, and full 4.13.4 and cpp sweeps run only at the release gate | S8cl item 5; sort B21; ledger (release gate) | `.github/workflows/` = `fuzzer-mingw`, `fuzzer-msvc`, `symex-mingw`, `tianguis-publish`; no Linux leg, no cpp, no `schedule:`. Z3 4.13.4 already runs on every push on all three Windows legs, so the 'run 4.13.4 on a schedule' half is struck; what remains is CI-A (Linux c, every push) and CI-B (cpp and 4.13.4 on Linux), §11. | closed: shipped (REC-1, 2026-11-27): `.github/workflows/symex-nightly.yaml` runs the `cpp` and `z3-4.13.4` legs on Linux on a schedule (CI-B), and `symex-linux.yaml` runs c on every push (CI-A) |
| CI-03 | `s8by_remainder`'s units check is not deterministic under load | S8ct | **Cause (S8cj):** the test's own threads each leaked a 17 MB Z3 context (nim-z3's current-context threadvar, never destroyed with the thread), so the process crossed Z3's 100 MB strategy threshold between `base` and the compared runs (PRC-32); under a sweep's load other processes do not matter (the count is per process), but a cpp build crossed the line at a different thread. Fixed: the threads release their contexts (`setCurrentContext(nil)`), so `tests/tsymex_rfc0005_s8by_remainder.nim:189`'s `check r.units == base.units` compares two threads at one count, which the probes show exact (mode 15r: six threads, one figure). Header corrected. Includes INT-04; owner S8cj. \| `docs/rfc/0016-research/S8cj.md` conclusion 4; `s8cj/hist-c-z3-5.1.log` mode 15r | closed: test-harness; fixed |

<!-- worklist:end 5.4 -->

### §5.5 Infrastructure

<!-- worklist:begin 5.5 -->
| ID | Item | Source | Evidence | Owner |
|---|---|---|---|---|
| INF-01 | The differential fuzzing harness (§4), slice D1 | coordinator ledger, S8cq blocker (2026-11-02) | every sort blocker was found by hand | closed: slice D1 shipped (REC-1, 2026-11-27): the generator, job and sink (`tests/s0016_k8a_gen.nim`, `.github/workflows/k8a-differential.yaml`, `tests/s0016_k8a_sink.nim`), the K8b families at their pairwise floor (`tests/0016-pairwise.floor` 55/55, 61/61, 47/47), the axis floor (`tests/0016-axis-rows.floor`), and `blockedRows` empty; pinned by `tsymex_0016_k8b_pairs` |
| INF-02 | Fork (c): a gated clean replay as a safety net, which would catch a false `sxSat` on a clean path. **Decided 2026-11-06: not added** (item `fork-c-clean-replay`, decision D-0016-2); native pins and D1 carry it | RFC-0005 "the open fork (c) below" (line 1667 at 67f0b622; the DoD audit cited it at 1615); DoD audit fork 2 | the fork was never written down in RFC-0005; this is its first record | closed by D-0016-2 (record) |
| INF-03 | The findings ledger and a weekly rate report (§3.2) | this RFC | The ledger exists (handoff F-0001 onward). The weekly rate report is dropped: D-0016-1 closes on the work list, not a rate. | closed |
| INF-04 | S8ck after item 1 (slice S8ck-r): items 2 (`Z3FuncDeclOwn`, `Z3FuncInterpOwn`, `Z3RcfNum` hooks never release `ctx`), 3 (`Z3Ast[S: static]` hooks unused for `Z3Int`/`Z3Bool`), 4's version half (`tffi`, `tversion`, `tmultiversion` assert a 4.x runtime), 5 (`injectShapeFault` comment), 6's first half (ADR-0023's "a lowering-time degrade must never raise", keep or simplify), 7 (`s8s_precision` run wall 13.2 to 19.1 s on Windows), 8 (`examples/properties.nim:30`, examples in nim-z3 CI on c and cpp), 9 (a leak gate that fails on invalid reads, writes and frees, shown RED on a planted bad `dec_ref`), 10 (record and reduce the spacer read; do not file), 11 (generated seq hooks on the raise path release every element), 12 (separate real leaks from live globals, `trcf`'s 26 `Z3ContextOwn` blocks). Item 4's hang half and item 6's second half are in §5.7 | `jobs/s8ck.md`; `worker-reports/s8ck-item1.md` | **done 2026-11-18**: item 1 closed (cc5ffc9 identical to ae509f0 on invalid accesses and leaks); items 2 to 12 closed at nim-z3 1320c2e; pins tsymex_0016_s8ckr_threadstate, tsymex_rfc0005_s8cb_replay, tsymex_phase15_g4_distinct_sort and the asan-slice core set clean under LeakSanitizer; tsymex_0016_s8ckr_threadstate writes the K9 records (`pinExact` on `typeclass:int`, on the main thread and on Nim threads, before and after a release). The bound Z3Int/Z3Bool hooks (nim-z3 d86efda) exposed an over-release in the axiom-path `map` (`runtime.nim`, a `Z3FuncDecl` built without its own reference freed the closure decl), fixed with `wrapFuncDecl` (s8bv_card_uninit, s7_closure) | closed: S8ck-r nelli half done 2026-11-17 (rfc-0016-w4s8ckr): LeakSanitizer is on in the ASan leg (`detect_leaks=1`, `tests/asan/lsan.supp`, a fourth self-test plant `tests/asan/plant_nim_leak.nim`). nelli's leaks are fixed at the root, not suppressed: A, a first write compiled to a bitwise copy in `pcre_select.normalize` (an initializer; `tsymex_0016_s8ckr_firstwrite_audit` keeps the shape out of src/); B, a never-read string cursor in `tsymex_rfc0005_s8ca_strings` (the test reads `s`); D, threadvars never destroyed at thread exit (`releaseSymexThreadState`, `src/nelli/thread_state.nim`: armed at a Nim thread's exit, called by a foreign thread's owner; `tsymex_0016_s8ckr_threadstate_audit`). C (item 2) stays suppressed as `leak:context::newContext` until the milpa.lock bump to the nim-z3 commit that closes item 2. Upstream Nim 2.2.10 bugs, stock and patched, for a report decision: A `tests/asan/nim_firstwrite_leak.nim` (sempass2 `nfFirstWrite` after a nested write), B `tests/asan/nim_cursor_strlit_leak.nim` (cursor inference on a written, never-read `var s = "ab"`); threadvars are not destroyed at thread exit, `tests/asan/nim_threadvar_exit_leak.nim`. S8ck-r lock bump 2026-11-17: milpa.lock at nim-z3 d86efda (items 2, 3, 4 version half, 8 to 12 there); `leak:context::newContext` removed, `tests/asan/lsan.supp` has no entries. Under LeakSanitizer (stock libz3) the context leak is gone; clean: s8cf_classes, s8ca_strings, S6b_regex, CR1_CR5_closure_heap, h_stepC_heapidentity, s8ca_closures_heap (nelli builds no datatype sorts, so the constructor fix is unreachable here). Still RED: s8ckr_threadstate (80 B) and s8cb_replay (40 B): d86efda's own thread-exit hook (nim-z3 16eb6e2, `setSlot` -> `onThreadDestruction`) never leaves Nim's handler list, so the list payload (a never-destroyed threadvar) leaks per thread; nelli's disarm frees it only when its own entry was the last. Fix belongs in nim-z3 (remove its hook at exit and on `setCurrentContext(nil)`, free the list when empty, as `thread_state.disarmThreadStateRelease` does); proven locally, both suites clean. Item 5 done (runtime.nim `injectShapeFault` comment: shapes are raise origins, not shown swallow sites; coverage rests on the generated-C scan). Item 6 done: the ADR-0023 in-band sinks stay, reasoning recorded in runtime.nim (a raise ends the whole run as sxUnknown, a degrade taints one path; UPS-01). Item 7: s8s_precision is split into _b.._h; on msvc main run 44169016729 the run walls are 0.3 s and _b 35.2 s; a msvc tests_regex nightly on this branch compares against it. Nightly 44176662259 (at 1081fa7a, before the lock bump) fixed 2026-11-17: (1) tsymex_0016_k5a_reads, red on every leg: `thread_state.nim` read `compileOption("threads")`; it cannot import `buildprofile` (buildprofile -> pcre_engine -> thread_state is a cycle), so it now guards on `declared(onThreadDestruction)` / `declared(nimThreadDestructionHandlers)`, the system symbols it calls, which exist exactly when the build has threads; no import added, d3_include_census unchanged. (2) the ASan heap-use-after-free in tsymex_rfc0005_s8u_precision_b is not a cache outliving its context: `ensureDistinctSort` inc-ref'd the inject decl after making the eject decl, and a ref-counted Z3 context keeps a fresh result alive only until the next ast-returning call (`api::context::save_ast_trail`), so inject was freed (allocated heap_model.nim:457, freed by the eject `Z3_mk_func_decl`, read by `Z3_inc_ref`; still red at c0989684 on the ASan libz3). Each decl is now pinned as it is made (`mkPinnedUnaryDecl`, both branches); tsymex_phase15_g4_distinct_sort reproduces it (ASan RED at c0989684, GREEN after) and joins the ASan core set. No other threadvar holding Z3 handles outlives its run: each is reset per run or keyed by its context. (3) tsymex_rfc0005_s5_str's 34-byte leak is a third Nim 2.2.10 shape, not A or B: an owned temporary (the seq `split` returns) is not destroyed when a later argument raises a Defect from an inline check (`tests/asan/nim_defect_temp_leak.nim`); the probe evaluates the raising separator first. Item 3 measured (the newly bound `Z3Int`/`Z3Bool` hooks, branch vs main 316b086e at nim-z3 cc5ffc9, run alone after compile, side by side, peak RSS by getrusage): r4_strip 182.7 s / 245 MB vs 181.0 s / 242 MB; s8bb_constructs 23.1 s / 12 MB vs 22.3 s / 42 MB; no cost. Item 7: the diagnostic is msvc run 44202063528 (running at this writing); base s8s_precision_b 35.2 s. Closed 2026-11-18 (rfc-0016-w4s8ckr). Lock bump to nim-z3 1320c2e ("Remove the thread-exit handler when the context slot is cleared": `disarmExitHook` from the exit handler and from `setSlot(nil)`; nim-z3 CI green on all 19 jobs), identity dag-sha256:84184cfa. Under LeakSanitizer on the ASan libz3 the pins that were RED at d86efda are clean (run here against the stock libz3, so leak detection only; the nightly runs the ASan libz3): tsymex_0016_s8ckr_threadstate (80 B) and tsymex_rfc0005_s8cb_replay (40 B), and so is the rest of the asan-slice core set (19 tests, 0 sanitizer reports, `tests/asan/lsan.supp` still empty, no new suppression). Foreign threads: nim-z3 found that a raw pthread (not created by Nim) that calls it needs `-d:useMalloc`, because Nim's allocator does no setup for a foreign thread. nelli's only such caller is tsymex_rfc0005_s8cb_replay (section 6, `pthread_create`); src/ calls Z3 from no raw pthread (`nativestack.nim` only reads the calling thread's stack bounds). The test now has `tests/tsymex_rfc0005_s8cb_replay.nim.cfg` (`-d:useMalloc` on linux) and a compile-time `doAssert defined(useMalloc)` pinning it; it passes with and without the define on Linux. Item 7: msvc diagnostic run 44202063528 (at c0989684, before the lock bump) conclusion failure, but the failures are not item 7: its `sweep (msvc shard 0)` passed with s8s_precision 0.3 s, _b 29.4 s (base 35.2 s), _c 0.9 s, _d 0.4 s (main run 44169016729 measured 35.2 s for _b), so item 7 shows no regression; its asan job reds were the three S8ck-r nightly reds fixed by 5e9363b8 and the lock bump (s8cb_replay, s5_str, s8u_precision_b), and `universe (msvc)` failed for ZERO pin records, as a regex-restricted run writes none. Smoke at 1320c2e: CR2_cachekey, allowlist_ceilings, 0016_universe (NELLI_PIN_DIR unset), tbiasthreading, tparallelcheck, k5a_reads, s8ckr_threadstate_audit pass; dt-crosswin.sh on s8ckr_threadstate cross-compiles for windows |
| INF-05 | Audit the older "Different mechanisms, reported and not fixed here" lists against the remainder chain. This document took the lists of slices landed through batch 10 whose remainder has no later slice (S8ca, S8by, S8cc, S8cf, S8cb, S8cd, S8cl, S8cn) item by item. The earlier lists were each carried into a remainder slice whose job said "defer nothing", but no one has checked that every item reached one | RFC-0005, about 80 such lists | **done 2026-11-03** (owner audit of the lists of 72 slices, S8c, S8e/S9 and S8g through S8bt, plus the inline not-fixed notes in S8y, S8ah, S8ao and S8bk): 318 rows fixed, 17 owned by RFC-0005, 9 already owned here. The 13 unowned rows (11 distinct items) are filed in §5.8 as AUD-01 to AUD-11 | closed |

<!-- worklist:end 5.5 -->

### §5.6 Upstream reports

Outward-facing. Decided 2026-11-06 (item `upstream-reports`, decision
D-0016-3): file UPS-01 and UPS-03, which have reductions; hold UPS-02 until
S8cj reduces it. None is filed yet.

<!-- worklist:begin 5.6 -->
| ID | Report | Source | Evidence | Owner |
|---|---|---|---|---|
| UPS-01 | Nim: a raise-path destroy (a destructor swallowing an in-flight exception on the C backend) | S8ce | reduction at worker `s8ce-work/probe/purenim.nim`, condensed in `worker-reports/s8ce.md` | closed: filed 2026-11-07: https://github.com/nim-lang/Nim/issues/26661 (body from `docs/rfc/0016-research/UPS-01.md`) |
| UPS-02 | Z3 5.1: `Failed to verify: m_cache.mk_unique(p) == p` on wide factoring | S8by remainder; S8cj item 2 | **Reduced (S8cj) to three assertions** `(> p 1) (> q 1) (= (* p q) 16777207)`: on 5.1.0.0 the VERIFY fails in `nlsat::solver::imp::reinit_cache` (from `reorder`) and the check returns `unknown` (`canceled` at any rlimit 5M-50M; `unreachable` under `arith.nl.order = false` or `random_seed = 1`, the not-canceled path) for a composite, a prime and with `p, q < 200000`; 4.13.4 answers `sat` in 2,175,259 units with no message (decision regression). No `arith.nl.*` or global `nlsat.*` setting avoids it; dropping the lower bounds does. c and cpp agree. Draft report `docs/rfc/0016-research/UPS-02.md` (nightly and the `z3` binary still to run). Includes PND-10. \| `docs/rfc/0016-research/UPS-02.md`; `s8cj/ups02b-*.log` | held (D-0016-3); ready to file once the nightly is run |
| UPS-03 | Z3: invalid read in `spacer::pob_queue::reset()` | S8ck item 1, item 10 | fixedpoint only, unreachable from nelli; S8ck item 10 reduces it | closed: filed 2026-11-07: https://github.com/Z3Prover/z3/issues/11601 (4-line input and C driver in `docs/rfc/0016-research/`; reproduces on 4.13.4, 5.1.0.0 and the 2026-11-07 master nightly) |

<!-- worklist:end 5.6 -->

### §5.7 Pending classification

These could not be classified as tag blockers or not. The sort's UNVERIFIABLE
rows (U1–U8) are awaiting disposition before the tag and are **not moved**;
they are listed so nothing is lost. Each moves into §5.1–§5.4 once its
disposition shows it is not worse than `main`, or stays with RFC-0005 if it is.

<!-- worklist:begin 5.7 -->
| ID | Item | Source | Why pending | Owner |
|---|---|---|---|---|
| PND-01 | PCRE JIT stack limit `-27` read as a false `sxUnsat` | sort U1; S8cf items 1, 2 | needs a JIT build; the image's 8.45 has none Closed round 2: remainder INT-19. | closed |
| PND-02 | 8.39 JIT's 113 prefix-scan differences; 8.44, 8.39, 8.37 class behaviour; the differential-only leg for older PCRE builds and multi-item POSIX classes on 8.37 | sort U2; S8cf item 12; S8co items 2, 8 | needs those builds or the Windows legs Closed round 2: remainder PRC-33, INT-19. | closed |
| PND-03 | Stack size on macOS and the BSDs (compiled with `--compileOnly` only, never run) | sort U3; S8cp item 6 | no host; the item asks for a 2 MiB fallback where never run One row with S8cp-r item 6; home K5b; a compile-only macOS leg cannot exercise the 2 MiB fallback. | never: no macOS or BSD host (REC-1, 2026-11-27): compile-only evidence; `os=macosx` is refused by name and the cell `build:stack/macosBsdFallback` records it |
| PND-04 | Latent crash `byteLeafIds` segfault (moved to CRH-07) | sort U4; S8co item 1; S8cf remainder | avoided, not fixed; no SUT at e497dcf reaches it; a wrong refcount can hide a use-after-free | moved |
| PND-05 | **Latent crash:** rc=139 of probe p7 (top-level `let ra = symexFind(...)` plus an unused proc with `=sink`, `=dup` and `quit`) | sort N3; S8cp item 4; S8cb note | 200 of 200 runs rc 0 per sha on c, no valgrind or ASan; the cause is unknown and it is not fixed Closed round 2: superseded by INT-18; rc=139 absent in 450 runs per tree. | closed |
| PND-06 | ~~The October notes' false `sxUnsat`~~ merged into INT-20 | sort U5; S8cl item 1 | the SUT does not exist to run | merged |
| PND-07 | `z3ApiErrorCount` over-count changing a verdict | sort U6; S8ck item 6 | read, not observed; looks like a decline Closed round 2: U6 and U7 are verified. | closed |
| PND-08 | `tregex_index` hang on Z3 5.1, and whether the walker can reach it | sort U7; S8ck item 4 | the nim-z3 suite's shape was not ported to a probe Closed round 2: U6 and U7 are verified. | closed |
| PND-09 | Every row of the sort on Z3 4.13.4 | sort U8 | covered by the release gate's full 4.13.4 sweep Closed round 2: c + Z3 4.13.4 969/969 identical to 5.1, `0005 handoff:274-276`. | closed |
| PND-10 | ~~Whether a verdict reached after Z3's `mk_unique` check can be trusted~~ merged into UPS-02 | S8cj item 2 | **Answered (S8cj):** there is no verdict after the message. The failed VERIFY throws; the check returns `unknown` either as `canceled` (limit cut first) or `unreachable` (exception first), never `sat`/`unsat`, so nelli declines (`sxUnknown`). Pinned natively by `tests/tsymex_0016_s8cj_mkunique.nim` through `symexFind` on `p > 1 and q > 1 and p * q == 16777207` with fd 2 captured: never `sxUnsat`; `sxUnknown` whenever the message was printed; a `sxSat` (4.13.4) carries a natively checked witness. \| `docs/rfc/0016-research/S8cj.md` item 2; `docs/rfc/0016-research/UPS-02.md` | merged; test added |
| PND-11 | S8cu's known limits (moved to SND-13) | S8cu | if the scan misses a check-off region, the walker assumes checks are on, which is the false `sxRaised` S8cu fixed; `main` faulted on these routines, so a miss may be worse than `main` | moved |
| PND-12 | S8cu's resumed rows: ~~`push assertions:off`, a global initialiser under a push, a nil deref with SIGSEGV against a caught `NilAccessDefect`, the cross-module rows~~ dropped round 2; the `cmpIgnoreStyle` hang moved to CRH-08 | S8cu (resumed 2026-11-02) | S8cu is producing the three-way table | moved |
| PND-13 | Z3's own internal recursion depth, not audited when S8ct bounded the walker's term walks | S8ct (B19 disposition) | to be checked at disposition. **K2-0 probe (2026-11-08): not reachable from a SUT.** A straight-line SUT of 3000 additions stops the compile in the parser (the VM iteration cap in `parseDeferList`), far below Z3's own recursion depth; 1500 additions then an equality do not finish in 25 s, but 40 finish in about a second, so the cost is superlinear in the walk, not a Z3 stack. Probe and a `skipCell` record: `tests/tsymex_0016_k20_probes_child.nim` (`PND-13`). | closed: unreachable from a SUT (K2-0) |

<!-- worklist:end 5.7 -->

After round 2, §5.7 holds PND-03 and PND-13 only.

### §5.8 Intake at RFC-0005's close (2026-11-03)

The findings batch 11 and the 0.9.0 release left, with the unowned rows of
the INF-05 owner audit. RFC-0005 closed at `8177eb27` (walker 264). None of
these is worse than `main` 6cbfe8f as recorded at intake; a row whose class
says "unclear" carries the reason. Where a row restates an item already listed
above, it names that item and adds what intake learned, and the item above
stays the one to work. Classes: **precision**, **crash** (a crash or compile
stop, with its standing against `main`), **performance**, **test-harness**,
and, for audit rows only, the audit's own class.

**From batch 11 and the release.**

<!-- worklist:begin 5.8a -->
| ID | Item | Source | Class | Owner |
|---|---|---|---|---|
| INT-01 | ~~Windows re-exec replay marshalling~~ merged into PRC-01 | S8ct, "For RFC-0016" 1 | precision | merged |
| INT-02 | ~~The ref-merge walk peaks at 8.36 GB~~ merged into CRH-03 | S8ct, "For RFC-0016" 2 | crash, same as `main` | merged |
| INT-03 | ~~A regex literal of about 2600 groups~~ merged into CRH-04 (closed) | S8ct, "For RFC-0016" 3 | crash | merged |
| INT-04 | ~~`s8by` units check not deterministic under load~~ merged into CI-03 | S8ct, "For RFC-0016" 4 | test-harness. S8cj: the cpp gate's flakiness was the same mechanism (process memory crossing Z3's 100 MB strategy threshold between the compared threads), fixed with CI-03. | merged |
| INT-05 | An object field of a two-alias type stops the compile (`expected 'O = Alias'`), at `main` and on the channel; pinned "declines as main does" in `tsymex_rfc0005_s8ct_deepterm` Evidence: builds and declines as `main` does (`feUnsupportedParamType`), `tests/tsymex_rfc0005_s8ct_deepterm.nim:105-111`; not a compile stop. | S8ct, "For RFC-0016" 5 | precision | |
| INT-06 | The array-width decline (`termWalkMaxDepth`) catches an `int` index the path confines (`a[n and 7]`): the count reads the index's type, not the path | S8ct, "For RFC-0016" 6 | precision | |
| INT-07 | On Z3 4.13.4, a nim-z3 context made after one holding 80,000 `or` terms was destroyed builds terms about 800 times slower (20,000 `or`s: 0.14 s, then 119 s); a `symexFind` in between restores it. Not chased | S8ct, "For RFC-0016" 8 | performance | |
| INT-08 | `tsymex_rfc0005_s8ct_deepterm`'s teardown takes 78 s on Windows Evidence: S8cm split; `s8ct_deepterm` 43.6 s, `_b` 50.4 s | S8ct (coordinator, release intake) | test-harness | closed |
| INT-09 | ~~`splitLines` compile stop~~ merged into CRH-01 | S8ct, "For RFC-0016" 7 | crash (compile stop), same as `main` | merged |
| INT-10 | ~~Seven pins moved to `feGlobalRouteUnproved`~~ merged into PRC-04 | S8cs, "Precision cost" and "For RFC-0016" | precision | merged |
| INT-11 | The `trace1` row of `tsymex_rfc0005_s8cs_routes` (a `=trace` hook only the cycle collector runs) is a walker fault, `coerceIntLit` on an `svPtr`; `main` stops the compile on it Add a walker pin expecting a named decline on `trace1` (today Nim-only, `s8cs_routes.nim:195-199`), then fix `coerceIntLit`. | S8cs (coordinator, release intake) | crash (walker fault) **K2-0 probe (2026-11-08): reproduces on this head.** `trace1` (a `=trace` hook only the cycle collector runs) ends `sxUnknown` with `weInternalWalkerFault: ValueError: coerceIntLit: composite prototype for integer literal kind=svPtr`; native reaches the label. A dynamic-subtype `=destroy` (W-19b) is the same fault. Pinned: `tests/tsymex_0016_k20_probes.nim`. | closed: the `=trace` hook only the cycle collector runs declines by name (REC-1, 2026-11-27); `tests/tsymex_0016_k20_probes.nim` `INT-11` pins no `coerceIntLit` fault and `pinDecline` on `hook/=trace/cycleCollector` |
| INT-12 | Under `--exceptions:setjmp` on Windows, the walker crashes entering its 16 MB fiber (SIGSEGV in `runSymexCaught`, before any walk). The same fiber and the same crash as `main`; the setjmp suite pins the default crash on Windows and cpp | S8cu, "Windows" | crash, same as `main` **K2-0 (2026-11-08): not probed, Windows only.** The crash is in the 16 MB fiber under setjmp on Windows; this build is Linux. `skipCell` in `tests/tsymex_0016_k20_probes.nim`; the Linux c arm of `tsymex_rfc0005_s8cu_nil_setjmp` is green and carries the Windows pin. **Open; admission refuses it (R-M1):** `admitBuild` refuses `--os:windows --exceptions:setjmp` by name (`bfExceptions`, cell `build:exceptions/setjmp/windows`, `tests/tsymex_0016_k5b_refusals.nim`); the fiber crash itself is not fixed. | never: stays refused (REC-1, 2026-11-27): the Windows setjmp fiber crash is not fixed; admission refuses `--os:windows --exceptions:setjmp` by name (`bfExceptions`, `tests/tsymex_0016_k5b_refusals.nim`) |
| INT-13 | ~~Re-executed replay declines on a host runtime hook~~ merged into PRC-02 | batch 11 (`7b2ab1e5`, `tsymex_rfc0005_b11_hoststate`) | precision | merged |
| INT-14 | ~~Re-exec footprint reads type symbols~~ merged into PRC-01 | batch 11 (`7b2ab1e5`) | precision | merged |
| INT-15 | `setControlCHook` is not among the runtime hooks `hostRuntimeHook` checks, so a re-executed replay does not decline when the host set one, and the child runs without it. Not classified: needs a three-way row | batch 11 (`replayproc.nim`) | unclassified (§5.7 rule) **K2-0 (2026-11-08): Linux half probed by reading, Windows half not runnable.** A fork replay copies the host's hooks, so there is no divergence on Linux or macOS; the re-exec replay is Windows-only. `hostRuntimeHook` (`replayproc.nim`) checks six hooks and not `setControlCHook`. `skipCell` in `tests/tsymex_0016_k20_probes.nim`. Classification: a Windows-only replay-fidelity gap; its three-way row needs a Windows leg. | closed: `putHostHooks` (the proc the row calls `hostRuntimeHook`) now declines when `SIGINT` holds a handler other than the runtime's own (read once as `replayproc` loads, compared when the hooks are put), naming `setControlCHook`; it is run-dependent. Pinned through `symexFind` and `replayWitness` on the re-exec path (`tsymex_0016_int15_ctrlc_reexec`, run on Linux under `-d:nelliReplayReexec`; Windows takes the same path, the cross-compile builds) and on the fork path, where the child copies the handler and confirms (`tsymex_0016_int15_ctrlc`). A hook set by a module loaded before `replayproc` is not seen. Walker 509 |
| INT-16 | The 0.9.0 migration note's counts recounted against v0.8.0 (37 new `SymexErrorKind` members, the ordinal table). **Done** in batch 11 (`8f00b736`); recorded so the item is not reopened Closed (`8f00b736`). | batch 11 | test-harness (docs) | closed |
| INT-17 | ~~30 corpus suites over 60 s~~ merged into CI-01 | S8cm (done; `9ebe2a46`) | test-harness | merged |
| INT-18 | Probe p7 (sort N3) now declines (sxUnknown) where `main` decides correctly (sxSat; native hits at k=3). A precision loss on this SUT, not a soundness one. Its old rc=139 did not recur in 450 runs per tree (c, cpp, ASan) | pre-tag probes on `8177eb27` | precision | |
| INT-19 | PCRE 8.37 built without JIT, which is on the verified-library list, was not run. U1 and U2 were verified on 8.37 JIT, 8.39 JIT and 8.44 JIT: the candidate declines where `main` gives a false pair | pre-tag probes (U2) | test-harness | closed: run against PCRE 8.37 built without JIT (libpcre.so.1 loaded via LD_LIBRARY_PATH in the dev image; confirmed by LD_DEBUG): `tsymex_rfc0005_s8bt_libversion` (the loaded library is a verified cell, match and find, an unverified library declines by name), `tsymex_rfc0005_s8bt_limit`, `tsymex_0016_k5b_pcre` and `tsymex_rfc0005_r1_pcrelimits` all pass. The dev image carries a newer distro libpcre, so the 8.37 build is a local one-off and no CI leg runs it |
| INT-20 | U5's original SUT (October false sxUnsat) lives only on the offline worker. S8cl's reconstruction (`unsafeNew(p, 8); if p != nil`) is correct on the candidate. Recover the original, and pin it, when the worker returns Evidence: `origin/worker-sls2` is fetched (88 report files) but the U5 SUT is not among them; S8cl's reconstruction is pinned at `s8cl_magics.nim:61-72`. Recover from the host or declare the reconstruction the pin and close. Includes PND-06. | pre-tag probes (U5) | test-harness | closed: the original SUT lived only on the sls2 worker, offline since 2026-11-03 and superseded by eos; it is not recoverable. S8cl's reconstruction (`unsafeNew(p, 8); if p != nil`) is the pin (`sutUnsafeNotNil` in `tests/tsymex_rfc0005_s8cl_magics.nim`, registered) and is correct on the candidate |
| INT-21 | The check-off probe's `ai_caught` (`mitems` over `int16`, `assertions: off`) decides sxRaised. The raise looks real (int16 overflow at 32767 with overflow checks on), but no native run tried that input. Pin it natively | pre-tag probes (S8cp item) | test-harness | closed (S8cp-r) Pinned natively by W1-p: `tests/tsymex_0016_w1p_probes.nim` test `INT-21 ai_caught` runs `aIter(32767'i16)` and checks it raises `OverflowDefect` (neither `ai_hit` nor `ai_caught` reached), runs 0, 7, -1 and 32766 without a raise, and `pinExact`s the walker's `tRaisedExn("OverflowDefect")` verdict over `low(int16)`, -1, 0, 7, 32766, 32767. The raise is real. |

<!-- worklist:end 5.8a -->

**From the 0.9.1 wiring audit (2026-11-03).** What RFC-0005's post-tag
wiring audit (WA-1 to WA-13) and its fix slices W1 to W3 left open. Measured
against 0.8.0, as the audit was; none is worse than it.

<!-- worklist:begin 5.8b -->
| ID | Item | Source | Class | Owner |
|---|---|---|---|---|
| INT-22 | A clean, faithful winner is never replayed, so nothing learns that its witness ends the process after the target. `assertCoveredBy` still splats it and `symexForAll` still seeds it, in the host (`symex.nim:4057-4061`, `:982`). Unchanged from 0.8.0; WA-2 closed only the replayed case (`witnessUnsafe`) | 0.9.1 wiring audit | crash, same as 0.8.0 **K2-0 probe (2026-11-08): reproduces.** `proc quitAfter(k) = if k == 5: symexTarget("hit"); quit(0)`: the verdict is a clean `sxSat` with no errors; `assertCoveredBy(quitAfter, tLabel("hit"))` then ends the host process (rc 0, nothing after the call runs). Pinned in a child process: `tests/tsymex_0016_k20_probes_child.nim`. | closed `assertCoveredBy` now runs the winner's witness in the replay child (fork on POSIX, re-exec on Windows and under `-d:nelliReplayReexec`), not in the host (`cover_emit.nim` `childSplat`; `replayWitness` takes the settings' bound). A child that exits, is signalled or runs past `replayTimeoutMs` fails the call with a `SymexCoverageDefect` naming the ending; a normal return passes as before; a witness no child can run is still splatted in the host. D-0016-2 is untouched (the verdict stays the clean `sxSat`). `symexForAll`'s seed stays in-process, like any generated input. Walker unchanged |
| INT-23 | A replay that ends at a memory limit is run-dependent only when the child's `outOfMemHook` reports it (`replayproc.nim:423-424`, `:1272-1273`). Under `-d:useMalloc` the hook is not reached, and a kernel OOM kill is a `reSignalled` SIGKILL, so either is cached as a permanent `:unk` | 0.9.1 wiring audit | precision | closed: reproduced under `-d:useMalloc` only: the child dies of `SIGSEGV` (the failed allocation returns nil, no `outOfMemHook` runs), which was read as the program's own crash, so `runDependence` was `{}` and the `:unk` was cached and served. `signalledFromOutside` now counts `SIGSEGV` as run-dependent when `useMalloc` is defined (indistinguishable from a SUT nil dereference, so conservative: a verdict not stored is only re-derived). The default build (hook reports the limit) and a SIGKILL (`reSignalled`, run-dependent since INT-32) already were; pinned in both builds. Walker 509 |
| INT-24 | The run-dependence flag is a threadvar reset by each entry macro's settle (`replayproc.nim:90`; read at `symex.nim:646`). A user-level `saveSymexVerdict` of an `sfUnknown` right after a settle that set it skips its save too Evidence: `d8969822`; no `threadvar` in `replayproc.nim`/`replayresult.nim` | 0.9.1 wiring audit | performance | closed |
| INT-25 | Hypothesis: on macOS a kill at `replayTimeoutMs` does not reach the SUT's own child processes, and the child does not die with the host. `setpgid` and `PR_SET_PDEATHSIG` are Linux-only (`replayproc.nim:393`, `:471`, `:1095`, `:1105`). There is no macOS CI to probe it Includes HRV-03: on macOS/musl `quit(n)` is reported as exit 0 in the hint (`replayproc.nim:100-108`). | 0.9.1 wiring audit | unclear (hypothesis; no macOS host) | never: a hypothesis with no macOS host (REC-1, 2026-11-27); `os=macosx` is refused by name and the cell `build:replay/macosProcessGroup` records it |
| INT-26 | `RegexError` reaching `symexFindAllWitnesses` through the user exception hierarchy (WA-1, `symex.nim:4523`) is unpinned: W1 pinned a user exception type only. It needs a PCRE SUT | 0.9.1 wiring audit | test-harness | closed: pinned by `tests/tsymex_0016_h1_findall_regexerror.nim`: a PCRE-rejected pattern raises `RegexError` through `symexFindAllWitnesses`, caught by `except RegexError` and by the parent `except ValueError` (`sfSat`, matching native and `symexFind`), not reached past the raise and not taken by an unrelated handler (`sfUnsat`) |
| INT-27 | Under `--panics:on` `replayInScope` declines every target (`replayInScope`, `symex.nim:2318`; the gate `:3169`), so every lossy clean winner is `rsUnconfirmed` (`settleWinner`, `:3387`) and none is `trusted()`. In W1-c2's scope (the panics profile, §11). | 0.9.1 wiring audit | precision | |

<!-- worklist:end 5.8b -->

**From the RFC-0005 code review (2026-11-04).** The Lows the review's ten
rounds reported and did not fix under the through-Medium mandate
(`docs/rfc/0005-review.md`; floor reached at round 10, `2e7a0bb6`). Each row
groups related Lows and names the ledger rows it carries. None is a
Critical/High/Medium finding. Standing against `main` was not measured at
intake, so each row still needs its three-way row (§5.7 rule) before work.

<!-- worklist:begin 5.8c -->
| ID | Item | Source | Class | Owner |
|---|---|---|---|---|
| INT-28 | Replay child lifecycle and limits: SUT-started grandchildren survive when the child ends by itself; no memory cap on macOS/BSD and no CPU/FSIZE/NPROC limits or Windows `ActiveProcessLimit`; `pipe2`, the `PDEATHSIG` thread, `WaitForSingleObject` wrap, `resumeThread`, wire length overflow, "(deleted)" exe, non-atomic counter; ~~`waitpid(-1)` elsewhere~~ (only `waitpid(pid, …)` at `:480,1115,1140`) and no `setpgid` off Linux | 0005 review R1-24, R1-31, R1-32, R2-25, R2-27 | crash (hardening); not compared against `main` | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-a`). An ended child is left unwaited (`waitid` with `WNOWAIT`) until its group is killed, so what the SUT started dies however the child ends, on the fork and the POSIX re-exec paths alike (RED: `crash` on fork, all three endings on re-exec); `setpgid` and the group kill on every POSIX system; Windows already killed its job, now with `ActiveProcessLimit`. Limits: memory relative to the mapped address space by a portable probe (`memoryInUse`; macOS enforces none), CPU (`cpuBound`), file size (`replayFileSizeLimit`), and on Linux processes (`processBound`); `SIGXCPU`/`SIGXFSZ` read as `reTimedOut`, not a crash (RED: signalled). `pipe2` where it exists, `PDEATHSIG` checked against the host's pid after `prctl` and set on the re-exec child too (RED: the re-exec child outlived a killed host), `ResumeThread` checked, the re-exec target `/proc/self/exe` on Linux (RED: a deleted program could not replay), the replay count atomic. Already fixed by `c2e7751f`: the `WaitForSingleObject` bound (slices) and the `r.pos + n` wire overflow; `getLen` now also range-checks on a 32-bit target. Not observable here, so code only: the `pipe2` race, the `PDEATHSIG` race, `ResumeThread` failure, the counter race (its test passes on both sides). Windows evidence: the `symex-mingw` run of the pins |
| INT-29 | Replay child start-up robustness: a POSIX re-exec `execve` failure does `_exit(127)` and reads as a SUT crash; a child that cannot open its out file writes to nil and segfaults; the Windows private dir inherits the parent's ACL; the re-exec child inherits non-CLOEXEC fds; with fd 0-2 closed in the host the report fd is clobbered | 0005 review R2-21 to R2-24, R2-26 | crash (hardening); not compared against `main` | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-a`). A re-executed child takes its witness (removes `in`) only once its report is open; the host reads an empty report beside an untaken witness as no run (`reRefused`, run-dependent), which covers a failed `execve` (RED: exit 127, a crash) and a report the child cannot open (RED: signal 11 from a write to nil). The Windows private directory is created with a protected DACL naming the user alone (`replayPrivateDir`; pinned through `icacls` on Windows, mode 0700 on POSIX). The re-exec child closes every fd from 3 before `execve` (`close_range`; RED: a non-CLOEXEC fd reached it). The report pipe is moved above fd 2 (RED: a host with fd 0-2 closed read `exited 0`) |
| INT-30 | The wire reader accepts a zero-size seq, amplifies allocation and does not bound recursion depth; unverified: the Windows fiber stack under refc | 0005 review R2-28, R2-29 | crash (hardening); the fiber half is unverified | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-a`). An element that takes no bytes is written with a pad byte, so every seq count is backed by its bytes (RED: a crafted count read the next value's bytes, and a real seq of empty objects at the end was refused); elements are added as read, never allocated ahead (RED: 4 KiB per claimed element); `wireDepthLimit` bounds nesting at both ends with `WireError` (RED: the writer overran the call depth). The Windows fiber under refc was not run here: by construction a tracing collector scans from the fiber's stack to the thread's recorded bottom, so the SUT now runs on a fiber only under ARC/ORC (`fiberSafe`); `tsymex_0016_int30_refcfiber` (`--mm:refc`) runs the fiber path on Windows, whose evidence is the `symex-mingw` run of this branch; no RED was observed for it |
| INT-31 | Cache-key coverage: `--opt`, `--cc`, `--cpu` and `--os` are not in the `\|bf=` segment; a `{.push.}` inside `fn` itself is invisible to it (covered by the `feCheckOption` decline, worth a test) Includes W-18: the `;impl=` digest holes (importc/dynlib bodies, override callees, proc-value targets, `lib/`; `docs/migration/0.9.1.md:264-273`). The `\|bf=` half is closed by K5a. | 0005 review R2-16, R2-20, R3-16 | soundness (key coverage); not compared against `main` | closed: fixed (slice `rv0005-lows`). Part 2 (branch `rfc-0016-w4rvlows-b`, walker 406): the `importc` body hole is fixed: a program reaching a body the key cannot see (`implOpen`: a foreign body, a proc variable's target) stores no replay-settled claim (RED: a lossy witness confirmed against one C body was served, as safe, to a SUT whose C body exits). Pinned without a change: a `let` proc value's routine and an override's callees are keyed; the walk declines a call through a `var` proc value and a method whose overrides cannot be listed, so no claim is made; a push inside `fn` makes no stale claim (`tsymex_0016_int31_keyholes`). Part 3 (branch `rfc-0016-w4rvlows-b2`, walker 407): the `lib/` hole is fixed: the key carries `|tc=`, a SHA-256 of every file under the build's `lib/` and of the compiler binary, computed at compile time by a helper the running compiler builds once into the nimcache (`toolchain_id`, `toolchain_hash`); a build that cannot run it warns and keys its claims to itself alone (RED: a build under a toolchain copy whose `math.ceilDiv` differs, same `NimVersion`, was served the other copy's witness from the cache, and that witness misses the label natively; `tsymex_0016_int31_libkey`) |
| INT-32 | Replay and settle policy: ~~stale "trusted by construction" comment, unenforced one-digit codec~~ (fixed: `3476f039`), `storedGaps` prefix, `reSignalled` not run-dependent, first-soundness-per-type, lossy sibling precision; `witnessUnsafe` not rendered, `spinJitter` costing up to about 100 syscalls per op, ~~the `ReplayOutcome` doc saying "three-valued"~~ (fixed: `3476f039`); an always-hanging witness is cacheable and pays `replayTimeoutMs` every run, and a loser's timeout blocks the winner; a statically refused replay stored `rsUnconfirmed` and runnable on a hit (documented policy, to be revisited) | 0005 review R1-33, R1-34, R4-07, R4-10 | performance and precision; no wrong verdict described | closed: slice `rv0005-lows`. Part 3 (branch `rfc-0016-w4rvlows-c`, walker 406->408), `tsymex_0016_int32_settle`, `tparallel_int32_jitter`: gaps metadata present but malformed is a miss of the whole record (RED: the prefix was served); a child ended by a signal from outside the SUT is run-dependent, a fault or abort is not (`signalledFromOutside`; RED: a SIGTERM verdict was stored); `saveSymexRaisedImpl` keeps the strongest finding per type (`claimRank`: trusted, then host-runnable) with its own gaps and witness (RED: the first); a clean winner is lossy by its own extraction only (`RawResult.witnessExtraction`; RED: a sibling's `feExtractionFailed`); `witnessUnsafe` was already rendered by every format (`50ebce5b`), now pinned; jitter makes at most one yield per op, the rest CPU pauses (RED: 4608 yields over 150 ops, 3.11 ms; now 123, 2.34 ms); a child killed at `replayTimeoutMs` is no longer run-dependent, the bound being keyed, so the verdict is stored and a hit does not replay (RED: replayed every run; this reverses WA-7's timeout arm and SC1's for a kill at the bound: a confirmed claim is stored `witnessUnsafe`, failing closed); a lossy winner whose replay no child ran is the new `rsRefused`, not trusted and not host-runnable, stored only when the refusal is the build's (RED: `rsUnconfirmed`, runnable). Item 7 policy: storing a verdict killed at the bound, with a confirmed claim stored `witnessUnsafe` (failing closed), supersedes WA-7's timeout arm, SC1 and R5 D4b. Part 4 (branch `rfc-0016-w4rvlows-c`, walker 408 unchanged: no outcome moves), item 8: candidate replays run at once (`replayInOrder`, `replayresult.nim`, the one primitive the runtime's replay pass and `run_replayed` share; children are `PendingChild`, started then stepped, `replayproc.nim`, fork and both re-exec paths), at most `SymexSettings.replayConcurrency` (default 4, verdict-neutral, not keyed); the winner is the first in order that confirms once every earlier one has missed, no earlier running one is given up on, and later ones are stopped (RED: two hanging candidates before a confirming one took 4560 ms at a 2000 ms bound; GREEN under 4000 ms; a hanging later candidate is killed). Gate: `tsymex_0016_int32_settle` green on the fork path and under `-d:nelliReplayReexec`, the replay suites and audits green; fixed, pending the Windows legs on the push |
| INT-33 | Liveness on the fuzzer path: `ConcolicCollectResult.annotationViolations` has no reader; `saveSecondary` is unguarded, so the new `DbError` escapes `forAll`; the concolic flip solve lacks `maxSeqLen`/`seqQueryRLimit` and the theory facts `trySolve` adds Includes PRC-25. | 0005 review R1-25, R1-26, R1-27 | crash (R1-26) and precision (R1-27); not compared against `main` | closed: fixed (slice `rv0005-lows`). Part 2 (branch `rfc-0016-w4rvlows-b`): `saveSecondary` is guarded: its `DbError` goes to `Report.dbErrors` and ends a `strictDb` run with a report (RED: it escaped `forAll`; `tsymex_0016_int33_savesecondary`). The `annotationViolations` reader was wired by K8-0 (`5bac0a1f`, `tfuzzconcolicannotation`). Part 3 (branch `rfc-0016-w4rvlows-b2`, walker 407): the flip's exact, relaxed and undefined-side solves go through `checkCapped` with `globalRoots` (`flipCheck`), under `queryRLimit` and a `queryTimeoutMs` capped at `z3TimeoutMs` (RED: a closure condition's result was free in the flip solve, so the flip materialized `x = 0` and took the same arm again, `ccoUnrelatedCoverage`; now `x = 7`, intended; `tsymex_0016_int33_flipsolve`). The `maxSeqLen`/`seqQueryRLimit` caps now apply too, but no concolic verdict depends on them: concolic symbolicates no string, bytes or float draw, so a flip query holds no sequence leaf; no RED exists for them. The R26 rlimit suite holds (`tsymex_g2_flip`) |
| INT-34 | Design cleanups: `FindingHint`/`FindingGap` kinds are strings; include-split `runtime_*` modules and a `symex.nim` that mixes codegen, cache codecs and settle; the `engineSymexDbErrors` threadvar sink; `loweringPendingTaint` still a threadvar with `walk`/`walkCapSynced` as two shallow layers; the `sx2:` prefix is redundant with the walker version | 0005 review R1-28, R1-29, R2-10, R2-14, R4-08 | design debt; no wrong verdict described | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-d`, part 6, walker 416; the rest on the integration branch, no walker bump). Parts 1 and 2: `FindingGap.kind`, `FindingHint.kind` and `FindingHint.severity` are the `SymexErrorKind`/`SymexErrorSeverity` enums, stored by name as before so the text and an older record read the same (R1-28); a symex DB error rides the engine frame of the run that made it, and that run's report shows it, passed or failed, in place of the `engineSymexDbErrors` threadvar the next failing run drained (R2-10; RED: a passing run reported none of its errors, and a nested run took its enclosing run's); a key starts with the walker version that wrote it (`w416:`), not the fixed `sx2:` (R4-08). A1/A2 (R2-14): the pending lowering taint and its undefined behaviours are one private `PendingDegrade` threadvar in `symval`, reached only through its verbs (`queueDegrade`, `takePending`, `setAsidePending`/`restorePending`, `checkpoint`/`rollback`, `peekPending`, `pendingIsEmpty`), kept a threadvar on purpose (lower reports a decline on this side channel); `walkCapSynced` is folded into `walk` as one statement bracket (`enterStmt`, `walkStmt`, `leaveStmt`), in the same order. B0-B7 (R1-29, the runtime split): `walk_types`, `walk_path`, `lower_expr`, `walk_solve`, `walk_ctx`, `walk_expr` and `runtime_heap` are modules below `runtime.nim`, and no runtime-family file includes another (the include census and the A2a include-graph guard pin it); each leaf resets and releases the threadvars it owns; an upward edge goes through a typed hook object (`WalkExprHooks`, the `walk_path` fork hook), with no pointer cast; `runtime.nim` re-exports by name what it exported before, so the public surface is unchanged. C1 (R1-29, the `symex.nim` split): the record encodings move out of `symex_cache` into `symex_codec`, which does no I/O, with the on-disk records unchanged (`tsymex_0016_int34_codec`); the four DB macro forms are one `dbMacroSkeleton`; `targetLit` names every `SymexTargetKind`, so a new kind is a compile error, and `rebuildTargetNode` is gone; the facade drops from 961 to 940 lines and `facadeLineCeiling` ratchets 970 to 950. Nothing is left |
| INT-35 | Exit-group guards: a compile-time `fields()` check that every group-typed field of `WalkCtx`/`LoopFrame`/`CallFrame`/`CallFrameCtx` is visited by `forEachExitGroup`; per-frame constructors so a group cannot be default-constructed unbound; `mitemsSince` yields `var T` so an entry's depth is mutable; `replayNotRun`'s hint check | 0005 review R5-08, R6-03, R6-04 | design debt; guards against a future soundness slip | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-d`, walker 413). Part 5: every field of `WalkCtx`, `CallFrame`, `LoopFrame` and `CallFrameCtx` holding an exit group (directly, as a frame, or a seq of frames) must be named walked or unwalked beside `forEachExitGroup`, or `runtime.nim` does not compile (`collectExitGroupFields`, R6-03); `mitemsSince` is private to `exits`, so a parked entry's handler depth cannot be changed from outside (R5-08; RED: it compiled from a test). Left: per-frame constructors (R6-04: an unbound group still fails only at its first `park`), `replayNotRun`'s hint check. Part 6: every frame is made by `initLoopFrame`/`initCallFrame`/`initCallFrameCtx`, which bind its exit group to the walk's clock; all 14 field-by-field constructions are gone, and a source audit pins it (cell `walk/exits/frames`; RED: 14 sites). `replayNotRun` leaves no candidate hint, is not `rsRefused`, ends no child and adds no run-dependence (pinned). `exits` exports a read-only `itemsSince` for readers outside it, so `tsymex_rfc0005_r2_walktaint` builds again (its in-place stamp goes through `visitSince`). Nothing is left |
| INT-36 | The finding collector's edges: `droppedSymexFindings` has no production consumer and is per-thread, so a worker thread's drops are invisible; `popEngineFrame` merges speculative nested runs and double-reports; a finding filed mid-statement is not stamped with later stray taint (pre-existing) | 0005 review R5-07, R6-08, R4-09, R3-17 | precision (R4-09, R5-07) and soundness (R3-17, not compared against `main`) | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-d`, walker 413). Part 5 (walker 408->413): a statement's stray taint reaches the findings it filed since it began (`stampStatementSince`), so a hit solved before the stray was found is a candidate, not a clean winner (R3-17; RED: the exit stamp alone left it in `w.found`). No source shape is known to leave stray taint, so the pin drives the stamp through `strayFindingProbe`, as R2's walktaint probe does. Left: `droppedSymexFindings`'s consumer and per-thread scope (R5-07), `popEngineFrame`'s merge of nested runs (R4-09). Part 6 (walker 413 unchanged: no verdict moves): the drop count is one atomic count for the process, so a drop on a thread the property started is counted; a run's `Report.droppedSymexFindings` is how far it moved during the run, and the text, JSON, JUnit and GitHub renderers show it when non-zero (R5-07; cell `report/findings/dropped`; RED: no such field). `popEngineFrame` merges a nested run's findings into the enclosing frame on the claim (`fn` and target), not the call site: one re-found at its own site joins the entry the enclosing frame holds for that claim, keeping the more severe and then the higher `claimRank`; two sites in one run stay two entries (R4-09; cell `report/findings/nested-merge`). Pinned by `tsymex_0016_int36_report`, now registered. Nothing is left |
| INT-37 | Precision and unverified probes: `claimStrayPendingTaint` over-taints coalesced pending taint; a possessive quantifier on a non-group item may add 0 to the PCRE size bound (probe near 65536); `symBodyHash` on a bodiless routine (importc or forward declaration) may fail at compile time | 0005 review R2-08, R2-09, R6-09 | precision; two items unverified | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-d`, walker 413). R2-09 and R6-09 (part 5): both probes run, neither a defect. PCRE 8.45 has a possessive opcode for every repeat of a character, type, class and back-reference, so a possessive on a non-group item adds nothing; seven families taken to the largest count the reader decides all compile under `re()`, and one more is undecided. A SUT calling an `importc` routine and a forward-declared one compiles and is keyed. R2-08 (part 6): the one raw walk-level `lower` with no drain of its own, `syncAddrCells`'s `mkTableSet`, now drains onto its path, so a stray at a lowering's entry is a walker fault: `claimStrayPendingTaint` stops a debug build on it (RED: `strayClaimProbe` found no stop) and keeps the sound statement-wide fallback in release (cell `walk/stmt/stray-claim`). No suite in the taint and lowering gate tripped the new assertion, so no other stray was found; the probes that queue stray taint on purpose (`stmtExitTaintProbe`, `strayFindingProbe`) set it aside or stamp it directly and never reach the entry check, so no suspension of the assertion exists |
| INT-38 | Cache hygiene: the notes record can be torn mid-save; old `:raised` indexes (before `:raised2`) are never cleaned up | 0005 review R6-07, R8-04 | performance; no wrong verdict | closed: fixed (slice `rv0005-lows`, branch `rfc-0016-w4rvlows-d`). Part 5: a notes re-save first writes a head the loader refuses, so a failure part-way reads back as the old record, the new one or nothing (R6-07; RED: the new run's first diagnostics under the old head). Part 6 (walker 416), the fork settled: a key now starts with the walker version that wrote it (INT-34), so a record's version is read off its key, and `pruneForeignSymexRecords` is the general sweep, explicit and opt-in: it empties every record of another walker version (the `sx:`/`sx2:` keys before 416, their `:raised` indexes and slots among them) and reports how many; a test id and this walker's records stay, and no run calls it, so a walker bump still only misses (R8-04; a backend lists its keys through the new optional `primaryKeysImpl`) |
| INT-39 | Remove `SymexResult.fromCache`, which no code path sets (WA-11), in 0.10.0 with a migration note | item `fromcache-field`, decision D-0016-4 | `src/nelli/smt/types.nim`; the readable cache-hit flag is `SymexFinding.fromCache` | closed K10d (`rfc-0016-k10d`, 2026-11-09) |
| INT-40 | A fork replay child inherits the host's current value of a routine `{.global.}`, so after earlier host calls a walker SAT through that global can be confirmed from run history; the verdict carries no `runDependence` (re-exec replay starts from the initial value and refutes) | 0.9.2 review SC1 (residual, predates Wave 1) | soundness: run-history dependence; unverified beyond code reading | closed: the premise does not reproduce as unsoundness. Run through `symexFind` on both paths (`tsymex_0016_int40_routineglobal`, and its `-d:nelliReplayReexec` twin): the walk havocs the routine global (`feGlobalHavoc`), a fork child inherits the host's advanced value and a re-exec child starts from the declaration's initial value, and each confirms only a witness its own child hit. Which witness is confirmed differs by path; no trusted `sxSat` fails its own replay and no trusted `sxUnsat` appears. Pinned per path; walker unchanged at 508 |
| INT-41 | `symexFind`'s expansion calls `newLit(settings)` (`symex.nim:~3743`), which reads the deprecated `arithChecks` inside Nim's `macros.nim` and raises a Deprecated warning no call-site push can silence | 0.9.2 review (CR-B) | diagnostic | closed K10d (`rfc-0016-k10d`, 2026-11-09) |
| INT-42 | The 0.9.2 code review's open Lows: R2-03 (`arithStamp` derives from the resolved push), R2-04 (one refusal-cause enum behind `hostRunnable` and `hostRefusalReason`), R2-05 (rename `effectiveArithChecks`), R2-06 (collapse `BuildRefusal.field`), R2-08 (zero-arg concolic entries), R2-10 (`k1lite.sh -b` validation), L9, SC3, D8 | `docs/rfc/0016-review.md` rounds 1-2 | design and test hygiene; no wrong verdict | |
| INT-43 | Z3 5.1.0's official Linux release archive (the `symex-linux` host leg) consumes about 1.66 times the rlimit units the podman image's Z3 5.1.0 does on the same queries (`tsymex_rfc0005_s8cn_step1d`: `rlimit=740770840` host, `446158528` podman, 74 queries both), so a budget-sensitive verdict flips: `grow_stale_dead` returns `sxUnknown` (`Z3: canceled` under `seqQueryRLimit = 20000000`) where podman returns `sxUnsat`. Known-red in `tests/0016-allowlist/linux-host-known-red.txt` until the budget is set from a unit that does not depend on the Z3 build, or the leg uses the image's Z3. S8cj: the Z3 build is one of three process-external inputs to a unit count; the others are the process's Z3 memory (the default solver's strategy reads it at 20 / 100 / 300 MB thresholds, PRC-32) and wall clock (the strategies' `try_for` stages), so a budget-sensitive verdict can also flip between a small test process and a real run, or on a slow host. Not re-measured here; the 1.66x remains unexplained by S8cj's mechanism unless the host leg's process sits in another memory regime (the probe is `Z3_get_estimated_alloc_size` at the query). | CI-A3 baseline, run 42434778262; `docs/rfc/0016-research/S8cj.md` conclusion 5 | precision (host-specific; the verdict is sound) | |
| INT-44 | On the cpp backend `tsymex_rfc0005_s8by_remainder`'s "what the context holds moves neither a scratch solve's spend nor its outcome" fails `r.units == base.units` (`holds 1`: 13236530 against 19018808, `holds 3`: 5854996; the `holds 0` baseline spends 19018808, and the outcomes and `infeasibleUnits` agree). The c backend passes it on Z3 5.1.0 and 4.13.4 and the podman cpp row passed at 0.9.1, so the unit count of a scratch solve depends on the compiled backend or the host's Z3 build; the verdicts are unaffected. Known-red in `tests/0016-allowlist/nightly-cpp-known-red.txt` until the pin compares an outcome rather than an exact unit count on the leg | CI-B first nightly, run 42440545873 | precision (cpp host; the verdict is sound) | closed Passed on cpp in `symex-nightly` run 42487154319 (rebased CI-B tree); the cause was the S8cj Z3-context leak in the test threads (INT-04), fixed on main |
| INT-45 | The first `symex-msvc` (c, vcc, Z3 4.13.4) nightly run found MSVC-only reds that `symex-mingw` cannot see: `tsymex_rfc0005_s6a_budget` (cl.exe C2124, a constant division by zero in the generated C), `tsymex_rfc0005_s8cs_routes2` (the test's `asm "nop"` is not accepted on x64, C4235), `tsymex_0016_k5a_fwrapv` (the build is refused by design under vcc and the test has no vcc arm), and `tsymex_rfc0005_s8bz_overlap` (SIGSEGV in a `=dup` hook under `tVariant` during module-init IR construction). Fixed: the first three are test-side fixes in `13578374`; `s8bz_overlap` was a Nim 2.2.10 codegen defect (under vcc a `{.packed.}` case object's `#pragma pack(pop)` landed outside the union, so pack(1) leaked to every later struct in the module), fixed by toolchain patch 0007, a backport of nim-lang/Nim#24461, published in `2.2.10-windows-x64` on 2026-11-08 | CI-B first nightly, run 42446649374 | toolchain defect (vcc codegen) plus test portability | closed `fuzzer-msvc` run 42489572022 passed `s8bz_overlap` under vcc with patch 0007; the nightly msvc known-red list no longer carries any INT-45 entry |
| INT-46 | `tfuzzforkworker`'s "submit succeeds once this process is single-threaded again" raised `ForkUnsafeError` ("2 OS threads alive") on the 4-core host leg: the fork-safety guard counted threads that were already joined and exiting. Red once in four `symex-nightly` / `symex-linux` Linux runs (z3-4.13.4 leg of run 42458557944, shard 10). Fixed: the guard ignores threads that are already exiting (`4d343177`) | CI-B, run 42458557944 | flake (host timing); the guard it tests is sound | closed |
| INT-47 | New MSVC-only reds on `symex-msvc` (run 42487154319), none in the 0.9.1 era: `tsymex_0016_k8a_gen` and `tsymex_0016_k8a1_template_except_as` fail to build under vcc (`symex.nim(2828, 29) Error: node has no type`, via `pinExact` and `scanFootprint`); `tsymex_0016_k20_probes` HRV-46 sees the PCRE interpreter exit -1073741571 (stack overflow) where the pin expects `ceSegv`; `tsymex_0016_universe` exits 1 after 0.2 s at its K1a-ids RED self-tests (suspect a CRLF or path assumption in the id join). Fixed: `846d18e9` (the `scanFootprint` guard on the untyped except-as binding, Windows replay re-exec only), `ea0d8251` (`pinCrash` maps 0xC00000FD to `ceSegv`), `4f682783` (the W-19b per-platform expectation), `1758f2ad` (`.gitattributes` eol=lf); all four pass under vcc in `fuzzer-msvc` run 42502121504 | CI-B, run 42487154319 | unclassified until triaged (the build error may be a walker defect on Windows) | closed |
| INT-48 | Nim accepts duplicate same-signature method overrides across modules; the dispatcher picks one silently (upstream Nim issue candidate; PRC-02 probe 4) | PRC-02 probe 4 | upstream defect, no nelli verdict | |
| INT-49 | Intake #176 (`[nightly] msvc:tsymex_0016_k5b_cfg_fwrapv`): the `-d:nelliFwrapv` cfg suite failed to compile under vcc (rc=1). Its vcc arm imported `s8cu_helpers`, which imports `nelli/symex`, whose compile-time `admitBuild` refuses `-d:nelliFwrapv` under vcc (cl.exe has no `-fwrapv`; signed overflow stays undefined there): `symex.nim(58, 10) Error: nelli/symex: this build is refused ... [field: fwrapv]`. Reproduced on Linux with `scripts/dt-vcc-frontend.sh` against the pre-`f6458d10` file. The refusal is the product being native-honest; the test was not. Fixed: `f6458d10` stopped the import under vcc; the fwrapv suites (`k5a_fwrapv`, `k5b_cfg_fwrapv`, `w3z_p2_fwrapv`) now branch on the product's own admission (`when admitBuild(buildSemantics, buildProvenance).isSome`), never on the C compiler, so their three `when defined(vcc)` census entries are gone | CI-B nightly, run 42608737906 (2026-11-09, sha 8af8f2fe), intake #176 | test portability (the product's refusal is correct) | closed `symex-nightly` run 44076804398 (main, 2026-11-17): msvc gate expected=1035 red=0, the suite green under vcc |
| INT-50 | Intake #173, #174 and #175 (`[nightly] ceiling-cpp:*`, `ceiling-msvc:*`, `ceiling-z3-4.13.4:*`), regressions half: listed ceiling offenders now run past 2.5 times their recorded seconds. `tsymex_rfc0005_s8cf_point_b`; and the n36 family `tsymex_r6_n36_raise_degrade`, `tsymex_r6_n36_raise_degrade_d`, `tsymex_rfc0005_s1c_verdict`, `tsymex_rfc0005_s8ag_indexsplit_c`, where R2's per-candidate tail walks exhaust the run budget. Not a verdict change: the CI-D ratchet fails the leg on time alone | CI-B nightly, run 42608737906 (2026-11-09, sha 8af8f2fe), intake #173 #174 #175 | performance regression (CI-D ceiling); no verdict change | : `s8cf_point_b` is fixed on `rfc-0016-w4perf`; the n36 family is being fixed on `rfc-0016-w4perfb` (a tail walk only for a replay-confirmed candidate). The row closes when both land and a nightly's ceiling step is clean on all three legs |
| INT-51 | Intake #173, #174 and #175 (`[nightly] ceiling-cpp:*`, `ceiling-msvc:*`, `ceiling-z3-4.13.4:*`), new-offenders half: unlisted tests over the 150 s fail line (60 s x 2.5). `tsymex_0016_k5b_cfg_release` (cpp 404 s), `tsymex_0016_floatchecks` (281 s), `tfuzzconcolicundefined` (218 s), `tsymex_0016_d1vcc_frame` (msvc 215 s), `tsymex_0016_fieldoff` (msvc 166 s), `tsymex_0016_k4a_dispatch` (z3-4.13.4 182 s). They are split or sped up, never added to `tests/0016-allowlist/ceiling-offenders-*.txt` | CI-B nightly, run 42608737906 (2026-11-09, sha 8af8f2fe), intake #173 #174 #175 | test harness (CI-D ceiling); no verdict change | : `rfc-0016-w4int51` splits or speeds up all but one, every check kept, against main nightly 44169016729 (sha 316b086e; its new offenders: cpp `k5b_cfg_release` 322.6 s, `floatchecks` 219.5, `k4c_math` 163.2, `tfuzzconcolicundefined` 151.5; msvc `d1vcc_frame` 242.6, `k5b_cfg_release` 203.0, `k9cg_unbacked` 169.3, `k9cg_unbacked_np` 153.4; z3-4.13.4 `floatchecks` 170.1, `d1vcc_frame` 166.9, `k9cg_unbacked_np` 158.9, `tfuzzconcolicundefined` 157.6). Split: `tsymex_0016_floatchecks` into `_nan`, `_inf` and `_caught`; `tsymex_0016_k4c_math` into `_int`, `_float` and `_libm`; `tsymex_0016_k4a_dispatch` (149.4 s on cpp) into `_signed`, `_scalar` and `_stmt`; `tsymex_0016_k9cg_unbacked` and `_np` into one seq source per file (`_e`, `_l`, `_n`, `_p`); `tfuzzconcolicundefined` into `_div` and `_clean`, whose `divGate` campaign, run twice with the same seed, now runs once. Sped up: `tsymex_0016_d1vcc_frame` no longer compiles the engine for itself (the child-build helpers moved from `s8cu_helpers` to `tests/probe_build.nim`, which imports no engine module), so only the probe's child build is left. `tsymex_0016_fieldoff` ran 77 to 123 s in that nightly and is unchanged. Open: `tsymex_0016_k5b_cfg_release` is one compile, the release `-O3` of `smt/runtime.nim`'s 13.6 MB of generated C++ (449 s of a 546 s local cpp run; the suite itself runs in 4 s), which no split of the test reduces; it waits on a decision. The row closes when a nightly's ceiling step lists none of them |
| INT-52 | Intake #177 (`[nightly] cpp:tsymex_0016_k6b_hookcopy`): the suite did not compile on the cpp backend (red on every nightly cpp leg from 2026-11-10, run 42804432874, to 2026-11-17, run 44076804398). Its emitted hook body wrote `a->v` for a hook's `var` parameter, which the cpp backend passes as a C++ reference, so the six hookcopy cells had no cpp records and the cpp universe join failed with them. A test emit defect, not a walker one: the c backend and the walker's verdicts are unaffected | CI-B nightly, run 42804432874 (2026-11-10, sha db6c3da6), intake #177 | test portability (cpp emit) | closed fixed by `rfc-0016-w4k8cb` (840c3a68, landed through integration batch int5): the emit is per backend, and `field/inactiveBytes`, pinned on the c backend only (the cpp layout is the `inactiveBranch` pin), has a `rows=linux-cpp` entry in `tests/0016-allowlist/defined.txt`. Main nightly 44169016729 (2026-11-17, sha 316b086e) ran the suite green on cpp (63.7 s; the cpp gate lists only the INT-43 known-red), and every cpp sweep shard, the cpp universe job and the asan job were green |
| INT-53 | Intake #178 (`[nightly] cpp:tsymex_rfc0005_s8cn_step1d`): a mis-filing, not a new failure. The suite is the INT-43 known-red of `tests/0016-allowlist/nightly-cpp-known-red.txt`, and every cpp gate since 2026-11-10 lists it under `known-red (allowlisted, still red; not failing)`. `scripts/rfc0016-intake.sh --extract` kept the FAIL block's title across that header, so on a night with any new cpp failure (#177's, from run 42804432874 on) the known-red test was filed and commented as `red tests NOT in the allowlist (new failures)`; on 2026-11-09, with no FAIL block, it was not. The red itself is INT-43: `grow_stale_dead` returns `sxUnknown` (`Z3: canceled` under `seqQueryRLimit = 20000000`) where the pin wants `sxUnsat`, `N45STATS queries=74 rlimit=745082924`. Reproduced 2026-11-17 with `scripts/dt-bounded.sh` on both backends (c and cpp: the same 74 queries and 745082924 units) in a dev image carrying the official Z3 5.1.0 archive (`rfc-0016-w4devimg` fd32c393), so INT-43 is the Z3 build, not the backend. Fixed: `a555923d` ends the FAIL block at any other unindented line (self-test case added, red before the fix); on run 44076804398's cpp gate output the extractor now yields only `tsymex_0016_k6b_hookcopy` | CI-B nightly, run 42804432874 (2026-11-10, sha db6c3da6), intake #178 | CI intake tooling (no verdict change); the red is INT-43's | closed INT-43 stays open for the red itself (a Z3-build-dependent unit count; the verdict is sound) |
| INT-54 | Intake #179 and #181 (`[nightly] msvc:tsymex_rfc0005_s8ct_isolation_d`), #180 and #182 (`msvc:tsymex_rfc0005_s8ct_reexec_d`): #181 duplicates #179 and #182 duplicates #180. Both suites failed to compile under vcc in one nightly only (run 42804432874, 2026-11-10, sha db6c3da6) with `interpretation requires too many iterations` at the default `maxLoopIterationsVM` (10M): isolation_d in `check_options.routineChecks` via `isStdlibFile` (`strimpl.endsWith`), reexec_d (`-d:nelliReplayReexec`) in `system/iterators`. Not a flake: the VM iteration count is a deterministic function of the tree, the toolchain and the path lengths, and the PRC-02 and PRC-07 work merged after the green 2026-11-09 nightly (8af8f2fe..db6c3da6) added compile-time parse and scan work that took these two compiles past 10M at Windows path lengths under the CI toolchain. Fixed with no VM-limit raise by 28df0350 (memoised whole-call-graph collectors, a named `RoutineSlots`, single-pass `fileDeclaresHook`, set-visited `replayFootprint`), a12b3ad0 (`isStdlibDecl`/`isRuntimeCode` answered once per file) and fe215c45 (`vm_alias_guard` visits through a set), which reached main in 75b36f5a (2026-11-11). Both suites have compiled and passed on every msvc nightly since (run 43006870598 on 2026-11-11 through run 44076804398 on 2026-11-17: 75 s and 64 s). The duplicate pairs were an intake defect: one key found twice in a run (the gate's new failure and the baseline diff's REGRESSED) opened two issues; `a555923d` collapses findings by (leg, test) | CI-B nightly, run 42804432874 (2026-11-10, sha db6c3da6), intake #179 #180 #181 #182 | build portability (compile-time VM budget on Windows paths); no verdict change | closed `symex-nightly` run 44076804398 (2026-11-17): msvc gate red=0, `s8ct_isolation_d` and `s8ct_reexec_d` rc=0 |
| INT-55 | Found by K8b's `faExnMemory` family: its 24-program gate batch (seed 20261117) stops the COMPILE with `Error: unhandled exception: No such file or directory [OSError]` raised in the compile-time VM, with no frame beyond `oserrors.nim(92) raiseOSError`. Programs 0..3 compile and are exact; programs 4..13 as one batch fail; program 6 (a macro-declared `ref object` field) alone compiles and is exact, so the trigger is a combination in one module, not one program. Not a verdict disagreement: no run reaches the walker | RFC-0016 K8b, `faExnMemory` generated programs | compile crash (walker, compile-time path) | closed: fixed in K8b. A walker defect in a compile-time path, not in the generator: `scoped_names.markByRef` (RFC-0005 S8ba) gave a by-reference mark the base node's file (`setLineInfo(base.lineInfoObj.filename, ...)`), and the compile-time VM's `setFile` (`opcNSetLineInfoFile`) runs the name through `expandFilename`, whose OSError is native, escapes the VM and stops the compiler. A node `parseStmt` built has a pseudo path (no file on disk), so any macro-emitted routine passing a heap lvalue (a field, element or ref field) to a `var` formal crashed the compile; the family hit it through `twRoute` (every write routed through a `var` parameter), which the rotation gives programs 3, 7, 11, ... (program 3 is a `local`, no heap base, hence 0..3 compiling). Found by running the compiler under gdb with a breakpoint on `raiseOSError`: `rawExecute -> fileInfoIdx(RelativeFile) -> expandFilename`. The mark now carries `scoped_names.nim`'s own path (`byRefMarkFile`); only its line and column are ever read (`byRefName`), so verdicts and IR names are unchanged and the walker version stays. Pinned by `tsymex_0016_int55_parsedbyref` (an object field, a seq element and a ref-object field through a `var` formal in a parsed routine: sat, sat, exhaustive unsat), and the `faExnMemory` family is registered (`tsymex_0016_k8b_exnmemory_a`/`_b`, 24 programs, every run exact, pairwise 61/61) |
| INT-56 | K8b's remainder and decisions. Shipped: the three test-side pin families (`faCallShape`, `faExnMemory`, `faGeneric`) through K8a-gen's generator, their metamorphic relations, the cells-exercised record K1 reads, and the pairwise figure with its floor. Open: fuzzer families for the admission axes other than construct (magic, typeclass, typeop, pragma, stdlib, build, readonly, defined), which iterate `cells(axis)` so that "every exact row exercised on its build rows" (section 12 item 4, first clause) is a figure; today only the construct axis has a family (K8a-gen's shapes) | RFC-0016 K8b | test-harness | closed K8b decisions (section 10 left them open). (1) The pairwise figure is t = 2 coverage over each family's dimension values (`tests/s0016_k8b_pairs.nim` `famDims`), counted only from `exact` runs, so it measures combinations the walker is exact on; per family covered/total, floor in `tests/0016-pairwise.floor` with the universe size, a changed universe must be re-measured. (2) The cells-exercised record is a second record kind in the same `.jsonl` files as the pins (`kind = exercised`), so `universe-join.sh` carries it unchanged and `pinRecords` skips it. (3) K1 judges each family that has records on the leg's row against the floor; a leg that ran no family is not judged. (4) A family batch runs each program with one relation, rotating by id (`familyCases`), which keeps a suite near a minute per family on c; `genBatch` still runs every relation. (5) Programs come from a greedy pairwise cover (`coverChoices`, 48 seeded draws plus one built on the first uncovered pair). (6) The section 6 neighbours are relations: `twHoist` (evaluation order), `twRoute` (a write through a `var` alias); AUD-07 is `twUninst` plus the `uninst` dimension. (7) Each family runs as two suites (`familyFiles`: `tsymex_0016_k8b_<family>_a`/`_b`), consecutive slices of one seeded stream (`k8bFirst`), so each fits the per-test time ceiling (alone on c, cold cache: about a minute; the CI cpp figure is about twice that). The floor is judged by K1 on the UNION of a family's halves (`exercisedJoinProblems`): splitting a batch never lowers its figure, and a family with records from one half only fails naming the missing half (a partial run does not judge it). A half checks findings and exactness, not the floor. callshape's batch is 30 programs (55/55; 22 gave 52/55), exnmemory 24 (61/61), generic 26 (47/47). (8) INT-56 in progress (2026-11-17) on branch `wip/int56-axes` (2fc6b5b6), not merged and not registered here. Design: a fragment per exact row (`tests/s0016_k8b_snippets.nim`: Nim source over `a, b: int8` adding an `int` to an accumulator; 125 magic, 49 pragma, 29 stdlib, 36 typeclass, 28 typeop and 18 defined fragments, none for build or readonly); `genAxis` packs `per` rows per program (shape `shAxis`, seeded order, one rotating relation: twDead, twExtract, twTemplate, and twComm with the fragments reversed, withheld when a fragment raises); the denominator is the axis table's admitted rows (`s0016_k8b_axes.modelledRows`, read through `cells`) and the numerator is the rows named by `exact` cells-exercised records whose family is the axis, per build row; the floor `tests/0016-axis-rows.floor` is judged by K1 (`axisJoinProblems`) when all of an axis's suites (`axisFiles`) ran on the leg. Every fragment compiles under every relation (a probe compiled them all). First run on c (per = 6, three suites at once): the pragma batch was 16 exact, 2 declined (`feGlobalRouteUnproved`), with 0 disagreements and 45 pragma rows exercised. The stdlib batch in the same file and the magic batch (programs 0..10) each ran past the 900 s kill. The typeclass batch (programs 0..5) ended the process with no message (rc 1, likely a signal). None of the three is classified yet: isolate the program with -d:k8aDump and `per` = 1 before filing a row. Not started: build (proposal: the K5b cfg suites run a small generated batch and record `build:<cfgName>`, the checks-off suites likewise, and PCRE rows need regex programs) and readonly (its fragments need the K6 write shapes). (9) The first run's failures, classified (2026-11-17, `per` = 1 and per-run timing, `-d:k8aTrace`, which `emitCases` now emits: a `K8ATRACE` line before each run and a `K8ATIME` line with its time, outcome and first message line after). magic (programs 0..10 past 900 s): program 0, orig, never returns; every magic row alone (rows 0..32 of the stream) is exact; the hang is `ord($t <= $u)` packed beside a `card` and an enum order, an engine defect filed as INT-57. typeclass (rc 1 at 794 s): program 0, orig, never returns (a 900 s rerun was killed, rc 137, so the rc 1 is that same run ending some other way, not reproduced); it packs `len($t)` (row `string`) with five integer rows, INT-57 again. typeop, which the first run never reached: `letCursor/string` alone (`acc = acc + len($t)`) never returns, INT-57; the other 27 rows are exact alone. stdlib (past 900 s): no hang; FP rows are expensive and no step bound covers them (`math.trunc` alone 52-62 s, packed program 1 83 s orig and past 250 s extracted), INT-59; `math.round` declines `ubFloatToIntRange` on an unreachable target, INT-58. Harness defects, fixed here: `twComm` on a one-row program renders the same source (the self-test caught it at `per` = 1; `applicable` now withholds it); `math.toFloat64`'s fragment called `system.toFloat` (an int conversion, `feUnadmitted`) and `math.toFloat32`'s converted an int, so neither reached its row (both now change a float's width, `convertFloatWidth`); `cstring`'s fragment read the value (`len`, a conversion: `feUnsupportedOp`), where the row is the by-value formal site only (now the shape `tsymex_0016_k2c_typeclass` pins). With these, at `per` = 1: typeclass 72/72 exact, typeop 54/54 exact apart from `letCursor/string`, stdlib 54/58 exact (the four are INT-58's round and the old toFloat64 fragment). Remainder: the axis suites cannot pass while a packed program holds an INT-57 row (`IntToStr`, `Int64ToStr`, `BoolToStr`, `LeStr`/`LtStr`/`EqStr` beside arithmetic, typeclass `string`, typeop `letCursor/string`/`fieldDefault/string`); either the stream keeps those rows out of packed programs until INT-57 closes, or `per` drops; then time each suite alone on c, split or lower `per` under 75 s, measure the floor, register the suites. magic rows 33..124 and the defined axis were not run at `per` = 1. (10) Blocked rows, the sweep's end, and `per` = 1 (2026-11-18). BLOCKED ROWS: `s0016_k8b_snippets.blockedRows` names each row an open worklist defect breaks and that defect's row; `axisOrder` shuffles every fragment and then drops the blocked ones (blocking or readmitting one keeps the others' order), and each suite prints them as `k8b blocked (not exercised)`. A blocked row is never exercised, so the figure counts it against its axis like a row with no fragment. The list retires itself: `tsymex_0016_k8b_axes` (`s0016_k8b_axes.blockedProblems`, over the worklist) fails once an entry's row leaves `open`, naming the entry to delete and the floor to re-measure; an entry naming no worklist row or no fragment, or a row blocked twice, fails as a typo. Blocked (18): INT-57 magic `IntToStr`, `Int64ToStr`, `BoolToStr`, `EqStr`, `LeStr`, `LtStr`, `LengthStr`, `ConStrStr`, `AppendStrStr`, typeclass `string`, typeop `letCursor/string`, `fieldDefault/string`; INT-58 stdlib `math.round`, `math.floor`; INT-59 `math.trunc`; INT-60 magic `LengthArray`; INT-61 magic `CharToStr`, `AppendStrCh`. THE SWEEP (`per` = 1, `-d:k8aTrace`): magic rows 33..124 of item (9)'s order, each under its original and one relation: `LengthStr`, `ConStrStr` and `AppendStrStr` never return (INT-57's `len($t)` shape, killed at 900 s); `LengthArray` declines (INT-60, filed, red pin `tests/tsymex_0016_int60_lenarrarith.nim`); `CharToStr` 84-95 s and `AppendStrCh` 106-114 s (INT-61, filed); `DotDot` declined, a harness defect (its fragment used a slice as a value, which the row declines by design; the row is `..` in a for or slice head, now a for loop over `0 .. (t and 3)`, exact); the rest exact, about 0.4 s a run. defined: 18/18 exact. Alone per row, typeclass 35/35 (at most 1.4 s), typeop 26/26 (at most 1 s), stdlib 26/26 (at most 5.5 s). pragma `routine/base` declines `feGlobalRouteUnproved` on the dev image: a method call whose overrides cannot be listed without the patched compiler's dispatch table (`hasMethodTable`, PRC-02b), by design and not a row; it is exercised only on a build row whose toolchain has the table. Harness defect fixed: `-d:k8aTrace` emitted `epochTime` without `std/times` (`s0016_k8a_gen` now imports and exports it under the define). PER = 1: packing is what costs. At `per` = 6 with the blocked rows out, typeop program 2 took 359 s and its template twin ran past 550 s, typeclass program 1 99 s, the stdlib programs 14-81 s, rows that each solve alone in at most 5.5 s: filed as INT-62. Every axis suite now runs one row per program, so a suite's cost is its compile, and each axis's stream is cut into consecutive slices (`axisFiles`, 11 files): typeclass 2, typeop 1, pragma 2, stdlib 1, magic 4, defined 1. Alone on c on eos (idle, 8 cpus; `tsymex_0016_k8b_generic_a` 32 s there): typeclass_a 35 s, typeclass_b 37, typeop 40, pragma_a 39, pragma_b 38, stdlib 49, magic_a 47, magic_b 43, magic_c 44, magic_d 43, defined 37; every run exact apart from pragma_b's `routine/base` (2 runs declined), no disagreement. The workstation under load 20-30 measured the same files at 44-244 s (generic_a 112-129 s), so its figures are not the ceiling's. FLOOR (`tests/0016-axis-rows.floor`, linux-c, dev image): typeclass 35/37, typeop 26/33, pragma 50/153, magic 116/141, stdlib 26/29, defined 18/21, build 0/13, readonly 0/13 (271/440). The unexercised remainder is the blocked rows, `routine/base`, and rows with no fragment: typeclass `pointer`; typeop `table`, `multiVariant` (both sites) and `letCursor/uninterp`; pragma's 102 rows outside the fragment table (mostly inert routine and type pragmas); magic `SetLengthSeqUninit`, `Dup`, `Echo`, `Exit`, `TypeTrait`, `DeclaredInScope`, `CompileOptionArg`, `Slurp`, `StaticExec`, `RunnableExamples`, `InstantiationInfo`, `CompileDate`, `CompileTime`; defined `read/uninitialised`, `convert/floatToIntVia`, `call/opaqueBody`. REMAINING (INT-56 stays open): the build and readonly axes (no fragments; proposal in item 8), fragments for the rows above, and readmitting the blocked rows as INT-57..61 close (the self-test forces it). (11) The build and read-only axes, and fragments for rows that had none (2026-11-18). BUILD: a row is a compile switch, a property of the whole binary, so each switch row has its own suite compiled under it (`tsymex_0016_k8b_axes_build_<switch>`, its `.nim.cfg` or, for setjmp, `.nims`), and the fragment names its switch (`Snippet.cfg`, a new field; `s0016_k8b_axes.buildSuiteOf` maps each fragment to the one suite whose cfg holds it, `buildSuiteProblems` checks every switch is compiled once). The suites run the switch's one-row program (`genAxisKeys`, the axis stream at `per` = 1 filtered to the row) through `buildAxisBatch`. `tsymex_0016_k8b_axes_build` (the default build) runs the three libpcre rows' regex fragment and records only the library the binary loaded (8.45 interpreter on the Linux image, 8.37 JIT on the Windows legs); the 8.37 interpreter is loaded by no leg. A suite whose switch cannot be built on the leg (setjmp on cpp and Windows; fwrapv under vcc, which `nelli/symex` refuses, so that arm writes the record by hand) writes one `skipped` record with no cell (a new outcome `axisRecordProblems` accepts), so K1 still sees every build suite ran. Fragments: a shared ref and two `new`s (mm=arc, mm=atomicArc), a seq (useMalloc), a caught raise (setjmp), arithmetic (release, fwrapv), and the in-range side of each disabled check. All 11 exact on c. READ-ONLY: one suite, `tsymex_0016_k8b_axes_readonly`, a fragment per proved shape in the K6 corpus's form (a `for` over a global seq, a user `=copy`, a `ptr` formal, a callee given a `var` element of a `Table` and the table): 13/13 exact. A `Table` built by `{k: v}.toTable` declines `feUnsupportedStmtKind` (both `viewwhole` rows and `letCursor/table`), so those fragments build it with `initTable` and `[]=`. OTHER AXES: typeclass `pointer` (the K2c pin's shape: a global `ptr` handed to a `pointer` formal; the template relation declines `feGlobalRouteUnproved`, the original is exact); typeop `letCursor/table`, `fieldDefault/table`, `letCursor/multiVariant`, `fieldDefault/multiVariant` (an object with two `case` sections), all exact; `letCursor/uninterp` declines, filed as INT-63 and blocked; magic `SetLengthSeqUninit` (a shrink: a grow declines by design), `Dup` (of an `int`: a seq's declines), `Echo` and `Exit` (on a path no input reaches), `DeclaredInScope`, `CompileOptionArg`, `Slurp` (the suite's own file, `querySetting(projectFull)`: generated code has no source path), `StaticExec`, `RunnableExamples`, `InstantiationInfo`, `CompileDate`, `CompileTime`, all exact. FLOOR (linux-c, dev image): typeclass 36/37, typeop 30/33, pragma 50/153, magic 128/141, stdlib 26/29, build 11/13, readonly 13/13, defined 18/21 (312/440). REMAINING (INT-56 stays open): fragments for pragma's 102 rows outside the fragment table, magic `TypeTrait` (needs `std/typetraits` in every magic suite) and defined `read/uninitialised`, `convert/floatToIntVia`, `call/opaqueBody`; `pragma:routine/base` on a toolchain with the dispatch table; the 8.37 rows on the Windows legs (JIT) and on no leg (interpreter); and readmitting the blocked rows (INT-57..61, INT-63) as they close. (12) The pragma axis's remaining rows, the last fragments, and the close (2026-11-18). PRAGMA: a fragment for each of the 102 rows outside the table, run one row per program over six suites (`tsymex_0016_k8b_axes_pragma_a`..`f`, slicing the stream in sixths). A name the walk meets as a stdlib pragma alias or macro pragma (`benign`, `rtl`, `since`, `async`, ...) is a custom pragma of that name in `tests/s0016_k8b_pragmas.nim`; a builtin word Nim rejects in the row's position is a custom pragma declared beside its use (`param used`, `fatal`, `executeOnReload`, `sendable`) or, for a type, a non-exported one in that module with the type it marks (`type/dynlib`, `type/nosinks`: a type section in a routine declines `feUnsupportedStmtKind`); `type/effectsOf` binds a routine to a local of its type (Nim rejects `effectsOf` on a declared proc type). ROWS WITH A SUITE OF THEIR OWN (`s0016_k8b_snippets.ownRows`, out of the stream, `ownAxisBatch`): `routine/importcpp`, `routine/exportcpp`, `type/importcpp` in `tsymex_0016_k8b_axes_pragma_cpp` (run on the cpp backend; the importcpp routine meets INT-68's opaque arm there); `routine/base` in `tsymex_0016_k8b_axes_pragma_dispatch` (applies where `replayproc.hasMethodTable`, the 0008-patched toolchain, PRC-02b); `routine/importjs`, `type/importjs`, `routine/importObjC` in `tsymex_0016_k8b_axes_pragma_foreign` (a JavaScript leg; an Objective-C compiler). A leg that cannot build them writes one `skipped` record naming the leg that would. `tsymex_0016_k8b_axes` checks each own row has a fragment, an axis suite, no block and one entry. OTHER FRAGMENTS: magic `TypeTrait` (`supportsCopyMem`, `tupleLen`; every magic suite imports `std/typetraits`), defined `convert/floatToIntVia`, typeop `letCursor/uninterp` (a closure local, INT-63 closed), all exact. FILED AND BLOCKED: INT-66 (`routine/magic`: a routine declared `{.magic: "AddI".}` declines, red pin `tests/tsymex_0016_int66_usermagic.nim`), INT-67 (`type/borrow`: a borrowed `.` on a distinct object, red pin `tests/tsymex_0016_int67_borrowdot.nim`), INT-68 (`routine/importc`, `header`, `nodecl`, `dynlib`: the opaque-call arm, sound by design, needs a modelled foreign body), INT-69 (defined `read/uninitialised`, `call/opaqueBody`: their answer is undefined, which the differential counts declined). INT-64 (`toTable`) fixed at walker 422; INT-65 (`nil` of a placeholder sort) filed with a red pin. FLOOR (linux-c, dev image, eos): typeclass 36/37, typeop 31/33, pragma 140/153, magic 130/141, stdlib 28/29, build 11/13, readonly 13/13, defined 19/21 (408/440). Every unexercised row is blocked by an open row (INT-57, INT-59, INT-61, INT-66..69) or recorded skipped with the leg that would exercise it (the seven own pragma rows; build's libpcre 8.37 rows: JIT on the Windows legs, the interpreter on no leg). CLOSED: the axis figure is complete in that sense; each blocked row is readmitted by `blockedProblems` failing once its defect leaves `open`. |
| INT-57 | Found by K8b's axis suites (INT-56): a query over `$n` (`iekIntToStr`, Z3 `str.from_int`) beside integer arithmetic or a set's `card` is one on which Z3 stops advancing its step counter, so `queryRLimit` and `walkRLimit` never end it. Under the pin settings (`queryTimeoutMs = 0`) the walk does not terminate: `len($t) + t + 129 <= 3` (the `OverflowDefect` query of the addition), `acc = acc + len($t)` (typeop `letCursor/string`), and `ord($t <= $u)` packed beside `card({a} + {b})` and an enum order (the target's own query, or `incomplete (theory seq)`). Each was killed at 900 s (typeclass program 0, magic program 0, typeop program 6). Under a 20 s wall bound each returns, with the stall named in its errors (`Z3 stopped advancing its step count`); the unsat shape is then `sxUnknown`. | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | non-termination (solver step bound) | closed Breaks "never hang, always classify" on modelled exact rows (magic `IntToStr`, `LeStr`; typeclass `string`; typeop `letCursor/string`). Alone, `len($t) + t <= 3` is exact in about 9 s and `len($t) == 3 and t > 3` in 0.3 s, so the stall depends on the arithmetic around the length, not on `$` itself. A lower `queryRLimit` (5M) does not end it either. Not attempted: a theorem beside the query bounding `str.len(str.from_int(v))` by `v`'s digit count (the `bvIntInverseFacts` / `bitSetCardFacts` pattern), which may let Z3 decide the length arithmetic without the seq solver. Pinned red by `tests/tsymex_0016_int57_strlenstall.nim` (four checks, a 20 s wall bound, about 330 s), not registered while red. The `per` = 1 sweep (INT-56 item 10) found three more magic rows that never return alone, each a `len` over `$t` added to the accumulator: `LengthStr` (`len($t)`), `ConStrStr` (`len("ab" & $t)`), `AppendStrStr` (`s.add $t; s.len`), each killed at 900 s. The axis stream blocks twelve rows against this row (`s0016_k8b_snippets.blockedRows`: magic `IntToStr`, `Int64ToStr`, `BoolToStr`, `EqStr`, `LeStr`, `LtStr`, `LengthStr`, `ConStrStr`, `AppendStrStr`; typeclass `string`; typeop `letCursor/string`, `fieldDefault/string`); closing this row fails `tsymex_0016_k8b_axes` until they are readmitted and the axis floor re-measured. Closed (2026-11-18, walker 428). WHY IT HUNG: `querySolver` set Z3's `timeout` only when `queryTimeoutMs` was non-zero, and the pin settings set it to 0, so a solve's only bounds were step counts; Z3 stopped advancing its counter, so `queryRLimit` never fired, and `walkRLimit` could not either (a check is charged once it returns). (A) TERMINATION: with no run clock, the run's step-bounded solves share one wall deadline, the solver stall backstop (`stallBackstopMs`, 600 s, inside a sweep's 900 s; `beginStallDeadline` / `stallTimeoutMs`): each solve runs under Z3's `timeout` set to what is left of it, a cut solve is `beSolverUndef` naming the backstop, the walk stops (`walkStalled`, `shouldStop`, a named halt), and the run is `rdQueryTimeout`, so not cached; the clock only ever turns an answer into `sxUnknown`, never moves sat or unsat. A per-solve figure would not bound a walk of many stalling solves. `tests/tsymex_0016_int57_backstop.nim` (backstop lowered to 2 s): one stalled solve declines named; four end within one deadline (RED before: no halt, one backstop per solve). (B) PRECISION: the rendering `$v` of a bit-vector is registered (`registerIntRender`); `len($v)` lowers to an `ite` chain over `v`'s powers-of-ten thresholds, one more for a negative `v` against the walker's encoding of Nim's `$` (`"-" ++ str.from_int(-v)`, not Z3's `""`), exact at `low`; a concatenation with such a part (`"ab" & $t`, `s.add $t`) is the sum of its parts' lengths (`strLenOpt`); `$a op $b` lowers to a bit-vector order over the magnitudes' padded digit keys (`renderCmp`, `lexKey`); a merged `$b` compares by cases (`litCmp`). Exact rewrites, not an over-approximation, so no abstraction pass or fall-through is needed. VALIDITY: Z3 proves every digit band of every width (8/16/32/64, signed and unsigned) twice, `str.len` of the walker's term and the chain each equal the band's figure, the bands covering the width; the sequence theory does not decide the order restatement with both values free (an 8-bit `<` open at 120 s), so it is checked by evaluation: Nim's `cmp` for every 8-bit pair (signed and unsigned, `<`, `<=`, `==`) and every power-of-ten boundary at 16/32/64 bits. COSTS: before, each shape was killed at 900 s under the pin settings (`len($t) + t + 129 <= 3`, `acc + len($t)`, the packed `ord($t <= $u)` beside `card`; `LengthStr`, `ConStrStr`, `AppendStrStr` alone), or about 25-31 s to `sxUnknown` under a 20 s clock (`len("ab" & $t)`, `s.add $t`, before the concatenation case); after, every reproducer shape decides in under 1 s on c (slowest the packed `card` shape, 0.8-1.0 s, 3.0M units), and the twelve rows' pins walk in 950 to 375k units each (`tests/tsymex_0016_int57_strlenstall.nim`, 55 checks). READMITTED: the twelve rows (`s0016_k8b_snippets.blockedRows` is now empty); axis floor typeclass 35 -> 36/37, typeop 26 -> 28/33, magic 117 -> 127/141, stdlib 28 -> 29/29 (measured on eos, c, every axis suite exact apart from pragma `routine/base`, by design). One row stays out: readmitting the twelve moved magic `Slice` onto a target its fragment cannot reach, an unsat query the sequence solver does not decide (killed at 900 s before this row; the backstop now ends it at about 619 s, `sxUnknown`); filed as INT-74 and blocked against it. PROVEN (2026-11-18, walker 431, with INT-74): the order restatement is now proved, not only evaluated (`tests/tsymex_0016_int57_orderproof_{small,s19,s20,b19_same,b19_mixed,b20_same,b20_mixed}.nim`, split to stay under the 900 s per-test limit, each at most about 300 s on c): per kind and key size, `renderSignMag` is the sign and `|v|`, exact at `low` (A); per key size and digit count, the pad by band and the scaled key at that pad for every magnitude (K); per key size and position, the step of reading digits from the left, for free operands (S); per key size, digit-count pair and sign pair, `renderOrder` over free digits, with (S)'s instances asserted, is Nim's `cmp` of the rendered bytes (B), at every key size `renderCmp` uses (3, 5, 10, 19, 20); and `renderCmp` end to end for the 8-bit kinds (C). Three wrong orders (no tie, an unpadded key, `-` sorting last) each fail an obligation. To make the claim provable, `renderOrder` breaks an equal padded key by the pad (the shorter string first), not by magnitude. The proofs state their claims over the walker's own term (`lowerIntToStr`, extracted from the `iekIntToStr` arm). A value extended from a narrower kind (`int(a)`, `a: int8`) is registered, and so compared, as that kind; INT-74's test proves the walker's term of the extended value equals the narrower kind's. The length of a concatenation is the sum of its parts' (a sequence-theory identity), each part's rule exact (rendering chain, literal, `ite`, and `str.substr` by `substrLen`, proved for free operands). A rendering's byte is restated for the 8- and 16-bit kinds only (INT-74). |
| INT-58 | Found by K8b's stdlib axis suite (INT-56): `int(round(float(a) / 4.0)) == 103` and the same over `floor`, `a: int8`, are unsat (the rounding lies in [-32, 32]) but the walk ends the path at the conversion with `ubFloatToIntRange` and returns an untrusted `sxUnknown` in about 2 s. A reachable target over the same conversion (`<= 3`) is exact. | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed Two modelled exact stdlib rows, `math.round` and `math.floor`. Not yet probed: whether a plain `int(float(a) / 4.0) == 103` declines the same way (the conversion's range query rather than the rounding). Pinned red by `tests/tsymex_0016_int58_roundunsat.nim`, not registered while red. Closed (2026-11-18, walker 417). Probed first: the plain conversion `int(float(a) / 4.0) == 103` was already exact (`sxUnsat`, trusted), so the conversion's range query was not the defect and an FP operand is not declined as such. Root cause: the out-of-range side is decided at the op by `decideUndefined` (as every undefined op is: provably unreachable is pruned, anything else halts through `haltUndefined`, which lists a reachable side as a finding), and that check ran under the pruning budget alone (`loopPruneRLimit`, 250k units). A rounding (`roundToIntegral`) bit-blasts past it, so the side came back `zsUnknown` and the path halted untrusted, whatever the target. Fix: a side the pruning budget leaves undecided is asked again under the target query's own budget (`queryRLimit`), so unsat continues exact, sat halts with the finding, and only a side that budget also leaves open declines; this holds for every undefined kind, not only the conversion. The axis stream readmits `math.round` and `math.floor` (stdlib floor 26 -> 28 of 29, measured on c). Pinned by `tests/tsymex_0016_int58_roundunsat.nim` (the plain conversion as a control, round, floor, the version floor). |
| INT-59 | Found by K8b's stdlib axis suite (INT-56): floating-point rows are slow to solve and no step bound covers them. `int(trunc(float(t) / 3.0))` alone is exact in 52-62 s on c; under a 15 s wall bound its target query reports `Z3 stopped advancing its step count`. The packed program `sqrt, round, signbit, -%, isNaN, +%` is exact in 83 s, and its extract-to-proc twin ran past 250 s. | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | performance | closed Classified as an expected cost (FP division and rounding bit-blast), not a hang: each terminates at the pin settings. But the only bound on it is the wall clock, which the pin settings turn off, and the engine has no per-row solve budget to apply, so a suite cannot cap one row. Options: a per-row budget in `ResourceBudget`, or keeping FP rows one per program (`per` = 1) in the axis stream. Closed (2026-11-18, walker 421). Root cause: the conversion's range side over a rounded FP division is decided by bit-blasting the division and the rounding, and no step bound below the pin settings' covers that; the per-row budget the note offered would only have cut it. Fix: a query a float interval argument refutes is asked as `false` (`fpIntervalRefutes`): each FP term's value is bounded by an interval computed in host doubles, each rounded bound widened one ulp outward (exact bounds are not widened), with the argument turned off on a host thread without gradual underflow and on a subnormal literal whose rational does not round-trip. Its soundness argument is the doc comment in `runtime.nim`. `tests/tsymex_0016_int59_fpinterval.nim`: (1a) 1000 random FP terms, every refuted root checked false at all 256 inputs by Z3's simplifier, 12 also UNSAT by the solver; (1b) one rounded operation compared with a literal 0-2 ulps from its value at an extreme input, which catches the mutant with the widening removed (`refuted, but true at v = 128: fp.leq(fp.add(RTN, to_fp(sext(v)), 1e-3), -127.99900000000001)`); (2) the edges; (3) the trunc row walks in 12.07M units against a budget of 15M (it ran 52-62 s before); (4) the floor. `math.trunc` is readmitted to the stdlib axis stream. |
| INT-60 | Found by K8b's magic axis suite (INT-56): `len` of an array (magic `LengthArray`, a modelled exact row) declines when its value is an arithmetic operand. `len([int(a), 2]) + int(a) == 6` (sat at `a = 4`) and `let arr = [t, int(b), 1]; arr.len + t == 3` each return an untrusted `sxUnknown`: the compiler magic `len` (`LengthArray`) has no symbolic model (`feUnsupportedOp`). The same `len` in a comparison (`len([int(a), 2]) == 2 and a == 4`) is exact, as is the row's pin (`tsymex_0016_k4a_dispatch` `sLenArr`). | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed The row's table entry claims exact at every site, but the walker admits `len` of an array only where the parser reaches its comparison arm; an operand position falls through to the unregistered-callee decline. Pinned red by `tests/tsymex_0016_int60_lenarrarith.nim` (a comparison control is green), not registered while red. The axis stream blocks `magic:LengthArray` against this row (`s0016_k8b_snippets.blockedRows`) until it closes. Closed (2026-11-18, walker 417). Root cause: the call-form `len` arm in `dsl_parser` reached a model only for a seq, table or set receiver, so `len` of an array fell through to callee registration and the magic's stub-body decline (`feUnsupportedOp`) wherever it was read. Fix: `len(a)` of an array value folds to its type's element count, beside the `low`/`high` fold; as Nim's code generator (`genArrayLen`, the constant `lengthOrd`), the argument is not evaluated. The axis stream readmits `magic:LengthArray` (magic floor 116 -> 117 of 141, measured on c). Pinned by `tests/tsymex_0016_int60_lenarrarith.nim` (the comparison control, a literal and a `let`-bound array, the version floor). |
| INT-61 | Found by K8b's magic axis suite (INT-56): the length of a string built from a char is slow to solve. `len($chr(t + 128))` (magic `CharToStr`) alone is exact in 84-95 s on c, and `var s = "ab"; s.add chr(t + 128); s.len` (magic `AppendStrCh`) in 106-114 s, each under the original and its relation, against about 1 s for the other magic rows. | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | performance | closed Classified as a cost, not a hang: each terminates at the pin settings (`per` = 1, `-d:k8aTrace`). The row's own pin (`$c == "x"`) is fast, so the cost is the length of the char's string beside the accumulator's arithmetic, near INT-57's stall on `str.from_int` but on a different operation. No step bound covers it (the pin settings turn the wall clock off). The axis stream blocks `magic:CharToStr` and `magic:AppendStrCh` against this row until it closes. Closed (2026-11-18, walker 421). Root cause: the `int` addition's overflow side over `len($chr(t + 128))` asks whether `str.len(str.from_code(k))` leaves the `int` range, and Z3's sequence solver did not refute that in 12.4M units. Fix: each `str.len(x)` whose argument has a bound its structure gives (a literal, `str.from_code`, `str.at`, a concatenation of bounded parts, `str.substr`, an `ite` of bounded arms) gets `str.len(x) <= n` beside the query (`seqLenBoundFacts`), a theorem of the sequence theory, so the arithmetic refutes the side at once. `tests/tsymex_0016_int61_strlenbound.nim`: (1) every fact kind valid (its negation UNSAT with every argument free); (2) an unbounded part gets none; (3) `CharToStr` walks in 34,206 units and `AppendStrCh` in 36,423, each under 250k (84-114 s before); (4) the floor. Both are readmitted to the magic axis stream. |
| INT-62 | Found by K8b's axis suites (INT-56): the solve cost of a program that sums several exact rows' values grows far faster than the rows' own costs. Six type x memory-op rows (`letCursor` over `bool`, `seq`, `set`; `fieldDefault` over `array`, `seq`, `variant`), each exact alone in under 1 s, packed into one accumulator took 359 s on c, and the same program wrapped in a template ran past 550 s (killed). Six type-class rows took 99 s packed; six stdlib rows (no `round`, `floor` or `trunc`) 14-81 s, each alone at most 5.5 s. | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | performance | closed Each program is the K8b axis shape (`shAxis`: each row's fragment adds an `int` to one accumulator, the target compares it to a literal), seed 20261117 at `per` = 6. Not a hang that the pin settings can bound: the only bound is the wall clock, which they turn off. The axis suites avoid it by running one row per program (`per` = 1, INT-56 item 10), so no suite is red on it and nothing is blocked; it is the cost the packed shape exposed, and a reason the stream cannot pack rows until it closes. Not yet probed: which pairs of rows carry the growth, and whether the query or the walk (path count over the fragments' branches) is where the time goes. Closed (2026-11-18, walker 421). Probed with the six rows packed one at a time (`seq` then `set[char]`): the jump came from two UNSAT overflow sides of about 4M units each once a `set[char]` row's `card` joined a `seq` row (`acc + c1[1] + 2 + card(x2)` leaving the `int` range), and every later query bit-blasted the 256-bit set again (100-200k units each). Root cause: the overflow side is linear arithmetic over the operands' signed Int views, but nothing in the query states their ranges, so Z3 refuted it through the set's bit-blast; and every query that holds a count re-blasts its set. Fix: a query that counts a builtin set's members is asked first, under the small budget of step 0, with each count a fresh variable beside the ranges of the query's `int` views (`cardFreeAbstraction`, `bvViewRangeFacts`: a count over n bits in [0, n], an extension in its narrower range, a non-wrapping sum, difference or `ite` of ranged terms, read through `select(store(..))`). Its models are a superset of the query's, so its UNSAT is the query's own; each range is a theorem. `tests/tsymex_0016_int62_packcost.nim`: (1) every range kind valid, a 32-bit extension's bounds past a C int; (1b) the abstraction drops the set and refutes the side in under 20k units; (2) no range for an input, a product, a full-width extension or a sum that may wrap; (3) the six rows packed walk in 827,151 units against a rows' sum of 128,614 (6.4 times; bound 10 times; past 16.5M before); (4) the floor. The axis suites still run one row per program (`per` = 1); packing them again is a change to the axis stream's figures, not to this cost. |
| INT-63 | Found by K8b's typeop axis suite (INT-56): the modelled exact row `letCursor/uninterp` (a `let` copy of a placeholder-sort value: the handle is copied) declines on its simplest instance. `var x: pointer = nil; let c = x; acc = acc + t + 1` returns an untrusted `sxUnknown` with `feUnsupportedExprKind` (twice), and so does the same with `ord(c == nil)` read (four times), under the original and the template relation. | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed The row's table entry (`typeaxes.letCursorShare`, `itUninterp`: `msValue`) claims the copy is exact, but no `pointer` local reaches the cursor rule: the walk declines the `pointer` value itself (likely the `nil` of a `pointer`, or the local's declaration), before the `let` is judged. Not yet probed: whether a `pointer` parameter, or a closure (`__closure`) local, reaches the row. The axis stream blocks `typeop:letCursor/uninterp` against this row (`s0016_k8b_snippets.blockedRows`) until it closes; closing it fails `tsymex_0016_k8b_axes` until the row is readmitted and the axis floor re-measured. CLOSED (2026-11-18, K8b): the row itself was never the cause. A `pointer` has no modelled value, so the `nil` that starts the local declines (`feUnsupportedExprKind`, "nil literal of an unmodelled type") before any `let`; that gap is INT-65. A closure local is the `__closure` placeholder sort, and `let c = f` over one reaches the row (`letCursorDecline` reads `holdsSharedMemory`, which admits `letCursor/uninterp`: `msValue`): a call through the copy is exact, sat and unsat (`tests/tsymex_0016_int63_closurelet.nim`, pinned on the row's cell). The axis fragment is now that shape (`let V_f = proc (x: int): int = x + t; let V_c = V_f; V_c(u)`), the row is readmitted to the typeop stream, and the typeop floor re-measured. No walker change. |
| INT-64 | Found by K8b's read-only and typeop axis suites (INT-56): a `Table` built by `toTable` over a literal of pairs declines. `let x = {t: u}.toTable; x[t] == 7` (sat at `b = 7`) returns an untrusted `sxUnknown` with `feUnsupportedStmtKind` ("for-loop over `items` with 2 loop variable(s)"), while the same table built by `initTable` and `[]=` is exact | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed `tables.toTable`'s body is `for key, val in items(pairs)`: a multi-variable `items` loop over an `openArray` of tuples, which the items/pairs arm declined (it lowered only `for x in c` and `for i, x in pairs(c)`). Walker 422 (417->422; 418-421 reserved for other W4 work): over a seq or an array whose element is a tuple of as many fields as there are variables, each element is bound to a fresh name and each variable to its field (`mkField`); each variable is checked by `lentLoopDecline` as a single one is, so a body that may write the container while a variable is read still declines. Pinned by `tests/tsymex_0016_int64_totable.nim`: the `initTable` control, `{t: u}.toTable[t] == 7` (sat, exact on typeop `letCursor/table`), an unsat target over a two-entry `toTable` table (exact), and the loop form directly over a seq and an array of tuples (sat, trusted); red at 7746d32a. The K8b fragments that avoided `toTable` (both `viewwhole` read-only rows and typeop `letCursor/table`) keep `initTable` and `[]=`: they are exact either way. Not yet probed: a `for (a, b) in items(c)` var-tuple form and a tuple element holding a seq or a string. |
| INT-65 | Found probing INT-63 (K8b's typeop axis suite, INT-56): `nil` of a placeholder sort declines. `var x: pointer = nil; t + 1 == 6 and x == nil` (sat at `a = 5`) returns an untrusted `sxUnknown` with `feUnsupportedExprKind` ("nil literal of an unmodelled type"), with or without a `let` copy of `x`, and a closure local compared with `nil` (`f != nil`) declines `ceUnsupportedHof` ("proc value compared with nil") | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed A `pointer` classifies as a placeholder sort (`itUninterp`), which has no representation, so the parser's `nil` arm (`dsl_parser` `nnkNilLit`, ref and ptr only) declines; a closure is the `__closure` placeholder, and its comparison with `nil` is refused at the call-shape layer. Red pin `tests/tsymex_0016_int65_placeholdernil.nim` (unregistered until it is green): the three shapes above. The typeop row `letCursor/uninterp` does not need either (INT-63: a closure local reaches it). Not yet probed: a `pointer` reached by `cast[pointer](addr x)`, and whether a nil handle for a placeholder sort is sound to fabricate (canonicalize's walker-history note says no zero is: `zeroValueForType` declines for `itUninterp`). CLOSED (2026-11-18, walker 434). Native (Nim 2.2.10, c and cpp alike): an uninitialised `pointer` and one set to `nil` are nil; `addr x` and a `cast[pointer]` of a non-nil `ref` are not; one address converted twice is equal and two variables' are not; an uninitialised proc variable is nil and a lambda is not; a call through a nil proc value and a dereference of a nil `ptr` end the process (SIGSEGV). Model: a `pointer` holds the `ptr`/`ref` address it was converted from (`addr`, `pointer(p)`, `cast[pointer](r)`: `nilSideCore`, now also in value position), or its own nil (`pointerNilTy`, the nil of `ptr uint8`; also the zero of an uninitialised `pointer`), and its nil test is lowered as a `ptr`'s; `refEq` compares addresses of different pointee sorts (a ground nil on either side decides it as the other side's nil test; two non-nil ones decline `heUnresolvedRef`, since a `cast` may name one location at two types). A `ptr` cast from a `pointer` declines `heUnsafeCast` (it was a `weInternalWalkerFault` when dereferenced); an integer cast to `pointer` keeps its `feUnsupportedExprKind` decline. A proc value is the routine or closure it was built from, or nil (`nilClosure`, a closure with no site: an uninitialised proc variable, a `nil` stored in one); compared with nil it is `closureEq`'s, a placeholder against a proc value declines `ceUnsupportedHof`, and a call through nil declines `ceUnsupportedHof`. The placeholder sort was not given a nil: `pointer` keeps its `__unsupported` classification (its parameter and field sites still decline). Pinned by `tests/tsymex_0016_int65_ptrnil.nim` (the three reproducer shapes, an uninitialised `pointer`, `addr` and `cast` conversions, a `pointer` formal, equal and distinct addresses, three declines, a closure's and a proc variable's nil, a nil call, the walker-434 floor), which replaces the unregistered `tsymex_0016_int65_placeholdernil.nim`; red at f89fb0c7. Blocks no axis row (the typeop row `letCursor/uninterp` is reached by a closure local, INT-63). |
| INT-66 | Found by K8b's pragma axis suite (INT-56): a routine the program declares with `{.magic.}` declines. `proc plus(x, y: int): int {.magic: "AddI".}` is `system.+` under another name, and `plus(t, u) == 5` (sat) returns an untrusted `sxUnknown` with `feUnsupportedOp` ("the compiler magic `plus` ({.magic: "AddI".}) has no symbolic model") | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed The walk models a magic where it meets the system routine's name (`binopForInfix` and the call arms dispatch on `+`, not on `implMagic`), so the magic axis's exact row `AddI` is never consulted for another name; the pragma row `routine/magic` (a `read` row: decided where the callee is resolved, `implMagic`) is reachable only through such a declaration. Red pin `tests/tsymex_0016_int66_usermagic.nim` (unregistered until green). Blocks pragma `routine/magic` in the axis stream (`s0016_k8b_snippets.blockedRows`). CLOSED (2026-11-18, walker 423): a call of a routine the program declares with a binary `{.magic.}` and no body is the infix of the system routine of the same magic and signature (`dsl_parser.userMagicRewrite`: the magic's operator from `userMagicInfix`, the system symbol found by `bindSym` and matched on `implMagic` and every formal's and the result's type, the infix typed as the call through a `borrowBaseViews` view), so the infix arm models it as it models `t + u`, overflow and narrowing included. A magic the infix arm does not model (a unary one, `AbsI`) or one no system routine of the same signature carries still declines `feUnsupportedOp`. Pinned by `tests/tsymex_0016_int66_usermagic.nim` (`AddI` sat and unsat, `LtI`, `int8` `MulI` sat and its `OverflowDefect`, the `AbsI` decline, the walker-423 floor); red at 2206eb51. The pragma row `routine/magic` is readmitted to the axis stream. |
| INT-67 | Found by K8b's pragma axis suite (INT-56): a field read through a distinct object that borrows `.` declines. With `type D {.borrow: `.`.} = distinct O`, `D(O(x: t)).x == 5` (sat at `a = 5`) returns an untrusted `sxUnknown` with `feUnsupportedExprKind` ("`.` on unsupported type distinct D(O{x:i64})") | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed The type row `type/borrow` is a `read` row (the type's classification reads it), but a field access through the distinct barrier is not lifted for a borrowed `.`. Red pin `tests/tsymex_0016_int67_borrowdot.nim` (unregistered until green). Blocks pragma `type/borrow` in the axis stream. CLOSED (2026-11-18, walker 423): Nim admits a field read through a distinct object only through a borrowed `.`, so the dot arm reads one (an `itDistinct` operand and an `nskField` field) as the base object's field read, with the operand viewed at its base type (`distinctBaseTypeNode`, `parseBorrowViewedExpr`, as a borrowed routine's argument is). Pinned by `tests/tsymex_0016_int67_borrowdot.nim` (a field of a conversion, two fields of a `let`, an unsat relation, a distinct parameter); red at 2206eb51. Not yet probed: a write through a borrowed `.` and a distinct of a `ref object`. The pragma row `type/borrow` is readmitted to the axis stream. |
| INT-68 | Found by K8b's pragma axis suite (INT-56): the foreign-routine pragma rows cannot be exact. `importc` (C `abs`), `header` (C `llabs` with its header), `nodecl` (C `labs`) and `dynlib` (`abs` from the C library) each make the call the opaque-call arm (`isBodilessForeign`): a fresh result and a `feOpaqueCallUnmodelled` path taint, so every run declines | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed Sound by design (before S8b such a call walked an empty body and could answer a false `sxUnsat`), but the rows' table entries (`importc`, `dynlib`: `read`, decided by the opaque-call arm; `header`, `nodecl`: inert beside a foreign body) are reachable only through a foreign routine, so the axis cannot exercise them exactly. `header` and `nodecl` on a Nim-bodied routine do not compile (no prototype is emitted before the call). Exact needs a modelled foreign body, e.g. a summary table for the C library routines a program imports (`abs`, `labs`, `llabs`), consulted before the opaque-call arm. The own-suite cpp rows `routine/importcpp` and `type/importcpp` meet the same arm on the cpp leg. Blocks pragma `routine/importc`, `routine/header`, `routine/nodecl`, `routine/dynlib` in the axis stream. CLOSED (2026-11-18), by design: a foreign body is not visible to the walk, so the opaque-call arm (any result, the run carrying `ubTailUnverified`) is the correct model, and no exact value model exists in general (an `importc` binds a C name, not a body the walk can read). There is no narrower exact case: nelli models no C library routine (no `memcmp`/`strlen`/`abs` summary exists), and keying one on the C name would trust a binding the walk cannot see (a program may `importc` its own `abs`). A `never` record needs a `never` cell and the four pragma rows are admitted (`read`, decided by the opaque-call arm), so the row is closed on them instead: the axis differential judges a run whose answer is the opaque arm's undefined one as exact when its witness hits natively (INT-69), and the four fragments call the foreign routine after the label (`Snippet.post`: a call before it declines the run `feOpaqueCallUnmodelled`, one after it leaves the tail `ubTailUnverified`), so `routine/importc`, `routine/header`, `routine/nodecl` and `routine/dynlib` are readmitted and exercised through the opaque arm. The own-suite cpp rows `routine/importcpp` and `type/importcpp` are unchanged. |
| INT-69 | Found by K8b's defined axis suite (INT-56): the axis differential has no outcome for a row whose modelled answer is undefined. `read/uninitialised` (a `{.noinit.}` local read before a write: `sxSat`, untrusted, `witnessUndefined` carrying the indeterminate read, `feGlobalHavoc`) and `call/opaqueBody` (an `importc` call: `feOpaqueCallUnmodelled`, `ubTailUnverified`) are decided as the model says, and `pinExactImpl` counts both declined | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | precision | closed Not a walker gap: both answers are pinned exact-as-undefined elsewhere (`pinUndefined` in `tsymex_0016_k10aa_axis`; `call/opaqueBody` in `tsymex_0016_k10b_round`). The axis figure counts only `exact` records, so the two rows stay unexercised until the differential judges a row whose model is undefined as `pinUndefined` does (the verdict untrusted, sat, carrying the row's kind; the native side not run) and records that as the row's exercise. Blocks defined `read/uninitialised` and `call/opaqueBody` in the axis stream. CLOSED (2026-11-18): `pinJudge` takes the undefined behaviours a program's modelled answer carries (`undefined`, from each row's `Snippet.undefined` via `s0016_k8a_gen.undefinedSrc`); a `sxSat` untrusted ONLY by them (the kinds within the set, and `trustedSat` once they are cleared) is the model's answer, reproduced when its witness hits natively, and recorded as `pinUndefined` records it (`pvDeclined` by the kind, with the native hit); the axis harness counts the run exact. Any other untrusted verdict, a kind outside the set, or a witness that misses natively still fails. Pinned by `tests/tsymex_0016_int69_undefinedaxis.nim` (the `{.noinit.}` read on c, the opaque body, and three refusals); red at 2206eb51. `read/uninitialised` and `call/opaqueBody` are readmitted to the defined stream (the opaque fragment calls the foreign routine after the label, `Snippet.post`). |
| INT-70 | Found by K8b's pragma axis suite (INT-56): a type section in a template a routine declares stops the compile. `template w() = (type O = object ...)` inside the SUT, with any type pragma or none (and a proc type, and a generic object), fails the build with "node has no type" (`dsl_typebridge.viewTypeImpl`, from `routeType`); `pragma_e`'s `twTemplate` relation wrapped the then-local `type/dynlib` and `type/nosinks` fragments in one | RFC-0016 K8b, the admission-axis suites (INT-56), seed 20261117 | robustness (a compile crash of user code) | closed The template's body is not semchecked where it is defined, so the type symbol its section declares has no type; the route scan (`routeScan`'s `nskType` and `nnkBracketExpr` arms) handed it to `routeType`, whose `getTypeImpl` is a hard compile error. Each fragment alone only declined (a type section in a routine is `feUnsupportedStmtKind`, unchanged); the pragma was never the trigger. Walker 423: both arms skip a type node with no type, as the `nskVar` arm's K8A-1 binding does (the expanded copy of the body, where the template is called, declares the typed symbol and is scanned), and `routeType` treats an untyped symbol or instance as unlisted instead of reading it. `routeType` was the only unguarded `getTypeImpl` the scan reaches from a template body; `routeRecFields` reads typed impls only. Pinned by `tests/tsymex_0016_int70_templatetype.nim`: an object type with no pragma and with a custom one, a proc type and a generic object in a template each compile and decline cleanly, and the K8b fragments' top-level types read in a template are exact (`type/dynlib`, `type/nosinks`); red (the file does not compile) at 2206eb51. |
| INT-76 | Found by INT-65's zero-value follow-up: a `c_longdouble` local faults the walker. `var x: c_longdouble; if x == 0.0: symexTarget("h")` returns `sxUnknown` with `weInternalWalkerFault` (`eqBV`: `a.kind == b.kind`), and so do `!=`, `<` (`cmpBV`, width mismatch), `c_longdouble(k) == 3.0` and a field of the type (`FieldDefect`); an initialised local (`var x: c_longdouble = 1.5; x + 2.0 > 3.0`) is walked as an IEEE double and returns a trusted `sxSat`, an answer it gives whatever the C target's `long double` is | RFC-0016 INT-65 follow-up (zero values), 2026-11-18 | robustness (an internal walker fault), and a trusted answer on a target-dependent type | closed The type classifies as the `__unsupported:c_longdouble` placeholder (K2c STY-06, the refused `float128` type-class row), which a parameter declines (`feUnsupportedParamType`), but a local's uninitialised declaration only tainted the path and bound nothing, so a later read met a float literal in the BV comparison arms; an initialised local bound the float64 value its initialiser computed, and an expression of the type was lowered as `float64` (its compiler alias). Not caused by INT-65: f89fb0c7 (INT-65's parent) faults identically on every shape and gives the same trusted `sxSat`. Native (Nim 2.2.10, gcc x86-64, c and cpp): C's `sizeof(long double)` is 16 where Nim's `sizeof(c_longdouble)` is 8; Nim's arithmetic casts each operand to `double` (`(NF)(x) + (NF)(0.2)`), so a sum is a double's, but a conversion stores the C value: `c_longdouble(k) == 9007199254740992.0` is false at `k = 2^53 + 1` (exact in the x87 64-bit mantissa), where a `float64`, and MSVC's `long double`, rounds to 2^53 and it holds. The value is the target's, and the float layer has no target-parametrised model, so the type declines rather than being walked as `float64`. CLOSED (2026-11-18, walker 435): every site that makes a `c_longdouble` value declines `feUnsupportedParamType`, the parameter site's kind, with a halting marker (`declineLongDouble`; `isUnsupported.unHalt`, `walkUnsupported` halts): a declared local, initialised or not (`isLongDoubleTyped` on the name, before any lowering), and any expression of the type (`parseExpr`: a conversion, a field read, arithmetic, a literal of the type). A halted path binds nothing, so no read meets a value of another sort; an object with a field of the type has no zero and declines with the same kind; a decline on no feasible path is not reached (a hint). `float` and `float32` locals are unchanged. Pinned by `tests/tsymex_0016_int76_longdouble.nim` (the reproducer, `!=`, `<`, arithmetic, the 2^53 + 1 conversion, a conversion, a field read and write, an unread local, an object used through its other field: `pinDecline` on `typeclass:float128`; an infeasible local and `float`/`float32` locals with literals: `pinExact`; the walker-435 floor); red at a604b3c2. |
| INT-71 | Found by INT-62: a `seq` local declared by a template inside the walked routine (`var x {.gensym.}: seq[int] = @[t, u]; acc = acc + x[0]`), in a module that imports `z3`, declines every read with `feGlobalRouteUnproved` and returns an untrusted `sxUnknown`. The same body written inline, or the template over a `string` local, is exact; INT-62's rows moved to a module of their own (`tests/int62_rows.nim`) are exact. | RFC-0016 INT-62 (rfc-0016-w4perf), 2026-11-18 | precision | closed The route scan of the template-expanded routine reaches the `z3` library's module-level state (`currentZ3Ctx`, softlink's function pointers) and probes its owning types' lifetime hooks; one `=destroy` holds a `while` loop and cannot be summarised, so `routeAnyValue` is opened and a read of any variable (a parameter included) declines. Which node of the template's expansion leads the scan into `z3` is not yet pinned down. Reproducer `tests/tsymex_0016_int71_gensymseqroute.nim` is red and unregistered (a pin must be registered). Closed (2026-11-18, walker 425). Instrumented end to end (every routine the route walk reads, its callees and types, every hook and route): the entry node is the type slot of the template's `IdentDefs`. A template body is bound where the template is defined, so the expansion keeps `seq[int]` as `Call(OpenSymChoice "[]" (29 overloads), seq, int)`, not the inline form's `BracketExpr(Sym seq, Sym int)`. `routeScan` read that slot as code: the call's head is no symbol, so it recursed into the choice and took every `[]` in scope at the template as a callee, `z3`'s overloads among them; from there the walk reached `z3`'s types and their `=destroy` hooks. Nothing in the template form runs that the inline form does not: the over-approximation was reading a type expression as code. Fix: `routeScan` reads an `IdentDefs` whose every name is a typed symbol of a variable, parameter, constant or temporary without its type slot; each name's symbol arm routes its resolved type (`getTypeInst`), so every hook of the declared type is still read. A name without a typed symbol (a field, an untyped template binding) keeps the slot read. Sound: a type slot is evaluated by the compiler and runs nothing at run time. Pins: (1) the template's `seq` local, the inline control and a template's `string` local exact through `pinExact` (typeop:letCursor/seq, letCursor/string; exhaustive int8 domain); (2) a template's local of a type whose `=destroy` writes a global the walk reads still declines `feGlobalRouteUnproved` naming that global; (3) the floor. |
| INT-74 | Found by INT-57's readmission: magic `Slice`'s axis fragment, `let s = ($t & "ab")[0 .. 1]; acc = acc + (s.len + ord(s[0]))`, against a literal its first byte cannot give (axis program 35 of the magic stream, `acc == 13`: the first byte is `-` or a digit, so `acc` is 47 or 50..59). The target's query is unsat, and Z3's sequence solver does not decide it: 15.5M units in 60 s on c (`sxUnknown`, the run clock), the same at 07ca792d (walker 425) and at walker 428. Under the pin settings it ran to the 900 s kill of `tsymex_0016_k8b_axes_magic_b`; since INT-57 the stall backstop ends it at about 619 s, `sxUnknown` with `beSolverUndef` naming the backstop. | RFC-0016 INT-57 (rfc-0016-w4int57), 2026-11-18 | precision | closed Not INT-57's shape: the rendering's length and order are decided (`strLenOf`, `renderCmp`), but a slice and an index of a concatenation over it go to the sequence solver. The fragment was exact before INT-57 only because its earlier stream position drew a reachable literal. Tried: facts beside the query for each registered rendering it mentions (its length is the digit chain; its first byte is `-` for a negative value, else a digit): still `sxUnknown` at 60 s (83M units), so the solver's cost is elsewhere in the slice. Untried: lowering `str.substr` / `str.at` over a concatenation whose leading part's length is known (here the rendering's, at least 1) to the part's own bytes, and the first byte of a rendering to a bit-vector formula. The axis stream blocks `magic:Slice` against this row; `tests/tsymex_0016_int57_backstop.nim` pins the decline (named, inside the backstop, never a verdict). Closed (2026-11-18, walker 431). A byte at a fixed index of a rendering, and of a concatenation, a `str.substr` with numeral bounds or an `ite` over one, lowers to a bit-vector formula (`strByteAt`, `byteAtOpt`; digit `j` is `q urem 10` over a chain of divisions by ten); a slice's length is SMT-LIB's definition over its base's length (`substrLen` in `strLenOf`); `iekStrAt` reads both. A value extended from a narrower kind (`int(a)` for an `int8` `a` reaches `$` as `sign_extend(56, a)`) is registered as that kind (`registerIntRender`), so its 8-bit rewrites apply; without that the pins stayed `sxUnknown` (10.9M and 30.5M units against a 2M budget). VALIDITY (`tests/tsymex_0016_int74_renderslice.nim`, the walker's own term via `lowerIntToStr`): Z3 proves every digit band's bytes against Nim's decimal definition for the 8- and 16-bit kinds (the 16-bit signed kind in 1.3 s); `substrLen` for free `u, i, n`; the concatenation, slice and `ite` byte rules against `str.at` for free strings at indices 0..5 (188 s); and the narrowing, per narrower kind (8/16/32, signed and unsigned), wider width and rendering signedness, plus nested extensions, a truncation, an arbitrary term, an operation over an extension and an extension from 4 bits: the recognizer narrows exactly a sign extension read signed and a zero extension read either way, and the walker's term of the value as given equals the recorded kind's term for all `x` (3.7 s). Mutation: accepting a sign extension read unsigned fails both obligations in 8 cases (`(E)` `zsSat`). The 32- and 64-bit renderings keep the walker's `str.at` (`byteAtMaxWidth = 16`; pinned, an extended 32-bit value too): a 32-bit band of seven or eight digits is `zsUnknown` at 60 s with the chain of divisions by ten (six digits 14.9 s), as it was at 120 s with a direct division by `10^k`. COSTS: before, 15.5M units in 60 s, `sxUnknown` (the backstop at about 619 s under the pin settings); after, magic `Slice`'s program 35 is exact (`sxUnsat`) in 27.5k units, 0.44 s on c, and five sibling pins (sat and unsat, over the slice, its `-`, a lone digit, a leading digit) in 1.5k to 26k units each. READMITTED: `magic:Slice` (`s0016_k8b_snippets.blockedRows` is empty); magic a-d each 64/64 exact, 32 rows exercised; axis floor magic 127 -> 128/141. `tests/tsymex_0016_int57_backstop.nim` keeps the named decline on a 32-bit slice (`sutSliceWide`). |
| INT-73 | A conversion to an alias of an anonymous tuple type (`type TE = (D, int)`, then `TE((D(v: k), 5))`) aborted the compile with `mkTupleLit: not an itTuple: itUninterp` (`types.nim(2870)`): `classifyType` read a named tuple alias (`tuple[x, y: int]`) as the tuple but not an anonymous one's, which classified `__unsupported:TE`, and the tuple constructor's `mkTupleLit` asserted an `itTuple`. Reproduced on main 7f6dca28 with no hook (a plain alias and its conversion). Found while modelling PRC-47's `sink` tuple aliases | PRC-47 (`rfc-0016-w4prc47`), 2026-11-18 | robustness (a compile abort); no verdict change elsewhere | closed the alias classifies as the tuple (`dsl_typebridge.classifyType`); a tuple constructor whose type is not read as a tuple of its arity now declines at the site (`feUnsupportedExprKind`) instead of asserting |
| INT-75 | A `for` destructuring its loop variable in parentheses (`for (a, b) in it(k)`, `for (i, x) in pairs(s)`, `for (a, b) in st` over a container of tuples) failed the compile: the typed tree holds one `nnkVarTuple` where the flat form holds a symbol per name, and the walker's `for` arm asserted a symbol (`iterVar.expectKind nnkSym`); `for i, (a, b) in pairs(st)` failed the same way on its second variable (`n[1].expectKind nnkSym`). Found by PRC-50 (`for (o, i) in` an iterator yielding a tuple) | PRC-50 (`rfc-0016-w4prc50`), 2026-11-18 | robustness (a compile abort); a user's program is never a compile error | closed closed `rfc-0016-w4prc51` (walker 432->433, 2026-11-18). In the typed tree the iterator is resolved (`items(st)`, `pairs(s)`, the user's call), and `transf.transformYield` unpacks a yielded tuple into the names of either form at its `yield`, so the walker reads `for (a, b) in X` as `for a, b in X` (the user-iterator arm, A3-S2a, already bound each name to its component). `items`/`pairs` over a `seq` or an array now destructure their element: each name its component of the element read at the step, a scalar one a copy (native: a write to a later element in the body is seen at that step; to the current one is not), any other through the S8cn lent-loop decline. Still declined by name, as their flat forms are: `mitems`/`mpairs` destructured (each name a `var` view of its component; the walk spells the loop variable as the element's typed lvalue, and a component has none). Only the destructured `mpairs` (m3) is read on C alone: a plain-Nim reproducer with no nelli import (`var st = @[(k, 2), (3, 4)]; for i, (a, b) in mpairs(st): b = a + i`) compiles on c and fails on cpp at Nim 2.2.10 ("'a_1' declared as reference but not initialized", "invalid cast of a prvalue expression of type 'int' to type 'NI&'"), a native compiler defect; the destructured `mitems` forms (m1, m2) compile on both, so PRC-51 moved them out of the `when not defined(cpp)` guard and pins their decline on c and cpp, `pairs` over a string (`seByteIterUnsupported`), a destructuring nested in a user iterator's flat form. `fieldPairs` admits no parenthesised form (native: "wrong number of variables") |
| INT-78 | An `int` component of a seq's tuple or object element was held as a Z3 Int (`heapLeafTerm`/`liftHeapValue` under `intHeapCell`, S8as/S8ax), while a `seq[int]` element, a table's 64-bit cell and a bit-vector local hold the same `int` as a bit-vector: a literal's bit-vector component went into its leaf array through `bv2int` and back into the bit-vector world through `int2bv`, the F5 shape. `{"a": x}.toTable` (walked since INT-75) made `s8cq_twice11` q10 cost 393,184,773 units (98-214 s) against 6,067,999 at d977c2f2, and `@[(1, x), (x, 2)]` with one component moved through a `seq[int]` ended `sxUnknown` (`beSolverUndef`) after 250,007,127 units (491 s) where native never hits. Found by PRC-51's twice11 reshape | PRC-51 (`rfc-0016-w4prc51`), the `s8cq_twice11` q10 reshape, 2026-11-18 | performance and precision (an undecided verdict Nim decides); no wrong verdict | closed closed `rfc-0016-w4prc51` (walker 433->437; 434-436 are taken, 2026-11-18). A seq's data array holds an `int` leaf as the bit-vector of its width, the sort `allocateSeqDataRaw` gives a `seq[int]` element, for every element type: `seqCell` on `heapLeafTerm`/`svLeafTerms`/`svWithLeaves`/`liftHeapValue`, passed by every builder and reader of a seq's leaf arrays (`allocateSeqArrs`, `seqElemAt`, `seqStoreArrs`, `constSeqArrs`, `conformSV`'s seq arm). Heaps and a table's container value keep S8as's Int cells (`tvTree`, unchanged here). The other direction moved too: a parameter the run promotes to an Int (`x: range[0..1000]`, `@[(1, int(x))]`, read back and compared) went from 936 to 209,813 units, decided both ways, which is what the same value costs through a `seq[int]` (`@[1, int(x)]`: 210,177). `s8cq_twice11` carries q10's `toTable` form (`q10t`) beside the `initTable` one. Not fixed here, seen while probing: `for p in items(@[("a", x)])` (a seq literal as the `items` operand) is a `weInternalWalkerFault` (`lowerLeafInExpr` asserts `iekVar`/`iekField`, got `iekSeqLit`), at 081b39c4 and after |
| INT-79 | A seq literal written directly as a `for` operand (`for p in items(@[("a", x)])`, `for x in @[k, 5]`) was a `weInternalWalkerFault`: the `itSeq` arm of the `for` lowering bound the operand to a temporary only when it held a call (S8cd), so the literal reached the index statement, whose container `lowerLeafInExpr` asserts is `iekVar`/`iekField` (it met `iekSeqLit`). A literal handed to a user iterator (`for x in evens(@[k, 4, 5])`) did not fault but declined (`feUnsupportedOp`): the expansion binds the formal to a copy, and the S8cn lent-loop check read the copied formal as a parameter a caller's pointer may reach. Seen by INT-78; `s8cq_twice11` q10 (`mgetOrPut(key(), 0)`) also stayed `sxUnknown` because the `mgetOrPut` model admitted only a literal or symbol key | INT-78 (`rfc-0016-w4prc51`), seen while probing the q10 reshape, 2026-11-18 | robustness (an internal walker fault where Nim iterates) and precision (an undecided verdict Nim decides); no wrong verdict | closed closed `rfc-0016-w4prc51` (walker 437->438, 2026-11-18). A seq operand that is not a variable or a field chain over one is bound to a temporary once where the loop starts, as `let s = @[...]` is (Nim evaluates `items`' argument once). A user iterator's formal bound as a copy is recorded (`ParseCtx.copiedIterFormals`) and `rootReachedByPointer`/`mayWriteRoot` read it as a fresh local (`transf.putArgInto`, paFastAsgn): only the iterator's own `addr` reaches it. `mgetOrPut` with a computed key (the value read) evaluates the key once into a marked `let`, after the receiver and before the default (Nim's order), and uses it as the key; a receiver holding a call still walks the stdlib body, and the writer arms (`+=`, `inc`, `= v` on the cell) keep the literal/symbol gate (they address the cell more than once). Declined by name, not faults: a seq of seqs (`seNestedSeqUnsupported`, as its `let` form), and a user iterator's actual computed by seq `&` (`feUnsupportedOp`; the walker has no seq `&` model anywhere, `let h = g & @[4]` declines alike) |
| INT-80 | The walker had no model of seq concatenation: system's `&` over seqs (`seq & seq`, `seq & T`, `T & seq`; `let h = g & @[4]`) reached the infix arm's catch-all and declined (`feUnsupportedOp`, an unsupported infix operator), and `add` of an `openArray` (`s.add(@[2, 3])`, `s &= t`, `b.s.add([k, 4])`) reached `iekSeqAdd` with a seq for an element and was a `weInternalWalkerFault`. String `&` (`iekStrConcat`) and a one-element `add` were modelled. INT-79 pinned the decline on an iterator's actual computed by `&` (`evens(g & @[4])`) | INT-79 (`rfc-0016-w4prc51`), the u4 decline pin, 2026-11-18 | precision (an undecided verdict Nim decides) and robustness (an in-band walker fault where Nim appends); no wrong verdict | closed closed `rfc-0016-w4prc51` (walker 438->439, 2026-11-18). `iekSeqConcat(left, right)`: length `len(left) + len(right)`, and per data array of the element (every part of a tuple or object, each at its own sort, INT-78) the array lambda `ite(i < len(left), left[i], right[i - len(left)])`, as `iekSeqSplice`'s view is built: quantifier-free (a select beta-reduces to the `ite`), and the lambda captures the operands' arrays as they are when `&` runs, so a later write to either does not show through (Nim's copy). The parser takes system's `&` with a seq result: an element operand becomes a one-element literal, each operand read where Nim reads it (`parseOperandPair`); a seq of seqs declines by name (`seNestedSeqUnsupported`), as its literal does. `add` whose actual Nim converts to an `openArray` (`isOpenArrayActual`; `&=` is a template over it) is `s := s & t` on a variable and on a field (`doSeqAddAll`); an element `add` (a seq of seqs' `p.add(@[x])`) is unchanged. Follow-up (walker 439->441, 440 taken, 2026-11-18): `sequtils.concat(a, b, ...)` over a varargs bracket is a left fold of `iekSeqConcat`, its elements read in order (`omElements`), `concat[T]()` the empty seq, an unbacked element declining by name; an argument already an array or a seq of seqs keeps the body. Self-append (`s.add(s)`, `add(s, s)`, `s &= s`) needed no change: the `s := s & s` lowering reads `s` once, so it doubles. Native: system's `add` is `let xl = x.len; setLen(x, xl + y.len); for i in 0..high(y): x[xl+i] = y[i]` with `y` a view of `s` taken before `setLen`, so within the capacity every read is an old element and `s` doubles; past the capacity `setLen` reallocates and `y` reads the freed block (Nim 2.2.10 ORC: a heap-use-after-free under ASan; with `-d:useMalloc` the first appended `int` is the allocator's free-list word and a `string` element segfaults; the default allocator and refc happen to double). The walker does not model capacity, so it reports doubling there too: a precision limit against a stdlib memory-safety hazard, not modelled |
| INT-72 | K9d-3: `tsymex_a7_rune`'s `runeOob` (`r.ord > 0x10FFFF`, `r: Rune`) is `sxUnsat` in the walker, and the native run refutes it. `Rune` is `distinct int32`, so `boundaryOf(Rune)` generates the int32 boundary points through the base type and `runeOob(Rune(2147483646))` reaches the target natively (`pinExact ... walker says sxUnsat for label("oob") but input (2147483646) hits it natively`). The walker pins a `Rune` parameter to [0, 0x10FFFF] (ADR-0017, Invariant 3), a model invariant that no native `Rune` constructor enforces; so the verdict is sound over valid runes and unsound over every int32 the type admits. Same class as the `symexAssume` gap (F-07): a domain the walker restricts and the native run does not. Open: either the Rune domain generator must be restricted to the invariant (a `boundaryOf(Rune)` overload of valid code points, which makes this pin legitimate) or the invariant must be recorded as an assumption with a gate. The suite stays unconverted until that is decided; `tsymex_a7_runes_iter` and `tsymex_m6_probeproto_strproto` take Rune parameters too | K9d-3 pinFind conversion | soundness (walker domain restriction not mirrored natively) | closed fixed in the walker (426): a free `Rune` ranges over int32, its native domain; `$r`/`toUTF8` encode 1-6 bytes up to 0x7FFFFFFF and a negative Rune as `""`, `size(r)` is modelled by the same thresholds, `Rune(n)` checks int32 (`RangeDefect`, it was a false `sxSat`), an int conversion of a Rune converts its value (`uint32(Rune(-1))` was the identity). Decoded runes stay what Nim's decoder returns (concrete literals only). ADR-0017 amended: [0, 0x10FFFF] was a model encoding, not a contract. The three Rune-parameter suites convert; K9d census 386 -> 383 |
| INT-77 | K9d-8: a float `range` parameter (`range[0.0 .. 1.0]`, `range[-1.5'f32 .. 2.5'f32]`, anonymous or named) does not compile in the walker: `parseRangeBracket` (`src/nelli/smt/dsl_typebridge.nim`) reads both bounds with `intVal` (`Error: node lacks field: intVal`), so any suite whose SUT takes one fails at macro time instead of declining. The value set Nim admits is `lo <= x and x <= hi` in the base width: the closed IEEE interval, NaN excluded, -0.0 admitted with 0.0. The bar is to model that exactly wherever the type lands (a parameter, an object field, a seq element) | K9d-8 pinFind conversion | precision | closed fixed in the walker (436): a float range (anonymous or named) is classified as its base float refined with the closed interval (`IRType.floatRange`, `withFloatRange`), asserted at allocation and at a seq element read (`rangeCondsIfNeeded`), clamped in an unread witness cell, emitted and keyed by its bounds' bits. Modelled exactly, no decline. Found converting the float family (K9d-8) |
| INT-82 | K9d-10: a ref parameter compared with a node the SUT allocates (`Node(...)`, `new`) is a false `sxSat`. `assertFreshness` (`runtime_heap.nim`) keeps a fresh address distinct from nil and from the path's live refs only, and a caller's ref parameter (or a ref reached through one) is never among them, so `p == n` holds in the model. Natively no caller's object is the one the SUT has just allocated: `p == n` is false on every input, and every target behind it (a write through `n` read back through `p`) is unreachable. `tsymex_h_verification` asserted the false verdict as intended (its section 2 comment); its two witnesses do not hit natively | K9d-10 pinFind conversion | soundness | closed fixed in the walker (440, provisional): an allocation is distinct from every object of the walk's entry state. A disjointness predicate per ref sort (`@pre_<T>`, EUF, no quantifier): the `new` arm's address is `not @pre`, and every entry-state address a query mentions is `@pre` -- a parameter's leaves and a global's entry value by name, and a `select` on an input heap (`heap_<key>`) or a parameter's seq / table backing, through stores and merges, guarded by its index being `@pre` for a Ref-keyed array (`refProvenanceRoots`, heap_model.nim, asserted from `globalRoots`). Read off the query's terms, so it is complete for every address a query can name, not only the path's live set. `tsymex_h_verification`'s `param_ctor_eq_hit` and `param_ctor_write_hit` are pinned `sxUnsat` (pinFind). A module-level ref read before any write still declines (`feGlobalReadUnmodelled`), pinned in the reproducer |
| INT-83 | K9d-10: the walker declines a `pointer` parameter and a `pointer` field of a by-value parameter (`feUnsupportedParamType`), where a `ref` or `ptr` one is modelled. `pinFind` now generates a `pointer` domain (nil and the addresses of `ref int` cells), so a verdict would be pinned natively the moment the walker decides one | K9d-10 pinFind conversion | precision | closed fixed in the walker (443, provisional; e8b48a20): Nim's `pointer` is an address of its own sort (`tPtr(pointerPointeeTy())`, `Ref_pointer`; `classifyType`), related to each typed sort by a pair of unary functions minted per sort, `@toAddr_T` and `@fromAddr_T` (heap_model.nim, the `pointer` section), with each application's round trip and nil-to-nil as ground facts (no quantifier). The casts and conversions (`cast[pointer](r)`, `pointer(q)`, a typed address passed as a `pointer`, `cast[ptr T](p)`) lower through `iekPtrCast`; a cell read through `cast[ptr T](p)` is a cell of `T`; two whole objects of different types are two addresses (`@addrKind`); an allocation is apart from a `pointer` parameter (INT-82's provenance, through the casts). A `pointer` parameter, field and element is modelled; its witness is the typed cell the model aliases it to, or a scalar cell of its own (`resolvePointer`). Named declines: a location read at two types is `heUnresolvedRef`; a `seq[pointer]` parameter is `feUnsupportedWitnessType` (its witness is not rendered). Integration with INT-65 (`rfc-0016-w4int65`, 74a5bdfe, unmerged): INT-65 holds a non-nil `pointer` as the typed ptr it was converted from, its nil as `ptr uint8` (`pointerNilTy`), and declines a non-nil cross-sort compare (`refCrossSortEq`) and `cast[ptr T]` of a `pointer` (`heUnsafeCast`); this model is a superset and wins. Conflict spots: `dsl_parser.nim` `parseNilCompare` (INT-65's `ntyPointer` arm), the `nnkNilLit` arm and the `var x: pointer` zero in `parseStmtInner` (`pointerNilTy`, dropped: a `pointer` nil is `nil_pointer`), the `nnkCast` arm (INT-65's `nilSideCore` pass-through and `cast[ptr T]`-of-`pointer` decline, replaced by `pointerCastIR`); `runtime.nim` `refEq` and `refCrossSortEq` (the pointer half goes: both sides are `Ref_pointer`; the proc-value half stays). Re-pin then in `tsymex_0016_int65_ptrnil`: `i65PointerCrossSort` (`heUnresolvedRef` decline -> exact `sxUnsat`) and `i65PointerBackCast` (`heUnsafeCast` decline -> exact, sat at a = 4); `i65PointerArith` (integer arithmetic on an address) should still decline; rerun the rest of that file. Also textual: `tsymex_0016_p6_nillit` (both re-pin the pointer nil arm; keep one, floor 443), `tsymex_0016_k2c_typeclass` (the E2 comment), `tsymex_rfc0005_s8cl_lifetime_b`'s GC_ref pin (INT-65 moved it to `cast[Cell]`) and the CR2 version pin. Found converting the ref family (K9d-10) |
| INT-81 | K9d-10: the walker's witness builds a ref cell as the static type of the position it fills (`resolveRef`, `new(result)`, `runtime.nim`), not the run-type tag the model chose. A sat verdict that needs a descendant behind a base-typed parameter (a method override, `of`, a down-conversion) is right, but its witness replays as the base type and misses the target natively; a cell shared by a base-typed and a descendant-typed position is allocated at the size of whichever is built first | K9d-10 pinFind conversion | witness fidelity (the verdict is sound) | closed fixed in the witness builder (the walk is unchanged, so no walker version bump): a witness cell is built once per model address, as the dynamic type its run-type tags name, and every position holding the address gets that one object, upcast. The snapshot writes each hierarchy cell's tags (`<cell>.@lvl<j>`; down to `<cell>.@floor`, the deepest static type of a position holding it, they are that type's chain, deeper ones the model's input tag where the walk read the level) and renders the fields its dynamic chain declares (`heapFieldOwners`, heap_model.nim); the witness tuple registers every type of its positions' hierarchies and every type a walk tested the tag against (`hierFamily`), and `resolveRef` builds the cell as the deepest registered type the tags spell (`cellDynBuild`, `buildCellAs`). A type no symbol names makes the witness lossy (`paramsFidelity`). pinFind's ref domain builds and copies a hierarchy object by reference (`objectRefDomain`, `copyCellInto`): Nim's C backend generates a broken `=copy` for a descendant of a case object (`Sup` assigned an int), which `s8bn_remainder_e`'s `CMid8` hit. `tsymex_rfc0005_s8bn_remainder_d` and `_e` are pinned (census ceiling 37 -> 35) |
| INT-84 | K9d-11a: a holey enum parameter's hole is a trusted `sxSat` witness. The walker bounds an enum by `[0, maxOrd]` (#163 W7), which for a holey enum keeps its holes as model values, so a target only a hole reaches (`e != sA and e != sB` over `Sparse = enum sA = 0, sB = 3`) is a trusted `sxSat` at ordinal 1 or 2. Natively a hole is no value of the type and no caller can pass one: no input reaches the target. `tsymex_163audit_range_domain` asserted the false verdict as a documented imprecision (`sparseHole`), and pinFind replayed the hole witness (a conversion to a holey enum does not check holes), so the pin passed vacuously until `convWitness` refused a hole | K9d-11a pinFind conversion | soundness | closed fixed in the walker (444, provisional; 3605e3b5): a holey enum's lifted `itInt` carries its declared ordinals (`IRType.enumOrds`, `classifyType`'s enum arm), and `enumHoleConds` (heap_model.nim) asserts them as one disjunction of runs. Exactly on what `runSymexImpl` allocates for the parameters (`allocInputDomain`: a scalar, its fields and elements, a builtin set's hole bits are zero); with 0 as well at a read site (a seq element, a table value, a ref cell's field: a zero-initialised slot of an enum without ordinal 0 holds 0 natively) until the walk lowers a hole it does not see made, a conversion to a holey enum (`iekConvIntWidth.ciwHoley`; Nim checks `low .. high` only) or an opaque call (`freshRetSym`, the opaque havocs; `enumHolesMade`). An assignment's range check keeps `low .. high` (`rangeCondsIfNeeded(holes = false)`). pinFind's set domain takes an enum's declared values (it built sets holding holes). Native evidence (pinned toolchain): `Sparse(k)` of a hole converts (warning `HoleEnumConv`) and of 7 raises `RangeDefect`; `cast[Sparse](2)` is ordinal 2; `var w`, `default`, `newSeq`, `setLen`, an object constructor, `new` and an array of an enum without ordinal 0 all hold 0; `for e in E` over a holey enum needs std/enumutils and yields the declared values; `succ`, `pred`, `inc` and `a .. b` do not compile. Left: a zero-initialised element or field read through a container (`newSeq[Wide](1)[0]`, `new(WRef).w`) of an enum without ordinal 0 is `sxUnsat` (the read site's `[low, high]` excludes 0; not this row's holes, and older than it). A cast to an enum and `items` over one decline. Found converting the impure family (K9d-11a) |
| INT-85 | K9d-11a: a zero-initialised slot of an enum or range without ordinal 0 is refuted at 0. `newSeq[Wide](1)[0]`, a `setLen` growth slot and `new(WRef).w` for `Wide = enum wA = 2, wB = 5` or `range[3..9]` hold 0 natively, but every read out of a container bounded the value to `[low, high]` (`rangeCondsIfNeeded` at the read site), so "it holds 0" was a false `sxUnsat`; `newSeq` and `setLen` of such a range declined (`defaultZeroTotal`) | INT-84 (left) | soundness | closed fixed in the walker (445, provisional; a3400c47): a read site (a seq element, a heap cell's field or pointee, a case object's arm field, a table value, a nested part of a compound element) asserts the declared domain only where the slot does not hold a value the program made (`readRangeConds`, heap_model.nim). `madeValueCond` reads the value term through the views the walk builds over a backing (`store`, `ite`, the constant array of `newSeq`'s zero, `setLen`'s `lambda`) to a Boolean that holds exactly when the value is a numeral: a created slot is modelled exactly as 0 already (`seqNewZeroArrs`, `new`'s zero store), so only a caller's value (a free backing, an input's constant) keeps its domain, and a caller's seq grown by `setLen` keeps it on its old slots. A `range` excluding 0 has a zero (`defaultZeroTotal`), except as a discriminator (`discHoldsZero`). The INT-82 provenance marker (`@pre_<T>`) was not needed: the value term itself tells a made slot from a caller's. Native evidence (pinned toolchain): `newSeq`, `setLen`, `new`, `default(T)`, `default` of an object, a local and an array of `Wide` and of `range[3..9]` all hold 0, and an object constructor leaving a `Wide` field out and an untouched `result` of `Wide` hold 0; for `range[3..9]` those two do not compile ("requires explicit initialization"), the others compile with `UnsafeDefault`, `UnsafeSetLen` or `ProveInit` warnings. Predates INT-84 (the reproducer is red alike at 50edafcd). Left: a float range excluding 0.0 (`readRangeConds` reads integer kinds only); `tsymex_r11_range_invariant_audit` is red on the branch from INT-84's direct `bvRangeConds` in `enumHoleConds` (not this row) |
| INT-86 | K9d-12: a discarded read through a nil reference (`discard p.n`, `discard p[]` of a nil `ref` or `ptr`) is a `sxRaised(NilAccessDefect)` claim, and a label behind it is refuted, but natively it does not fault: Nim lowers it to `(void)((*p).n);`, which the C compiler does not load, so the call returns and the label is reached. A kept read (`result = p.n`) faults natively, as the walker says. Found converting `tsymex_0016_wa_runtime`: its `lossyNil` claim, run in a child on its only nil input (`pinCrashSelf`), exited 0 | K9d-12 pinCrashSelf conversion | soundness | closed fixed in the walker (447, provisional; e0294880). Native truth (pinned toolchain, gcc and g++, c and cpp; default, `-d:release`, `-d:danger`, `--opt:none`, `--mm:refc`, `--panics:on`, `--overflowChecks:off`, `--fieldChecks:off`, `--rangeChecks:off`; `--nilChecks` is a deprecated no-op in 2.2.10): Nim never elides a read itself, it emits `discard E` as `(void)(E);`. Three classes follow. Elided under every build and every `-O` (no load, returns): `discard p.n`, `p[]`, `p.q.n`, a `var ref` parameter's `p.n`, `p.arr[1]`, `p.arr[i]` (the index check reads `i` only), `p.s`, `p.str`, `p.k`, `p.n == 0`, `p.n.float`, `p.n div 2`, a float `+`; and, only where the check is off, `p.n + 1` / `-p.n` (`overflowChecks`), `p.v` of a variant (`fieldChecks`), `p.n.int8` (`rangeChecks`), `p.s[0]` (`boundChecks`). Kept (faults under every build): a check that reads the value (`p.n + 1` checked, `p.s[0]`'s index check, a variant's field check, a range conversion), a call taking it (`discard side(p.n)`), a used value (`result = p.n`). Optimiser-dependent (faults at `-O0`, returns at `-O2`): `let _ = p.n`, an unused `let x = p.n`, `discard (p.n, 1)`, `discard p.s.len`. The fix: `deadReadOf` (dsl_parser.nim) classifies a discard's operand and a dead local's initialiser (`ParseCtx.deadLocals`, marked in `parseDeferList`: no later statement of its list names it) by `cPure`, which reads the routine's own check options (`checkedHere`, `overflowChecked`, `floatCheckedHere`). `drElided` walks nothing; `drOptimiser` tests each dereferenced pointer in order and declines on a nil one (`feUnsupportedOp`, the path goes on tainted), since `OptLevel` is only `optUnknown`; anything else is the ordinary lowering. Left: `discard p.arr[i]` through a nil `ref` with a variable index is still claimed a crash (natively only the index check runs); a regime-dependent discard (`push overflowChecks: off`) is reached only where the walker models the push (in a checked build it declines `feOverflowCheckOption`); the MSVC leg's `/Od` was not probed (the symex legs are gcc): INT-89's suite now asks it on the `fuzzer-msvc` walker leg (`msvcField`, `msvcDeref`, run in a child), pending a run. The INT-86 note's side observation does not reproduce: a module-level `try` catches a `ValueError` and an `IndexDefect` raised by a called routine on c and cpp (default and `-d:release`; a Defect is uncatchable under `--panics:on`, as designed); the run that printed past the call was this row's own discarded nil read, which does not fault. A `var` result through nil (`discard varN(nil)`: an address, natively no fault) is still claimed a crash: INT-89 |
| INT-87 | K9d-12: the walker declines a `cstring` parameter (`feUnsupportedParamType`), where a `string` one is modelled, so every `cstring` call is `sxUnknown` and pinned by nothing. `pinFind` has had a `cstring` domain since K9d-6 (the string domain minus the values with a NUL) for the day the walker takes one | K9d-12 triage (the plan's walker-decline list) | precision | closed fixed in the walker (448, provisional; 9e37524b): a `cstring` is held by value, `tCString()` (types.nim), a `(nonNil: bool, bytes: string)` tuple whose zero is nil, so every zero-initialised path is nil; a parameter's bytes are in `(\x01..\xff)*` (no NUL) and empty when nil (`allocateSym`). Modelled (`parseCStringExpr`, dsl_parser.nim): `nil` and a literal (its bytes up to the first NUL), `isNil` and `== nil` (the pointer only, no content read), `==` (content, nil equal only to nil), `len` (0 for nil), `high`, `$` (`""` for nil), `c[i]` (nil a nil dereference; `i == len` the NUL terminator; past it undefined, `depositUndefinedOob`), and a cstring passed to a callee. Declined by name (`feUnsupportedOp`): a write through a cstring, a cast to cstring, `cstring(s)` of a string the routine holds (it aliases the buffer), any conversion of a cstring to another type (its address), and a content read beside a `var` or address-holding parameter or a write the body may make (`cstrAliasHazard`: the caller's buffer may be that memory). `<`, `<=` and `cmp` decline as an address: natively they are not a content order (below). The witness renders `cstring` through `readCString`, its buffers kept alive for the run. `c[i] == 'q'` reads `str.at(bytes ++ "\x00", i)`: `seqLenCaps`' byte-test rewrite now takes a `cstring`'s bytes as a byte leaf and looks through `str.++` of byte terms (`byteBuilt`, runtime.nim), without which `s.high == 2 and s[0] == 'q'` ran out of units (unknown) where the string form decides in 6.7k. `magic:CStrToStr` is modelled in the universe; the type-class row admits `cstring` at `tcClassify` |
| INT-88 | K9d-12: two `ptr` parameters of different pointee types that the target needs at one address (`cast[pointer](a) == cast[pointer](b)` over `ptr int` and `ptr float`) are a trusted `sxSat`, which is right natively (`addr x` and `cast[ptr float](addr x)`), but the walker's witness builds one cell for each, at two addresses, so it replays without reaching the target and the pin fails. Found verifying the plan's entry for a non-nil pointer compare across types, thought closed under INT-83 (which made `pointer` an address of its own sort) | K9d-12 triage (the plan's walker-decline list) | witness fidelity (the verdict is sound) | closed fixed in the witness builder (the walk is unchanged, so no walker version bump; 6ea48e98): addresses are global across pointee sorts. The snapshot keys a typed address the run cast into the `pointer` space by its `pointer` address (`addrSpaceKey`, through INT-83's `pointerViews`), so two typed positions the model puts at one `pointer` address are one cell, owned by a `ref`, else by a position of a sort the walk read or wrote (`heapSortObserved`), else by name. The witness builds that cell once, as its owner's type, sized for the largest pointee any position holding it has (`registerPtrSize`, emitted per `ptr` sort by `emitWitnessTuple`; `cellAlloc`), and every position at another sort is a typed view of the one allocation (`cellForeignView`, `cast[ptr T](base)`), whichever is built first. Where the shared bytes cannot be rendered as the model's, the witness is recorded lossy (`feExtractionFailed`, `crossSortCellFidelity`) and the replay settles it: a `ref` holding the cell at another sort (its object is sized by its own type), the walk constraining two of its sorts (each sort's heap is a separate array, so one location may hold two values no bytes do), or a constrained sort that is not the owner's. Left: `crossPtrBoth` (`a[] == 5 and b[] > 1.0` at one address, natively unreachable) is an untrusted `sxSat`, not `sxUnsat`: the walk does not relate two sorts' heaps at one address (INT-83 declines a location read at two types only through a `pointer` cast), filed as INT-90 |
| INT-89 | K9d-12 (INT-86 probe): two discards the walker read through a nil `ref` where natively nothing is read. (1) A `var T` result naming a field of a nil `ref` (`proc varN(p: ref B): var int = p.n`) is an address, not a read: natively `varN(nil)` computes `&(*p).n` and `discard varN(nil)` drops the `(void)(*T)` read, so the call returns and the label after it is reached (pinned toolchain, c and cpp, `-O0` through `-d:danger`). The walker walked the callee's `result = p.n` as a dereference: `sxRaised(NilAccessDefect)`, the label behind it refuted. A copy of the result (`result = varN(p)`) loads it and faults natively, as the walker says. A `lent` result of the same shape declines (`feUnsupportedOp`, a by-value argument sharing a `lent` result): sound. (2) `discard p.arr[i]` through a nil `ref` with a variable index (INT-86's left item): natively only the index check runs, the walker claimed the nil access | INT-86 native probe of the discard class | soundness | closed fixed in the walker (449, provisional; 448 reserved; 40f0e09a). Native truth (pinned toolchain, gcc and g++, c and cpp; default, `-d:release`, `-d:danger`, `--opt:none`): (1) `discard varN(nil)` and `discard lentN(nil)` return; `varN(p) = 3` faults (a store). A view's address runs its own index checks under every checked build (`p.arr[i]`: `IndexDefect` out of range, nothing in range, `p` nil or not) and reads an index the check uses (`p.arr[q.n]` faults through a nil `q` at every level but `-d:danger`); a pointer the address is computed from (`p.q.n` loads `p.q`, `p.q.arr[i]`) faults through a nil `p` at `-O0` and returns at `-O2` (the call is inlined and the load is dead). (2) `discard p.arr[i]` emits `if ((NU)(i) > 2) raiseIndexError2(i, 2); (void)((*p).arr[i]);`: in range it returns, out of range (5, -1) it raises `IndexDefect`, `p` nil either way; `-d:danger` has no check and returns. An unused `let x = p.arr[i]` runs the same check, then faults at `-O0` and returns at `-O2`. The fix (dsl_parser.nim): `cPure` collects index checks (`checks`, innermost first) instead of refusing a checked index, and an array index of its own type under `rangeChecks: off` is unchecked; `indexCheckLower` spells an array's check as an `ixCheckOnly` `isIndex` over a stand-in array of the static length (one longer than 256 declines) and a seq's or string's as the element read, whose check reads the container. A discard and a dead local run their checks before the INT-86 lowering. A discarded `HiddenDeref(<view call>)` lowers the call under `ctx.viewAddrCall` (`viewCallLower`); `ensureProcRegistered` registers that callee under `#viewaddr` with `resultAddrOnly`, and its `result = <location>` (the single-assignment body, an assignment, a `return`) lowers through `viewResultLower`/`viewAddrLower`: the index checks, a nil guard that declines (`deadReadDecline`) on each pointer the address loads, never the pointer the location is offset from, and a zero result no caller reads; a nested discarded view is the same call. The remnants (450, provisional; 8c2c5e1a). Native (pinned toolchain, gcc and g++, c and cpp; default, `-d:release`, `-d:danger`): `lent` is emitted as `var` is, a pointer return (`NI* lentN(...)`, a 64-word object's `lent` too), never a copy. Through a nil `ref`, these return at every level: `discard fwdV(nil)` and `discard fwdL(nil)` (a view of a view), `discard lentN(nil)`, `noRead(varN(nil))` and `discard noReadRet(varN(nil))` (a `var` formal takes the address), `let a = addr varN(nil)`, `discard addr varN(nil)`, `discard unsafeAddr lentN(nil)`; these fault at every level: `varN(nil).inc`, `varN(nil) = 3`, `swap(varN(nil), y)`, a used `doRead(varN(nil))`, a used `lentN(nil)`; these are the optimiser's (fault at `-O0`, return at `-O2`): an unused `let x = varN(nil)` or `lentN(nil)`, `discard doRead(varN(nil))`, `noReadL(lentN(nil))`. The fix (dsl_parser.nim): `byValueWritten` takes `addrOnly` (the call is `ctx.viewAddrCall`), under which a `lent` result, and a `ref`/`ptr` formal whose address the callee takes, decide nothing, so a discarded `lent` call is the `#viewaddr` address (it declined); a `var` formal's actual that is a view call (`bareViewActuals` gives C++'s `HiddenAddr(HiddenDeref(<call>))` C's bare-call shape) lowers through `viewAddrExpr`, the address, and the S8cn write-back decline follows (it read the location and claimed a nil access); a dead local copying a view's location (`ParseCtx.deadLocals`) registers the callee under `#viewdead` (`resultDead`: `viewAddrLower` keeps the location's own pointer in the nil guard), so a nil on it declines (it was claimed). `inc`, a store, `addr` of a view call, a used `lent` and a `lent` by-value argument decline by name (`feUnsupportedOp`, `feUnsupportedStmtKind`, `heUnsafeCast`). MSVC: no local route runs `cl` (the image is a Windows container); the suite's `msvc*` forms (`discard p.n`, `discard p[]`, `discard varN(nil)`, `discard lentN(nil)`, each in a child that must return) ask it on the `fuzzer-msvc` walker leg, whose default build passes `cl` no `/O` (`/Od`). Left: the same optimiser class outside views is still claimed: `discard rd(nil)` (`rd(p: ref B): int = p.n`) and `noReadL(p.n)` (a by-value argument the callee ignores) are `sxRaised(NilAccessDefect)`, and natively fault at `-O0` and return at `-O2` (the call is inlined and the load is dead), as INT-86's dead reads do; the MSVC answer awaits a `fuzzer-msvc` run |
| INT-92 | INT-89 remnant: INT-86's optimiser class across a call. A nil read whose value a call leaves dead was claimed a crash: `discard rd(nil)` (`rd(p: ref B): int = p.n`), an unused `let x = rd(nil)`, and `noReadL(p.n)` (a by-value argument the callee never names) were each `sxRaised(NilAccessDefect)`, the label behind them refuted. Natively each faults at `-O0` and returns at `-O2`: the call is inlined and the load is dead. A nil read is C undefined behaviour; it reliably faults only when its value is live | INT-89's left item | soundness | closed fixed in the walker (452, provisional; 451 reserved; d4df3a35). Native truth (pinned toolchain, gcc and g++, c and cpp; the default build and `-d:release`), each on a nil `ref`: these fault by default and return under `-d:release`: `discard rd(p)` (expression body), `discard rdAsgn(p)` (`result = p.n`), `discard rdRet(p)` (`return p.n`), `discard rdChain(p)` (`p.q.n`), `discard rdEffect(p)` (a store, then `result = p.n`), an unused `let x = rd(p)`, `noReadL(p.n)`; these fault under both: a used `rd(p) > 0`, `discard rdUse(p)` (the body reads `result` and branches on it to a store), `discard ctl(p)` (`if p.n > 0:` a store: control dependence on an effect), `useArg(p.n)` (the formal is stored). The decision: the walker claims a nil fault only for a read whose value is live; a read it proves dead is the optimiser's and declines by name (`feUnsupportedOp`, INT-86's reason), never a claim and never unreachable; anything unproven stays live. The fix (dsl_parser.nim): a call whose value nothing reads (a discard's operand, a dead local's initialiser: `deadResultCall`) is parsed under `ctx.deadResultCallNode` (`deadResultExpr`); `ensureProcRegistered` registers its callee under `#resultdead` when `deadResultCandidate` proves the body never reads `result` (`resultReadIn`: any occurrence but an assignment's bare left-hand side, and any nested routine, counts as a read) and dereferences a `ref`/`ptr`; parsed with `resultValueDead`, its `result = E`, `return E` and expression body lower through `deadResultLower`: a pure `E` (`deadReadOf`'s `drOptimiser`) runs its index checks, declines on a nil pointer (`deadReadDecline`), and returns a zero no caller reads. In `userCallStmt`, a by-value actual whose formal the callee's body never names (`formalNeverNamed`, by name, so a capture or shadow counts as named) and that is a pure read through a `ref`/`ptr` is the same dead read; the formal gets a zero. Both require every pointer to be one the walk tests for nil (`derefsTestable`), else the ordinary lowering stands. Remaining shapes, fixed in the walker (453, provisional; b4b8016d, red a9384020). Native truth (pinned toolchain, gcc and g++, c and cpp; default and `-d:release`), nil `ref`: fault by default, return under `-d:release`: `discard rdLocal(p)` (`let v = p.n; result = v`), `discard rdLocalRet(p)` (`let v = p.n; v`), `localUnused(p)` (`let v = p.n` unused in the callee), `discard outerRd(p)` (`= rd(p)`), `discard outerRdAsgn(p)` (`result = rd(p)`), `discard outerLocal(p)` (`let v = rd(p); result = v`), an unused `let x = outerRd(p)`, `discFormal(p.n)` (`discard x`), `letFormal(p.n)` (`let y = x` unused), `discard mkR(p)` (`result.a = p.n`), `mkR2(p).b == 1` (`result.a = p.n; result.b = 1`); fault under both: `outerRd(p) > 0`, `rdLocal(p) > 0`, `discard rdLocalUse(p)` (branches on `v`), `letFormalUse(p.n)` (`y` stored), `discard mkRUse(p)` (branches on `result.a`), `mkR(p).a == 1`. The generalisation (dsl_parser.nim): one summary, composed at the call site. `onlyDeadUses` proves every use of a local or formal dead: `discard v`; `let y = v` with `y`'s uses dead in the rest of its list; `result = v` / `result.f = v` where the caller does not read that part (`ResultUse`); a by-value actual whose formal its callee uses only so (`formalDeadIn`, 3 calls deep, by name). `parseDeferList` adds a local whose later uses are all dead to `deadLocals` (`deadLocalsBound`: bound to a zero after the decline). The `#resultdead` registration carries the fields its caller reads (`#resultdead:<f>`, from `f(p).b` in `parseExpr`); `resultReadIn` no longer counts a write of a field path of `result`, nor a read of a field the caller reads; `deadResultLower` covers a dead field write (`parseAsgn`) and forwards a call into the whole dead result (`deadResultExpr`); `mayDeadRead` admits a callee whose dereference is in a routine it calls. A routine body that is a lone `let` is a one-statement list; a dead result's tail `result = (stmts; e)` is expanded as a list. Anything unproven stays live. A hook call semcheck leaves without a type (`wasMoved(x)`, a call of the generated `=wasMoved`) stopped the compile in the dead-use scan (`isViewCall` read the call node's type: "node has no type", `s8bo_nil`); a routine call's view and value are now read off its callee symbol's signature (`calleeReturnSpelling`; 9b9613c2, still 453). Left: the MSVC `/Od` answer awaits a `fuzzer-msvc` run, as INT-89's does |
| INT-90 | K9d-12: two `ptr` parameters of different pointee types at one address (`a: ptr int`, `b: ptr float`, `cast[pointer](a) == cast[pointer](b)`) share one cell's bytes, but the walk keeps a separate heap array per pointee sort and does not relate them at a shared address. `a[] == 5 and b[] > 1.0` is natively unreachable (the int 5's bits read as a float are a subnormal below 1.0), yet the walker answers an untrusted, lossy `sxSat` (INT-88's witness marks the doubly constrained cell lossy and the replay settles it) instead of `sxUnsat`. Left by INT-88 | INT-88's left gap (`crossPtrBoth`) | precision | closed fixed in the walker (454, provisional; dbe08a8a, a6030f6d, 0d272c0c): the per-sort heaps stay, and two typed views of one address are related byte-wise where the model spells both exactly (the design is at `crossSortDesyncKey`, heap_model.nim; the byte-array memory of KLEE/angr/SMACK would re-encode every heap read of every run, so the consequence of one is asserted only where two sorts meet). A view is a fixed-width integer, a float, or a flat object/tuple of those with no run-type header, laid out at the offsets the compiler gives its fields for the target (`IRType.cFieldOffsets`, `macros.getOffset`; padding bytes are no leaf, so free; an `importc` struct or a layout pragma other than `packed` leaves the offsets unknown and declines; `{.packed.}` declines at the pragma axis). A read of a view sort at an address, when another view sort is in the `pointer` space (`pointerSortsUsed`), asserts for each overlapping leaf pair that the bytes agree over the path's current heaps at that address and its image `@fromAddr_U(@toAddr_T(a))` (`crossSortLink`, `pointerMapAddr`; `fp.to_ieee_bv`, `int2bv` of an Int-sorted cell, byte ranges by `cpuEndian`; `crossSortFacts` into `globalRoots`). A write of a view leaf is spliced into every other view sort's overlapping leaves at the image address (`crossSortPropagate`), a `new`'s zero-init too (`spliceCellStore`). Every write of a path's heaps goes through one choke point (`heapPut`): a store into a shared view's leaf heap that no splice reflects, wherever it is made, desyncs the path (`@xs:desync` in `allocCounters`), as a havoc epoch does, and it emits no further fact (a `ptr`'s guarded store into a scalar field of a view object was a false `sxUnsat`); `tsymex_0016_int90_heapput_audit` pins the shape. A sort entering the space after a write of the run turns facts off (`crossSortEnter`; a late cast was a false `sxUnsat`), after any access marks the witness lossy. A pair holding a bool, an enum, an array, a ref, a string or a case object keeps INT-88's lossy, untrusted verdict. The witness: a cell held only at view sorts with no desync is the model's (`crossSortExactCell`): every view's rendered leaves are written into the shared allocation (`renderCrossSortViews`, `resolveRef`), so such a sat is trusted and pinned, a view wider than its owner or over its padding included |
| INT-93 | int6 integration: `pointer(addr x) == pointer(addr y)` with `x: int` and `y: float` locals was a trusted false `sxSat` (INT-65's `i65PointerCrossSort`, once INT-83's pointer model met it). INT-83 tags a `ref`'s whole object by its type, but an address cell (`addr x`) carried no tag and no provenance, so two sorts' cells were unrelated in the `pointer` space, and a caller's pointer could equal a callee local's address. INT-90 deliberately lets two `ptr` parameters of different sorts share an address, so a decline of cross-sort pairs is wrong (it turned INT-88 and INT-90 red) | int6 merge of INT-65 and INT-83 (`tsymex_0016_int65_ptrnil`) | soundness | closed fixed in the walker (455): the address of a `var` or `let` of the routine (not a parameter, `result`, a global, a `{.global.}` or a `for` variable: `frameSlotLocal`), and of a field of a plain object or tuple one, is an address into the local's own frame slot (`isNew.nFrame`, `nFrameOff`: 0 for the local, the compiler's `cFieldOffsets` for an object's field, the index for an anonymous tuple of non-zero-sized fields, else unknown). Its typed cell is minted under a name of its own (`frameCellName`: one name is one slot on every path, so facts about it hold run-wide): it is no object of the walk's entry state (INT-82's `allocatedNames`, `not @pre`), and converted to `pointer` (`pointerAddrOf`, `pointerFrameFacts`) its address has the frame kind (`@addrKind`, a code no `ref` whole object has), its object's number (`@addrObj`, one per local per frame descent) and its offset (`@addrOff`); two images of one object at one offset are asserted equal. So two locals' addresses differ whatever their types, a parameter's pointer never addresses a callee local, a local is no `new` object, and two addresses into one local are equal exactly at one offset (the first field is the local's own address). INT-90's cross-sort parameter aliasing is unchanged. An array element's address (`addr a[i]` of an array local) has no cell in the walk and declines by name (`feUnsupportedExprKind`, a precision gap) |
| INT-94 | `tsymex_0016_k9cg_unbacked_p_filterit` (`filterIt` over a `seq[seq[int]]` parameter, a label reachable on every path) spent the whole walk work cap (1G units, 160-260 s on c, over the Windows legs' 240 s watchdog) and returned an untrusted `sxUnknown`. The fan-out was not the loop's: every `result.add(it)` of a `seq[int]` loop variable ran PRC-47's `=dup` model, a k-unrolled copy loop over the element's (empty) `=dup`, about 12x the paths a step and a `beBudgetExhausted` taint on every path whose inner seq was longer than the unroll bound | `tsymex_0016_k9cg_unbacked_p_filterit` header; int6 D1b's measurement of the shape | precision | closed fixed in the walker (490): the `=dup` a sink position runs on a seq of plain values (`isPlainValueType`: ints, bools, floats, strings, and seqs or arrays of those, so no user hook anywhere in it) is the value copy, as the explicit `=dup(x)` call's arm already read it (RFC-0005 S8cb item 5); `dupSeqValue`'s element loop is kept for a seq that holds a hooked type, whose per-element effects it exists for. The probe is 94 searches, 4.0M units and about a second of walk, a trusted `sxSat` (before: 25,509 searches, 1G units). The walk's statement-level order is unchanged: the label past a loop is reached only once the k-unroll has built every path, so the loop's own cost is what the budget buys; PRC-46/47's hooked-type suites are unchanged. Suite: 43 s on c and 48 s on `z3-4.13.4` (compile included), from 260 s and 229 s. |

<!-- worklist:end 5.8c -->

**From the INF-05 owner audit (rows marked UNOWNED).** The rows the audit
marked OWNED-0016 were already in this document (PRC-31, PRC-32, INF-04,
PND-07, PND-08, UPS-01) and are not repeated.

<!-- worklist:begin 5.8d -->
| ID | Item | Source | Class | Owner |
|---|---|---|---|---|
| AUD-01 | `isLoose` leaves an `isIntOffset` parameter unstamped. By design (ADR-0001: `isLoose` is opt-in unsound and carries its banner on `main`); needs a "stays by design" record, not a slice | S8w | soundness, opt-in and documented; not worse than `main` | never: stays by design: `never(reason)` cell, written by K1a-test |
| AUD-02 | `acDivByZero` off with `acOverflow` on leaves the continuation unconstrained at a zero divisor. A nelli setting with no Nim counterpart (Nim's zero check rides on `overflowChecks`); a witness relying on it would trap on replay, which S8ct's child contains | S8aa | unclear (policy); not worse than `main` | closed: by structure, not by a refusal. `SymexSettings.arithChecks` was removed in K10d, so the combination (zero check off, overflow on) cannot be expressed: `emits(acDivByZero)` and `emits(acOverflow)` both read `regime == rgChecked` (`arith_regime.nim:265`), and the unchecked regime sends a zero divisor to the trap sink (`lower_expr.nim:3546`, S8aa), never an unconstrained continuation. Pinned by `d1_regime_helpers` F-3 (`emits(acDivByZero) == (regime == rgChecked)`), `tsymex_0016_checksoff`, and `tsymex_rfc0005_s8aa_remainder`. Nim has no independent switch: the C code generator emits the zero check under `overflowChecks` |
| AUD-03 | No clean no-zero type remains for the free-`retSym` guard pins; they are now `sxUnknown` on a `HashSet[string]` arm field, so the guard's coverage is weaker. No verdict defect | S8z | test-harness | closed: by structure, not a gap in a fixture. After S8z every type that allocates free without a decline of its own has a modelled zero (a `range` excluding 0 cannot be an untouched result in Nim), so no clean no-zero type exists to restore the guard pins on. The pins on the `HashSet[string]` arm field remain (`tsymex_r6_r2_zerodefault_result` T5h-4, `tsymex_rfc0005_s6b_ops`, `tsymex_rfc0005_s8l_exits`, `tsymex_rfc0005_s8i_models`); they pin the sound `sxUnknown` |
| AUD-04 | Macro-VM closure capture: a nested proc capturing a loop `var` kept one closure environment across iterations (seen as a duplicate case label). **Probed, no instance** at `main` 6cbfe8f and the channel at 67f0b622; the one known instance was fixed in S8z (`tagOrdOf` top-level). No other RFC-0016 item audits this class (AUD-06 and AUD-07 are the `let`/parameter alias guard's coverage) | S8z; coordinator probe, 2026-11-03 | unclear at audit; probed, no instance | closed |
| AUD-05 | Step 1c's equality classes are syntactic over the roots: an equality the query implies without stating it is not seen. Shown, not closed (`tsymex_rfc0005_s8aq_remainder` (4)); the uncapped steps still decide these queries | S8ai; S8aq item 4 | precision | |
| AUD-06 | The build-time VM-alias gate runs on one suite per CI leg, not the whole corpus (deliberate: about 15–18 s per compile). Carried unchanged through S8ak and S8al | S8ah, S8ak, S8al | test-harness | closed: the whole-corpus gate costs 15 to 18 s per compile, so the sampled form is the design: `symex-nightly`'s `vm-alias` job runs `scripts/vm-alias-slice.sh -n 12` over a rotating slice of the registered `tsymex_` tests, in addition to the one suite per CI leg |
| AUD-07 | A generic never instantiated in the scope's compilation unit gives the VM-alias guard an un-instantiated `getImpl()` tree | S8al | test-harness | closed: pinned by K8b's `faGeneric` family (`tests/tsymex_0016_k8b_generic_a.nim`, `tests/tsymex_0016_k8b_generic_b.nim`; the fixed programs and pins are in the second). The un-instantiated generic is the family's `uninst` dimension (a sibling generic never instantiated, or one referenced only under `when false`) and its `twUninst` relation (a second one added must leave the verdict unchanged); the generated programs cover it pairwise with every form and type argument, two fixed programs run it under every relation, and `aud07Sat`/`aud07Unsat` pin it sat and exhaustive-unsat (`family:generic:k8b/uninst/whenFalse`). Every run is exact against native |
| AUD-08 | ~~Non-integer `HashSet` elements decline~~ merged into PRC-12 | S8am | precision | merged |
| AUD-09 | A `var` global initialised by a literal is not read at its initialiser: its entry value is fresh. A deliberate sound choice (S8as item 3) | S8as | precision | never: stays by design: `never(reason)` cell, written by K1a-test |
| AUD-10 | The nil-dereference check of a lazily read operand happened where the read moved (S8ax's `orderOperands`), not where Nim checks it. The S8ax probe turned this into two blockers, both fixed: S8cq makes argument reads follow the C backend's temporaries (`nimArgTemps`; `tests/tsymex_rfc0005_s8cq_argorder.nim`), and S8cu makes a nil dereference an uncatchable crash routed through frame exits (`tests/tsymex_rfc0005_s8cu_nil.nim`, `_nil_native`, `_nil_setjmp`) | S8ax; S8be item 7; S8cq; S8cu | soundness at audit; fixed | closed by S8cq and S8cu |
| AUD-11 | S8aw's `L`-against-`indexof` link now covers native terms only; the walker no longer emits `seq.last_indexof` or `str.indexof` for `rfind`/`find`. A coverage note, no wrong verdict or decline described | S8au | precision | never: stays by design: `never(reason)` cell, written by K1a-test |

<!-- worklist:end 5.8d -->

AUD-04 and AUD-10 were the two rows whose standing against `main` the audit
could not settle. Both are closed: AUD-04 by a probe at both shas that found
no instance, AUD-10 by S8cq and S8cu.

### §5.9 From the research round (2026-11-06)

The research list's rows that §5.0-§5.8 and §8's mechanisms do not already
carry. Ids are the research list's (`docs/rfc/0016-research/MERGED-worklist.md`,
which has the evidence); each needs its three-way row before work. One id per
row, so K1's scan sees each (§8.2). W-43 is K3's; W-19 is SND-14; W-19d and
W-30 were meta-rows applied in round 2; W-57 is §10's domain rule; W-59 is
CI-A2's derive mode; W-60 is CI-B's CI-C and CI-D. A `never` row's Home names
the slice that writes its cell; until the cell lands, the slice id is its
state (§8.2).

<!-- worklist:begin 5.9 -->
| ID | Item | Home | Owner |
|---|---|---|---|
| W-08 | `nodeWritesHeap` is a fail-open denylist | K6a | closed K6a (`rfc-0016-k6a`, walker 299, 2026-11-09) |
| W-09 | the hook copy-proof defaults to "copied" | K6b | closed K6b (`rfc-0016-k6b`, walker 299, 2026-11-09) |
| W-10 | `ptrUsesStayLocal`, `routeStoresThroughDeref`, `bindsViewWhole` share the denylist shape | K6c | closed K6c (`rfc-0016-k6c`, walker 299, 2026-11-09): `routeStoresThroughDeref` is `mayWrite`; `bindsViewWhole` is an exhaustive case; `ptrUsesStayLocal` is an escape predicate sharing D-05's foreign-write facts (`foreignWriteNode`, `opaqueRoutine`), not built over `mayWrite`, because a store of the pointer to a global by name is an escape and not a write through it; it is now fail-closed (an exhaustive case, an address through a deref or returned or passed to an unwalked callee escapes), so its two misjudged shapes no longer rely on the `nnkAddr` expression gate; no SUT got a false trusted verdict from any of the three |
| W-12 | object field defaults (with W-20) | W1-f (decline), K3b (exact) | closed (2026-11-07, W1-z): W1-f found the decline premise wrong; the walker already agreed with native in every shape (see the W1-f row). (2026-11-09) K3b: the zero side reads the `typeop:fieldDefault/<kind>` rows; `wasMoved`, `reset` and `move` pinned at the bitwise zero |
| W-14 | `int` hard-coded as BV64; i386 unread | K5b (32-bit refused) | never: stays refused (REC-1, 2026-11-27): `ptrBits=32` is refused by name (`admitBuild`, `bfPtrBits`); no 32-bit CI leg |
| W-17 | `nimOldCaseObjects`/`strictCaseObjects` unread | K5a (`caseObjects` field) | closed: `nimOldCaseObjects` is read (`caseObjects`, `buildprofile.nim:208`) and a `cmOld` build has no row and is refused by name (REC-1, 2026-11-27); pinned in `tests/tsymex_0016_k5b_refusals.nim` (`caseObjects = cmOld`) |
| W-22 | `parseBool` with `len 4` hangs | K2-0 (with CRH-09) | closed K2-0 (2026-11-08) reproduces: the walk is still running after 25 s (child process, marker file shows it entered `symexFind`); pinned in `tests/tsymex_0016_k20_probes_child.nim` (CRH-08 hangs the same way). **HANG-1 (2026-11-27): not a non-terminating walk.** Run under `pinSettingsConst` the the walk walk ends at the 600 s stall backstop with `sxUnknown` (`beSolverUndef` stall + `beBudgetExhausted` maxLoopUnwind), about 11 min. The cost is Z3 time the K7 units under-charge: loop-arm prune checks over `str.to_code`/`int_to_bv`/`bvule` (toLowerAscii on a symbolic char) end `zsUnknown` after 125k units yet take 0.3 to 1.8 s each (about 0.1M units/s against the 4M units/s the walker charge is calibrated to); the paths grow about 20x per outer iteration (23 active at iteration 1). **HANG-1 closed (2026-11-27, walker 509).** The walk was not hung: sequence-theory checks (query mentions a seq term, seq theory on) ran at 4.95 us per Z3 unit against the walker's calibrated 0.254, so `walkRLimit` was under-charged 3.8x (60M budget: 59.4 s for 61.08M units, 1.03M units/s; 76 `canceled` checks at 125,000 units took 35.3 s of 39.2 s solve time; 40 sat checks 2.24 us/unit; 1870 unsat checks 0.44 us/unit). A check of that shape that spends at least `seqSearchUnitsFloor` (10,000) units is now charged `seqSearchUnitWeight` (16) times them (`ownContextCheck`), and its rlimit is held to what the walk has left over the weight, so the walk ends on `ckWalkWork` (`beBudgetExhaustedPrune`) instead of the 600 s stall. The pin runs in-process under `walkRLimit` 40M. Precision (lowering `toLowerAscii` without the `str.to_code`/`int_to_bv` bridge) remains with the STR slices, not this row. |
| W-23 | `--mm:refc` stops the compile | W1-c1b (refusal) | never: stays refused by design (D-0016-7, REC-1, 2026-11-27): `mm=refc` is refused by name (`bfMm`); pinned by `tsymex_0016_int30_refcfiber`, `tsymex_0016_k5b_refusals` |
| W-24 | `filterIt` raises `weInternalWalkerFault` | K2-0 (with CRH-09) | closed (K2-0, 2026-11-08): `filterIt` no longer raises `weInternalWalkerFault`; it is a named `feUnsupportedExprKind` decline (`nnkCommand`), pinned in `tests/tsymex_0016_k20_probes.nim`. Precision stays W-36's neighbour. int6 D1 (73e91183) reads that command as a call, so `filterIt` is walked; the row is re-pinned through `pinFind` (the sat witness `@[1]` replays natively; a never-reached label is an untrusted `sxUnknown` past the k-unroll bound, never a sat). |
| W-27 | macro `error()` sites reachable from SUTs | K2a | |
| W-50 | the build profile keyed and read | W1-c1a, K5a | closed: the build profile is keyed and read (REC-1, 2026-11-27): `buildSemantics` reads every field at `src/nelli/smt/buildprofile.nim` (mm, exceptions, backend, fwrapv, ptrBits, cpu, os, endian, caseObjects, danger, release, threads, stackTrace, lineTrace) and `admitBuild` refuses by name; pinned by `tsymex_0016_k5a_profile`, `tsymex_0016_k5a_reads`, `tsymex_0016_k5b_refusals` |
| W-51 | per-build memory pins | K5b | closed |
| W-52 | shifts and `sizeof` as host facts; symbolic `low(int) div -1` | `div -1`: W1-d1a; `sizeof`: a `never(nrPlatform)` cell, K5b | : K5b done for `sizeof` (the never cell `build:sizeof/host`); the shifts half has no cell yet |
| W-53 | INT-31 widened to every build read | K5a | closed: INT-31 is closed and every build read goes through the profile (REC-1, 2026-11-27); pinned by `tsymex_0016_k5a_reads`, `tsymex_0016_k5a_profile`, `tsymex_0016_k5b_refusals` |
| W-55 | the native-pin helper copied per file | K9a, K9b | closed: one shared copy remains (REC-1, 2026-11-27): `nativeHits` is defined only in `tests/s8cu_helpers.nim:44,52` and imported by the suites; no per-file `nativeHits` definition is left. The out-of-process `nativeRun`/`nativeHit` of the `s8ct_isolation` suites and `b11_hoststate` are subprocess runners with another signature, not copies |
| W-61 | probe agreements with no pin | W1-p, K9d-0 | closed: the probe agreements are pinned (REC-1, 2026-11-27): SND-07 `ua3_diff`, SND-12 `gc_shared`, INT-21 `ai_caught` in `tests/tsymex_0016_w1p_probes.nim` |
| W-15 | `isThreadvarSym`/`isImportedVar` read a `getImpl` failure as "no": fail closed | K2a | closed: fail-closed by construction |
| W-19b | S8cs "not covered" store routes (threads, signals, dynamic-subtype hooks, ORC cycle collector); Windows re-exec unseen macro hooks; S8cu scan misses (`mitems` instantiated under a push elsewhere, never-popped push, importer outside the graph, nelli under a user push); opaque proc with `var T` params leaves the environment unmutated | K2-0 (probe each), then fix or a `never` record | closed REC-1 (2026-11-27): every item with a SUT shape is pinned or recorded; the two without one moved to W-19d. K2-0 (2026-11-08), per item. Reproduces as walker faults (`sxUnknown`, never a wrong verdict): threads (`createThread`: `ptrPointeeTy`), dynamic-subtype `=destroy` hook and the ORC cycle collector (`coerceIntLit`, INT-11). Declines, no fault: signal handlers (`feOpaqueCallUnmodelled`), never-popped push (`feCheckOption`). Closed: opaque proc with a `var T` parameter (`feGlobalHavoc` havoc of the argument; no stale value is trusted); nelli under a user push (WA-A pins it as documented, no decline). Open: a macro-built push with a macro-built pop (SND-13, false `sxRaised`); `mitems` under a push elsewhere (INT-21 pins the in-module form only); importer outside the graph (no SUT shape found). Windows re-exec macro hooks: `skipCell`, no Windows host. Pins: `tests/tsymex_0016_k20_probes.nim`. |
| W-19d | S8cu scan misses with no pin: `mitems` instantiated under a push elsewhere (INT-21 pins the in-module form only), and an importer outside the graph (no SUT shape found yet). Split out of W-19b | K2-0 (probe each, then a pin or a `never` record) | |
| W-19c | closure unverified: S1b block/break binding, S7 `lowerInExpr` drains | K2-0 (probe), then fix | closed (K2-0, 2026-11-08): S1b nested block/break binding and for-loop labels, and S7 expression-position statement lists, `try` and argument-order drains, agree with native over their domains (`tests/tsymex_0016_k20_probes.nim`, `pinExact`). |
| W-34 | `$` of seq/array/tuple/object/set/cstring (C-05, PRC-35; needs PRC-07 for `addQuoted`) | Wave 4 | |
| W-35 | `==` on seq/array/tuple (C-08, PRC-34, HRV-53) | Wave 5 PRC-STR-a (`wip/w5-prceq`) | closed fixed in the walker (514, payload aliasing 517): a seq of atoms keeps PRC-34's quantifier-free form (`seqEqZ3`: equal lengths, element-wise `==` under a sound length bound, else the masked data arrays); an array, and a seq of any non-atom element (a seq, array, tuple, enum, `distinct` or a type with a user `==`), walk the compiler's instance of system's `==` (`isSystemRecordEq`, now also `system/comparisons.nim`), whose element `==` is the one Nim resolved, so a user's overload runs and nested seq/array/tuple elements recurse through their own instances. A `when nimvm` statement in system's seq `==` (recognised by its `seqToPtr` declaration; a user's stays the declined `Nimvm` magic row) lowers its runtime branch (`nimvmRuntimeBranch`), and system's seq `==` payload-address shortcut (`seqToPtr(x) == seqToPtr(y)`) is dropped from the walked body. A float element is IEEE (NaN unequal to itself, +0.0 equal to -0.0). The shortcut is what the walk cannot see (the seq value model keeps no payload address), so PRC-STR-a2 (517) declines by name (feUnsupportedOp, `seqAliasRisk`) every `==` whose operand type holds a seq of a non-reflexive element (a float, a user `==`, any record or enum element: only seq/array nests of non-float atoms are proved reflexive) unless an operand is a fresh value (`isFreshOperand`: a construction whose components are themselves fresh or carry no such seq, or a by-value call). That covers `s == s`, `let t = s; t == s`, a field and a local bound to it, a `lent` result against its source, a payload shared across a call boundary (`f(s, s)` into a callee's `x == y`), a tuple built from one seq twice (`(s, 1) == (s, 1)` is true natively) and a `var` or `sink` parameter. An array of floats and a seq of non-float atoms stay exact. An unbounded seq of floats keeps `seqEqMasked`'s decline |
| W-36 | formals typed by a default are unreadable: `sort`, `sorted`, `align`, `formatFloat`, `parseHex` (C-06; the `sort` compile stop of CRH-01 is gone at 83c1d304, and it now declines) | Wave 4 | |
| W-37 | `min`/`max(openArray)`, `low`/`high` on seq/array values (C-07, HRV-19) | Wave 4 | |
| W-38 | `&` with a char operand; `intToStr`; `s.add('c')` outside loops (C-04) | Wave 4 | |
| W-39 | `for i in a ..< s.len` with a non-symbol bound written in the body (A-04) | Wave 4 | |
| W-40 | iterator shapes: yield under case/for/try, `return` in an iterator, break/continue over a user iterator, closure iterators, tuple-yield of a var (A-11) | Wave 4 | |
| W-41 | `split` variants, `contains(set[char])`, `fmt`, `%`, `cmp(string)`, `count`, `binarySearch`, `mapIt`/`toSeq`, `parseFloat` (C-09, C-14) | Wave 4 | |
| W-42 | `string` element view beside the whole `vs(s[0], s)` (B-03) | Wave 4 | |
| W-44 | `Table[K, ref T]`/`seq[T]` values; Table non-string keys at zero-init (B-09, HRV-04) | Wave 4 | |
| W-45 | value-object slicing, `of` on values (natively `of` is true on a sliced value) (B-12) | Wave 4 | |
| W-46 | set by value; a set over 8 bytes passed by pointer untracked (B-10) | Wave 4 | |
| W-47 | stdlib generic objects (Option, OrderedTable, CountTable, Deque) decline by catch-all, not by allowlist (B-11, HRV-62) | K4c | closed: done (2026-11-09, K4c): the four heads are `declined` rows of the stdlib-body axis (`options.Option`, `tables.OrderedTable`, `tables.CountTable`, `deques.Deque`); any other stdlib generic object is the axis's absent case with the same kind |
| W-48 | harvested precision with no row (the HRV list in the research file) | Wave 4; many close on a probe | |
| W-49 | open PRC/INT/AUD rows after the reconciliation, evidence refreshed | Wave 4 | |
| W-62 | CI odds: mingw B5-4, the `fuzzer-msvc` pull-request trigger, R1-12/13 unpinned, `dt-bounded` orphans, witness folding across nim-z3; refc never tested is a `never` cell under D-0016-7 | CI-B, H1; the refc cell K5b | : H1 did: R1-12 pinned (`tsymex_0016_h1_runreset`; R1-13 was already pinned by `tsymex_rfc0005_r1_variantset`); `dt-bounded.sh` now passes `podman run --timeout` so conmon kills an orphaned container (HRV-94); witness folding across nim-z3 is Z3's `simplify` and `z3Version` is a cache-key segment, with the nightly `z3-4.13.4` leg as the second version (HRV-95). Never: the `fuzzer-msvc` pull-request trigger, since this repository does not use pull requests (finished branches fast-forward to main). Remaining: mingw B5-4 (needs mingw-side profiling in a CI run) and the refc cell (K5b) |
| W-63 | JIT PCRE suites `skip()` on every Linux build: a JIT build row | CI-B | closed: the Windows legs are the JIT rows (PRC-27); K2a's `skip(` census rechecks it. Evidence (CI-B, `symex-nightly` run 42458557944 at 46af70b2, leg `msvc`, pcre64.dll JIT): the nine suites that take the JIT branch ran and none skipped (`tsymex_rfc0005_s8bt_limit_langs_b` ok=2, `s8cf_jitlimit` ok=2, `s8cf_jitlimit_b` ok=1, `s8cf_jitutf` and `_b` to `_f` ok=2 each, skipped=0 and rc=0 on all nine; `jit-rows.txt` in the `nightly-msvc-merged` artifact; the gate step `W-63` fails the leg if any has ok=0 or a skip) |
| W-64 | 12 `SymexErrorKind`s with no producer, two produced only in dead arms (HRV-05) | K1 (error-kind coverage), K10d | closed done (K10d-1, walker 513): 24 kinds leave `SymexErrorKind`. Sixteen had no producer under `src/` (`ceUnsupportedCapture`, `feConvDomainExcluded`, `feConvFloatToIntUndefined`, `feFloatWidth`, `feTransparentArgNotInert`, `feTransparentResultUsed`, `geUnresolvedGeneric`, `geVtableDispatch`, `hePtrArith`, `heUnsupportedVarRef`, `seByteIndexUnsupported`, `seBytesLengthTooLarge`, `seBytesSymbolicLength`, `seParseIntPreE`, `eeRaiseUnimplemented`, `eeTryUnimplemented`). Eight more were defensive arms no program reaches: `weBreakOutsideLoop` and `seVariantFieldOnDeclinedCtor` (their halts are `weInternalWalkerFault`, a walker invariant; the IR-level break and continue tests in `tsymex_rfc0005_s1b_kinds` still reach them), `ceNotImplemented` (an anonymous closure iterator is a typed `nnkLambda`, so the parser's `nnkIteratorDef` expression arm is gone, and a closure witness leaf is refused by the type bridge, so that arm is a `weInternalWalkerFault`), `eeUninterpRefExtraction` (likewise a `weInternalWalkerFault`), `feEnumOrdinalUnresolved` (the decline stays, as `feUnsupportedExprKind`: no enum shape tried defeats `getTypeInst`), `ekZ3SolverError` (nim-z3 has no such subclass) and `ekZ3MemoryError`, `ekZ3InternalError` (collapsed into `ekZ3Error`: Z3's memory limit aborts the process or cancels the query rather than raising). `ekZ3Error` stays in `errorkind.txt` (ceiling 1): it has a producer, but no program or setting reaches it and an errorkind cell has no `never` state to record that in. Ordinals moved, and a `stkUndefined` target's key spells a `UbKind` by `ord`, hence the walker bump; persisted findings carry a kind by name, and an unknown name reads as absent. |
| W-65 | stale "STUB/defer" comments and dead boundary arms; the `caseNarrow` duplicate; `dOpaque` stubs | H1 | closed: H1 removed four catch arms and their exception types that nothing raised (`SymexRaiseUnimplementedError`, `SymexTryUnimplementedError`, `SymexClosureUnimplementedError`, `SymexRaiseOutsideHandlerError`; the error kinds stay, ordinals are cache-key stable) and corrected the stale STUB comments. H1b closed the remainder. HRV-26: traced, nothing produces `dkSpanComposite` (the classifier builds identity, affine, predicated, branching and opaque only; `compose` yields a span-composite only from one), so the kind, its constructor, its composition cells (derived and stubbed) and the `spanCompositeStubHits` tripwire were removed and the table is total over the five kinds that exist (`tsymex_g6_algebra`). HRV-32: the `case` expression arm now mines tags through the helper the statement arm uses (`lowerOfBranchLabels`, `withCaseNarrow`), walker 371, `tsymex_0016_w4h1b_caseexpr_narrow` (RED: sxUnknown by the 10-tag budget; GREEN: sxSat and sxUnsat). HRV-99: the four string-carrier boundary arms of `runSymexCaught` and `SymexRefUnresolvedError` (no raiser anywhere) were proved unreachable and removed (`tsymex_0016_w4h1b_dead_arms`); the string-carrier catches at `lowerStrArm`'s call site, the other boundary arms and the fixed-name degrade symbols are reachable defensive declines and stay |
| W-66 | close six GitHub issues for shipped work: #152 #153 #160 #161 #162 #163 | H1 | closed: H1 closed all six on 2026-11-16, each with its pin re-run green at b9d1998b. #152: `tsymex_phase15_g8_multi_param` and `tsymex_phase15_g10_smoke` (also scan-tail jobs in `symex-mingw` run 44000551627). #153: `tsymex_rfc0005_s8i_models` (RFC-0005 S8i, truncating `mod`). #160: `tz3free_probe` (RFC-0004, v0.7.0). #161: `tsymex_161_overflow_obligation`. #162: `tsymex_162_range_base_width`. #163: `tsymex_163_opaque_transparent` and the `tsymex_163rev_*` suites |
| W-67 | RFC-0002 listed but absent; issues #146/#148/#149/#150: commit or drop | H1 | closed: the decision is commit. RFC-0002 (parser normalization) shipped in v0.3.5 (`c75cfdf`; review closed with 0 findings open), so its RFC and handoff are committed as `docs/rfc/0002-parser-normalization.md` and its handoff, the `.gitignore` entries are dropped, and ADR-0030's dangling links point at them. #146, #148, #149 and #150 are closed as shipped (RFC-0002 slices N0-N3, A1-A3, C1-C2; `tsymex_phase15_N2_kindgate_audit`, `tsymex_phase15_A2b_bitwise`, `tsymex_phase15_C1_canonical_kind`, `tsymex_phase15_C2_staticparams`). The RFC's audit rows record Corey's 2026-08-14 floor and proven states at `c75cfdf` |
| W-68 | stale docs: SYMEX_PLAN status, ADR "PROPOSED" for landed ADRs, 0.9.0 known-gap text, RFC-0001 "Complete", CLAUDE.md's active RFC, 0014/0015 gates citing a pre-0.9.0 baseline, `docs/symex/README.md`'s decline catalogue (W1-z rewrites it) | H1 | closed: H1 refreshed SYMEX_PLAN's status block and its out-of-scope list, ADR-0022/0028/0029 (now accepted; their landing commits cited), ADR-0001's deferred list, `docs/symex/templates-macros.md`'s two stale limitations (`isUnsupported` taints since SND-1; `nnkIfExpr` is supported), the 0.9.0 migration note's nil-dereference line (superseded by S8cu in the same note), RFC-0001 (`Implemented`, a vocabulary word) and its handoff's reading order, CLAUDE.md's active RFC (now 0016), and the 0014/0015 gates (current recorded baseline, not `base-bbde48c`). `scripts/check-readme-kinds.sh` passes (all 39 fe*/ub* kinds named; no README kind is absent from errorkind.nim). Not audited line by line: the PHASE11/12 deferral tables, `determinism.md`'s UNSAT-caching note and `abstraction-internals.md`'s disc-promotion note (HRV-110's tail) |
| W-69 | "not green on a good day" wording in CLAUDE.md and `sweep-diff.sh` | | moved: repository wording (CLAUDE.md, scripts/sweep-diff.sh), outside this RFC; no engine cell |
| MOV-01 | the moves to RFC-0017 (N20, OQ1, CRH-03's OOM, `maxLoopUnwind`, #138, caps): record each in RFC-0017 with its id, then close here | W1-z | closed: done (2026-11-07, W1-z): recorded in `docs/rfc/0017-symex-reach.md` §7 and cited from slices M1, L1, P1 and E1 |
| STY-01 | `return` in `finally` on a raised path: c re-raises, cpp returns (A-10) | K5b (`never` cell of the build axis) | never: stays by design: `never(reason)` cell, written by K5b |
| STY-02 | Table/HashSet iteration order, hash- and build-dependent (C-13) | K4c (`never` cell of the stdlib-body axis) | never: done (2026-11-09, K4c): `stdlib:tables.Table/iterationOrder` and `stdlib:sets.HashSet/iterationOrder` are `never` rows; the declines name them |
| STY-03 | pointer order `<` (C-10, W-28) | K10a-axis (`never` cell of the definedness axis) | never: done (2026-11-09, K10a-axis): `defined:order/pointer` is a `never` row of the definedness axis; the ref/ptr comparison reads it |
| STY-04 | `owned T`, `Atomic[T]` (HRV-18) | K3a (`never` cell of the type × memory axis) | never: done (2026-11-08, K3a): `typeclass:owned` and `typeclass:atomic` are `never` rows of the type-class axis |
| STY-05 | `nextafter` (HRV-27) | K4a-table (`never` cell of the magic axis) | never: no SMT-LIB FP-theory primitive for nextafter: `never` cell `magic:nextafter` (K4a-table) |
| STY-06 | concurrency inside the SUT, sNaN payloads, float80, full Unicode case fold, symbolic-length sort (HRV-105) | K3a, K2b, K4c (one `never` cell each) | never: K3a done (2026-11-08): sNaN payloads and float80 are `never` rows (`typeclass:float/sNaNPayload`, `typeclass:float128`). K4c (2026-11-09): symbolic-length sort, concurrency and full Unicode case fold are `never` rows (`stdlib:algorithm.sort/symbolicLength`, `stdlib:typedthreads.createThread/concurrency`, `stdlib:unicode.toLower/fullCaseFold`); the sort decline names its cell, the other two have no declining site to name it (createThread is a walker fault, W-19b; toLower on a symbolic Rune did not terminate in a 900 s probe). K2c (2026-11-09): `classifyType` reads the `float128` row, so a `c_longdouble` parameter declines `feUnsupportedParamType` (it was modelled as a double) |
| STY-07 | `addr s[0]` then growth (B §1.2) | K10a-axis (`never` cell of the definedness axis) | never: done (2026-11-09, K10a-axis): `defined:grow/elemAddr` is a `never` row of the definedness axis; the stale element pointer decline reads it |
| STY-08 | Z3-version-dependent `deepUnsat` (HRV-63) | K5b (`never` cell of the build axis) | never: stays by design: `never(reason)` cell, written by K5b |
| STY-09 | the AUD-01, AUD-09 and AUD-11 records | K5b (AUD-01), K2a (AUD-09), K4c (AUD-11) | closed: the three records exist (REC-1, 2026-11-27): AUD-01 `build:setting/isLoose`, AUD-09 `build:semantics/globalLiteralEntry`, AUD-11 `stdlib:strutils.rfind/indexofLink`, each a `never` cell |

<!-- worklist:end 5.9 -->

## §6 — Slice procedure

Unchanged from RFC-0005's worker brief, with two additions from its lessons:

- **RED first, natively.** Every item is pinned RED against a native run on
  the same build before the fix, per §2.2.
- **A slice that lifts a decline runs its neighbours.** It pins the shape it
  lifts, and also the same shape with the value shared rather than copied, and
  with the evaluation order reversed, before it claims a verdict. Until §4's
  harness exists, this is the hand-run version of it.
- Report anything found and not fixed as a finding (§3.2), with its class and
  its three-way table, not as prose at the end of a slice note.
- **Fuzzer, CI and consumer intake.** Each issue the nightly fuzzer job or a
  red CI-B run opens (labelled `rfc-0016-intake`, §10, §11), and each
  consumer report, becomes an `F-NNNN` row with its three-way probe within
  the week, and is named by a cell (§8.2). Each wave's integration slice
  (W2-z, W3-z, W4-z) checks that none is older than seven days.

## §7 — Open forks

None open. `/architect` rounds 1-3 (2026-11-06) resolved every point their
lenses raised by recommendation (§8-§13; the handoff's round-1 ledger lists
each). Corey's decisions on the research round are D-0016-5 to D-0016-9:
Wave 1 as 0.9.2 after the design rounds; about twenty tracker rows plus the
generated ledger; refc refused by name; int-offset soundness owned by
RFC-0014; undefined behaviour as an outcome instead of a wrap setting.
Earlier: Decided by Corey on 2026-11-06:

- **`exit-criterion`:** the work list alone (B, D-0016-1).
- **`upstream-reports`:** file UPS-01 and UPS-03, hold UPS-02 (B, D-0016-3).
- **`fork-c-clean-replay`:** not added (B, D-0016-2).
- **`fromcache-field`:** remove the field in 0.10.0 (B, D-0016-4; INT-39).

## §8 — Closure design (`/architect` rounds 1-3, 2026-11-06)

**Why a design section was needed.** A read-and-probe of the whole walker
surface at `83c1d304` (six lenses: constructs, types × memory, magics and
stdlib, the soundness machinery and builds, reconciliation of this list, and
the test surface; reports in `docs/rfc/0016-research/`) found seven clean
false verdicts that no row here named (§5.0). They share one shape: **a clean
model at a place that is not a table.** A transparent `else:
parseExpr(operand)` (`dsl_parser.nim:10658`, `:10845`), a type id built from a
node's `repr` (`:20461`), a local pragma dropped by a loop that keeps only
`noinit` (`:19771-19792`), a build flag read only by replay and never by the
walker (`defined(nimPanics)` at `symex.nim:2343` and
`canonicalize.nim:6537`), a C-compiler fact modelled as a Nim fact
(`runtime.nim:8862-8870`, `:24500-24502`). The carrier is not the problem: the
same audit traced 23 taint mechanisms (fork, merge, call cache, unroll, prune,
halt, replay settle, cache load) and none loses taint. What is missing is
admission: §2.1 says a model is admitted by an allowlist, and in these places
nothing admitted it.

**The property this RFC lives on**, in one sentence: *every trusted definite
verdict a consumer can obtain through a public entry point (§10) has been
reproduced natively on that build row (§8.3), or its cell declines.* K9's pin
record is the evidence, K1's join is the check, and §12 item 1 is the
property measured. It first runs end-to-end in Wave 1, over the seven §5.0
cells (K1-0, §11).

Fixing the seven one at a time is the whack-a-mole RFC-0005 played. This
section replaces it with one mechanism that makes an unadmitted model
impossible to write silently, and a finish line (§12) that is a property of
that mechanism's output, not a count of rows.

### §8.1 Admission: per-axis verbs over private rows, default decline

`smt/admission.nim`, a Z3-free module above `types.nim` (its keys,
`IRTypeKind`, `MemOp`, `ArithOp`, `SymexErrorKind`, live there). Callers never
see a row; each axis exports a decision verb that returns the answer, and an
enumerator that K1 reads. Test and tracking metadata (which file pins a cell,
which RFC row it closes) never enters `src/`. One generic table type serves
every axis, so an axis is two declarations (its site enum and its rows) plus
its verb:

```nim
type
  Scope* = enum                         ## what a cell belongs to
    axConstruct, axTypeClass, axTypeOp, axPragma, axMagic, axStdlibBody,
    axBuild, axReadOnly, axDefinedness,             # admission axes
    faCallShape, faExnMemory, faGeneric             # test-side pin families
  Axis* = range[axConstruct .. axDefinedness]
  CellKey* = object                     ## identity: (scope, rendered key)
    scope*: Scope; key*: string         ## the only producer of `key` is the axis's `render`
  Admit*[P] = object                    ## a proof, constructible only in admission.nim
    ok: bool; payload: P; kind: SymexErrorKind; reason: string; cell: CellKey
  Intent* = enum iModel, iNever         ## ledger only: declined for now vs stays
  NeverReason* = enum nrTheory, nrBudget, nrPlatform, nrUnobservable, nrByDesign
  Row[S; P] = object
    case admitted: bool
    of true:  payload: P; builds: set[BuildRow]; sites: set[S]
    of false: kind: SymexErrorKind; reason: string
              intent: Intent; never: NeverReason   ## `never` read when intent == iNever
  AxisTable[K; S; P] = object
    axis: Axis; rows: Table[K, Row[S, P]]          ## array[K, …] when K is an enum

func admitted*[P](a: Admit[P]): bool
func payload*[P](a: Admit[P]): P                   ## asserts admitted
func decline*[P](a: Admit[P]): (SymexErrorKind, string)   ## the reason names $cell

# per axis: a site enum, the rows, and the verb
type MagicSite* = enum msUnsignedOps, msCallExpr, msProcRegister, msDefectScan
const magicAxis = axisTable[string, MagicSite, Empty](axMagic, …)
func admitMagic*(name: string; site: MagicSite): Admit[Empty]
func magic*(name: static string): CellKey          ## static: the row must exist
func admitTypeOp*(k: IRTypeKind; op: MemOp): Admit[CopyModel]
func admitDefinedness*(op: ArithOp; cls: OperandClass; b: BuildSemantics): Admit[Defined]
func admitPcreLib*(version: string; jit: bool): Admit[PcreEngine]  ## absent: psUnverifiedLib
iterator cells*(axis: Axis): Cell
```

(2026-11-07, W1-z) ADM-1's spike (`origin/rfc-0016-adm1` `04cd1ab7`) changed the interface
above, and the code is the reference where they differ: the decline kind is
`Option[SymexErrorKind]` (PCRE's refusal is `psUnverifiedLib`, not a
`SymexErrorKind`); an admitted row is admitted per site set and carries an
`elsewhere` kind for the other sites; the key type parameter is dropped
(`AxisTable[S, P]`, string keys), since both first consumers key on text; rows
are a `const` seq searched linearly, not a `Table`; and the per-axis verbs live
beside their payload types (`pcre_engine.admitPcreLib`,
`dsl_parser.admitVarMagic`), because those types are not importable from
`admission.nim`. `builds` is not yet on `Row`.

Rules the types carry, not the reviewer:

- **Admission is a proof the IR demands.** `Admit`'s fields are private, so
  only `admission.nim` constructs one, and the IR constructors of every
  keyed-axis node take it as an argument (`mkMagicCall(a: Admit[Empty], …)`,
  `mkParam(copy: Admit[CopyModel], …)`). A parser arm that skips the table
  does not type-check. The census (K2) is then needed only on the construct
  axis, where no table exists.

  (2026-11-09, ADM-IR) What shipped differs from the examples above, and the
  code is the reference: the type x memory-op node is
  `mkZeroValue(zero: Admit[TypeOpModel]; ty)`; the opaque-call node takes an
  `OpaqueScan` (`mkOpaqueCall(..., scan, ...)`), not an `Admit`, because the
  defect scan unions many rows (definedness and magic defect rows) and the
  scan's fields are private to `definedness.nim`, so a kind enters only through
  an admitted row; `mkMathCall(math: Admit[StdlibBody]; op, args)`;
  `mkArithBlock(proof: ArithScopeProof; stmts)`, with the proof constructible
  from an admitted pragma row, an admitted stdlib row, or the build's own
  unchecked arithmetic (`asBuild` has no row); and a magic has no node of its
  own (`mkMagicCall` was never needed: a magic lowers to ordinary nodes), so
  `lowerMagic(proof, body)` is the one helper `dispatchMagic` runs every arm
  under, with a census of `of "<magic>"` arms outside a dispatch. PCRE is the
  one axis enforced at its runtime consumer: it has no IR node (a pattern is a
  string consumed at walk time), so `admitPcreLib` gates the engine where it is
  loaded.
- **Absent is a decline.** A string-keyed axis (magics, pragmas, stdlib
  bodies) answers not-admitted with `feUnadmitted` (or the axis's own absent
  kind, `psUnverifiedLib` for PCRE) for a key it has no row for. An
  enum-keyed axis is an `array[K, …]`, so a missing key is a compile error and
  the lookup is O(1) on the walk's hot path.
- **A decline names its cell.** `reason` carries `$cell`, so a consumer's
  report names the cell §6's intake keys on.
- **Out of scope is a ledger intent, not a third answer.** A consumer does
  the same thing for "not yet" and "never": decline with a kind. `Intent` and
  `NeverReason` are for the ledger, and an `iModel` decline is open work
  (§12 item 2).
- **An exact row states its build rows.** `exact(key, rows)` with an empty
  `rows` set does not compile. Which test pins a row is not on the row: pins
  report themselves (§8.2).
- **Dispatch is generated per site.** Each axis's site enum names the places
  that consume it, each row names its sites, and
  `dispatchMagic(site: static MagicSite, …)`, a macro, expands to the `case`
  whose `else` is a decline and `error()`s at compile time on an arm with no
  row for that site or a row for that site with no arm. K4a's RED asserts each
  site member is instantiated exactly once (a `{.compileTime.}` registry).
  The first site converted is `dsl_parser.nim:11866-11892`: the
  `unsignedIntOps` lookup and the per-name switch after it, whose
  `else: discard` falls through to generic call handling today.
- **The magic axis keys on name.** Whether a magic is modelled at a site is
  the magic axis's question; whether its operands make it undefined (a
  literal `-1` divisor, a signed width) is the definedness axis's, keyed by
  `OperandClass`. One enum, one axis each.
- **`feUnadmitted` is `dcNoAnswer` until K7 lands.** The walker's
  `isUnsupported` arm continues every live path with `forkPathTainted`
  (`runtime.nim:24508-24512`) and `pathTaint(dcOmitted)` is empty
  (`types.nim:3650-3652`), so a `dcOmitted` decline there would let an
  `sxSat` through clean. `feUnadmitted` moves to `dcOmitted` only once K7's
  `halted` drops the path.

**Not axes.** Things the ledger enumerates that no engine table answers:
`SymexErrorKind` coverage (each member is the kind of some declined row or
`pinDecline`, or it is deleted) and `CapKind` coverage (each cap has a pin
that a cut run is never `trusted()`, §8.4 K7) are derived by K1 from the pin
records. **Call-site × callee shape**, **exceptions × memory** and **generic
instantiation** (nested instances, `when T is …` in an uninstantiated body,
`mixin`/`bind`, static params, distinct arguments, proc-typed formals, the
instantiation cap; `geUnresolvedGeneric`, `geInstantiationCapped`, AUD-07)
are test-side pin families (`faCallShape`, `faExnMemory`, `faGeneric`),
because the walker has no single dispatch point for them; each gets a K8b
fuzzer family.

The axes and what they absorb:

| axis | key | consumers | absorbs |
|---|---|---|---|
| magic | name | four sites: `unsignedIntOps` and the switch at `dsl_parser.nim:11866-11892`, `ensureProcRegistered`, the opaque-call defect scan (`:4152`) | `varParamMagics` (`:4254`), the four string arrays (`:4018-4030`), `unsignedIntOps` |
| type class | `NimTypeKind` × modifier (`var`, `sink`, `lent`, `owned`, `static`, `typedesc`) | `classifyType` (`dsl_typebridge.nim:1247-1520`), a chain of structural guards, not a `case` | distinct (by sym), range, enum holes, `cstring`, the `varargs[T, conv]` element conversion, `static[N]`, proc types |
| type × memory op | `array[IRTypeKind, set[MemOp]]` | `typeCopiedByValue` (`:7835`, on `NimNode`) and `holdsSharedMemory` (`:16561`, on `IRType`) through one `classifyType` normalisation, itself a row of the construct census | the S8cq by-value allowlist |
| pragma | pragma name × place (local `var`/`let`; routine and parameter; type), each list checked against Nim's `pragmas.nim` text | `localDeclGate`, the routine and type walks | the `noinit`/`global` special cases at `:19771-19792`; `union`, `packed`, `byref`/`bycopy` (today read by no `smt` module); `noalias` is a definedness `OperandClass` (C `restrict`) |
| build | `BuildSemantics` (§8.3) | `symexFind` at macro time | `verifiedLibs`' role for Z3, Nim and PCRE (`admitPcreLib`) |
| read-only | node kind and call shape proved not to write | one `mayWrite(n)` | the four parser predicates `nodeWritesHeap` (`:16574`), `routeStoresThroughDeref` (`:22429`), `ptrUsesStayLocal` (`:6546`), the hook copy-proof (`:22505`) |
| definedness | `array[ArithOp, array[OperandClass, …]]` read with the profile (§9); opaque calls answer through the magic and stdlib-body rows (defined / undefined-when / absent) | the arithmetic lowering; K10b's gate | `arithTrapConds`, `currentArithWraps` (`runtime.nim:1976`) |
| stdlib body | `(module, routine)` walked by body, with its check-option delta | the inliner | the implicit "walk any `lib/` body" |

`bindsViewWhole` (`runtime.nim:21011`) works on `IRStmt`, not `NimNode`, and
stays a separate IR-level predicate with its own fail-closed rewrite.

**Constructs are the axis that is not a `const` table.** Dispatch there is
`case n.kind` plus positional child reads. Admission is the `classOf` shape
(`types.nim:3228`, an exhaustive `case` with no `else`): every `case` over a
`NimNode` kind in `src/nelli` (the parser, and also `concolic.nim:165-200`,
`replaywire.nim:140-175`, the `symex.nim` footprint scanners,
`check_options.nim`, `vm_alias_guard.nim`) either has no `else`, or its
`else` body is a decline call. K2's census enforces it by parsing each source
file's AST at compile time; a child-shape corpus (a `getImpl` snippet per
construct row, asserting an IR with no unsupported node or a named decline)
covers the positional reads.

**Proof spike.** ADM-1 moves two existing tables onto the module with no
verdict change, and makes their consumers *take* an `Admit` rather than ask
for one (`ensureProcRegistered` for the first): `varParamMagics` (19
string-keyed entries, 16 modelled) and
`verifiedLibs` (`pcre_engine.nim:143`, record-keyed, three consumers in
`pcre_engine.nim`, whose lookup returns a payload, the engine model, and whose
absent kind is `psUnverifiedLib`). The second is why `Admit` carries a
payload and an axis-specific absent kind; if the spike finds the shape wrong,
the interface changes there, before any new table is written on it.

### §8.2 The universe ledger is an output

`tests/tsymex_0016_universe.nim` (registered in `nelli.nimble`) iterates
`cells(axis)` for every axis and family, joins them to the pin records and
the work list, and **emits** `docs/rfc/0016-universe.tsv`. Unlike `.drift`,
the TSV is committed: the test diffs its output against the committed copy,
which is how "only grows" (§12 item 5) is checked by a machine and not by
review.

- **A cell is a `CellKey`**: a scope and the rendered discriminant the code
  actually reads (an operator name, a conversion pair, a magic name, a type ×
  memory operation, a family shape). Identity has no file or line, so a
  refactor does not churn it.
- **What is enumerated:** every axis of §8.1, the three families, and the
  error-kind and cap-kind coverage derivations. Magic names are scanned from
  all of `lib/` with multi-line declarations; `TMagic` is not importable, so
  its count is a dev-image script output, not an assertion.
- **States:** `exact(rows)`, `declined(kind, reason)` (intent `iModel`: open
  work), `never(kind, NeverReason)`, and for unsat cells **exhaustive** vs
  **sampled** native evidence, printed separately. The test rejects
  `unclassified`, and on each leg an `exact` cell that claims the leg's row
  with no record from it counts as unclassified there, so it lands in the
  allowlist and ratchets out instead of passing silently.
- **Pins report themselves.** The K9 helpers write one record per pin at run
  time: test file, entry point, `CellKey`, target, domain, `exhaustive`,
  `PinVerdict` (an enum: `exact`, `declined`, `raised`, `crashed`,
  `skipped`), native result, the build segment, `rowOf`'s row, and for
  `pinCrash` the probe's own flags. Records go to `$NELLI_PIN_DIR` (default
  `tests/.pins/`, git-ignored), one file per run id, so two runs of one test
  file never clobber and two Z3 versions of one segment never merge.
  `dt-bounded.sh` forwards the variable into the container. K1 joins cells to
  records; it does not scan test text.
- **K1 runs after the pins it joins.** In CI, the shards upload their record
  directories as artifacts and a join job per leg runs the universe test over
  them. Locally, `sweep.sh` excludes the universe file from its parallel set
  and runs it last over the sweep's record directory, failing if the
  directory is empty. Each `BuildRow` with a run leg must have a record
  directory dated within seven days; a dead leg is a failure, not an absence.
- **The work list is data.** `docs/rfc-data/0016-worklist.toml` holds one
  `[[row]]` per id: `id`, `title`, `class`, `state` (`open`, `closed`,
  `merged`, `moved`, `never`, `owned:RFC-NNNN`), `cells` (rendered
  `CellKey`s), `home` (slice), and for `never` a `NeverReason`. §5's tables
  are rendered from it between markers by `scripts/render_worklist.nim`, and
  K1 fails when the rendered block is stale. K1 reads the TOML with a
  flat reader in `tests/` (arrays of tables, string and string-array fields
  only), never the markdown. A `cells` entry is validated by parsing it back
  to a real key, so a typo fails instead of silently naming nothing. The F
  ledger's rows live in the same file with `source = "F-NNNN"`.
- **What the join checks.** Every `open` row names at least one cell, against
  `tests/0016-allowlist/ids.txt`. Every `closed` row names a cell that is
  `exact` or `never`, or a registered `pin` file. Every `never` row names a
  `never` cell that exists. A row's `home` is a slice id until its cell lands.
- **What it certifies.** Single-site exactness. Combinations (a construct
  nested in another, a memory route through a call) are the fuzzer's,
  measured by the pairwise figure (§12 item 4), which K1 reads from K8b's
  cells-exercised records as a second record kind.
- **Ratchet.** Allowlists live in `tests/0016-allowlist/<scope>.txt` and
  `ids.txt`. What the test checks: every unclassified cell (or unnamed open
  id) is in its allowlist, and every allowlist entry is still unclassified (a
  stale entry fails, which forces removal). What review checks on the diff:
  an allowlist grows only in the commit that introduces its scope, by exactly
  that scope's cells. K1a's first content is the error-kind derivation (every
  member of `SymexErrorKind`, nearly all unpinned on day one), the two ADM-1
  axes, the build rows and the id list.
- **First commit proves it runs.** The slice that lands it shows it RED on
  each CI leg with a planted unclassified cell, demonstrated by run URL.
- **Skips are records.** `skipCell(magic("DivU"))` writes a `skipped` pin
  record; K2a's census fails on a bare `skip(` or an unexplained platform arm,
  against its own ratcheted allowlist.
- **Threads.** Pin records and marker capture are per thread
  (`markers.nim:70`); K9's helpers merge at exit. Running `symexFind` off the
  main thread (`parallel.nim:843` with `symexSeedPhase`, `symex.nim:990-1007`)
  is a cell of the build axis, pinned by the three isolation suites
  (`s8bp_isolation`, `s8ca_stack`, `s8ct_isolation_e`).

### §8.3 BuildProfile: one constant, read and keyed

The SUT and nelli are one binary, so most of the build is a compile-time
fact. Some of it is not: the PCRE engine is read through a dynlib call
(`pcre_engine.nim:93`) and the Z3 version at run time. So the profile is
split by *when it is known* and by *whether it is keyed*, and a new field is
keyed or not by where it lands; no field list can be forgotten:

```nim
type
  BuildSemantics* = object   ## compile time, keyed; const buildSemantics*
    checks*: set[CheckOption]; panics*: bool; mm*: MemModel; exceptions*: ExcMode
    backend*: Backend; opt*: OptLevel; fwrapv*: bool; ptrBits*: int
    cpu*: Cpu; os*: Os; endian*: Endian; caseObjects*: CaseObjMode   ## enums, not strings
  HostSemantics* = object    ## run time, keyed; read once at the first symexFind call
    pcre*: PcreEngine; z3*: Z3Version
  BuildProvenance* = object  ## rendered on findings and pin records, not keyed
    ccFamily*: CcFamily; nimVersion*, patchset*: string; assumedAbsent*: set[CFlag]
func buildSegment*(b: BuildSemantics; h: HostSemantics): string  ## fieldPairs, tagged, versioned
func rowOf*(b: BuildSemantics; h: HostSemantics; p: BuildProvenance): Option[BuildRow]
```

`rowOf` is the one projection from a build onto the rows cells claim
(Linux c, Linux cpp, Z3 5.1, Z3 4.13.4, mingw, MSVC), an exhaustive `case`
in `buildprofile.nim` with a written justification for each field it treats
as neutral: `opt` is neutral except through undefined behaviour (K10);
`release`/`danger` act only through `checks`; arc and orc agree except for
the cycle collector (a `never` cell, S8cs). Each neutrality claim is pinned
by K5b's cross-build cfg suites. `admitBuild` refuses a profile `rowOf`
cannot project, so a consumer's `-d:release --mm:arc` build either lands on a
pinned row or is refused by name; it never borrows a row's verdicts. Pin
records carry `rowOf`'s answer beside the segment, so K1 needs no map.

`buildprofile.nim` absorbs the build *reads* that exist today: `buildChecksOn`,
`buildMemModel`, `buildBackend`, `buildExceptions` (`canonicalize.nim:6549-6595`),
the `compileOption` reads in `check_options.nim:113-120`, `engine.nim:59`,
`runtime.nim:25916` and `dsl_parser.nim:18386-18998`. It does **not** change
`check_options.nim`'s model: `routineChecks` is a deviation from `defaultOn`
(`check_options.nim:104`, `:123`, `:739`), an absolute baseline, and that is
why a checks-off build carries the `feOverflowCheckOption` marker on every
routine (`dsl_parser.nim:1471-1474`). Rebasing it on the build would drop the
marker on exactly the builds W-07 describes. The C compiler version is a
run-time fact of the pin record.

**What `querySetting` cannot read is refused or produced, never guessed.**
`querySetting(compileOptions)` does not see `--passC` from the command line,
`nim.cfg` or `config.nims` (Nim routes those to `compileOptionsCmd`,
`commands.nim:862-864`; `vmops.nim:169` returns only `compileOptions`), nor
`{.localPassC.}`, nor the `-O` level. So nelli does not try to read
`-fwrapv`; it **produces** it. A consumer who wants defined signed wrap
compiles with `-d:nelliFwrapv`, and `buildprofile.nim` does
`when defined(nelliFwrapv): {.passC: "-fwrapv".}`, a global pragma that
reaches every C and C++ unit of the program, the runtime's included
(`pragmas.nim:1164-1168` → `extccomp.nim:474-475`, `:579-590`; the command is
hashed into each unit's footprint, so nimcache recompiles). `-fwrapv`
defines `+`, `-`, `*` and negation only; `low(T) div -1` and `mod -1` stay
undefined. It lands in K5a with the field, never after it. The define
is then a fact of the build, not a claim, and `fwrapv` is a semantic field.
`admitBuild` refuses it under `vcc`, which has no such flag.

Three things derive from the profile:

1. **The cache key.** `buildSegment` iterates `fieldPairs` over
   `BuildSemantics` and `HostSemantics`, under a versioned tag. (Nim's `$` on
   an object changes with any field rename or reorder.) It replaces the hand
   list at `canonicalize.nim:6558-6592` (INT-31's `|bf=` half), the `|z3=`
   segment (`:6645`) and the `defined(nimPanics)` default at `:6537`. The
   same treatment covers `SymexSettings` (`canonicalize.nim:6501-6530`): every
   field is keyed unless it is named in an explicit neutral `const`, so a new
   setting cannot be silently unkeyed.
2. **Refusals.** `admitBuild` runs the compile-time half in `symexFind`'s
   macro (an `error()` naming the field) and the host half once at the first
   call. Refused by name: `--mm:refc` (D-0016-7, from Wave 1), 32-bit `int`,
   big-endian, an unverified Z3, Nim or PCRE build, `-d:nelliFwrapv` under
   `vcc`, a profile `rowOf` cannot project, and arm64 and macOS **until a CI
   leg runs the suite there** (a compile-only leg cannot satisfy §12).
3. **On the verdict.** `Soundness.buildSegment` carries the segment, so a
   finding renders "decided on c/orc/goto/64-bit, panics off" and a cached
   verdict read under another profile is a different key, never a hit. The
   CR2 cache-key test holds one golden segment per run leg, selected by
   `when defined(cpp)` / `defined(vcc)` / the Z3 version, never by the
   segment function itself.

Every walker arm that depends on the build reads `buildSemantics`; a test
pins that `defined(nimPanics)`, `compileOption(` and `defined(release)` occur
in `src/nelli` only inside `buildprofile.nim`. W1-c1a and W1-c1b pin the
sites they reroute by name; K5a extends the pin to the rest (the
`compileOption("assertions")` reads in `dsl_parser.nim`).
`{.push.}` regions stay in the IR
as `feCheckOption` markers, with `defaultOn` as their baseline (above), not the profile;
`check_options.nim` the per-routine delta. An inlined stdlib body's push is
visible only in `implDigest`, so an `admitStdlibBody` row carries its
check-option delta or declines under a push.

**Build rows and legs.** Linux c (CI-A), Linux cpp and Z3 4.13.4 (CI-B),
mingw (symex-mingw), and **MSVC**, a shipping build no `tsymex_*` file runs
today: a `symex-msvc` job (c, vcc) joins the CI-B rotation. arm64
(`ubuntu-24.04-arm`) and macOS (`macos-14`) are refused until their own run
legs exist; INT-25 and PND-03 wait on the macOS one.

### §8.4 The mechanisms, as views of admission

| K | what | closes |
|---|---|---|
| K1 | universe test and ledger (§8.2); error-kind coverage, deleting producer-less kinds | the finish line itself; W-64 |
| K2 | dispatch census over every `case n.kind` in `src/nelli`; `typeIdOf(sym): Option[string]` as the only source of exception type ids (`none` is `eeUnknownExnType`); child-shape census corpus | W-01, W-04, W-15, W-21, W-27, W-33 |
| K3 | the type-class, type × memory-op and pragma axes (the pragma lists are hand-written: Nim has no enum of pragmas, so the guard is checked against Nim's `pragmas.nim` text) | W-02, W-12, W-20, W-43, B-04 |
| K4 | the magic axis with a lib-wide guard; a bodied magic not admitted as walked-by-body declines; the stdlib-body axis seeded from a `feStdlibBodyWalked` hint; every raise-text decline gets a `SymexErrorKind` | W-05, W-06, W-22, W-24, C-11, C-16 |
| K5 | `BuildProfile` (§8.3) | W-03, W-14, W-17, W-23, W-50, W-51, W-52, W-53, INT-31 |
| K6 | `mayWrite(n)` over the read-only axis; a walked user callee recurses with a cycle bound, an opaque one may write anything; pinned on a write-shape corpus with native runs. `ptrUsesStayLocal` (K6c) is an escape predicate sharing D-05's foreign-write facts (`foreignWriteNode`, `opaqueRoutine`) rather than built over `mayWrite`: a store of the pointer to a global by name is an escape, not a write through it. It is fail-closed (exhaustive case, no `else`) | W-08..W-10 |
| K7 | degrade discipline by type, and every cap a typed halt (below) | W-07, W-11, W-16, D-13 |
| K8 | differential fuzzer (slice D1, §4, §10), its families generated from the axes, plus metamorphic relations (§10) | the next W-01, before a consumer finds it |
| K9 | one shared native-pin helper (below) | W-54, W-55, W-56, W-57, W-61 |
| K10 | undefined behaviour as an outcome (§9) | W-05, W-06, W-07, W-13 (settle half) |

**K7, concretely.** Paths are `seq[Path]` everywhere
(`walkStmt(stmt, paths, w): seq[Path]`, `runtime.nim:23704`; `Path` is a
`ref object` private to `runtime.nim:549`), so the type is introduced at arm
exits, as a layer over the existing `degrade`/`forkPathTainted`/`taintInPlace`
vocabulary, not beside it:

```nim
type Survivors = object               ## runtime.nim, beside Degrade
  live: seq[Path]
func halted(w: var WalkCtx; kind: SymexErrorKind; msg: string;
            scope = walkSite()): Survivors        ## records, returns no paths
func surviving(ps: seq[Path]; d: Degrade): Survivors  ## fold of forkPathTainted
func continued(ps: seq[Path]; d: Degrade): Survivors  ## fold of taintInPlace
func exact(ps: seq[Path]): Survivors                  ## the walker's word; no token
```

There is no "admitted" constructor: an `Admit` is the parser's fact and
proves nothing at walk time, so the walker's untainted exit is plain
`exact`, and what keeps it honest is K2's census of `Survivors(`, `exact(`
and `Degrade(` sites, not the type alone (privacy inside a 31k-line module is
nominal). `degrade` stops being exported; `halted` holds the one sanctioned
`discard` of its token. K7b converts the `isUnsupported` arm to
`walkUnsupported(…): Survivors`; K7c brings every `walkStmt` arm to return
`Survivors`. The 20 `discard w.degrade(` code sites (19 in `runtime.nim`, 1 in
`runtime_heap.nim`) come in four shapes: an arm return, a void return in a
routing proc, a per-path drop inside a loop (all three become `halted`), and
recorded-but-continued (`runtime.nim:19172` records `weInternalWalkerFault`
and routes the raises anyway), which becomes `continued`. W-11 (`svWithRaw`
returning the old value for a composite) and W-16 (`defectExclusions` making a
Defect path unreachable with `sxUnsat` still trusted) take the same
discipline.

**Caps are halts.** Seventeen caps stop a walk early (`types.nim:5873-5918`:
`maxFrontierSize`, `maxCallDepth`, `maxHeapDepth`, `maxLoopUnwind`,
`maxRecursionDepth`, `maxFreshnessAssertions`, `maxClosureInlineCount`,
`maxInstantiationsPerProc`, `maxSplitParts`, the `maxVariantConstructor*`
pair, `maxSeqLen`, `seqQueryRLimit`, `queryTimeoutMs`, `replayTimeoutMs`; and
the consts `maxModelledInitialSize`, `maxBitSetDomain`, `termWalkMaxDepth`,
`maxDefectScanDepth`). K7a adds `CapKind` with one `halted` (or `continued`)
site per member; K1 derives cap coverage like error-kind coverage. The
soundness half stays here; only "raise the cap" moves to RFC-0017 (MOV-01).

**K9, concretely.** It grows `tests/s8cu_helpers.nim`, which already
shares `native`/`declines`/`decides` by import, instead of starting a fourth
lineage beside the 35 `nativeHits` copies and the 55 `declines` templates.
`pinExact` is built on the public `assertCoveredBy` (whose splat already runs
the walker's witness natively) plus a loop over the domain, so nothing in
`symex.nim` is exported for it:

```nim
type Domain*[T] = object
  values*: seq[T]; exhaustive*: bool
func exhaustive*[T](v: openArray[T]): Domain[T]
func sampled*[T](v: openArray[T]): Domain[T]
const boundaryInts* = sampled([low(int), low(int)+1, -1, 0, 1, 7, high(int)-1, high(int)])
macro pinExact*(fn: typed; key: CellKey; target = tLabel("hit");
                domain = boundaryInts): untyped        ## returns the SymexResult
template pinDecline*(fn: typed; key: CellKey; kind: SymexErrorKind;
                     target = tLabel("hit"))
proc pinCrash*(key: CellKey; probe: string; flags: openArray[string];
               expect: CrashExpect)
proc skipCell*(key: CellKey; why: string)
iterator pinRecords*(dir: string): PinRecord           ## the reader K1 joins on
```

Three verbs. A raise is a target, not a verb:
`pinExact(fn, key, target = tRaisedExn("ValueError"))`. `pinExact` is
differential: `sxSat` means its witness hits natively, `sxUnsat` means no
domain value hits (exhaustive or sampled by the domain), and `sxUnknown`
fails. The common test is `discard pinExact(sut, magic("DivU"))`. `kind` is
mandatory on a decline. `pinCrash` compiles a probe and runs it in a child
(the `probe()` shape of `tsymex_rfc0005_s8cu_nil_native.nim:18-40`); the
probe inherits the host's `-d:` defines (so `-d:nelliFwrapv` reaches it),
picks `--cc:vcc` under `defined(vcc)` and `--cc:gcc` otherwise, and asserts
the exit class per OS (`0xC0000094` on Windows, `SIGFPE` on POSIX for a
division trap), not merely "did not finish". Since it bypasses every public
entry point, a `pinCrash` record can evidence only a `declined` or `never`
cell. K9a lands `CellKey` and `render` in `smt/admission.nim` with an
unchecked `cellKey(scope, static string)`; each axis's introducing slice
switches its keys to the checked constructor (`magic("DivU")` is a `static`
lookup), so no Wave-1 pin is retyped wholesale later.

## §9 — Undefined behaviour is an outcome (K10)

**The problem.** Nim's checked operations define their failure as a Defect.
Its unchecked ones are plain C operators, and C leaves several of them
undefined: the compiler may assume they never happen and rewrite code around
them, including code that runs *before* them. The walker today models one
build's outcome as the semantics:

- two's-complement wrap for signed overflow under checks off
  (`runtime.nim:24500-24502`; gcc folds `v + 1 > v` away, W-07);
- an x86 trap for `low(int) mod -1` (`:8862-8870`; gcc folds a literal `-1`
  to 0, W-05; arm64 returns 0 for any divisor);
- a catchable `DivByZeroDefect` for unsigned division by zero (natively
  SIGFPE, W-06). That outcome comes from two sites: the walked `div` forks
  through the `divByZeroConds` sink (`runtime.nim:1953`, drained at
  `:19026`), and the opaque-call defect scan reads `divMagics`
  (`dsl_parser.nim:4023-4025`, consumed at `:4152`).

Replay is no evidence: a replay on the native build agrees with that build's
choice and says nothing about `-O2`, clang, MSVC or arm64.

**What is and is not undefined, on the default build too.** Unsigned
`div`/`mod` by zero (`ccgexprs.nim:676-677` emits a plain `/`) and
`INT_MIN mod -1` (`nimModInt` is a plain C `%`, `lib/nimbase.h:587`, on the
checked path as well, `ccgexprs.nim:602-614`) are undefined with every check
on. Float to int out of range is the same class. **Shifts are not:** Nim's
codegen masks the count in C (`ccgexprs.nim:665-667`,
`<< (NU)(count & (width - 1))`) on every target and compiler, so
`shiftCountBV` (`runtime.nim:6213-6220`) is exact and is a *defined* row of
the table, pinned to that codegen line. (The research report's B-08 called it
a hardware mask; round 2 corrected it.)

### §9.1 Design

The CBMC / Frama-C RTE / Alive2 treatment, expressed in this engine's
existing vocabulary:

1. **The definedness axis** (§8.1): `(op, operand class)` read with the
   profile, three answers: *defined* (exact, including wrap where the
   profile defines it: unsigned arithmetic always, the masked shift always,
   signed add/sub/mul under a declared `-d:nelliFwrapv`), *Defect* (Nim's
   checked operation: the existing raise fork), *undefined*. The default
   build is a row of the table, and the table is written out in the ledger,
   not in prose. `arithTrapConds` is retired: it is a hardware-specific
   definite outcome.
2. **Each unchecked op forks on its definedness condition**, using the
   predicates the walker already has (`addNoOverflow` and its siblings,
   `runtime.nim:8478-8492`). The defined side continues exactly, with `¬cond`
   in its `pc` (not in `defectSurvivorPc`, which makes a callee uncacheable,
   `:23618`). The undefined side is decided **eagerly, at the op**, against
   the path condition there, with the check the loop arms use
   (`checkCapped(pathRoots(p, [cond]))` under `loopPruneRLimit`,
   `:15724-15737`):
   - **unsat:** `logPrune(p, [cond])` inside the current call's prune window,
     and the side is dropped. A call-cache summary is then reused only where
     the fact still holds (`pruneFactsSince` `:18124`, `pruneFactsHold`).
     Deciding at the boundary instead would put the fact outside the callee's
     window (`pruneMark`, `:23365`) and the clause would be dead.
   - **sat or unknown:** the side becomes a terminal path that leaves through
     the crash channel, never `routeRaise`, whose handler search would let a
     bare `except:`, an `except DivByZeroDefect:` or a `finally` consume it
     (`:25742-25823`). The channel is `haltUndefined`, a sibling of
     `crashRaise` (`:25899-25947`) with no setjmp arm, no `defectExclusions`
     check, and a `degrade` halt with the op's `UbKind` (`dcOmitted`, run
     coordinate `{scIncomplete}`) in place of a finding.

   This sink is ungated, like `arithTrapConds` (`:19091-19113`). Where a
   Defect fork already covers the condition (checks on), the op is *Defect*,
   not undefined, and there is one fork, not two. The cost is one capped check
   per unchecked op on a reachable path; W1-d1a's RED records paths and solver
   units on a fixed SUT set against 0.9.1.
3. **A trusted `sxSat` needs the whole run defined, not only its prefix.**
   C's undefined behaviour is not sequenced, and the walk stops at the first
   label hit (`shouldStop`, `runtime.nim:17308-17318`), so it never sees what
   follows. The gate is a scan, transitive over the entry's walked callees
   (`parsed.procs`, `symex.nim:4461`), for any op whose definedness row is
   *undefined* on this profile. An opaque call answers through its own row on
   the magic and stdlib-body axes (*defined*, *undefined when …*, or absent,
   which is "may be undefined"); a blanket "opaque means may be undefined"
   would mark nearly every `sxSat` whose tail reaches `echo` or `$`. The scan
   is `scanOpaqueDefects` (`dsl_parser.nim:4093-4170`) parameterised, with
   three branches flipped: foreign code with no row answers "may be
   undefined" (today "raises nothing", `:4165-4166`), float-source
   conversions are included (`:4132`), and overflow magics read the owner's
   check options as floats already do (`:4147-4154`). When the gate is on,
   the winner is checked by **a second walk from the entry** under the
   witness's choices in concrete-follow mode (`wmFollowConcrete`, built at
   `runtime.nim:29882-29894`; there is no resume-from-label), ignoring
   `shouldStop`, to a routine exit with `concretelyInfeasible` (`:19793`)
   true for every undefined side. A decline, a budget (`beBudgetExhausted`,
   `:20952`) or an undecided side counts as undefined, and so does a lossy
   witness (`wfLossy`) that cannot be followed. The second walk needs the
   model's pins, not the rendered value, so a lossy witness whose pins cover
   every choice is followed like any other; only a missing pin makes it
   undefined. `symexFindAllWitnesses` runs one walk per
   finding. K10b flips trust broadly and is a *round*.
4. **The verdict carries it, and replay cannot lift it.** Undefined
   behaviour rides the soundness machinery the way taint does: each kind is a
   `SymexErrorKind` member (`ubUnsignedDivZero`, `ubIntMinModMinusOne`,
   `ubSignedOverflow`, `ubFloatToIntRange`, `ubIndeterminateRead`, declared
   together and contiguous, `UbKind* = range[ubUnsignedDivZero ..
   ubIndeterminateRead]`); the `Degrade` token carries `ub: set[UbKind]`
   derived from its kind; `Path` carries `undefined: set[UbKind]`, joined by
   every carrier that joins `taint` (fork, merge, call cache, unroll, cache
   load; the S1 lattice test's carrier pin covers it). `Soundness` gains
   `witnessUndefined: set[UbKind]`, *derived* from the winner's
   `path.undefined` at settle as `pathTaint` is (`runtime.nim:24236`), plus
   the whole-run gate's answer. It is cached as the sixth field of codec
   version 4, a decimal integer of any length (`decodeSoundness` reads one
   character per field today, `symex.nim:355-357`, and a five-member set
   needs two), pinned by `ord(high(UbKind)) - ord(low(UbKind)) < 30`;
   `runDependence` becomes the optional seventh. `trustedSat`
   (`soundness.nim:162-169`) and `hostRunnable` both require it empty: a
   native replay that reaches the label cannot make the verdict `trusted()`,
   and neither `symexForAll` (`symex.nim:1121`) nor `assertCoveredBy` runs
   such a witness in the host. `cacheable` is unchanged. The rendered field
   says "undefined behaviour: <kinds>"; no separate hint kind. `SymexFinding`
   projects it as `FindingUndefined`, the way `gaps` is projected.
5. **Undefined behaviour is a target, not a status.** `stkUndefined`
   (`tUndefined(kinds: set[UbKind] = all)`), beside `stkNilAccess`
   (`types.nim:1862`). `UbKind`, not "class": class is the lattice's word.
   `sxSat` comes with a witness; `sxUnsat` means none of the *listed* kinds is
   reachable, never "no undefined behaviour", and `describeTarget`
   (`symex.nim:216`) renders the list. The result gains
   `undefined*: seq[UndefinedFinding[T]]` (kind, source anchor, witness), so
   `UndefinedFinding`, `FindingUndefined` and `undefined` rhyme; an undefined
   behaviour reached under any other target is listed there, not in
   `diagnostics`, which is typed for raised Defects. A halt under another
   target names `tUndefined` as the next query. No `SymexStatusKind` member is
   added; `SymexTargetKind` grows, which breaks every `case` on it without
   `else`: in-tree, `replayInScope` (`symex.nim:2343`), `wireTarget`/
   `unwireTarget` (`:2923-2943`) and the `bindSym` splices (`:3630`,
   `:3980-4024`, `:4212`, `:4246`); outside, any consumer's, which the 0.9.2
   note tells to add an `else` arm now.
6. **Replay does not run a `tUndefined` witness** (refused by target kind).
   `assertCoveredBy` never executes one in the host; its splat catches
   `Defect` regardless (W-26). `symexForAll` does not seed one unless asked.
7. **The native pin is UBSan**: `-fsanitize=undefined
   -fno-sanitize-recover`, gcc/clang, Linux (CI-A). MSVC has no UBSan and
   mingw's is unsupported, so the Windows legs carry declared
   `never(nrPlatform)` cells for these rows; the unsigned-zero-divisor crash
   pin asserts the exit class per OS (`SIGFPE` on POSIX, `0xC0000094` on
   Windows).
8. **`arithChecks` is removed in 0.10.0** (with `fromCache`, INT-39; both
   `{.deprecated.}` in 0.9.2 with the migration path in the message (2026-11-07, W1-z): Nim 2.2 rejects `{.deprecated: "msg".}` on an object field, so both fields carry the bare pragma and the path forward is in the doc comment and `docs/migration/0.9.2.md`): the
   checks are a fact of the build, and Nim's answer is the build's alone
   (with `optOverflowCheck` on, `div`/`mod` get the zero check and
   `nimDivInt`'s `low(T) / -1` check, `ccgexprs.nim:595-617`; with it off,
   plain C operators). Until then, from W1-d2: one predicate,
   `buildWraps = coOverflow notin buildSemantics.checks`, feeds every reader
   that decides wrap (`currentArithWraps` `runtime.nim:28471`, `wrapScan`
   `:28722`, `offsetExact` `:28883`), so the lowering and the Z3Int
   promotion cannot disagree (the #161 contradiction); `defaultSymexSettings`
   derives `arithChecks` from the build, so only an explicit opt-out
   disagrees; an explicit disagreement is warned by `warnIncoherentSettings`
   (`symex.nim:3532`, given the profile) and taints every path it touches
   with `feCheckOption`. A decline, not a refusal, so 0.9.2 breaks no caller
   that sets it. The `;ac=` cache segment (`canonicalize.nim:6513`) stays
   until K10d.

**Float to int out of range** moves to the halt. Today it is a tainted fresh
symbol (`feConvFloatToIntUndefined`, `dcFreshSymbol`,
`runtime_floats.nim:230`); under the time-travel rule a fresh symbol is not
sound for a trusted `sxUnsat` either. The sweep-diff records the precision
change.

**`{.noinit.}` is not a halt.** A read of a `{.noinit.}` variable is an
indeterminate value, and the walker already models it soundly as havoc
(`runtime.nim:9226-9240`), so an `sxUnsat` stays trusted. The defect is that
replay *confirmed* a witness that needed garbage memory (W-13). The fix is
item 4's field, per path from Wave 1: the read is observed where
`unwrittenKind` returns `feGlobalHavoc` for a `noinitReadPrefix` part
(`runtime.nim:9283-9293`, consumed at `observeRecvPart` `:20086-20096` and the
other `unwrittenIn` sites), not at the allocation (`noinitValue`, which runs
for `var x {.noinit.}: int; x = 5` too); it adds `ubIndeterminateRead` to that
path's `undefined`. Its native pin is MemorySanitizer or valgrind, since UBSan
does not detect it.

**Wave 1 (0.9.2) ships the fail-closed half** before the table exists (§11
W1-d1a-c, W1-d2, W1-d3): the zero side of an unsigned divisor and the
`INT_MIN mod -1` side halt through `haltUndefined` (K7's `halted` does not
exist yet; the nonzero side stays exact); a checks-off signed op declines on
both routes (the push marker and the setting); the per-path `{.noinit.}`
field. **Known gap in 0.9.2**, listed in its migration note: an undefined op
*after* the label does not yet untrust an `sxSat` (item 3 is K10b). *Closed
2026-11-09 by K10b (walker 301): `SymexSettings.wholeRunDefinedness`, on by
default, runs the second walk under the witness's model pins; the kinds it is
not shown defined in join `witnessUndefined`, `ubTailUnverified` for the
unanswerable ones (decline, budget, a lossy witness whose pins are incomplete, a body the scan cannot
read).* K10 in 0.10.0 restores the defined side of signed arithmetic under
`-d:nelliFwrapv` and adds the target.

## §10 — The oracle is part of the universe

Every `exact` cell is measured against native execution, so the native side
has to be right too.

- **Boundary values.** Integer domains include `{low, low+1, -1, 0, 1, 7,
  high-1, high}` (K9's `boundaryInts`). W-05 and W-07 live at `low(int)` and
  `high(int)`, which a `0..7` domain never reaches.
- **Witness-directed.** The native side always runs the walker's own `sxSat`
  witness, whatever the domain. An `sxUnsat` cell is `exact` only on an
  exhaustive domain; otherwise it is `sampled`. The fuzzer's own domains
  (§4.2) are exhaustive by construction; `sampled` comes from K9 pins.
- **The declared domain is the enumerated domain.** `symexAssume` is a no-op
  natively (`engine/markers.nim:127`); the harness enumerates exactly the
  domain the walker was told, or the generator emits the guard as a real
  early return.
- **Capture window.** Marker capture is per thread (`markers.nim:70`). The
  harness asserts the SUT starts no thread and runs each point in a fresh
  scope, so hooks fire inside the capture window.
- **Sanitized native rows.** A native run that executes undefined behaviour
  is not evidence (§9). The fuzzer's native build row includes
  `-fsanitize=undefined,address`; a cell goes `exact` only on a
  sanitizer-clean native run.
- **`exact` pins run on resource limits only.** `queryTimeoutMs` is wall
  clock (`canonicalize.nim:6498`), so a pin under it can flake to a decline;
  K9's `pinExact` sets rlimit budgets and no timeout.
- **Witness rendering has an oracle.** Per `IRTypeKind`: render, parse,
  compare with the witness, including NaN, −0.0, embedded NUL and shared
  `ref` cells (`runtime.nim:30854-30930`).
- **A second oracle where cheap.** For generated SUTs with no `importc` or
  pointer arithmetic, the Nim VM (`nim e`) gives a third column: walker
  against the Nim language versus Nim against the C backend. Every Tier-0
  row in §5.0 is a desugaring bug of the first kind.
- **Public entry points.** K1 refuses an `exact` cell whose pin record does
  not come from one of the six: `symexFind`, `symexFindAllWitnesses`,
  `symexForAll`, `assertCoveredBy`, the concolic path, or a cache hit
  (`loadSymexVerdict`, `symex.nim:4260-4390`), whose model is its key.
- **Metamorphic relations.** Semantics-preserving rewrites must leave the
  verdict unchanged: dead code under a provably false guard, commutative
  reorder, extract-to-proc, wrap-in-template, `let` ↔ `var` where unwritten,
  and the §6 neighbour shapes (shared vs copied, reversed evaluation order).
  It needs no native oracle and aims at the Tier-0 desugaring class directly
  (Le, Afshari and Su's EMI); K8b generates them per family.
- **Cost is measured.** Each pin record carries the walk's paths and solver
  units, and each sweep summary its wall time, so §12 item 7 is a figure.
- **Families from the axes.** The fuzzer's families iterate `cells(axis)`
  (every exact row with its shapes and build rows), so coverage means "row
  exercised on its build rows", not a hand list. `tfuzzconcolicmismatch` and
  `annotationViolations` (INT-33) are a second findings source; INT-33's
  reader is a K8a dependency.
- **Triage has a sink.** The nightly job uploads `findings/<date>.tsv` and
  the shrunk `.nim` files as an artifact and opens or updates one issue per
  new shape hash, labelled `rfc-0016-intake`. It also checks out the last
  release tag and fills the release column of the three-way row itself, and
  writes a dated heartbeat into the artifact. Each wave's integration slice
  checks that no `rfc-0016-intake` issue is older than seven days without an
  F row, and that the heartbeat is under seven days old (§6, §11).

## §11 — Slices and order

Each row is a slice within about three modules; a row marked *round* flips
verdicts broadly and is gated by a pinned sweep baseline from a worktree at
its base sha (`sweep.sh` + `sweep-diff.sh`), not by its own tests. Every new
test file a slice adds is registered in `nelli.nimble`'s `test` task in the
same slice; otherwise symex-mingw's derived corpus (`derive-ci-suites.ps1:18-19`)
never sees it.

**Walker versions.** Every slice that changes a verdict bumps
`symexWalkerVersion` (`canonicalize.nim:251`), updates the CR2 pin
(`tsymex_phase15_CR2_cachekey.nim:1103`, an `==` today) and adds a `>= N`
floor in its own test file, so no intermediate sha serves a cache written by
an earlier one. The integration slice of each release records the final
number.

**Releases.** Wave 1 ships as 0.9.2. Waves 2 and 3 ship together as 0.10.0
(`feUnadmitted`, the K3/K4/K7b verdict flips, the `buildSegment` cold start
and the removal of `arithChecks` are breaks). Wave 4 ships in 0.10.x patches,
except that a *round* slice ships in a minor.

**Wave 1 — 0.9.2: the seven clean false verdicts, plus W-20, W-21, W-26,
W-31 and W-33.** The order is forced by what each row needs:

1. **INF-05** first, then the three 0.9.1 baselines cut from a worktree at the
   `v0.9.1` tag (c, `-b cpp`, `-i z3-4.13.4`), uploaded as release assets of
   `v0.9.1` and named in `tests/0016-baselines.txt`; every later gate diffs
   against them, and §12 item 5 reads them without depending on a host.
2. **K9a**, so every RED below is a pin with a record.
3. **W1-c3** (a Defect witness can then be reported without killing the
   host), **W1-a**, **W1-c1a**, **W1-c1b**, **W1-c2**.
4. **W1-p**, **W1-b**, **W1-e**, **W1-g**, then **W1-f** after its one-time
   probe (which of a compile stop or a silent zero is today's behaviour
   decides its RED).
5. **W1-d1a**, **W1-d1b**, **W1-d1c**, **W1-d3**, then **W1-d2**, a round.
6. **K1-0**, the property end to end on the seven cells; **W1-m** at any
   point after INF-05; **W1-z** last.

In parallel, each in its own worktree: **ADM-1** (merged to `main` after the
0.9.2 tag, so it ships in 0.10.0) and **CI-A1** (provisioning only, no gate).

Every pin goes through a public entry point and runs its witness natively,
through K9a. Each new decline names its `SymexErrorKind` in the RED, and its
message points at a section of `docs/symex/README.md`, not at an RFC id.

| id | scope | modules | RED test (default build: c, orc, goto, checks on, unless stated) | size |
|---|---|---|---|---|
| INF-05 | Z3 4.13.4 tooling: `scripts/Containerfile.z3-4.13.4`; `-i <image>` on `dt-bounded.sh` and `sweep.sh`; `dt-bounded.sh` forwards `-e NELLI_PIN_DIR`; `tests/.pins/` git-ignored (RFC-0005's 4.13.4 sweep ran off an unversioned scratchpad script) | `scripts/` (3 files), `.gitignore` | `sweep.sh -i z3-4.13.4` on one file: its log names Z3 4.13.4; a pin run with `NELLI_PIN_DIR` set leaves its record on the host | xs-s |
| K9a | `pinExact`, `pinDecline`, `pinCrash`, `skipCell`, `Domain`, `boundaryInts`, the record writer and `pinRecords` (§8.4); `smt/admission.nim` with `Scope`, `CellKey`, `render` and the unchecked `cellKey`; the record's build segment rendered from `defined()` arms until W1-c1a swaps in the const | `tests/s8cu_helpers.nim`, `smt/admission.nim` (new) | a planted wrong `exact` pin fails; a `pinCrash` whose child exits 0 fails; each record read back through `pinRecords` round-trips every field | s |
| W1-c3 | `assertCoveredBy` splat catches `Defect` (W-26); every later in-host Defect witness needs it | `symex.nim:4080-4117` | `symexTarget("hit"); discard v + 1` with a `high(int)` witness: reported, host alive (today the process dies); on a panics-off build only (W1-c2 covers panics) | xs |
| W1-a | `typeIdOf` through `canonicalExnTypeSym` (`:1488`); W-01, W-33 | `dsl_parser.nim` (:20444, :20461) | `try: (if k==3: raise newException(ValueError,"x")) except ValueError as e: symexTarget("h")`: `tLabel("h")` `sxSat` (today `sxUnsat`), native hit at 3; `tRaisedExn("ValueError")` `sxUnsat` (today `sxRaised`). `let e = newException(ValueError,"x"); raise e` is `sxRaised ValueError`; `raise ex` with `ex: ref Exception` a parameter declines `eeUnknownExnType` | s |
| W1-c1a | `buildprofile.nim`: `BuildSemantics` (the Wave-1 fields: checks, panics, mm, exceptions, backend), `buildSegment`, absorbing `buildChecksOn`, `buildMemModel`, `buildBackend`, `buildExceptions` (`canonicalize.nim:6549-6595`) and the `compileOption` reads of `check_options.nim:113-120` (its `defaultOn` model unchanged, §8.3) | `buildprofile.nim` (new), `canonicalize.nim`, `check_options.nim` | the moved reads occur only in `buildprofile.nim`; `buildSegment` equals the old `\|bf=` text on each leg; no verdict change (sweep-diff empty) | s |
| W1-c1b | reroute the remaining Wave-1 reads (`symex.nim:2343`, `engine.nim:59`, `runtime.nim:25916`, the `defined(nimPanics)` default at `canonicalize.nim:6537`); refc refused by name (D-0016-7). The `dsl_parser.nim` assertion reads (`:18386-18998`) go to K5a | `symex.nim`, `engine.nim`, `runtime.nim` | `defined(nimPanics)` occurs only in `buildprofile.nim`; a `--mm:refc` compile of a `symexFind` SUT fails naming the field (`pinCrash`, `declined` cell) | s |
| W1-c2 | under panics a Defect is the S8cu `crash: true` escape (W-03, INT-27): `routeRaise` tests defect-ness before the handler search; a `raise` of an unknown-typed `ref Exception` under any `try` declines instead of warning; an `isDefect` claim sets `witnessUnsafe` (`soundness.nim:139-150`), so no host runs it. Destructors that run while a panic unwinds are a named known gap | `runtime.nim` (`routeRaise` :25666, :25733-25735, :25847, drains :19186, :23574), `tsymex_0016_panics.nim` + `.nim.cfg` `--panics:on` | `try: discard v+1 except Defect: symexTarget("h")`: `tLabel("h")` `sxUnsat`, `tRaisedExn("OverflowDefect")` not `sxRaised` (today both clean); native: `pinCrash`, exit class per OS. (2026-11-07, W1-z): the label is `sxRaised` with `witnessUnsafe` (the walker's Defect rule E6), never `sxUnsat` and never `sxSat`; `witnessUnsafe` is set on every crash claim, not only panics ones | s |
| W1-p | the three probe agreements without a pin: SND-07's `ua3_diff`, SND-12's `gc_shared`, INT-21's `ai_caught`, each ported with its native run | `tests/` only | each SUT's verdict matches its native run under `pinExact`; a disagreement becomes an F row, not a skip. (2026-11-07, W1-z): `ua3_diff` is conservative, not a native HIT (see SND-07) | xs |
| W1-b | local-pragma allowlist (`noinit`, `global`); every other local pragma declines `feLocalPragma` (W-02) | `dsl_parser.nim:19771-19792` | `gs = @[k]; var c {.cursor.} = gs; gs[0] = 9; if c[0] == 9: symexTarget("shared")` and its `let` twin: `sxUnknown` with `feLocalPragma` naming `cursor` (today a trusted false pair); `{.noinit.}`/`{.global.}` SUTs unchanged | s |
| W1-e | float width conversions decline `feFloatWidth` (W-04) | `dsl_parser.nim` :10658, :10845 | `let y = float32(x); if float64(y) == x: symexTarget("same")` and a hidden-conversion twin: `sxUnknown` with `feFloatWidth`; int↔float verdicts unchanged | s |
| W1-g | `x in a..b` / `notin` (W-31), in the infix list and, after template expansion, the `DotExpr` arm | `dsl_parser.nim:11070` | `if x in 0 .. 10 and x == 7: symexTarget("t")` `sxSat`, native 7; `notin`, `char` and enum slices | s |
| W1-f | object field defaults decline (W-20); `case` with `elif` (W-21) | `dsl_typebridge.nim` field walks (:646-650, the plain-record twin, tuple :1350-1356); `dsl_parser.nim` `case` sites :19259-19300, :10366, :5747-5821 | `type O = object; x: int = 5`, `var o: O; if o.x == 5: symexTarget("h")` compiles and declines with a named kind; `case x of 1: … elif x > 5: symexTarget("big") else: …` in all three forms: `sxSat`, native 6. (2026-11-07, W1-z): the field-default premise was wrong: native `var o: T` reads zero while `default(T)`, constructors and `new` apply the defaults, and the walker already agreed in every shape; W-20's compile stop was an empty `seq` default reaching the parser as a bare `[]`, fixed by lowering typed `seq` brackets as seq literals | xs-s |
| W1-d1a | `INT_MIN mod -1` and `low(int) div -1` (W-52) halt through `haltUndefined` (§9.1 item 2): eager capped check at the op, unsat to `logPrune`; the five `ub*` kinds declared contiguous with `UbKind` (unproduced ones allowlisted until K10a) | `runtime.nim` (:8862, `crashRaise` :25899), `types.nim` (+ lattice test); rewrites the trap pins in `s8aa_remainder`, `s8i_models` | `if x == low(int): (let q = x mod -1; if q == 0: symexTarget("t"))` not a trusted `sxUnsat` (today trusted; native hit); the `div` twin likewise; `except: symexTarget("c")` around it is not reached; the RED records paths and solver units on its SUT set against 0.9.1. (2026-11-07, W1-z): natively `low(int) mod -1` is SIGFPE on x86-64 and never reaches the label; the halt is still right because C leaves it undefined. Cost against 0.9.1: identical Z3 check counts, units unchanged on guarded SUTs, about 3x on the one SUT whose undefined side is reachable on a sat path | s |
| W1-d1b | unsigned division by zero: the `divByZeroConds` sink (`:1953`, drained at `:19026`) split so the unsigned zero side goes to `haltUndefined`; the opaque-call defect scan's `divMagics` (`dsl_parser.nim:4152`) answers "undefined", not `DivByZeroDefect` | `runtime.nim`, `dsl_parser.nim` | `let r = 10'u64 div uint64(k)`: `tRaisedExn("DivByZeroDefect")` not `sxRaised`; with `except DivByZeroDefect: symexTarget("c")` not a trusted `sxSat`; `r == 5` at `k == 2` stays `sxSat`; `if k != 0: …` keeps a trusted `sxUnsat`; native `pinCrash`, exit class per OS (`declined` cell). (2026-11-07, W1-z): unsigned div/mod by zero is SIGFPE natively while signed raises `DivByZeroDefect`; an opaque callee's unsigned division now forks no Defect and is not yet answered "undefined" (the opaque-scan "may be undefined" answer is §9.1 item 3, K10b). (2026-11-09, K10b): the parameterised scan answers it `ubUnsignedDivZero` through `IRStmt.opaqueUndefined`; the whole-run gate's second walk halts there | s |
| W1-d1c | the call-cache side of the halt: a summary relying on a pruned undefined side is replayed only where the prune holds | `runtime.nim` (`pruneFactsSince` :18124, `pruneFactsHold`) | a callee holding the division, called twice under contexts where only the second admits zero: not a trusted `sxUnsat` | xs-s |
| W1-d3 | `Path.undefined: set[UbKind]` joined by every taint carrier; the `{.noinit.}` read recorded at the read site (`unwrittenKind` :9283-9293, `observeRecvPart` :20086); `Soundness.witnessUndefined` derived from the winner; `trustedSat`/`hostRunnable` require it empty; codec v4 (`soundnessMetaVersion`, `symex.nim:268`; `:345-370`; static pin `:320-333`) | `runtime.nim`, `soundness.nim`, `symex.nim` | `var x {.noinit.}: int; if x == 0: symexTarget("z")` with the slot forced to zero: `rsConfirmed` and not `trusted()`, not host-run; `var y {.noinit.}: int; y = 5; if y == 5: symexTarget("w")` stays trusted; a version-3 record decodes as a miss; a set with `ord ≥ 10` round-trips | s-m |
| W1-d2 | checks-off signed op declines on both routes (W-07): delete the push-marker early return (`runtime.nim:24500-24502`); one `buildWraps` predicate feeds `currentArithWraps` (:28471), `wrapScan` (:28722) and `offsetExact` (:28883), with `:28980`, `dsl_parser.nim:1474` and `canonicalize.nim:6513` consistent; `defaultSymexSettings` derives `arithChecks` from the build; an explicit disagreement taints `feCheckOption`; `tsymex_0016_checksoff.nim` + `.nim.cfg` `--overflowChecks:off` | `runtime.nim`, `symex.nim` (`warnIncoherentSettings` :3532); rewrites the opt-out pins in the 13 verdict-bearing files of the 21 that name `arithChecks` (listed in the handoff) | `{.push overflowChecks: off.}` `if v+1 > v: discard else: symexTarget("hit")`: not a trusted `sxSat` (today clean at `high(int)`; gcc folds it away); the checks-off cfg suite: the same with no push; `arithChecks = {acDivByZero}` explicit on a checks-on build: not trusted | *round*, s-m |
| K1-0 | the load-bearing property on Wave 1's cells: a `K1a-lite` join of `pinRecords` against the seven §5.0 keys, on c, cpp and Z3 4.13.4; fails if any of them lacks an `exact` or `declined` record per row | `tests/k1lite.nim` (new), run by `scripts/k1lite.sh` and wired into `.github/workflows/symex-linux.yaml` (2026-11-07, W1-z): the file was named `tests/tsymex_0016_k1lite.nim` here before it landed | with one §5.0 pin deleted, the join fails naming its key and row | xs |
| W1-m | the walker on MSVC before 0.9.2: a `fuzzer-msvc` step compiles and runs every `tsymex_0016_*` file with `--cc:vcc` against the installed Z3 4.13.4; `workflow_dispatch` with a `ref` input; a glob matching zero files fails | `.github/workflows/fuzzer-msvc.yaml` | the step fails on a planted red `tsymex_0016_*` file and on an empty glob, each shown by run URL; its log names `vcc` | s |
| W1-z | integration: final walker number and CR2 pin; three-way rows (0.9.1 / head / native) for every W1 row; the §5.0 rows and F-0001..F-0007 closed with their sha; `arithChecks` and `fromCache` `{.deprecated.}` with the path in the message (bare pragma on a field, (2026-11-07, W1-z): see §9.1 item 8); `docs/migration/0.9.2.md` with the bump, the new kinds, the new declines, the §2.4 known gaps plus §9's "after the label" gap and W1-c2's destructor gap, a **Compile breaks** section (the `ub*` kinds and `UbKind`, `feLocalPragma`, `feFloatWidth`, `Soundness.witnessUndefined`, the codec cold start, `--mm:refc` now an error, and the advice to add an `else` to any `case` on `SymexTargetKind`); `docs/symex/README.md`'s decline catalogue (`:381-395`) rewritten; UPS-01 and UPS-03 filed with URLs in §5.6; RFC-0017 records MOV-01's items | `canonicalize.nim:251`, CR2 test, docs | §5.6 holds two issue URLs; RFC-0017 names N20, OQ1, CRH-03's merge, `maxLoopUnwind`, #138 and the caps; a script check that the README names every Wave-1 kind | s |

**0.9.2's gate.** CI-A does not exist yet, so the release is gated by
`sweep.sh` on c, `sweep.sh -b cpp` and `sweep.sh -i z3-4.13.4`, all from a
worktree pinned to the W1-z sha, each diffed against the 0.9.1 release-asset
baselines (every flip is a Wave-1 row or accepted in the migration note), and
by K1-0 green on all three. Then the three Windows legs and the W1-m step
green at that sha, then `/wiring-audit` and `/code-review` to floor. Then
publication: `nelli.nimble` to 0.9.2 (milpa refuses a tag that does not match
the version), a `workflow_dispatch` dry run of `tianguis-publish.yaml`, the
`v0.9.2` tag pushed, and the registry entry checked. W-32's five syntax
declines (research A-06) are precision, not one of the seven, and move to
Wave 4.

**Wave 2 — the enforcing substrate, live from its first commit.** K5a comes
first, since every record after it carries the real profile.

| id | scope | depends | size |
|---|---|---|---|
| K5a | full `BuildSemantics`, `HostSemantics`, `BuildProvenance` with enums, `rowOf` with its justifications, `-d:nelliFwrapv` producing `-fwrapv` (§8.3); `SymexSettings` keyed by `fieldPairs` with a neutral `const`; one golden segment per run leg in CR2; the `dsl_parser.nim` assertion reads moved; readers migrated with no verdict change (INT-31's `\|bf=` half) | W1-c1b | m |
| CI-A1 | provisioning: the `2.2.10-linux-x64` Nim artifact (verify it is published first), Z3 5.1 from its release archive with `LD_LIBRARY_PATH`, PCRE 8.45 from source, cached (Ubuntu's 8.39 is unverified); a workflow that builds one file | — | s-m |
| CI-A2 | `sweep.sh --host`: the same runner without podman, writing `<log>.summary` in `sweep.sh:277-294`'s shape (§12 item 6); a derive mode for the whole `test` task (W-59) | CI-A1 | s |
| CI-A3 | `symex-linux` on every push over CI-A2; a committed known-red allowlist from one baseline run on the Ubuntu toolchain; a watchdog step that fails when the K8a heartbeat is over seven days old or an `rfc-0016-intake` issue is over seven days old with no F row | CI-A2 | s |
| CI-B | the same workflow on `schedule:` and on `workflow_dispatch` with a `ref` input: cpp, Z3 4.13.4 on Linux, `symex-msvc` (c, vcc) absorbing W1-m; baseline logs as artifacts with `sweep-diff.sh` in CI (CI-C, W-60); the 60 s ceiling (CI-D, W-60); `vm_alias_guard` over a sampled corpus slice (the parser-VM cell, §2.5); a red run opens or updates an `rfc-0016-intake` issue. W-63's JIT PCRE row closes against the Windows legs (PRC-27) | CI-A3 | m |
| K9b | migrate the 35 `nativeHits` copies and the `declines` templates that already name a kind onto K9a's verbs; no retype (keys are `CellKey` from K9a) | K9a | s |
| ADM-1 | (from Wave 1's parallel worktree) `smt/admission.nim`'s `Admit`, `Row`, `AxisTable`; `feUnadmitted` (`dcNoAnswer`); `varParamMagics` and `verifiedLibs` (as `admitPcreLib`) moved onto it with no verdict change, and `ensureProcRegistered` taking an `Admit` (the second-consumer spike, §8.1) | K9a | s-m |
| K2-s | read-only census script: every `case n.kind` in `src/nelli`, every `Survivors(`/`Degrade(` literal, every bare `skip(`; prints counts, gates nothing yet | — | xs |
| K1a-cells | `tsymex_0016_universe.nim` (registered): cells of ADM-1's axes and the build rows; the error-kind and cap-kind derivations; the record join; allowlists under `tests/0016-allowlist/`; the committed `0016-universe.tsv` diff | ADM-1, K9b | s-m |
| K1a-ids | `docs/rfc-data/0016-worklist.toml` from §5, §5.9 and the F ledger; `scripts/render_worklist.nim` and the staleness check; the id join and `ids.txt` | K1a-cells | s-m |
| K1a-last | `sweep.sh` runs the universe test last over the sweep's record directory and fails on an empty one; the per-row seven-day freshness check | K1a-ids | xs |
| K1a-ci | post-shard join on each leg: record upload steps and a join job in `symex-mingw.yaml`, `symex-linux` and CI-B's; planted RED shown on each leg by run URL | K1a-last, CI-B | s-m |
| K7a | `Survivors` with `halted`, `surviving`, `continued`, `exact`; `CapKind` with one site per member; the 20 `discard w.degrade(` sites in their four shapes (§8.4) | — | s |
| K7b | `walkUnsupported(…): Survivors`; `feUnadmitted` to `dcOmitted`; W-11, W-16 | K7a, ADM-1 | s |
| K2-0 | the probe batch, one probe each and a row or `never` record from each: SND-13, CRH-06, CRH-08, CRH-09 (with W-22's `parseBool` hang and W-24's `filterIt` fault), INT-11, INT-12, INT-15, INT-22, PND-13, W-19b, W-19c | K9b | m |
| K9d-0 | the first pins through `symexForAll` and the concolic path (one per entry point), so §10's six entry points each have a record before Wave 3 | K9b | s |
| K8-0 | `annotationViolations` gets its reader (INT-33; K8a's second source) | — | s |
| K8a-gen | the generator: one family (§5.0's construct shapes), boundary domains, metamorphic twins for that family | K9a, K8-0 | s-m |
| K8a-job | a scheduled Linux job rotating one build row per night, `workflow_dispatch` with `ref`, a last-tag checkout filling the three-way release column, a dated heartbeat | K8a-gen, CI-A3 | s |
| K8a-sink | the triage sink of §10: a disagreement reduced, keyed by cell, filed as an `rfc-0016-intake` issue | K8a-job | s |
| S8cj | carried: thread-history spend; Z3 mk_unique (D-0016-3 waits on it for UPS-02) | — | m |
| W2-z | integration: CI-B and K8a dispatched at the integration sha and green, run URLs in the handoff; the record directory of each leg nonempty; the universe test's cell, SUT and verdict counts nonzero and in the handoff; the CI-A3 watchdog green | all of Wave 2 | xs |

**Wave 3 — the tables.** Each introduces its axis under §8.2's rule, adds its
fuzzer family, shrinks its allowlist, and switches its pins to the checked
`CellKey` constructor.

| id | scope | depends | size |
|---|---|---|---|
| K2a | dispatch census as a test over K2-s's counts, with an allowlist: the construct axis's `case n.kind` sites, the `skip(` and platform arms without `skipCell`, the `Survivors(`/`Degrade(` literals (AUD-09) | K1a-cells, K2-s | s |
| K2b | float width conversions exact (`fp.to_fp`, RNE) | K2a | s-m |
| K2c | child-shape census corpus with one snippet per `NimTypeKind` (includes CRH-01's remaining `classifyType` stops) | K2a | m |
| K3a | the type-class axis (`admitTypeClass`, §8.1) and the type × memory-op axis under `typeCopiedByValue` and `holdsSharedMemory`; STY-04 and STY-06's type cells (*round*) | ADM-1, K1a-cells | m |
| K3b | object field defaults exact (`wasMoved` stays bitwise zero) | K3a | m |
| K3c | the pragma axis's three lists (local, routine/param, type); `union`, `packed`, `byref`/`bycopy` decline until modelled | K3a | s-m |
| K4a-table | the magic axis's rows, keyed by name; the lib-wide guard; STY-05. (2026-11-07, W1-z): ADM-1 declares the `vsArm` site but nothing consumes it until here | ADM-1 | s |
| K4a-dispatch | `dispatchMagic` per site, the four sites (`unsignedIntOps` first); the once-per-site registry RED | K4a-table | s-m |
| K4a-guard | the opaque-call defect scan reads the axis | K4a-dispatch | s |
| K4b | an unadmitted bodied magic declines (*round*) | K4a-guard | m |
| K4c | stdlib-body axis with check-option deltas; STY-02 and STY-06's stdlib cells; W-47; AUD-11 (*round*) | K4a-guard, K2-0 | m |
| K5b | refusals (32-bit, big-endian, unverified Z3/Nim/PCRE, no `rowOf`, arm64, macOS, `-d:nelliFwrapv` under `vcc`); the stock-Nim corpus slice; cfg suites for `--mm`, `-d:useMalloc`, setjmp, `-d:release`, `-d:nelliFwrapv` (W-58); the per-build memory pins (W-51); STY-01, STY-08, AUD-01 and refc as `never` cells | K5a | s-m |
| K6a/b/c | `mayWrite` into `nodeWritesHeap`, the hook copy-proof, then `ptrUsesStayLocal`/`routeStoresThroughDeref`/`bindsViewWhole` (*round* each) | ADM-1 | m each |
| K10a-target | `stkUndefined`, `tUndefined`, `UndefinedFinding`, `FindingUndefined`; replay refusal by target kind | K7b | s |
| K10a-axis | the definedness axis with `noalias` as an `OperandClass`; STY-03, STY-07; unproduced `ub*` kinds leave the allowlist | K10a-target, K5a | s-m |
| K10a-float | float-to-int to `haltUndefined` (*round*) | K10a-axis | s |
| K10a-concolic | the concolic flip solve carries the definedness disjunction | K10a-axis | s |
| K10b | whole-run definedness (§9.1 item 3): the parameterised `scanOpaqueDefects` and the second walk under the witness's choices; the 0.9.2 known gap closed; a perf figure on the K10 SUT set (*round*) | K10a-axis, K4a-guard, K4c | m |
| K10c | UBSan pin suite (Linux); a one-off build with `-ffp-contract=off` pinned against the default; declared Windows cells | K10a-axis, CI-A3 | s |
| K10d | `arithChecks` and `fromCache` removed; `docs/migration/0.10.0.md` (`SymexErrorKind` deletions and additions, `stkUndefined` and the `case` sites it breaks, `Soundness.buildSegment`, the cache cold start, the `Admit`-taking IR constructors) | K10a-axis, K5a | s |
| PRC-01/02 | Windows re-exec replay: marshal case-object, `ptr`/`ref`, proc-value, `method` and `{.global.}` witnesses (the first precision item; consumers' main platform) | — | m, m |
| W3-z | integration, as W2-z, plus: every axis has at least one `exact` cell with a record on each of its claimed rows, and its allowlist is shorter than at its introduction; the 0.10.0 publication steps of 0.9.2's gate | all of Wave 3 | xs |

**Wave 4 — the search, then the tail.**

| id | scope | depends | size |
|---|---|---|---|
| K8b | fuzzer families per axis and per family (`faCallShape`, `faExnMemory`, `faGeneric`); metamorphic relations (§10) per family; the pairwise figure with its floor in `tests/0016-pairwise.floor`; cells-exercised records read by K1 | K8a-sink, Wave 3 | m-l |
| K8c | the walker under sanitizers: a scheduled job runs a slice of the corpus with nelli built under ASan, since a use-after-free in a Z3 AST can produce a wrong verdict, not only a crash (CRH-07) | CI-B | s |
| K7c | every `walkStmt` arm returns `Survivors` (§8.4) | K7b | m |
| K9c | the 132 decline assertions with no kind: each kind found by running it (W-56) | K9b | m |
| K9d | pins for the 481 verdict suites with no native idiom, generated by family where the SUT is a pure proc (W-54) | K9d-0 | l |
| K9e | pin strength: a mutation run over `runtime.nim`'s arithmetic and raise arms (operator swaps, dropped forks) reports the share of mutants some pin kills; the figure and its floor committed | K9d | s-m |
| K2a-fail | K2a's `skip(` census fails instead of listing, ratcheted | K9c | xs |
| H1 | hygiene: W-62, W-65, W-66, W-67, W-68, AUD-03, AUD-06, AUD-07 (to `faGeneric`), INT-19, INT-20, INT-26, CI-01's remainder | — | s |
| W-32 and the precision rows | §5 and §5.9 precision rows in the research list's frequency order; the VM column; witness round-trip pins | — | per row |
| W4-gco | the check-option resolver asks the compiler: toolchain patch 0010 adds `macros.getCheckOptions` (a VM callback reading `PSym.options`; `defined(nimHasGetCheckOptions)`), and `check_options.routineChecks` takes `compilerPosition` where it is defined, the text scan (`scannedPosition`) where it is not, fail-closed as before; walker 501; the routines a macro or a template produced walk on the patched toolchain and decline `feCheckOption` on a stock one, every such pin branched on the define with a fail-closed else; `tsymex_0016_w4_getcheckopts` pins the compiler's reading against the scan's (SND-13 as the known exception, see its row) | PRC-02b's toolchain | s |
| W4-z | the allowlists emptied; §12 checked item by item, each with its producing slice's evidence | all | s |

**Carried slices.** The pending `[[slice]]` rows from RFC-0005 map here:
S8cj to Wave 2 (above); `rv0005-lows` loses INT-31 (K5a, and its `;impl=`
half stays with the row) and INT-33 (K8-0) and keeps the rest for Wave 4;
S8ck-r (nim-z3 hygiene, INF-04), S8cg, S8ch, S8ci, S8co and S8cp-r are Wave 4.
INF-04's item 10 ("do not file") is superseded by D-0016-3: UPS-03 is filed
in W1-z.

## §12 — The finish line

Decision D-0016-1 closes the RFC when the work list is empty. This section is
how "empty" is measured, so that it is a test result and not an opinion. Each
item names the slice that produces it.

1. `tsymex_0016_universe` is green with **every allowlist empty** on every
   build row with a run leg (Linux c, Linux cpp, Z3 5.1 and 4.13.4, mingw,
   MSVC), each over a record directory dated within seven days: no
   unclassified cell; every `exact` cell has a pin record from a public
   entry point (§10's six) on each row it claims; every `declined` cell's pin
   asserts its kind; `sampled` unsat cells counted separately from
   exhaustive ones; every `CapKind` and `SymexErrorKind` covered. (K1a-cells,
   K1a-last, K1a-ci; the legs from CI-A3 and CI-B; emptied by Waves 3-4,
   checked at W4-z.)
2. Every row of `docs/rfc-data/0016-worklist.toml` is closed, merged, moved,
   owned elsewhere, or `never` with a `NeverReason`; no `iModel` decline
   remains (a declined-for-now cell is open work); the ids allowlist is
   empty. (K1a-ids; every fixing slice.)
3. No failing file on any gate; no bare `skip(` or platform arm without
   `skipCell`; no decline assertion without a kind. (K2a, K2a-fail, K9c.)
4. The fuzzer has exercised every exact row on its build rows, the pairwise
   figure is at or above `tests/0016-pairwise.floor` (which only rises), and
   the pin-strength figure is at or above its floor. (K8b, K9e.)
5. **No precision regression bought the empty list.** The committed
   `docs/rfc/0016-universe.tsv` only gains `exact` cells; a cell that leaves
   `exact` is named by a work-list row in the same commit. Before an axis
   exists, the Wave-1 three-way rows and each wave's `sweep-diff.sh` against
   the 0.9.1 release-asset baselines measure it. (K1a-cells; W1-z; W4-z.)
   `sweep-diff.sh` alone cannot: it diffs pass/fail per file, so a pin
   rewritten from exact to a decline passes.
6. The certifying gate logs carry their `.summary` sidecars: CI-A2 emits the
   same shape `sweep.sh` does (`scripts/sweep.sh:277-294`). (CI-A2.)
7. **Cost.** Each leg's suite wall time is within 25% of its 0.9.1 figure,
   any excess named by a work-list row; no single file over CI-D's 60 s
   ceiling; each workflow under its minutes cap. (CI-B, from the pin
   records' path and solver-unit counts.)
8. **Docs.** `docs/symex/README.md` names every `SymexErrorKind`, every
   `UbKind` and every `NeverReason`, checked by a grep in K1. (W1-z, K10d,
   W4-z.)

Size, from the research: about 1,000–1,100 cells, most classified in bulk from
the code's own dispatch; the tail is about 250 construct cells and 190
type × operation cells that each need a pin. Two to three months of slice
work plus the fuzzer's hours, measured by one test's output.

## §13 — Alternatives considered

- **Model the post-`transf` AST through the patched compiler.** Every Tier-0
  construct row is a desugaring the walker re-implements (`except T as e`,
  hidden conversions, stripped pragmas); the compiler's transformed tree has
  them already lowered. Not taken in this RFC: it rewrites the 23k-line
  parser against an unstable internal representation, and it does not touch
  the type, memory, magic, build or undefined-behaviour classes. A candidate
  for its own RFC, measured against K2's census once that exists.
- **CBMC or KLEE on the generated C** as a wide-domain `sxUnsat` oracle.
  Deferred: §10's boundary values and witness direction cover the known
  rows; reconsider if the `sampled` count stays high.
- **Gated clean-path replay** (INF-02): declined by D-0016-2; §9.1 item 3 is a
  model-side check on one path, not a replay.
- **A generic `Admission[K]` row type with `admit(table, key)`** (round 1):
  replaced in round 2 by per-axis verbs and generated dispatch (§8.1), since
  a shared row type left every consumer building its own key and its own
  `case`, two lists that could drift.
- **A `proven(paths, pin)` constructor for K7**: dropped; a pin string at walk
  time proves nothing, and after K10 no unsupported arm has a clean exit.
- **Reading `-fwrapv` and the compiler version from `querySetting`**: not
  possible (§8.3). `-fwrapv` is produced from `-d:nelliFwrapv` instead; the
  compiler version is a run-time fact of the pin record.
- **`-d:nelliFwrapv` as a recorded assumption** (`assumptions = {vaSignedWrap}`
  on `Soundness`, round 3): not needed once the define produces the flag, so
  the verdict depends on no unverified claim.
- **Pin file and RFC ids on `Cell`** (round 2): moved out of `src/` in
  round 3. The pin record is the only link from a cell to its test, and the
  RFC row names its cell.
- **A `bool` for `witnessUndefined`**: replaced by `set[UbKind]`, which
  renders which undefined behaviour and is still one field.
- **A hand-annotated ledger reconciled against the code**: replaced by §8.2's
  generated ledger.
- **A new `sxUndefined` status**: replaced by a target kind, a halt kind and
  `witnessUndefined` (§9.1), with no status break.
- **Refusing checks-off and `-d:danger` builds**: rejected per D-0016-9.
  Those are consumer builds; the walker models them (§9) or declines by cell.
- **Always producing `-fwrapv`**: it would change the consumer's program
  semantics behind their back and still leave `div -1` undefined. It stays
  opt-in through `-d:nelliFwrapv`.
- **A second solver or a proof check for every `unsat`**: partly taken. The
  Z3 4.13.4 row re-decides every query on a second build (§2.5), and a
  disagreement found by any route is re-decided by cvc5 during triage. A
  per-query proof check (Z3's proof objects, or a second solver on every
  query) costs more than the whole walk on the deep suites.
- **Metamorphic testing (EMI)**: adopted in K8a-gen and K8b (§10).
- **Mutation testing of the pins**: adopted as K9e.
- **Generating only UB-free programs** (Csmith's discipline): rejected for
  the fuzzer, whose job includes finding the undefined ops the walker
  mishandles; the generator tags each program's expected `UbKind` instead.
- **An IR interpreter as a third column** beside the walker and the native
  run: deferred. It would separate parser from walker bugs in triage, but
  the native run is the ground truth and K8's reduction already localises.
- **`admittedExact` and a regex over the RFC markdown** (round 3): replaced
  by plain `exact` with K2's literal census, and by the TOML work list
  (§8.2).
