# INT-43 findings: budget verdicts and the Z3 build (2026-12-25)

Research only; no product change. Base `897a8ffa` (`wip/w7-int43`).
Inputs: the CI-897 shard artifacts (`symex-linux-shard-{4,25,29}`), the
local and eos `nelli-dev` images, one probe
(`tests/probe_int43_s8bymem.nim`, not committed) run in the local image,
and the three suites on eos.

## 1. The 1.66x is a stale premise: there is one Z3 build now

- `scripts/Containerfile` since `fd32c393` (2026-11-17) installs the
  **official release zip**, the same asset and sha256 as
  `.github/actions/setup-z3-linux`
  (`z3-5.1.0-x64-glibc-2.39`, `f47be8d2...`). Before that commit the image
  carried Tumbleweed's `z3-devel` package, a distro build.
- Verified on both hosts that run sweeps: local and eos
  `localhost/nelli-dev:latest` are image `e203decbdd5e` (built
  2026-11-17 11:29 UTC); `/usr/lib64/libz3.so.5.1.0.0` has sha256
  `736f5b6474a1537f8ba58f61542273a9bdf677dda08789c104771a479959f92d`
  in both, `/etc/nelli-toolchain` records the archive's sha256, and
  `rpm -qa | grep z3` is empty.
- So INT-43's 446,158,528 (podman) against 740,770,840 (host) compared
  the **distro build** with the **archive build**. The row's own 2026-11-17
  re-measurement already showed the archive build in a container gives the
  host figure (745,082,924 on c and cpp). The "1.66x" is the distro build's
  cheaper search, which no longer exists anywhere in the project. No
  compiler flag, `_DEBUG`, LTO, seed or default-parameter investigation
  is left to do: there is nothing to compare against. `grow_stale_dead`'s
  `sxUnknown` under `seqQueryRLimit = 20,000,000` is therefore not
  "CI only" any more; it is what Z3 5.1.0 as released spends, in every
  environment the project runs, and its known-red entries describe the
  only build in use.

(Z3 4.13.4 remains the project's second admitted version, rotated through
the same action by K8a; "one build" means one 5.1 build. Its figures
differ from 5.1's by version, section 3, not by build.)

Consequence: option (a) "CI uses the image's Z3" is already the state of
the world and fixes nothing. The three reds of run 897 are not a build
difference. Each has its own cause, below; none of them is Z3 budget.

## 2. `fieldoff:698` and `w1d3_undefined:55`: a refuted native replay, not a cancel

CI bodies (shards 4 and 29): `status = sxUnknown`, `pathTaint: {}`,
`runTaint: {scSpurious}`, `replay: rsNotNeeded`, `undefinedKinds: {}`,
and the only run-tainting error is `feGlobalHavoc` ("a hit through them is
replayed"). No `Z3: canceled`, no budget error anywhere in the shard logs
(`grep -i cancel` over the three shards is empty), and the suites took
229 s and 117 s, nowhere near a kill.

Mechanism, from the code:
- `feGlobalHavoc` is `sevError` (`errorkind.nim:1206`), so the walker's hit
  on the indeterminate read is an `scSpurious` candidate that must be
  confirmed by replay (`replay_settle.nim:148-168`): `roConfirmed` makes it
  `sxSat` with `rsConfirmed`; **any other outcome, a refuted candidate
  included, stays `sxUnknown`** with a hint that `s8cu_helpers.show`
  filters out (it prints only `taintsRun` errors). The CI bodies are
  exactly that shape. The `runTaint` keeps `scSpurious` (the path existed),
  the settled `pathTaint` is empty (no winner), and `runtime.nim:12157`
  sets `rsNotNeeded` on an `sxUnknown`.
- Both tests precondition the replay with `scrub()`: zero 64 KB of stack
  below the test so the constructor's unwritten bytes read zero in the
  forked child and the witness confirms. `w1d3_undefined.nim:44-50`
  already documents the failure mode and accepts `sxUnknown` for it on
  cpp and on a re-executed child: "the scrubbed slot is not zero in the
  replay frames (a different stack layout)". On the Azure runner (Ubuntu
  24.04, gcc 13.3.0, glibc 2.39) the c build's frames land outside the
  scrubbed region or on non-zero bytes, the child reads garbage, the
  replay refutes, and the result is the documented cpp outcome on c.

So the verdict is sound (an unconfirmed claim stays unconfirmed) and the
red is the c-branch of two tests asserting a **host stack layout**, not
anything about Z3. It belongs to a different row than INT-43 (a
host-layout precision gap of the indeterminate-read replay); the fix is in
the test's precondition or the replay, see section 5.

## 3. `s8by_remainder:219`: a 45-unit jitter at the strategy boundary, plus a real leak

CI (shard 25): the four settle solves 72,126; `base` 876,345; every later
solve 876,300; `r.units == base.units` fails three times by 45 units.

Probe (`tests/probe_int43_s8bymem.nim`, the test's thread sequence with
`Z3_get_estimated_alloc_size` printed around every thread; local image,
the archive libz3, c backend):

```
start 0.00 MB; after settle 0.17 MB
holds 0: units=72126  before=0.17  atQuery=16.66  after=16.67 MB
holds 1: units=72126  before=16.67 atQuery=33.15  after=33.16
holds 2: units=72126  before=33.16 atQuery=49.67  after=49.68
holds 3: units=72126  before=49.68 atQuery=66.16  after=66.17
base   : units=876300 before=66.17 atQuery=82.65  after=82.66   <- flip
holds 0 (3M): 876300 ... holds 3 (3M): 876300; end 198.15 MB
```

Findings:
1. **The regime flip is deterministic and identical to CI's**: the fifth
   scratch thread is the first in the smt-core regime on both. The flip
   is not host-specific. (The probe reads 82.65 MB at the query and the
   strategy's `memory` probe is read after the solve's own translation,
   which is where the 100 MB line is crossed.)
2. **Every scratch thread leaks 16.5 MB of Z3 memory**, with
   `setCurrentContext(nil)` in place: the count never comes back down
   (0 to 198 MB over 12 threads). S8cj's fix (nim-z3's exit hook on the
   current-context slot, `context.nim:171-186`) is working as designed and
   is not what holds these contexts. One context per thread survives:
   the holder is most likely a term-carrying threadvar that the thread's
   context keeps alive and that Nim never destroys with the thread
   (`walk_solve.nim:7708 ctxPruneLog {.threadvar.}: seq[PruneFact]` is
   the first candidate; `ownSolverMeta` keys by raw pointer and is not).
   Not verified in this slice (context budget); it is the first slice's
   job, with the probe as its measurement. This leak is PRC-32's
   mechanism in production: any consumer with short-lived threads drifts
   into the smt-core regime after about six threads, and S8cj's
   "nelli-controllable in part, and fixed" is only half true.
3. **The crossing solve is a third regime.** Z3 4.13.4 in the podman
   image (eos, label `l4r-z413`, c, `897a8ffa`) shows the same shape
   with larger numbers: the four settle solves 26,695; `base` 25,616;
   every later solve 23,960; line 219 fails three times by 1,656 (6.5%).
   On CI's 5.1 run: 72,126 x4; `base` 876,345; later 876,300 (45). So
   `base` is always the thread whose own translation carries the count
   across the line, and the portfolio's `cond(memory)` stages are
   evaluated one by one during that solve: some run under the sub-100 MB
   condition and some above, a mixed regime no other solve of the process
   is in. Its figure is boundary-sensitive (where within the solve the
   line is crossed), which is why the local probe (a different binary with
   a different baseline count, 876,300 at `base`) shows no delta where
   CI's test binary shows 45 and 4.13.4 shows 1,656. This is not pointer
   jitter and not a build difference: it is the leak of finding 2 placing
   the fifth scratch solve on the strategy boundary. Fix the leak and
   every solve of the test runs in one regime, where S8cj conclusion 4's
   exactness holds. The line-219 pin is therefore a correct invariant
   measuring a real defect, with the wrong defect named in its header
   ("the threads release their contexts": they do not).
4. **Line 290 on 4.13.4** (`w.units == 786_490`, got 5,992,405) is the
   same leak one suite later: by suite (3) the process holds 12 leaked
   contexts (about 200 MB), and `lastNl`'s walk runs in 4.13.4's smt-core
   regime at 7.6x the pinned bit-blasting figure. The 5.1 pin (3,062,336)
   passes on CI because 5.1's figure for this walk happens not to move
   between the regimes the test reaches, so the pin is regime-sensitive on
   one Z3 and not the other. Same fix.
   [SUPERSEDED] (correction, INT-43 2c session 5: this is not a memory regime. 786,490 predates
      HANG-1 (dacf81aa), which charged raw sequence-search units at
      `seqSearchUnitWeight` = 16 and re-pinned only the 5.1 line. 5,992,405 - 786,490
      = 15 x 347,061: the 16x charge on 347,061 raw units. eos A/B, Z3 4.13.4 c:
      i43g-prehang1 (dacf81aa^) passes 786,490; i43g-hang1 (dacf81aa) gives
      5,992,405. Explicit pipeline: 5,875,054.)
   The 7.6x is the HANG-1 weight, not a memory regime; the leak fix
   does not change line 290.

## 4. Design: what a budget verdict may depend on

Measured axes of a unit count, same query: the Z3 build (distro vs
archive, 1.66x; gone), the process's Z3 memory (72k vs 876k vs 5.85M,
12x and 81x; present in every run that leaks a context), wall clock
(`try_for`; present under load), and pointer order (jitter ~1e-4). The
product's budgets (`budget.nim`: `queryRLimit` 250M, `seqQueryRLimit`
20M, `walkRLimit` 1G, `defaultConcreteBranchRLimit` 20M) are fixed unit
counts, so a verdict near a budget flips on all four axes. The
"no-weakening" rule (never raise a bound, never allowlist) is respected by
each option below.

(a) **CI uses the image's Z3.** Already true (section 1); addresses
nothing. Rejected as the fix, kept as a fact.

(b) **Budgets as a ratio to a reference query measured in-process (RFC-0022
H3).** Measures the build and host once, cannot track the memory axis: the
reference must run in the same memory regime as the query, and the
regime moves during a run (section 3.2). A ratio that is right at run
start is wrong by 12x after the sixth thread. Also makes every budget
a function of a calibration solve's own jitter. Rejected as the primary
mechanism; a reference solve is still useful as a *diagnostic* stamp
(see slice 4).

(c) **Pin the solver's strategy so the memory probe is not read.** Build
the own-context solvers from an explicit tactic instead of `newSolver(ctx)`
(Z3's `mk_solver`, the portfolio with `memory` probes and `try_for`
stages). This removes the memory and wall-clock axes from unit counts at
their source: the same tactic runs regardless of the process's memory and
of the host's speed. S8cj conclusion 2 declined it because the portfolio's
bit-blasting stage decides factoring in 72k where the smt core takes 876k
to 5.85M. That trade is better than it looked: the bit-blasting stage is
only ever *available* below 100 MB, so any real run (walk context 17 MB
plus translations plus one leaked context) already runs without it, and
the suites measuring 72k measure a regime consumers do not get. The
walker already does this where it must (`walk_solve.nim:4374-4376`:
`newSolverFromTactic` for `fmod`, `newSimpleSolver` on 4.13.4). This is
a walker semantics change (verdicts near budgets move: some current
`sxUnknown`s become decided, some 72k suites spend 876k) and bumps
`symexWalkerVersion`; it is product-level and build-independent, which
the brief prefers.

(d) **Stop the per-thread leak** (section 3.2). Independent of (c) and
required anyway: with (c) the leak still costs 17 MB per thread of a
consumer's process; without (c) it is what moves every verdict after the
sixth thread.

Recommended: **(d) then (c)**, with the two test-level corrections that
are not budget work (sections 2 and 3.3) filed as their own rows.

### Slices

1. **Leak** (new row, source INT-43 / PRC-32 reopened for this half):
   commit the probe as `tests/tsymex_0016_int43_threadctx.nim` pinning
   `Z3_get_estimated_alloc_size` after a joined scratch thread is within
   1 MB of before it (RED at 16.5 MB today); find the holder (start with
   `ctxPruneLog` and every other `{.threadvar.}` that can carry a Z3 term;
   `tests/tsymex_0016_d3_include_census.nim` lists the 39), release it at
   run exit as `runSymex` releases the current context (S8cj), GREEN.
   No walker bump.
2. **Explicit tactic for own-context solvers** (INT-43 proper): in
   `ownContextSolver`, replace `newSolver(ctx)` with
   `newSolverFromTactic(ctx, <pipeline>)` where the pipeline is the
   portfolio's smt-core path without `cond(memory)` and without `try_for`
   (`simplify; solve-eqs; smt` with `smt.string_solver` as today; the
   `fmod` and 4.13.4 arms unchanged). Measure the heaviest solver-bound
   suites on both Z3s before and after (S8ci's 54-cell method), bump
   `symexWalkerVersion`, update the CR2 pin, re-pin every suite whose
   verdict moved by name. Expect `grow_stale_dead` to stay `sxUnknown`
   unless the smt core decides it; if it does not, the row for it stays
   open as a precision gap with a measured figure, never a raised bound.
3. **`s8by_remainder:219` and `:290`** (re-measure after slice 1, both
   Z3s, c and cpp): with no leak the process never crosses the line
   during suite (1), `base` and every `r` run in one regime and the exact
   equality is expected to hold again on both Z3s; line 290's 4.13.4
   figure must be re-recorded (the 786,490 is a pre-HANG-1 count, not a
   regime reading: see the correction under finding 4). Only if a
   residual difference survives the leak fix is the pin's statement
   revisited, and then by pinning the invariant the product owes
   (outcome, infeasible units, and units within the measured residual),
   never by relaxing a budget. Correct the header: the threads did not
   release their contexts.
4. **Diagnostic stamp**: record `Z3_get_estimated_alloc_size` at each
   own-context solve in `-d:symexQueryStats` output (`N45STATS` gains
   `allocMB=`), so the next budget flip is read off the log instead of
   re-probed. No verdict change.
5. **`fieldoff:698`, `w1d3:55`** (own row, not INT-43): the c branch
   asserts that `scrub()`'s 64 KB covers the forked child's frames. Either
   make the precondition hold by construction (scrub from inside the
   replay child, before the SUT call, where the frame base is known) or
   extend the cpp acceptance to c with the same `if r.status == sxSat`
   guard. The first is the product-level fix (a confirmed
   indeterminate-read witness on every host); the second only moves the
   test. Prefer the first; it is a replay change, not a walker one.

### Fork for the operator

Slice 2 is a genuine fork: it trades the sub-100 MB bit-blasting regime
(72k on factoring, visible only in small test processes) for build- and
host-independent unit counts in every regime, and it bumps the walker
version with verdict moves near budgets. S8cj conclusion 2 recorded the
opposite choice; the leak measurement (section 3.2) is new evidence that
the regime it protects is not one consumers reach. Slices 1, 3, 4 and 5
are not forks.

## 5. Not done

- The holder of the leaked per-thread context is named as a lead, not
  verified.
- eos 5.1 baseline of the three suites (label `int43-base1`, snapshot
  `8f1cef40`, c): all three green (`rc=0 failed=0`), so on 5.1 the eos
  test binary's crossing solve shows no delta, like the local probe;
  `unittest` prints checkpoints only on failure, so its unit figures are
  not in the log. The 4.13.4 eos run (`er-l4r-z413`) is the one quoted: fieldoff and
  w1d3 green (the forked child's frames land on the scrubbed bytes under
  that image's build of the test), s8by red at 219 and 290.
- No `z3 -st` / `z3 -p` diff: with one build in play there is no second
  binary to diff against; the archive's own `z3` executable is in the zip
  the image already installed (`bin/z3`, not copied into the image).
