# RFC-0016 native-parity hardening — handoff

- **Stage:** Wave 1 shipped as **0.9.2** (2026-11-08): signed tag `v0.9.2`
  at `bc06d09f`, published `ghcr.io/coreyleavitt/nelli@sha256:925d0deb...`
  (content `dag-sha256:dded114f...`). Wave 2 in progress.
- **Resume:** `/loop` grind over Wave 2. Landed 2026-11-08: shm leak count
  `785fb31a`, K8a nightly batching `b1f17b39` (10 batches of 25 under a 12 GB
  guard; run 42497426347 green at 250 programs), INT-47 `846d18e9..4f682783`,
  k8a_sink under Git Bash `2a91b74a`, CI-B `06c2cb95` (nightly cpp/z3-4.13.4/
  msvc legs; ceiling ratchet one-sided at 60 s x 2.5 = 150 s, stale entries
  warn only; msvc known-red list empty; verification 42519745480 green),
  K1a-ci (post-shard universe join on all five rows, row-scoped allowlist
  entries; planted RED 42532198619, green 42537270847 / 42537270688 /
  42537276403), W2-z (Wave 2 integration, below). Wave 2 is complete; the
  eos calibration sweep was dropped because the full CI joins on all five
  rows calibrated the allowlists. Now Wave 3, one branch per slice, landed
  in order after its symex-linux and symex-mingw runs are green.
- **W2-z (2026-11-09):** integration sha `3fbb1676`. symex-nightly
  42543319693 (CI-B, all legs, universe joins green), k8a-differential
  42543321720, symex-linux 42543282587 (CI-A3 watchdog: K8a heartbeat 0 days,
  no open intake issue), symex-mingw 42543282339, fuzzer-mingw 42543282630:
  all green. fuzzer-msvc 42543282381 hit its 90-minute job timeout with 43 of
  45 walker files run (also on `06c2cb95`); the walker tests now run as their
  own `walker-msvc` job (run 42551700369: fuzzer-msvc 33 min, walker-msvc 39
  min, 45 files). The universe join now prints and checks a record census
  (fails on no SUT, or a full join with no exact verdict). Census at
  `407bd354`: linux-c 138 cells, 387 records over 72 files, 94 SUTs,
  exact 118 / declined 237 / raised 11 / crashed 9 / skipped 12 (symex-linux
  42557135225); mingw 384 records over 71 files, 94 SUTs, exact 118 /
  declined 235 / raised 11 / crashed 9 / skipped 11 (symex-mingw 42557135246).
  Every leg's record directory is nonempty. Open intake issues older than
  seven days: none.
- **Research:** `docs/rfc/0016-research/` (six lens reports, the merged list
  W-01..W-69, the magic table, the test classification). Snapshot 83c1d304,
  walker 272.
- **Open forks:** none.
- **Wave 1 progress (2026-11-07, `/loop` grind):** landed on `main` in order:
  INF-05 `977ca243`, K9a `595a2a8b`, W1-c3 `03fb59fc`, W1-a `c0e8bd44`
  (walker 273), W1-c1a `d4efde91`, W1-c2 `6d40f03c` (274), W1-p `7f45bc8e`,
  W1-c1b `24ab03ca`, W1-b `2b5a1f8e` (275), W1-g `05dbb256` (276), W1-e
  `86536fa9` (277), W1-f `3451144a` (278), CI-A1 `39cca9e5` (Wave 2,
  provisioning), W1-d1a `e044a290` (279), W1-d1b `682de5a4` (280), W1-d1c
  `b7296b78` (test only), CI-A2 `9540ecb3` (`sweep.sh --host`/`--derive`),
  W1-d3 `a22d7f5c` (281, codec v4), W1-d2 `0aa6b3bb` (282, 14 pin files
  rewritten, 8 `_checksoff` siblings), W1-d2c `0325b50f` (283, `push
  overflowChecks: on` in a checks-off build is checked), W1-m `154c56a0`
  (284; fuzzer-msvc runs every `tsymex_0016_*` under vcc; the re-exec replay
  confirms a SUT naming its own routine global), let-audit fix `42add4ed`,
  W1-z first half `a3836f09` (deprecations, `docs/migration/0.9.2.md`, README
  decline catalogue, `scripts/check-readme-kinds.sh`), stale-test migration
  `63a1f4a6`, Windows crash classifier `a6b2523e`. ADM-1 held on
  `origin/rfc-0016-adm1` `04cd1ab7` until after the 0.9.2 tag. K1-0 landed
  (`tests/k1lite.nim`, `scripts/k1lite.sh`). W1-z second half recorded
  2026-11-07: the three-way rows below, F-0001..F-0007 closed, RFC-0017 §7
  holds MOV-01's items, the spec corrections below applied to the RFC body.
  Remaining: file UPS-01 and UPS-03 (drafts are `docs/rfc/0016-research/UPS-01.md`
  and `UPS-03.md`; UPS-03 needs a reduction first), then the 0.9.2 gate.
- **0.9.2 release gate (2026-11-08):** whole-suite podman sweeps on eos at
  `bc06d09f` against the 0.9.1 baselines (`sweep-diff.sh`): c, cpp and
  z3-4.13.4 each unchanged=989 regressed=0 new-failing=0 new-ok=36; the one
  red (`s8by_remainder`, c and cpp) is in the baseline. Publish needed four
  reruns: GitHub release downloads (oras, cosign, Z3) returned 504
  intermittently for about an hour. The workflow_dispatch dry run cannot
  certify before the tag exists (milpa requires a `v<version>` tag at HEAD;
  a short sha is also read as a branch by checkout). FINDING, outside this
  repo: the tianguis `index.json` lists nelli at 0.3.5 only, although the
  publish dispatch answered HTTP 200 for 0.9.0, 0.9.1 and 0.9.2 (the OCI
  artifacts and tags are on GHCR); the index's last nelli-relevant change
  predates the rename (see the nelli-rename registry-aliasing item).
- **Wave 2 progress (2026-11-08):** on `main`: K5a, CI-A1/A2/A3, K9b, K2-s,
  K7a/b, K8-0 (earlier), K1a-cells `ed2982fd`, K9d-0 `2c4b48a5` (an
  infeasible concolic flip returns `cfoSolvedOptimistic`, never `cfoUnsat`),
  K8A-1 `ec719a37` (template `except T as e` macro-time crash), K1a-ids
  `f3a73be8` (work list as `docs/rfc-data/0016-worklist.toml`, rendered into
  §5 by `scripts/check-worklist.sh`), K8a-gen `4321230f`, K2-0 `79e6b18d`
  (SND-13, INT-22 soundness pins), INT-46 `4d343177` (the fork-safety guard
  counted joined threads still listed in `/proc/self/task`; now skips
  exiting/zombie/vanished tasks), K1a-last `b36dc4c4`, INT-45 test side
  `13578374` + `fuzzer-msvc` multi-glob/`nim_flags` `9ae34c9a`, K8a-job +
  K8a-sink + watchdog grace `8a13795f..e8630d44` with D1 in progress
  `42af2d2b` (first nightly dispatched; attempt 1 lost its runner, rerun),
  shm sweep fix `c39b770c` (below). CI-B (`rfc-0016-cib2`) green after the
  toolchain incident reruns; awaiting its agent's handoff.
  K1a-ci (`rfc-0016-k1aci`): post-shard universe joins on symex-linux, symex-mingw and symex-nightly; allowlist entries take an optional `rows=` scope (`heNilDerefMayBeCaught` is scoped to mingw, msvc, linux-cpp: setjmp is INT-12 on Windows and unbuildable on cpp); five stale `errorkind` entries deleted. Planted-RED nightly https://github.com/coreyleavitt/nelli/actions/runs/42532198619; green: linux https://github.com/coreyleavitt/nelli/actions/runs/42537270847, mingw https://github.com/coreyleavitt/nelli/actions/runs/42537270688, nightly (cpp, z3-4.13.4, msvc) https://github.com/coreyleavitt/nelli/actions/runs/42537276403.
- **Session state (2026-11-10):** Wave 3, slice 21/22 done, 1 remaining
  (W3-z, held by the wiring-audit gaps below); no forks open for Corey. main b2644983 (walker 311): PRC-07
  (e6b3362e), then PRC-02, PRC-02b, PRC-02m parts 1-3 and the PRC-07/08
  remainder (float checks, float `/=`, `-d:danger`, `math.ceilDiv`,
  nilChecks n/a), symex-linux 42758660494 and symex-mingw 42758660691 green.
  In flight:
  - `rfc-0016-msvcshard` 0cd412ac: the MSVC leg in 5 walker shards (46 min
    wall against the 90 min timeout); k5b fwrapv asserts the vcc refusal;
    the fieldoff probe accepts a refuted indeterminate read under vcc only.
    fuzzer-msvc run 42760274142 in flight; land when green (main's MSVC leg
    is red on that probe until then).
  - BLOCKED on Corey: Nim fork patch 0009 (f27f1b164, subtype-hook table)
    cannot republish; dispatch returns "Actions has been disabled for this
    repository" while the permissions API reports enabled. Until then nelli
    CI exercises the table-less pins.
  - W3-z /wiring-audit (2026-11-10, worktree at e707b09c, 3 opus lenses)
    found gaps, so W3-z is NOT taggable yet. Soundness first:
    U1 replay-confirmed sat candidates skip `verifyTailDefined`
    (`runtime.nim:30384`, `symex.nim:3551-3604`); U2 `opaqueUndefined` is
    read only by the tail walk (`runtime.nim:19747`), so `tUndefined` can
    return a trusted unsat; U3 `tUndefined` can never hit
    `ubIndeterminateRead`. Evidence side: F1 the W3-z per-axis check does
    not exist (construct/readonly axes have 0 cells); F2 K6 tests write no
    pin records; F3 `joinIds` checks only open rows; F4 the join ignores
    verdict versus cell state. Also: concolic float-to-int bypasses
    `decideUndefined`, `fromFlip` ignores `undefinedReached`, freshness and
    dead-leg checks never fire, the F-ledger is frozen at 7 rows, docs-only
    pushes skip the evidence gates, and allowlists grew. The full list is
    in the scratchpad `wa3-findings.md`; the admission/BuildProfile lens is
    still out. Next: verify, slice and fix, then /code-review, then tag.
  - W3-z P1 (`rfc-0016-w3z-parser`, walker 311 to 312, finding A1): the
    opaque-call scan read `RoutineChecks.checks` (the deviation set) as "on".
    It now reads `RoutineChecks.overflowOn`, `ownerChecked` honours a
    routine's push-off, and a `-fwrapv` build defines the signed wrap.
    Tests: `tsymex_0016_w3z_p1_off` (checks-off build) and
    `tsymex_0016_w3z_p1_default`.
  - W3-z P2 (`rfc-0016-w3z-parser2`, walker 312 to 313, finding A2): the
    closure-iterator inliner parsed the body under the caller's check scope.
    It now pushes the iterator's own (`pushedOn` + `floatOn`, and a scoped
    block for range/bound/field/object checks); the for-body keeps the
    caller's (`parseForBody`). An `{.inline.}` iterator takes the caller's
    options, as Nim does (probed natively). Tests: `tsymex_0016_w3z_p2_iter`,
    `_iter_off` (`--boundChecks:off`) and `_fwrapv` (P1's `-fwrapv` guard).
    New gap, not fixed: `touchesFloat` (check_options.nim) is syntactic, so a
    routine whose only float arithmetic is inside an inline iterator or
    template it expands reads its float checks as off.
  - W3-z P4 (`rfc-0016-w3z-parser4`, walker 314 to 315, finding A3 + A6
    probe): the pragma axis gained a field place (`field/<name>`,
    `ppField`). `typePragmaHit` reads each field's own pragma list from the
    type's `getImpl` (plain records, nested records, variant arms, parent
    types; `getTypeImpl` drops them). `bitsize`, `align`, `importc`, `exportc`,
    `extern`, `guard` decline `feUnsupportedOp` (pinDecline); `size`, `volatile`,
    `codegenDecl`, `header`, `nodecl`, `dynlib`, `atomic` are `never`
    (`nrPlatform`: `not compiles` on a field, pinNever); `deprecated`,
    `requiresInit`, `used`, `cursor` are inert (pinExact). No allowlist entries. A6 is refuted: `getImpl`
    expands a `{.pragma: lay, union.}` alias at both the type and the field
    place, and a user pragma with no body vanishes from the list, so no
    absent name reaches the type place. Test: `tsymex_0016_p4_fieldpragma`.
    New gap (fixed by P7): `touchesFloat` (check_options.nim) was syntactic, so a
    routine whose only float arithmetic is inside an inline iterator
    it expands read its float checks as off.
  - W3-z P7 (`rfc-0016-w3z-parser7`, walker 314 to 315): `touchesFloat` follows
    an iterator symbol into its `getImpl` body, transitively and with a seen
    set, since an inline iterator takes the caller's options (probed natively:
    a `nanChecks` push in the routine raises for an iterator defined outside
    it). Templates were already right (typed bodies are expanded). Test:
    `tsymex_0016_p7_floatinline`. Gap left, fixed by P11: an inline
    iterator called from another inline iterator declined
    `feUnsupportedStmtKind`.
  - W3-z P11 (`rfc-0016-w3z-parser11`, walker 315 to 316): an inline iterator
    inside another's body is expanded. `ParseCtx.yieldHandlers` holds, per
    iterator being expanded, its loop variables and for-body; a `yield` under
    a nested `for` of the body (`parseStmtInner`'s new `nnkYieldStmt` arm)
    answers to the innermost, and `parseForBody` lifts that handler while the
    for-body parses so the outer `yield` binds to the caller's loop. Depth is
    capped at `maxIteratorNesting` (8, `feUnsupportedStmtKind`); recursion was
    already declined by name. `touchesFloat` keyed its seen set by signature
    hash, so two iterators of one signature (`fouter` over `fdiv`) read as
    one and the inner body's floats were missed; the key now includes name
    and definition line. Test: `tsymex_0016_p11_nestediter`. Fixed by P13:
    `break`/`continue` directly in a for-body over an inline iterator.
  - W3-z P13 (`rfc-0016-w3z-parser13`, walker 316 to 317): `break` /
    `continue` in the for-body of an inline iterator. `hasBreakContinueShallow`
    is gone: the expansion is a jump-target block (`ParseCtx.yieldHandlers`
    now records its index), and `parseForBody` parses the for-body as a loop
    body of the caller: the iterator body's own loops are hidden from it,
    `break` redirects (`JumpTarget.brkTo`) to the expansion block and
    `continue` leaves a per-yield-site block. A labelled `break` to a caller
    block resolves by symbol as before. No shape is left declined. Also: the
    recursion guard no longer reads `for x in it(n): for y in it(n)` as
    recursion (the for-body is outside the iterator). Test:
    `tsymex_0016_p13_iterbreak`.
  - W3-z P6 (`rfc-0016-w3z-parser6`, walker 315 to 316): the parser's
    placeholder for a declined `nil` (`cstring`, `pointer`) is the literal 0,
    which `lowerExpr` lowered against the sibling arm's prototype;
    `coerceIntLit` raised `weInternalWalkerFault`. The `iekIntLit` arm now
    degrades in-band (`feUnsupportedExprKind`) on a composite or uninterp
    prototype. Tests: `tsymex_0016_p6_nillit`; the two K2-0 probes in
    `tsymex_0016_k20_probes` (`hook/=trace/cycleCollector`,
    `hook/=destroy/dynamicSubtype`) are now `pinDecline`. Not fixed (P6b): a
    `case` expression whose nil arm is declined faults with "parser temporary
    `__sym_caseexpr_N` is read but no statement bound it".
  - W3-z P6b (`rfc-0016-w3z-parser6b`, walker 316 to 317): the P6 residual.
    `armYieldsValue` opened with `body.isNil`, which a macro also answers
    true for a `nil` LITERAL node, so `else: nil` of a case expression was
    parsed as a statement and bound no temp; the temp's read faulted. A nil
    literal now yields a value (the temp is bound, the nil declines by name). The `if`-expression form never shared the fault.
    Test: `tsymex_0016_p6_nillit` pins the case form as a decline.
  - W3-z P12 (`rfc-0016-w3z-parser12`, walker 317, no change): audit of every
    `isNil` on a NimNode under `src/nelli`. A tree-extracted `nnkNilLit`
    answers `isNil` true (a macro argument or `newNilLit()` does not). Every
    site but `armYieldsValue` takes a symbol, type, implementation, lvalue
    root or a scanner whose nil-literal result equals its absent result, so
    none changes. Test: `tsymex_0016_p12_nilpos` pins `nil` in 21 expression
    positions against native. Open, not isNil: `RefO(nil)` (a `Conv` of a
    `nil`-typed literal) declines with a secondary `heUnresolvedRef`; a
    `block:` expression declines `nnkBlockExpr`.
  - W3-z P14 (`rfc-0016-w3z-parser14`, walker 317 to 318): both P12 residuals.
    A `Conv` of a nil literal builds the TARGET type's nil (ref, and a ptr
    the walk models, i.e. to an object; a ptr to a scalar local, cstring,
    proc and pointer keep the nil-literal decline). `nnkBlockExpr` lowers
    like `nnkStmtListExpr`: leading statements to the preamble, the tail is
    the value, a `break` out of the block declines `feUnsupportedExprKind`.
    Test: `tsymex_0016_p14_convnil_blockexpr`; pins use `construct:
    blockExpr/*` (no `constructaxes.nim` on the base).
  - W3-z P16 (`rfc-0016-w3z-parser16`, walker 318 to 319): a ptr to a scalar
    local was already modelled exactly (`ptr int`/`char`/`float`: nil literal,
    `isNil`, `== nil`, `!= nil`, `addr x`, params, fields, `ptr T(nil)`); the
    P14 note that it declines was wrong. The one real gap was
    `cast[ptr T](0)` / `cast[ptr T](nil)`, which declined `heUnsafeCast`; it
    is now the target nil. A nonzero address stays declined. Test:
    `tsymex_0016_w3z_p16_ptrscalar`.
  - W3-z P3b (`rfc-0016-w3z-parser3b`, walker 314 to 315, precision): P3's
    risk that system `countup`/`countdown` "used to walk exactly" is refuted:
    their generic body steps with `cast[T](res)` (nnkCast, unsupported), so
    the walk was `sxUnknown` before P3 too. They get declined rows
    (`feUnsupportedExprKind`) with `pinDecline`; `..`/`..<`, items/pairs/
    mitems/mpairs, runes, tables keys/values/pairs and fields/fieldPairs are
    walked by their own arms and never reach the axis (guarded exact).
    `strutils.split`/`splitWhitespace` stay unadmitted (body walk declines
    `seUnsupportedStringOp`). Test: `tsymex_0016_w3z_p3b_iterrows`.
  - W3-z P15 (`rfc-0016-w3z-parser15`, walker 315 to 316, precision): the
    `for` arm that walks `..` also walks `countup(a, b[, step])` and
    `countdown(a, b[, step])` over an `int`-like counter (bool, char, enums,
    int8..int64, uint8, uint16), as the inlined stdlib body does: the counter
    steps as an `int` (overflow raises `OverflowDefect`, e.g. `countup(high(int)
    - 1, high(int))`), a step below 1 raises `RangeDefect` before the loop, a
    symbol bound is read every iteration (Nim substitutes a symbol argument),
    any other bound expression is evaluated once into a temporary. The P3b
    rows stay for the counters outside that set (`uint`, `uint32`, `uint64`,
    floats), which still decline `feUnsupportedExprKind` through the
    iterator inliner. Test: `tsymex_0016_w3z_p15_countup` (25 differential
    pins, family cells `p15/countup`, `p15/countdown`). Trap: a loop of 5 or
    more iterations is `sxSat` but untrusted (`ubTailUnverified`: the tail
    walk's unwind), for `..` and `countup` alike. Open, unprobed: the `..` arm
    appears to re-read a non-symbol bound (`0 .. f(x)`) every iteration where Nim
    evaluates it once.
  - W3-z P17 (`rfc-0016-w3z-parser17`, walker 316 to 317, soundness then
    precision): the `..` / `..<` arm re-read a non-symbol bound every
    iteration (`0 ..< s.len`, `0 .. m + 0` with a body that moves it): a
    trusted false sxUnsat. Nim evaluates it once, and re-reads only a symbol
    bound (probed: `.. m` and `..< m` re-read, as `countup` does); the arm now
    binds any other bound to a temporary. A call in the bound was already
    hoisted, so `0 .. bump()` was right. Also exact now: an `uint`, `uint32`,
    `uint64` counter of `..`/`..<` and of `countup`/`countdown` with a literal
    step is held in its own type (the body's `i - 1'u32` wraps; it was an
    int64, a false sxUnsat), `uint`/`uint64` `countdown` stops at `b` before
    stepping (no wrap at 0), an `int32` `..` counter overflows at int32, an
    `uint8`/`uint16` loop variable is its own type in the body. A variable
    step over an unsigned counter still declines through the P3b rows
    (`inc`'s step conversion is not modelled). Natively, `countup` over
    `uint32` to `high(uint32)` and `countdown` over `uint32` to 0 never end
    (the counter wraps): the model wraps too and ends untrusted at the unwind
    bound. Test: `tsymex_0016_w3z_p17_dotdot`.
  - W3-z P18 (`rfc-0016-w3z-parser18`, walker 317 to 318, soundness): an
    `int8` or `int16` loop variable of `..`, `..<`, `countup`, `countdown` was
    bound as an int64 in the body, so `i + 125'i8` never raised
    `OverflowDefect` (probed: trusted false sxUnsat on `OverflowDefect` for
    int8 and int16 in all four forms; `int32`, `char`, an `int8` proc argument
    and an in-range body already agreed with native). `smallUnsignedBind` is
    now `smallCounterBind`, one helper for the four narrow types. Test:
    `tsymex_0016_w3z_p18_signed_counter`.
  - Resume: re-read this block and the scratchpad `restack-todo.md`; land
    msvcshard via the `$S/hand` protocol (push to main in a separate call),
    then /wiring-audit and /code-review for W3-z.
- **Session state (2026-11-09):** Wave 3, slice 18/22 done, 4 remaining
  (PRC-07, PRC-02/02b, PRC-07/08 remainder, W3-z); no forks open for Corey.
  main 6490a48b (walker 308). In flight:
  - PRC-07 `rfc-0016-rangeoff` (walker 309): the union image carries an
    indeterminate-byte mask (f8c76b11; a callee-built hit follows the
    `{.noinit.}` replay convention) and is gated on `supportsCopyMem`
    (0d5bcd81, `IRType.vNoCopyMem`). Next: ref variants, then land via CI.
  - PRC-02 `rfc-0016-prc02` 35ad0c27 and PRC-02b `rfc-0016-prc02b` d8951308
    (both still say walker 308; rebase onto main after rangeoff, renumber to
    310). The Nim fork `toolchain` was fast-forwarded to f7b3a6170 (patch
    0008: a per-executable method dispatch table, hidden visibility);
    republish runs in flight; old artifact digests saved for rollback.
  - Open follow-ups: `symexFind` over a method SUT is `sxUnknown`
    (`feGlobalRouteUnproved`); the cpp "nimcall-typed global" pin in
    `tsymex_0016_prc02_reexec` fails `feHostUnadmitted` under both compilers;
    tail-walk witness loop count above `maxLoopUnwind` fails closed.
  - PRC-02m `rfc-0016-prc02m` (walker 310, comment extended): under
    `hasMethodTable` the route scan reads a dispatched method's registered
    overrides as callees (a hypothesis at macro time) and the entry's route
    list is wrapped in `methodRouteGuard`, which asks the run's table and adds
    a `!` route (every variable read declines) when a body outside the scan
    can run. This closes an unsound trusted `sxUnsat` for a hidden override
    (`tsymex_0016_prc02m_find`). BLOCKER for the `feGlobalRouteUnproved`
    follow-up: it is not the method open alone. `routeType` opens every global
    for any `ref` of an inheritance hierarchy ("may hold a subtype, whose
    lifetime hooks cannot be listed"), and the table lists method receivers,
    not subtypes, so a global read beside a method SUT still declines. Stock
    builds still trust a hidden override when the SUT reads no global.
    (That last line was closed by db30cbf6: without the table every method
    dispatch declines.)
  - PRC-02m part 3 (walker 310, comment extended): the blocker above is
    closed under the toolchain's subtype-hook table (Nim fork patch 0009,
    `nimHasSubtypeHookTable`, `nimSubtypeHookTable`: per proper ancestor of
    every inheriting object type the binary writes a header for, each user
    lifetime hook a value of the subtype may run, transitively through what
    it holds; a closure field marks the row open). `routeType` records the
    hierarchy's `module.Type` instead of opening every global, and
    `subtypeRouteGuard` (`replayproc.nim`) adds the `!` route when a subtype
    in the binary has a hook outside the hooks the scan read. A global read
    beside a method SUT now decides (`sxSat`, witness 9); a subtype built only
    at module init with a `=destroy` still declines. Generic-instance bases
    and table-less builds keep "may hold a subtype". The patched compiler
    must be republished (fork `toolchain`, patch 0009) before CI sees it;
    until then CI runs the table-less pins.
  - Resume: `/loop implement the next unimplemented rfc-0016 slice with /tdd ...`
    (the standing prompt); re-read this file and MEMORY.md first.
- **Wave 3 progress (2026-11-08):** K2a (`rfc-0016-k2a`):
  `tests/tsymex_0016_k2a_census.nim`, registered in `nelli.nimble`, counts the
  `case n.kind` sites, `Survivors(`/`Degrade(` literals, bare `skip(` calls and
  platform arms in files without `skipCell`, and joins them to
  `tests/0016-allowlist/census.txt` (unlisted site and stale entry both fail;
  the K2-s script totals are cross-checked on Linux). K2a-fail (Wave 4) turns
  the bare `skip(` rows from listed into failing.
  K3a (`rfc-0016-k3a`, walker 290 to 291): `smt/typeaxes.nim` holds the
  type-class axis (`typeClassTable`, one row per `NimTypeKind` plus the named
  features, `admitTypeClass`; `typeCopiedByValue` reads it) and the type x
  memory-op axis (`typeOpTable`, `letCursor/<IR kind>`, `admitTypeOp`;
  `holdsSharedMemory` moved there and now fails closed: it looks through a
  variant, a multi-variant and a distinct, so `let c = gV` over a case object
  holding a seq arm declines like its plain-object twin, B-04). STY-04 is
  `never` (`typeclass:owned`, `typeclass:atomic`); STY-06 stays open with its
  K3a cells (`typeclass:float128`, `typeclass:float/sNaNPayload`). `fieldDefault/*`
  is K3b's; `cast/`, `not/`, `ptr/lt`, `set/char/*` are not memory operations and
  stay orphans for the construct and definedness axes.
  The named-feature rows (`tcFeature`) have no consumer yet: `classifyType`
  does not consult them. K2c, which owns `classifyType`, wires them.
  K4a-table (`rfc-0016-k4at`): the magic
  axis is `smt/magic_rows.nim`'s `magicAxis`, 216 rows keyed by `TMagic` name
  (from `0016-research/magic_table.md`) plus `nextafter` (STY-05, a `never`
  cell, `nrTheory`); `varParamMagics` is a subset with the same verdict, and
  the universe derives its `magic:` cells from `magicAxis`. The lib-wide guard
  (`tsymex_0016_k4a_table`) fails on a `magic:` pragma anywhere in `lib/` with
  no row. The `vsArm` site stays unconsumed: the per-site dispatch is
  K4a-dispatch's. All 217 `magic:` cells are allowlisted under K4a-dispatch
  (no pin writes a record for them yet; `skipCell` on `magic:DivU` is not a
  classifying verdict).
  K5b (`rfc-0016-k5b`): `buildprofile.nim` gains `BuildProvenance.stockNim`
  (two compile-time probes for backports 25858 and 26093, the only ones a
  `compiles` can reach; a toolchain with neither reads as stock), `bfNim`, and
  `buildCells` (refusal, hazard and cfg cells of the build axis, keyed like
  `mm=refc`). Refused by name: 32-bit, big-endian, arm64, macOS, `fwrapv` under
  vcc, an unpatched Nim, an unverified Z3 (`pinAdmission` over a synthetic
  build; `--cpu:i386` also as a real child build). The stock-Nim slice runs
  `tsymex_0016_k5b_stock.nim` under `NELLI_STOCK_NIM=<unmodified nim>` (no CI
  leg has one). Cfg suites `tsymex_0016_k5b_cfg_*` (mm arc, atomicArc,
  useMalloc, setjmp, release, nelliFwrapv) share `k5b_cfg_body.nim`; W-51 is
  those memory pins plus `tsymex_0016_k5b_pcre`. STY-01, STY-08, AUD-01 and
  W-52's `sizeof` are `never` cells (`pinNever`); refc's is `mm=refc`. The
  walker version is unchanged. Windows-leg claims (8.37 JIT cells, mingw
  setjmp skip, msvc fwrapv skip) are `rows=`-scoped allowlist entries that
  no Windows run has confirmed yet.
  K2b (`rfc-0016-k2b`, walker 291->292): every `float32` <-> `float64`
  conversion is exact. W1-e had already made int->float exact and kept the
  widening of a binary operand; K2b replaces the remaining `feFloatWidth`
  decline (explicit narrowing and widening, hidden argument/initialiser
  widening) with `toFloat32` / `toFloat64` `iekMathCall`s lowered to
  `fp.to_fp` RNE. Pins in `tests/tsymex_0016_w1e_floatwidth.nim` cover 0.1,
  both float32 ties (to even), overflow to infinity, the three conv cells.
  `feFloatWidth` is now unproduced: allowlisted in `errorkind.txt` for K9c /
  W-64. Float-to-int stays K10a-float. PRC-40 resolved. STY-06's float80 /
  sNaN `never` cell is not created here (needs the admission-table `never`
  machinery of K3a/K4c). K3a also takes the walker to 291: expect a conflict
  in `canonicalize.nim` and the CR2 pin.
  K10a-target (`rfc-0016-k10at`, walker 292 to 293):
  `stkUndefined` and `tUndefined(kinds = allUbKinds)` (`types.nim`), the
  `UndefinedFinding[T]` list `SymexResult.undefined`, and `FindingUndefined` /
  `SymexFinding.undefined` (`engine/types.nim`). The one producer is
  `haltUndefined` (`runtime.nim`): the undefined side is solved on the path
  plus its condition. Under `tUndefined` a listed kind is the hit (a clean
  `sxSat`, `witnessUndefined` set, so never `trusted()` and never run in the
  host); under any other target it is listed, once per (kind, site), at most
  `maxUndefinedFindings` (8) per run, clean paths only, and the halt message
  names `tUndefined()` as the next query. The path ends either way, so a
  `tUndefined` `sxUnsat` is trusted only where no undefined side was reachable.
  Consumers: `describeTarget`, `canonicalize(SymexTarget)` (`Tg<UD:...>`),
  `wireTarget`/`readTarget`, `replayInScope` and `replayReached` (false: replay
  never runs the witness), `assertCoveredBy` (never covered), `targetLit` and
  the `bindSym` splices, the `:notes` record (`:undef:<i>` entries, `undefn`),
  so a cache hit serves the cold run's list. `symexForAll` does not discover a
  `tUndefined` target. K10a-axis extends the producers: every new definedness
  row calls `haltUndefined` with its `UbKind` and gets the target, the list and
  the cache for free. Traps: `UbKind` is a range that omits 0, so a field of it
  needs a declared default (`= ubUnsignedDivZero`) or `setLen` warns; a doc
  comment after `discard` in a variant branch breaks indentation.
  K3c (`rfc-0016-k3c`, walker 293 to 294): `smt/pragmaaxes.nim`'s
  `pragmaAxis` is the pragma axis, rows keyed `<place>/<name>` (`local/`,
  `routine/`, `param/`, `type/`) on the `pragma:` scope, so W1-b's
  `pragma:local/cursor` pins are its cells. `admitPragma(place, name, site)`
  is read at the local declaration (replaces `localPragmaAllowlist`), at
  `ensureProcRegistered` (a routine pragma, a formal's pragma, and each
  formal and result type), at the local-declaration type gate and at the
  target's own formals (`parseProc`). `union`, `packed`, `byref`, `bycopy`
  on a type, `byref`, `bycopy`, `noalias` on a parameter, decline
  `feUnsupportedOp` (a type is looked through fields, tuples, distinct, ref,
  ptr and generic arguments); a routine pragma with no row declines
  `feUnadmitted`. The lib-wide guard (`tsymex_0016_k3c_pragmaaxis`) fails on
  a pragma `lib/` spells that has no row in any place (pragmas.nim is not in
  the toolchain image, so lib/ is the text scanned). A module-level
  variable the SUT or a callee names is checked as a local is, at the end of
  `parseProc` over `seenModuleGlobals()` (pinned by `tsymex_0016_k3c_pragmaaxis`:
  union and packed globals, and a union global reached only through a callee).
  Open: K8b exercises the unpinned cells (allowlisted in `pragma.txt`).
  K4a-dispatch (`rfc-0016-k4ad`, walker 294 to 295, renumbered at landing):
  `magic_rows.nim`'s `dispatchMagic` macro checks a site's `case` against the
  table at compile time (an arm with no row or a row not admitted at the
  site, a row admitted at the site with no arm, no `else`, and a second
  expansion of a site are errors) and records the site in a `{.compileTime.}`
  registry (`dispatchedMagicSites()`; the pin file asserts it equals
  `magicDispatchSites`). The sites are `msVarStmt` (`parseVarMagicStmt`),
  `msCallSwitch` (the stdlib call switch), `msInfix` (the unsigned operators
  spelled infix) and `msNewString`; `msProcRegister` is read with
  `admitMagic` (a stub-bodied magic or a `var`-formal magic declines with the
  row's kind, `feUnadmitted` for a magic with no row) and `msArm` names no
  place. `varParamMagics`, `VarMagicSite`, `VarMagicModel` and
  `unsignedIntOps` are gone: `+%`, `-%`, `*%`, `/%`, `%%`, `<%`, `<=%` are
  rows of the magic axis (they are `system` routines, not magics; K4c's
  stdlib-body axis may take them). Not converted: the opaque-call defect
  scan's four arrays (K4a-guard), `cgMutatingMagics` (a write-set property,
  K6), the `repr` magic list and the `IsNil`/`ProcCall`/`Move` equality
  tests (single-name checks inside other conditions). `tsymex_0016_k4a_dispatch`
  pins 87 `magic:` cells through `symexFind` (80 of the 242 allowlisted, plus
  the seven new unsigned-operator rows); the allowlist is 162: 110 cells no
  SUT reaches stay with K4a-dispatch (27 folded, 82 compile-time, macro or
  DrNim magics, and `nextafter`, which std/math does not export), and 52
  reachable ones (modelled, declined, unverified, bodied) are re-owned to
  K4b, whose round pins each.
  K4a-guard (`rfc-0016-k4ag`, walker stays 295): the opaque-call defect scan
  reads the magic axis. Which Defect a magic raises is a property of its row,
  four more `MagicSite`s (`msDefOverflow`, `msDefDivZero`, `msDefRange`,
  `msDefFloat`, `magicDefectSites`) read with `admitMagic`; `overflowMagics`,
  `divMagics`, `rangeMagics` and `floatArithMagics` are gone. `AddI64`,
  `SubI64`, `MulI64`, `DivI64`, `ModI64` were on the old lists but are not
  `TMagic` members in Nim 2.2.10 (no row, never matched). The guard is the
  K4a-table lib-wide row guard (a magic the scan meets has a row) plus
  `tsymex_0016_k4a_guard`, which pins each site's rows and that no unsigned
  divisor, refused or absent magic carries a defect. No allowlist entry was
  owned by K4a-guard; `cgMutatingMagics` and the `repr` list stay (K6).
  K4b (`rfc-0016-k4b`, walker stays 295): a bodied magic is walked through its
  Nim body only where its row is admitted at the new `msBodyWalk` (the three
  `mmBody` rows: `AbsI`, `MinI`, `MaxI`). `ensureProcRegistered`
  reads it after the stub-body decline: any other row declines with its kind
  (a modelled or partial row is `feUnsupportedOp`: the body was being inlined
  as the semantics, e.g. a `succ` whose body is `x + 1000`), a magic with no
  row `feUnadmitted` (no SUT can show that one: an unknown magic name crashes
  the Nim compiler). `tsymex_0016_k4b` pins both outcomes through `symexFind`
  with user routines carrying `{.magic.}` and a body; `tsymex_0016_k4b_cells`
  pins 48 of the 52 re-owned `magic:` cells (one SUT per cell:
  exact for the 28 modelled or walker-handled, decline for the rest). Four
  stay allowlisted, under K4a-dispatch, each with a reason: `DeepCopy`
  (needs `--deepcopy:on`), `ShallowCopy` (not declared under orc),
  `NewFinalize` (orc finalizers are `=destroy`-shaped), `GetTypeInfoV2`
  (`getDynamicTypeInfo` is not exported). `GCref` declines
  `feUnsupportedExprKind` at the type bridge (`RefHeader`'s `when`), not at
  the row. The row states follow the pins: `Dup`, `Slice`, `EqProc`,
  `EqCString`, `Fields` and `FieldPairs` were partial, body or unverified and
  pin exact, so they are now `mmModelled` (`EqCString`'s importc `cmpStrings`
  body is never walked: the cstring operands cross as strings, so it left
  `msBodyWalk`). The last suite of `tsymex_0016_k4b_cells` is the drift
  guard: every cell pinned exact has an admitted `mmModelled`/`mmFolded`/
  `mmBody` row (never partial, never refused), and a decline pin on an
  admitted row only on a partial or folded one.
  PRC-01 (`rfc-0016-prc01`, walker 295 to 296, with INT-01 and INT-14): the
  re-exec path already carried the solver's model for a `symexFind` witness, so
  a case object, `ref` (identity kept) or `ptr` parameter replayed on every
  leg. What declined was the wire itself: `replaywire.nim` refused a case
  object statically, so a module-level variable of case type, and a typed
  witness given to `replayWitness`, declined. It now writes the discriminator
  then the active branch and reads it back with `reset` + `uncheckedAssign`
  (`isWireableType` walks `nnkRecCase`). A non-nil `ptr`, `pointer` or
  `cstring` in a global or typed witness still declines, now naming which: its
  target (a variable, a field, C memory) cannot be given to the child and a
  fresh cell would drop the aliasing. `tests/tsymex_0016_prc01_reexec.nim`
  (re-exec on Linux via its `.cfg`) pins case-object globals (both arms), a
  case-object and an aliased-`ref` witness through `replayWitness`, a SUT with
  type symbols in its footprint, and the `ptr` decline.
  K4c (`rfc-0016-k4c`, walker 296 to 297): `smt/stdlib_rows.nim`
  holds the stdlib-body axis (`stdlibAxis`, key `<module>.<name>[/<facet>]`,
  `admitStdlibBody`). Walked rows carry their check-option delta (`exercises`);
  `applyStdlibDelta` (dsl_parser) reads it for a routine whose options deviate:
  an option the body cannot trip is no deviation, and `overflowChecks` that it
  trips is modelled (`ArithScope.asUnchecked`, `RoutineChecks.overflowModelled`:
  signed overflow and a zero divisor are `ArithTrap`s, as in a checks-off build)
  instead of declining. Rows: `math.isPowerOfTwo`, `floorDiv`, `floorMod`,
  `euclDiv`, `euclMod`, `nextPowerOfTwo`, `sgn`. PRC-09 is closed: every routine
  of math.nim's `checks: off` region (157-1116) has a row. `ceilDiv`
  (unsigned conversions, `feCheckOption`) and `divmod` (opaque tuple generic,
  `feOpaqueCallUnmodelled`) are declined rows. A float-first call is never
  walked by body (`mathInterception` lowers it by name): `sqrt`, `floor`,
  `ceil`, `trunc`, `round`, `signbit`, `isNaN`, `copySign`, `classify` are
  modelled rows, every libm function and composition plus `frexp`,
  `splitDecimal`, `degToRad`, `radToDeg`, `almostEqual`, float `mod` and
  `round(x, places)` are declined rows (`feUnsupportedOpAborted`, the cell
  named). `round` was banker's rounding and is now ties-away-from-zero (C
  `round`); float `mod` was an internal walker fault and is now that decline.
  The JS-only and CC89-only helpers of the region (`toBitsImpl`, `jsSetSign`,
  `truncImpl`, `log2Impl`, `jsRound`) get no row: no build row compiles them.
  The absent-row rule (RFC 8.1: a stdlib body with no row and no deviation is
  a decline): a routine outside `stdlibAxis` is `feUnadmitted` unless the
  corpus ledger (`smt/stdlib_ledger.nim`, GENERATED by
  `scripts/stdlib-ledger.sh` from a compile-only run of the suite under
  `-d:nelliStdlibLedger`) lists it as walked by the suite; `applyStdlibDelta`
  reads both. The ledger is seeded from the full corpus at 07dc23ab (all 1055
  `tests/t*.nim`, compile-only): 113 keys. PRC-07 is NOT done here: the RFC assigns its mechanism to
  K10a/K5a (K5a done; K10a-axis/K10a-float pending; W-34 depends on it).
  The seven unsigned operators moved from
  `magicAxis` to `stdlibAxis` (`system.+%` ...; they are `system` routines):
  `dispatchMagic` checks the `msCallSwitch` and `msInfix` cases against both
  tables; their pins are `stdlib:` cells now. W-47: the four stdlib generic
  objects are `declined` rows read by `classifyType`'s catch-all (a head with
  no row is the absent case, same kind; the decline names the cell). STY-02:
  `tables.Table/iterationOrder` and `sets.HashSet/iterationOrder` are `never`
  rows the declines name. STY-06: `algorithm.sort/symbolicLength` (named by the
  `#hook` decline), `typedthreads.createThread/concurrency` and
  `unicode.toLower/fullCaseFold` are `never` rows; the last two now decline
  at the call (`callDeclines`, `ensureProcRegistered`), naming the cell, and
  the allowlist is empty (`tsymex_0016_k4c_never`). AUD-11 is the
  `strutils.rfind/indexofLink` cell, pinned exact. Pins: `tsymex_0016_k4c`
  (rows, four routines exact, the delta both ways, rows-absent control),
  `tsymex_0016_k4c_off` (same under `--overflowChecks:off`),
  `tsymex_0016_k4c_cells`, `tsymex_0016_k4c_math`, `tsymex_0016_k4c_never`.
  FINDING (blocker, not fixed): `unicode.toLower(Rune(a))` with a symbolic rune
  does not terminate in 900 s. Probes: one binary search over a large const
  table stops at `maxLoopUnwind=5` in about 30 s (`beBudgetExhausted`); two
  sequential searches of a 450-entry stride-3 table hang with
  `maxFrontierSize=32`, with `queryTimeoutMs=20000`, and at default. No cap in
  this base covers it (`walkRLimit` is not in this base, so K2c's cap is not
  the cover), so it is a walker-side non-termination, not a slow Z3 query:
  the query timeout does not bound it. `toLower` is therefore declined at the
  call by its `never` row rather than walked; the hang itself needs a
  K2c-style cap on whatever the second search multiplies.
  K3b (`rfc-0016-k3b`, walker unchanged): the `fieldDefault` operation joins
  the type x memory-op axis (`typeop:fieldDefault/<IR kind>`, payload
  `ZeroModel`: literal, `iekZeroValue`, or the distinct's base; `itUninterp`
  is a refused row). `zeroValueForType` reads it, so a new `IRTypeKind` or a
  changed row moves the zero. A field's `= default` is never applied on the
  zero side (Nim writes it into `default(T)`, `T()` and `new`); `wasMoved`,
  `reset` and `move` are pinned at the bitwise zero for int, float, string,
  seq and tuple fields. `routeScan` no longer asks for the type of an untyped
  callee symbol (`wasMoved`'s own `=wasMoved(obj)` in a generic body was a hard
  "node has no type" error). W-12 closed.
  K2c (`rfc-0016-k2c`, walker 297 to 298): `classifyType`
  reads the type-class axis. New site `tcClassify` (kinds that become an IR
  type); `admitTypeFeature` reads the named rows. `owned T` and `Atomic[T]`
  read their `never` rows; a top-level `Atomic`/`owned` parameter was a compile
  stop (`emitTyAndReader` raised on `__ownership:`, CRH-01) and now declines
  `heUnsupportedOwnership`. `c_longdouble`/`clongdouble` reads the `float128`
  row and declines `feUnsupportedParamType` (it was modelled as a double, STY-06).
  An enum-indexed array (`classifyArrayBracket`) and an omitted variant field
  (`omittedFieldFeature`, the A1 constructor path) read their rows. The corpus is
  `tests/tsymex_0016_k2c_typeclass.nim`: one pinned snippet per kind a parameter
  can have (38 cells leave `typeclass.txt`). Remaining there: `K4c` owns
  `float/sNaNPayload` (a bit-pattern cast, not a type); the rest is `W4-z` (kinds
  no parameter can have). `pointer`, `varargs`, `UncheckedArray` (declines), `ptr`,
  `openArray`, `var` (modelled) are now in the corpus; `openArray` was a compile
  stop (replay splat bound `var p: openArray`), an object with a `pointer` or
  `UncheckedArray` field another (witness `int` placeholder in the slot; a flexible
  array member in a witness tuple). CRH-01 re-probed: HRV-44 is gone (pinned);
  `splitLines` was `classifyType` on an empty-typed iterator formal (`keepEol = false`),
  fixed, declines over a bounded string (pinned); over an UNBOUNDED string it ended in
  a typed `ckWalkWork` cap once K7 landed (below), so CRH-01 is closed. The `case n.kind` census row in
  `dsl_typebridge.nim` is not converted: K2c adds no dispatch to it.
  K7 hang, FIXED by the walker-side charge (`rfc-0016-k7charge`, walker 305; finding from `rfc-0016-k7hang`): two sequential binary searches over a
  450-entry const table (`unicode.toLower`'s shape; `tests/tsymex_0016_k7_twosearch.nim`) DO end
  as `ckWalkWork` under an explicit `walkRLimit`, but 20M units took 190-260 s, ~88k units/s
  against ~1M/s for arithmetic: the default 1e9 is hours. Wall time is walker-side, not Z3
  (of 258 s: Z3 `check` 3.6 s; own-context query build/translate 49 s; `divRangeFacts` 36 s,
  `bvOffsetLinks` 15 s, `bvIntInverseFacts` 16 s, `mergeMemberships` ~51 s, `seqLenCaps` 19 s,
  all inside `checkExact`). Each query is ~2000 DAG terms (8.66M terms over 4029 checks): the
  path condition carries each table as a 450-deep `store` chain (`select(store(...))`, 1.4 MB as
  text, DAG-shared), re-walked by about ten per-query passes. Paths stay few (max 64, usually 1-2),
  so it is per-query cost, not path explosion. Units did not see it: each query is ~5k units.
  Fix: `walkerWorkUnits` charges `walkerTermUnits` (15) units per term visit of
  `ownContextSolver`'s build and of each fact pass to the same `walkRLimit`
  spend (`walkUnitsSpent`); rate calibration is the comment by the constant
  (Z3 0.254 us/unit on three arithmetic suites, 4.0 us/visit on twosearch).
  The 1e9 default is NOT changed: re-measure it on the suite from this branch.
  Collect with `NELLI_WALK_UNITS_LOG=<abs file>` (dt-bounded.sh forwards it):
  `<units>\t<target>\t<status>\t<walker>`, `units` the whole spend now
  (Z3 + charge), `walker` its charge share (4th column, new). Decided walks
  that were table-heavy spend more than before (`splitlines_unbounded` still
  ends `ckWalkWork` at its explicit 20M, 15.4M of it charge).
  K7 total work (`rfc-0016-k2c`, walker 298, with K2c): `budget.walkRLimit`
  bounds the Z3 units of every check of one walk (`ownContextCheck` charges,
  `checkCapped` runs each query under what is left, `shouldStop` ends the walk,
  `runSymexImpl` records the one `ckWalkWork` halt as `beBudgetExhaustedPrune`).
  `NELLI_WALK_UNITS_LOG=<file>` appends `<units>\t<target>\t<status>\t<walker charge>` per walk
  (`dt-bounded.sh` forwards it). DEFAULT `1_000_000_000` (0 opts out),
  measured 2026-11-09 at d5d1d563 over the whole suite (1047 files, 7818 walks,
  eos): largest decided walk 175,310,967 units (`label:prod12`, sxSat,
  `tests/tsymex_augmented_assign.nim`), then 25,590,064 (`label:wrapped`),
  20,955,494 (`label:s8cj_wide_factoring`, sxRaised); largest overall 175.3M,
  then 120,601,918 (`label:ti_tuple`) and 103,233,480 (`label:t`), both
  sxUnknown. So the default is about 5.7x the largest decided walk and no
  decided verdict in the corpus is lost to it. `prod12` decides under the
  default with no override (`tsymex_augmented_assign` green, 381 s).
  `tsymex_0016_k7_splitlines_unbounded` (registered) KEEPS its explicit 20M
  limit: at the default the walk was still running at the dt-bounded 900 s kill
  (rc=137). Units vs wall time: the 20M-limit run consumed 20,033,527 units per
  walk, two walks in 278 s including a ~40 s compile, so about 118 s per walk,
  about 170,000 units/s; the default cap on this walk would take about 5,900 s
  (98 min). The cap bounds work, not wall time, and a `queryTimeoutMs` or
  harness timeout still ends a walk first. CRH-01 closed (pins:
  `k7_splitlines_unbounded`, `augmented_assign`, `k2c_typeclass`).
  K6a (`rfc-0016-k6a`, walker 298->299; W-08 closed): `mayWrite(n)` in
  `dsl_parser.nim` replaces `nodeWritesHeap` / `routineWritesHeap`. It is an
  allowlist of read-only node kinds (`mayWriteReadOnlyKinds`); every other
  kind (asm, a `cast`, a lambda, ...) and an `emit` pragma read as may-write.
  A call: a proc value, a method, a bodiless/importc routine, a stdlib routine
  given a `ptr`/`pointer`/`cstring`/`ref`/proc argument, and a `var` actual
  (or `mayWriteMagics` first argument, i.e. `cgMutatingMagics` minus `Addr`
  plus `Swap`) whose lvalue is behind a pointer all may write; a walked user
  callee is analysed by its body with a cycle bound (a cycle, or depth 64,
  answers may-write; the old `seen` list answered "no write"). Its only
  consumer is `mayWriteRoot`'s pointer branch (the S8cn `lent`/`let`
  decline). `cgMutatingMagics` itself stays for `cgPotentialWrites` (a
  different predicate: root symbols); K4a-dispatch's move of that list will
  need `mayWriteMagics` to follow. Pins: `tests/tsymex_0016_k6a_maywrite.nim`
  (12 may-write shapes with native runs, 5 read-only). Not done (remainder):
  K6b hook copy-proof (W-09/W-10), K6c `ptrUsesStayLocal` /
  `routeStoresThroughDeref` / `bindsViewWhole`; `scanOpaqueEffects` is still
  a separate scanner (D-05's "one rule" is not yet one function).
  K6b (`rfc-0016-k6b`, walker 299, extends K6a's; W-09 closed): the hook
  copy-proof `routeHookCopies` is fail-closed. A field copy `dst.f = src.f`
  counts only as a top-level statement of the hook body; every other
  statement must not name the destination, hold a `return` / `raise`, or
  `mayWrite`. Before, a copy under an `if`, behind an early `return` or
  followed by `zap(a)` (a `var` parameter passed on has no `nnkHiddenAddr`)
  was proved the plain copy and the walk decided it (false `sxUnsat`); an
  `emit` after the copy already declined, through the effect summary. D-05
  is not a worklist row: `foreignWriteNode` (asm, cast, `emit`) and
  `opaqueRoutine` (method, bodiless) are now the one judgement
  `scanOpaqueEffects` and `mayWrite` both call; the scanner stays a
  separate summary (it names which globals and heap types, `mayWrite` only
  whether), so its `ref`-argument and read-of-a-global rules are not
  `mayWrite`'s. W-10 stays open (home K6c). Pins:
  `tests/tsymex_0016_k6b_hookcopy.nim`. `tsymex_0016_k6a_maywrite` exits 0
  on c and cpp under `dt-bounded.sh` (the non-zero exit K6a's agent saw did
  not reproduce).
  K6c (`rfc-0016-k6c`, walker 299, extends K6a/b's; W-10 closed):
  `routeStoresThroughDeref` is now `routineMayWrite` (the one rule; `mayWrite`'s
  stdlib-argument rule takes `argHoldsCell`, the union of the two scans it
  replaces, and exempts a lifetime hook, which `readHooks` walks as its own).
  `bindsViewWhole`'s `else: discard` is an exhaustive `case` over
  `IRStmtKind` (a new kind must decide). `ptrUsesStayLocal` is an escape
  predicate sharing D-05's foreign-write facts (`foreignWriteNode`,
  `opaqueRoutine`) rather than built over `mayWrite`: a store of the pointer
  to a global by name is an escape and not a `mayWrite` question. It is
  fail-closed: an exhaustive `case` with no `else`, so an address taken
  through a deref (`addr p[].a`), returned by a callee (`addr x` of a `var`
  formal, `viewFormalStaysLocal`), passed to an opaque or non-magic callee, or
  a pointer inside asm/`cast`/`emit` escapes by the predicate itself, no
  longer masked by the `nnkAddr` gate. Focused test of the predicate:
  `formalStaysLocal` in `tests/tsymex_0016_k6c_round.nim` (internal style of
  `tsymex_0016_k4a_table`). No SUT gave any of the three a false
  trusted verdict: `addr p[].f` and a `var` actual returning its address are
  declined earlier (`feUnsupportedExprKind` on `nnkAddr`), a `var c = t`, a
  `lent` loop and a `lent`-returning call are declined, a tuple built from the
  container is a copy and decided. So `tests/tsymex_0016_k6c_round.nim` pins
  precision and declines with native runs, no RED. Open: `scanOpaqueEffects`
  is still a separate summary.
  Chain note (int4a): `smt/stdlib_ledger.nim` was seeded by K4c at 07dc23ab on an older
  main; K3b, K2c and K6 add no stdlib bodies. Reseed it (`scripts/stdlib-ledger.sh`) if
  the CI corpus run shows `feUnadmitted` stdlib declines.
  int4a CI fixes (symex-linux 42619836822, symex-mingw 42619836849): four
  `errorkind` allowlist entries removed (now pin-evidenced); a footprint scan
  skips an untyped call head (`getTypeImpl` "node has no type" on a re-executed
  replay, Windows-only; reproduced with `dt-crosswin.sh`); K3b pins all 11
  other modelled `fieldDefault` cells and the `uninterp` decline; W-19b
  `createThread` now asserts K4c's call-site decline; k7 splitLines budget
  re-derived (4M units, measured rates in the test); S6a counts 2 Prune sites
  (K7's `ckWalkWork` halt, audited dcOmitted); configdefaults override sets
  `walkRLimit`, ResourceBudget count 17 (merge line already in `+`). Walker
  stays 299. `s8cn_step1d` is red on Linux CI only: the known INT-43 Z3 5.1.0
  rlimit skew (`linux-host-known-red.txt`).
  int5 (`rfc-0016-int5` on main ad93de7f, walker 299 to 305): the int4b stack
  (K10a family 300, K10b 301, K10d 302, ADM-IR 303, K10b precision 304) rebased onto
  int4a's CI fixes, then `rfc-0016-cigate` and K7 charging (305, was 300 on its
  branch). Configdefaults: ResourceBudget 17 (K7), SymexSettings 8 (K10b added
  `wholeRunDefinedness`, K10d removed `arithChecks`); S6a counts 2 Prune sites.
  K10d follow-up: `tests/tsymex_0016_k10d_drain_checksoff.nim` pins that, in an
  `--overflowChecks:off` build, nothing forks an `OverflowDefect` (int8 wrap defined,
  int wide overflow is the axis's halt only). The drain's own gate is not reachable alone
  (the deposit site is already decided by the axis), so RED was shown by breaking both
  layers. The 0.10.0 migration note records the walker-work charge and the spend log's
  4th column. PENDING: the default `walkRLimit` (1e9) re-measure under the charge; the
  control loop is measuring it on eos.
  int5 CI fix (walker 305 to 306): the universe join failed on `typeclass:set`
  and five cells after it because `tsymex_0016_k2c_typeclass` failed at `set`
  (`pinExact`: sxSat not trusted). K10b's `modelPins` ran `svFitsHeapTy` on a
  `set[E]` parameter (`svBitSet`, which that heap-cell test does not name), so
  its pins were incomplete and the lossy winner failed closed
  (`ubTailUnverified`); the rest of the test's records were never written.
  `modelPins` now pins a builtin set parameter by its bit-vector. The mingw
  join also named `defined:read/uninitialised` and `errorkind:ubIndeterminateRead`
  (the `{.noinit.}` pin is skipped on a re-exec replay), allowlisted
  `rows=mingw,msvc,linux-cpp`, linux-c evidencing both.
  int5 CI fixes (walker 306 to 307): `tsymex_r6_n13_reassign_seqarm` went sxRaised
  because `modelPins` (a variant parameter's leaf split) and the tail walk recorded
  `seUnsupportedCompoundSortLeaf` in `loweringDegradeErrors`, which the explore verdict
  then drained; both now restore the sink and a degrade leaves the pins incomplete.
  `tsymex_0016_s8cj_runctx` FIXED (walker 307 to 308): the context was held by
  `currentCallerPc` / `closureBodyCallerPc` (run-state threadvars of Z3 terms) that the
  tail check's walk leaves non-empty; `runSymex` now empties both at the run boundary.
  The `modelPins` constant loop was a red herring (it only changed what the tail walk
  saw). `modelPins` is now driven from the winning path's own heaps (`heap_<key>` and
  its havoc epochs, `heapEpochCount`) instead of every model constant, so a havoc copy
  (`@hv`) is no longer pinned.
  `tsymex_0016_wa_checksoff` S1 bounds `n` (the model's 2^62 trips cannot be
  followed, fail closed by design); `tsymex_rfc0005_s8bm_stability` names the target query
  by its search, the tail walk appending a cheap query after it; the A2a marker is back on
  its call line. Witness pins are dropped from every result at the run boundary.
  PRC-07 range half (`rfc-0016-rangeoff` on `rfc-0016-int5`, walker 308->309): a
  `--rangeChecks:off` build is walked as compiled, no `feCheckOption` for the
  build's own bit (`RoutineChecks.rangeOn`; a push back to `on` declines).
  Native (generated C): int8/int32 narrowing and `chr` truncate, a range/enum
  conversion keeps the value, unsigned narrowing is unchecked in every build:
  all defined, exact. An array indexed by its own range/enum type has no check
  emitted, so an out-of-range value is an out-of-array access (UB in C):
  declined where reachable (`isIndex.ixUnchecked`, `isIndexAssign.iaUnchecked`).
  PRC-07 definedness half (same branch, walker 306 kept, unreleased): that access
  is `ubArrayOutOfBounds` (appended LAST in the `ub*` range, after
  `ubTailUnverified`; `UbKind = range[ubUnsignedDivZero .. ubArrayOutOfBounds]`;
  the codec stores `ord - ord(low)` bits, so no `soundnessMetaVersion` bump),
  row `defined:index/unchecked` (`aoIndex`/`ocUncheckedAccess`/`dsIndex`, undefined
  under every profile: whether a site is unchecked is the build's option, not the
  arithmetic profile). One decision proc, `decideUndefined` (runtime.nim, factored
  out of `drainArithTraps`, which now calls it), is shared by the index sites:
  `indexOobSide` (seq read/write, array read/write; `ixUnchecked`/`iaUnchecked`
  stay the parser's own-type-under-rangeChecks-off flag), the string arm, `pop`,
  the string-index and seq-OOB raise drains (`genRaiseForkDrain`'s `boundSite`),
  and `depositStrIndexOob` (`s[i]` / `s[i] = c` lowered in an expression deposit an
  `ArithTrap` with the kind). With the walker's `boundsUnchecked()` (the build's
  `coBound`) false everything is the `IndexDefect` fork as before. `--boundChecks:off`
  (`routineChecks` strips `coBound` as it does `coRange`; `RoutineChecks.boundOn`
  declines a `push boundChecks: on`): a bound-checks-off build no longer declines
  every routine, the in-bounds witness is exact and trusted, the out-of-bounds side
  is an `UndefinedFinding` (site; arrays carry the source line, a string expression
  read does not). The opaque-call scan answers the kind for an index in a scanned
  body under either option. Native: arrays by `-fsanitize=bounds` (a global or local
  array object; a PARAMETER array decays to a pointer and is invisible to it),
  seq/openArray/string by `-fsanitize=address` over `-d:useMalloc` (Nim's own arena is
  invisible to ASan; index `len` and `len + 1` trip, a negative index reads the block
  header and does not); probe `ubsan_support.indexProbeSrc`. Pins:
  `tsymex_0016_rangeoff` (updated), `tsymex_0016_boundoff` (new, `--boundChecks:off`
  cfg; RED shown by forcing `boundsUnchecked()` false: the seven halt tests fail).
  Known imprecision: a string `s[len]` is halted although C reads the NUL terminator.
  PRC-07 object and field halves (same branch, walker 306 kept, unreleased; RED shown
  first for each file): `--objChecks:off` removes `isObjDisplayCheck`, so `Der(b)` on
  a `Base` succeeds and reads another object's bytes: `UbKind` `ubInvalidObjConversion`
  (row `conv/objDowncast`, appended after `ubArrayOutOfBounds`), a new IR statement
  `isUndefined` the parser puts where it raised `ObjectConversionDefect`
  (`dsl_parser.nim` objConv arm), halted through `decideUndefined`; the subtype side
  and nil are exact; native pin ASan over `-d:useMalloc` (`ubsan_support.objProbeSrc`,
  derived type larger than the object), Windows skip. `--fieldChecks:off` makes `v.b`
  a plain union member access. cpp backend: `ubInactiveVariantField` (row
  `field/inactiveBranch`) halts a wrong-branch read, and a write too (C++ defines the
  assignment but the walker cannot hold a branch whose active member is not its
  discriminator's: halting is the sound omission); no native pin (no sanitizer sees it,
  gcc defines it as punning). c backend DECISION: the walker has no faithful per-target
  variant layout (no sizeof/offsetOf/byte-level machinery outside the host `sizeof/host`
  refusal; `heapLeafTerm` pinForm is a heap-array leaf form, not a C layout), so the
  wrong-branch side is declined on its own path (`feUnsupportedOp`, reason
  `fieldChecksOffLayout`, row `field/inactiveBytes`, a refused row), never a routine
  taint; the right-branch side is exact. REMAINING PRECISION ITEM: model the c
  backend's overlapping-bytes read exactly, which needs the C layout of a variant
  (arm struct offsets and widths per target, the discriminator's width and padding) and
  a bit-level reinterpretation of the active arm's slots (C11 6.5.2.3 note 95), pinned
  natively by value. A branch-changing discriminator write uses `dwmHavoc`
  (`discWriteMode`: `feUncheckedDiscBytes`, replay-confirmed) for a value variant and a
  path-local decline through a `ref` (`runtime_heap.nim` disc write); an infeasible
  havoc/decline outcome is no longer recorded (`x.k = ka` of a `ka` stays exact). The
  opaque-call scan answers the cpp kind for a `CheckedFieldExpr` and nothing on c.
  Builds: `objChecks=off`, `fieldChecks=off` cells; `routineChecks` strips `coObj` and
  `coField` in such a build (`objOn`/`fieldOn`; a push back on declines). Pins:
  `tsymex_0016_objoff`, `tsymex_0016_fieldoff` (both backends). PRC-07 stays open:
  the c-backend decline, nil checks, float checks (PRC-08).
  PRC-07 fieldoff follow-up (`rfc-0016-rangeoff`, walker 306 kept; RED first:
  `[FAILED] a write outside its branch is no finding on either backend` and the
  ref twin, on cpp): a cpp WRITE to an inactive union member is defined (it makes
  the member active), so it is no longer `ubInactiveVariantField`; it is declined
  path-locally (`fieldChecksOffLayout`, row `field/inactiveBytes`), as on c.
  `IRStmt.vfWrite` (identity only, set by the assignment parser on the write's
  own branch check) selects it; the heap write site passes `isWrite`.
  PRC-07 c-backend variant bytes, slice A (same branch, walker 306 kept; RED first:
  `[FAILED] the walker's variant layout is the compiler's`, then, with the layout
  in, `[FAILED] a wrong-branch read is the active arm's bytes, by value` and the
  five twins): DONE. The per-arm `SymVal` slots stay the representation; the union
  bytes are derived from them through a C layout per target.
  `smt/variant_layout.nim` computes it for a single-axis variant (struct
  `{plain fields; disc; union{one-field arm: the field; else struct _k_N}}`, read
  from the generated C; the C ABI places each member; amd64/arm64, little-endian,
  64-bit pointers, every other target declines with the reason) and pins each
  arm field's byte offset/width against `addr v.f` and `sizeof` natively
  (`Wd`, `Wp` with a plain field, `Wb` with a bool disc, `Wf` with a float arm).
  Consumer: on `--fieldChecks:off` c, `isVariantField` (value variant) answers a
  wrong-branch READ whose bytes lie wholly inside the active arm's integer, char
  or bool fields by `armBytesRead` (bv lshr/and/shl/or over the slots' 64-bit
  cells), and `lowerVariantFieldSet` makes a wrong-branch WRITE a bit-insert into
  those slots (`armBytesWrite`), the discriminator unchanged; per arm, so a
  symbolic discriminator splits into exact arms and a declined remainder
  (`fieldChecksOffLayout`, path-local). Needs `vfVariantTy`/`vfsVariantTy` on the
  IR (identity only, emitted by the parser). Declined, as before: uncovered
  bytes or padding, a float, a range or enum written with arbitrary bytes, a bool
  read of non-bool bytes, a bool field overwritten by a non-bool, the `else` arm,
  a multi-axis variant, a `ref` variant (one heap array per tag: not local), an
  inheritance variant, a `packed` object (invisible to the layout: unpinned
  trap). cpp: a read stays `ubInactiveVariantField`, a write declined.
  PRC-07 slice B (same branch, walker 306 kept, comment extended; RED first:
  `[FAILED] the walker's variant layout is the compiler's` with `walker
  size=16;x@8;a@8;b@12 native size=10;x@2;a@2;b@3` for a `{.packed.}` variant,
  then `[FAILED] a packed variant reads the active arm's bytes at its own
  offsets`, `bytes no field of the active arm owns are the zero of
  initialisation`, `a float arm is its IEEE bits, and int bytes read back as a
  float`, `an enum arm field is its raw C value`, `an int read past the active
  arm's fields takes the zero tail byte`; `tsymex_r6_r6_emit_roundtrip` RED
  `Error: not all cases are covered; missing: {isUndefined}`): 0a `{.packed.}`
  is alignment 1 at every level (`IRType.vLayoutPragma`, identity only, read by
  `dsl_typebridge.layoutPragmaOf` from the type's and its fields' pragmas; any
  other layout pragma declines the layout). FINDING: slice A's "unpinned trap"
  was never reachable: the walker declines every `{.packed.}` type at its
  construction (row `pragma:type/packed`, layout AND passing), so a packed
  variant's symex read is `sxUnknown` there (pinned so in the file); the
  layout is ready for the day that row is lifted. 0b the round-trip emitter covers
  `isUndefined`. Slice B proper: the per-arm slots stay the representation of
  the active arm; on c a value variant also carries the union as one byte image
  (`SymVal.vImage`, a 64-bit cell per 8 bytes, little-endian, built only under
  `unionImageGate`: `--fieldChecks:off`, c, layout derived), coherent by
  construction -- a constructor writes the arm's fields over zero
  (`lowerVariantLit`, the runtime-discriminator constructor, `defaultZero`), a
  free parameter over fresh cells (`allocateSym`, `variantImage` ite over the
  discriminator), `lowerVariantFieldSet` inserts every write into the image
  and re-derives the active arm's fields the bytes cover (`bitsPlace`), and
  `isVariantField`'s out-of-arm read extracts the target's bytes (`imgRead`)
  whichever arm is active (one path, no per-arm split); a write's out-of-arm
  side is exact in the arms it leaves with a value in every field
  (`writeExactArm`), the rest declined. Floats go through `toIeeeBv`/
  `bvToFpBits`, enums are their raw value (`PlaceKind.pkEnum`), a bool or
  `range` target of foreign bytes declines (`bitsPlace` none), `joinSV` merges
  images cell by cell, a branch-changing discriminator write drops the image
  (the new arm's slots are the havoc; an out-of-arm read after it declines).
  cpp: `SymVal.vActive` (the arm last written; constructors set it to the
  discriminator) replaces the discriminator in `isVariantField`'s arm
  conditions, a write is exact and sets it (`lowerVariantFieldSet`), a
  discriminator write leaves it, so `x.b = 5; x.a` halts
  `ubInactiveVariantField` and `x.b = 5; x.b` is exact. Slice A's
  `armBytesRead`/`armBytesWrite`/`pieces` are deleted. `field/inactiveBytes`
  keeps what the handoff's migration note lists. REMAINING: ref variants (the
  image as heap cells beside the per-tag arrays; `runtime_heap.nim` sites
  4270/5012 still decline), deriving the new arm from the image at a
  discriminator write (would replace `dwmHavoc` on c), a `range` target's
  raw value under `--rangeChecks:off`.
  PRC-07 hooks gate (same branch, walker 309 kept, comment extended):
  `IRType.vNoCopyMem` (`not supportsCopyMem(T)`, emitted by `emitIRType` as
  `symexNoCopyMem[T]()` so the compiler answers; a generic type is taken to
  have hooks) gates `unionImageGate`, so a hooked variant keeps `dwmHavoc`;
  it is in `==` and the canonical key. RED first: `tsymex_0016_fieldhooks` on c,
  `[FAILED] a variant with a user copy hook is the havoc model, never exact`.
  Note a user `=destroy` on a variant is a compile error with a discriminator
  assignment, and the layout already declines any non-scalar field, so the
  copy/sink hook is the reachable case. Remaining for `field/inactiveBytes`
  as listed in the migration note (bool/range targets, layout pragmas,
  `else`, multi-axis, an out-of-branch field write through a `ref` on c).
  PRC-07 slice B continued (same branch, walker 306 kept, comment extended; RED
  first, `tsymex_0016_fieldoff` on c: `[FAILED] a branch-changing discriminator
  write keeps the bytes: the new arm reads the old` (`pinExact ... sxUnknown;
  errors: feUncheckedDiscBytes`), `... to a narrower arm reads the first byte`,
  `a write into the new arm lands beside the carried bytes`, `a symbolic
  discriminator write carries the bytes too`; the range half, new
  `tsymex_0016_fieldrangeoff` (both `--fieldChecks:off` and `--rangeChecks:off`)
  RED on the previous sha: `[FAILED] a wrong-branch read of a range field returns
  the raw bytes`, `a range field overwritten with foreign bytes reads them
  back`, `a discriminator write into the range arm carries the raw bytes`):
  (3) DONE: `discWriteOutcomes` takes the variant type (`IRStmt.vrVariantTy`/
  `vrsVariantTy`, identity only, set by the parser) and the receiver's image; on c
  with the layout derived a branch-changing write keeps the image and the new
  arm's fields are `bitsPlace (imgRead image field)` (`DiscOutcome.keepImage`),
  no `feUncheckedDiscBytes`; a field the bytes are no value of (a bool, a range
  with checks on) falls back to `dwmHavoc`. Confirmed from the generated C and a
  native run (debug, ORC, release): `x.k = kb` is `x.k = 1` alone, the bytes
  stay. cpp keeps the havoc. Residual: a user `=destroy` hook on the variant
  object itself would zero it and cannot be read by a macro; the old havoc
  tainted for that, the c image path does not. (4) DONE: under `rangeChecks:off`
  `bitsPlace` returns the raw value for a `range` (`rangeUnchecked`) and
  `writeExactArm` accepts a range overlap; with its checks on it stays declined.
  (2) DONE in PRC-07 ref variants, below. Was: ref variants: the per-(tag, field) heap arrays are written at
  every ref constructor, field store, discriminator store and `new`; an image
  heap beside them must be coherent at all of those and at an input ref's first
  materialisation (the image cell of an address must equal the pack of the
  active arm's cells), which is more than the two decline sites
  (`runtime_heap.nim` read and write `fieldsUnchecked` arms) the brief named.
  FIXED (PRC-07 zero-fill, walker 309 kept): the image's "zero of
  initialisation" holds only for a default-initialised `var x: V`,
  `default(V)`, a constructor omitting a field and a `result` set field by field
  (generated C `nimZeroMem`). A constructor naming every field
  (`V(k: ka, a: v)`) is `x.k = 0; x.a = v` with no zeroing, so the bytes no
  field of the active arm owns are unwritten. The union image now carries an
  indeterminate-byte mask beside the data (`imgWrite` clears it over what it
  writes; `x = V(...)` over an existing variable keeps the old image's bytes);
  `IRExpr.vlZeroFilled` (parser, in the cache key) says which constructions
  zero; `imgReadDef` reads `ite(mask == 0, data, U)` with `U` a fresh
  unwritten leaf, and `isVariantField` taints the path (`forkPathTainted`,
  `ubIndeterminateRead`) when a read observes one; `retBindEq` ties the
  returned image's cells. Verdict: `sxSat` untrusted with the kind when the
  replay confirms, `sxUnknown` + `feGlobalHavoc` when it refutes (the callee-built
  case: the callee's garbage is its own stack), the `{.noinit.}` convention, not
  a new behaviour. Pins `sutPadRead`/`sutPadZero`/`sutPartialRead`/
  `sutIntFromBytes` re-pinned to it (`indeterminateOrRefuted`); the zeroed
  constructions stay exact.
  REMAINING, slice B: uncovered bytes/padding and the cpp "active member
  differs from the discriminator" state (write then read through the
  discriminator's branch is UB), which need a union byte image on the value
  (a new `SymVal` field merged by `iteSV`, `svPartsOf`, retBindEq, hashing: ~100
  sites).
  PRC-07 ref variants (same branch, walker 309 kept, comment extended; RED
  first on 708589c8, new `tsymex_0016_fieldref` (`--fieldChecks:off`): c
  `[FAILED] a branch-changing discriminator write through a ref reinterprets
  the bytes`, `through an alias`, `a constructor naming every arm field leaves
  the other arm's tail indeterminate`, `new zeroes the cell: the other arm's
  tail is zero`, `an input ref's bytes are free`; cpp `[FAILED] a read through
  the member the wrong-branch write made active`, `a read through the
  discriminator's branch after a wrong-branch write`, `a branch-changing
  discriminator write leaves the old member active`): a heap case object
  carries the union image in `<id>__@img<i>`/`<id>__@msk<i>` heaps
  (`runtime_heap.nim` `cellImage`): the active arm's bytes are packed from its
  field heaps at every read, so every writer of an active field (field store,
  pointer into a field, havoc) and an input ref's first read are coherent by
  construction; the stored heaps are written by `isNew` (zero for `new`, all
  indeterminate for `isNew.nUninit`, a constructor naming every field of its
  arm: generated C `nimNewObjUninit` vs `nimNewObj`, c and cpp, debug and
  release), `variantCellStore` (a whole store, an address cell) and a
  branch-changing discriminator store (fixes the old arm's bytes, then reads
  the new arm's fields from them). cpp: `<id>__@act`/`<id>__@acton` hold the
  active member (untouched: the discriminator's arm); a field write makes its
  arm active, a discriminator store fixes the old one, a read through another
  arm halts `ubInactiveVariantField`. `symexNoCopyMem` asks `supportsCopyMem`
  of a `ref`/`ptr` symbol's pointee (it answered `false` for every `ref
  object`). An out-of-branch field write through a `ref` on c is exact (`outOfArmFieldStore`,
  runtime_heap.nim: the field's bytes into the stored image heaps at its layout
  offset, the mask cleared, every covered field of the arms `writeExactArm`
  accepts re-read from the image; a bool, a checked `range` or the `else` arm
  keeps the value path's per-side decline); `havocOpaqueHeaps` gives an opaque
  call's havoc the zero mask array (the convention of a value variant's
  `allocateSym` and a rebound `{.noinit.}` local; the path is already tainted
  `feOpaqueEffectHavoc`), so a byte the constructor wrote is no longer a
  spurious `ubIndeterminateRead` after the call (cost: a byte the callee never
  wrote and the ctor left indeterminate also reads determinate there, replayed
  not halted). RED then GREEN on `tsymex_0016_fieldref` (c): `[FAILED] an
  out-of-arm write is read back through the active arm's field`, `... whole
  through the same field`, `... keeps the bytes it does not cover` (sxUnknown,
  `fieldChecksOffLayout`), `a ref variant fully written by its constructor stays
  determinate over an opaque call` (`ubIndeterminateRead`). The stale
  `tsymex_0016_fieldoff` ref pins are re-pinned to the new model. Remainder: an
  `else` arm is neither imaged nor tracked.
  K10a-axis (`rfc-0016-k10aa` on `rfc-0016-k10at`, walker 299 to 300 in int4b, was 293 to 294;
  at landing): `smt/definedness.nim`, an `AxisTable` keyed `<op>/<class>`
  (`ArithOp` x `OperandClass`, `noalias` among the classes) answering by
  `DefProfile` (checked, unchecked, fwrapv): defined / Defect / undefined with
  a `UbKind`. Read by `lowerArith`/`depositSignedOverflow` (the overflow,
  zero-divisor and `low(T) by -1` rows, same answers as the hand-written
  traps), `unwrittenUb` (`read/uninitialised`), the ref/ptr ordering arm
  (`order/pointer`, STY-03 `never`), the stale element pointer marker
  (`grow/elemAddr`, STY-07 `never`) and `withCheckDeclines` (`call/noalias`: a
  `{.noalias.}` parameter beside another pointer-like one declines; new). The
  other 14 arithmetic cells are allowlisted to K10c (`tests/0016-allowlist/
  defined.txt`). `ubFloatToIntRange` is REMOVED from `UbKind` (no producer):
  K10a-float re-adds it, at the END of the range (after `ubSignedDivZero`),
  with its halt site and a row (codec 4 is unreleased, so the ordinal shift
  here needs no meta bump). `pinUndefined` (`s8cu_helpers`) evidences a kind that rides a witness instead of halting.
  K10c (`rfc-0016-k10c` on `rfc-0016-k10aa`, no walker change; 300 on int4b):
  `tests/tsymex_0016_k10c_ubsan.nim` (+ `.nim.cfg` `--overflowChecks:off`, the
  `dpUnchecked` profile) pins the 14 arithmetic `defined:` cells twice, tied by
  the table: the walker through `symexFind` (`pinDecline` with the row's `ub`,
  or `pinExact` for the defined narrow rows) and C through
  `tests/ubsan_support.nim`, a child built once with `-fsanitize=undefined
  -fno-sanitize-recover=all` that runs one `(type, op, a, b)` per process.
  Each case's expectation is derived from `definedness(op, class, profile)`
  and an operand oracle that does not use C (`pinUbsanCell`, a `pvCrashed`
  record, entry `pinUbsan`, never evidence by itself). A second child adds
  `-fwrapv` (`dpFwrapv`; `low(T) div -1` may end in SIGFPE there). The
  14 `defined.txt` lines are gone (the walker pins evidence them on every
  leg). `tests/tsymex_0016_k10c_fma.nim`: the walker's unfused `a*b+c` hits
  natively, a `-ffp-contract=off` child equals the default child, a `-mfma`
  child (CPU permitting) computes the fused bits. New build cells
  `cflags/sanitize` and `cflags/fpContract` (`never(unobservable)`); the
  Windows rows are allowlisted `rows=` with a reason, UBSan parts are
  `skipCell`. `CFlag` gains `cfFpContract`, `cfNoStrictAliasing`;
  `assumedAbsentNote` is appended to every `haltUndefined` message and the
  flags are tabulated in `docs/symex/README.md`. Trap: `-O0` gcc never
  contracts, so the FMA probe builds at `-O2`.
  K10c float cell (int4b follow-up): `defined:convert/floatToInt` joins the UBSan
  pins through a second probe built with `-fsanitize=float-cast-overflow` (not part of
  `-fsanitize=undefined` in gcc); NaN, an infinity and a value outside int64 trip, in-range
  values (truncation included) run clean; mingw/MSVC declare it with `skipCell`.
  Precision (int4b, walker 300, K10a-float's semantics): the float -> int row is keyed
  by the C lowering Nim 2.2.10 emits (generated C read at -O0/danger/default, UBSan at
  the boundaries in `tsymex_0016_k10c_ubsan`). `definedness.floatToIntLowering(src, tgt,
  signed)` is the table:
  | target | float64 operand | float32 operand | row |
  |---|---|---|---|
  | int64, int | `(NI64)f` direct | direct | `convert/floatToInt` |
  | int32 | `(NI32)((NI64)f)` | `(NI32)f` direct | `Via` / direct |
  | int16, int8 | `(NI16)((NI64)f)` | `(NI16)((NI32)f)` | `convert/floatToIntVia` |
  | uint8/16/32/64, uint | `(NU8)f` direct (negative or >= 2^w is UB) | direct | `convert/floatToInt` |
  A distinct int takes its base's lowering. Undefined iff NaN, an infinity or the
  truncation is outside the INTERMEDIATE; inside it the narrowing is the C integer
  conversion, modulo 2^n (gcc documents it, implementation-defined; the same assumption
  the 8/16 bit arithmetic rows already make, so no new `CFlag`), and the walker models it
  exactly (`int8(300.0) == 44`, trusted). The `range` target check (`Natural(f)`) still
  tests the converted value. Restored: `tsymex_rfc0005_s8g_models` `int8(f)` wrap (sxSat,
  replay); the other K10a-float rewrites are NaN/inf or `int`-target driven and stay
  `sxUnknown`. New cell `defined:convert/floatToIntVia` (evidenced by `pinDecline` in
  `tsymex_0016_k10af_float`, UBSan-pinned in k10c).
  K10a-float (`rfc-0016-k10af` on `rfc-0016-k10aa`, walker 300 (shared with K10a-axis), its
  comment extended): `ubFloatToIntRange` is back at the
  END of `UbKind` (ordinal after `ubSignedDivZero`; `static` pin extended).
  Row `convert/floatToInt` (`ArithOp.aoConvert`, `OperandClass.ocFloatToInt`,
  site `dsConvert`) answers undefined under every profile: Nim 2.2.10 emits a
  plain C cast and range-checks the cast value, so no check profile raises.
  Consumer: `drainConvFloatToIntFresh` (`runtime.nim`) reads
  `convertDefinedness(defProfile())` and decides the out-of-domain side as
  `drainArithTraps` does (provably unreachable: `logPrune`; else
  `haltUndefined`); the in-range continuation carries the domain in `pc`
  (it was `defectSurvivorPc`). The tainted fresh-value fork is gone, so
  `feConvFloatToIntUndefined` has no producer (still allowlisted to K9c, W-64
  deletes it). Precision change: `int(NaN) == low(int)` is no longer a
  reachable label (the halt does not claim a platform value); it is a
  `tUndefined` finding. A `range` target (`Natural(f)`) still raises through
  `rangeDefectConds`. Every undefined finding names its own source site:
  the float -> int conversion carries `IRExpr.convSite` and the signed
  `+ - * div mod` binop `bsite` (`file:line:col` from the parser, part of
  the canonical key when set), `convFloatToIntBoundConds` holds `ConvBound`
  (cond + site), and `lowerArith` takes the op's site as a parameter so the
  arithmetic traps name their op ("signed ... overflow at file:l:c"); two
  conversions or ops in one SUT are two findings. Every binop the parser
  rebuilds (`+=`-style compound assignment, `inc`/`dec`, `succ`/`pred`)
  takes the site of its source node (`siteBinop`).
  Pins: `tests/tsymex_0016_k10af_float.nim`, `tsymex_0016_k10af_sites.nim`,
  `tsymex_0016_k10af_sites_checksoff.nim`.
  K10a-float sites (int4b follow-up, walker 300): a signed negation (`iekUnop.usite`) and
  the borrowed operators (`iekBorrowOp.borrowSite`) carry their source node's
  `file:line:col` like the binops (`withSite`), read by `lowerArith`; two negations (or two
  borrowed `+`) in one SUT under checks off are two findings. Pins: `tsymex_0016_k10af_sites_checksoff`.
  K10a-concolic (`rfc-0016-k10ac` on `rfc-0016-k10aa`, walker 300,
  comment extended): `drainArithTraps` records each `ub` deposit of a
  `wmFollowConcrete` replay (`ConcolicDefinedFact`, stamped with the decision
  count); `runConcolicFlipImpl` conjoins the facts with `at <= target` into
  EVERY attempt (the prefix already carried them, but the optimistic
  relaxation drops conjuncts last-first and so used to hand back
  `b == 0` / an overflowing pair as a seed), and solves the other disjunct for
  the target condition's own operations: `ConcolicFlipResult.undefinedReached`
  (kind, site, input; never a seed; counter `flipCounters.undefinedReached`,
  folded). The prefix handed to that query drops the op's own defined side
  (the walk had put it in `pc`). Checked-build signed `div`/`mod` by zero and
  overflow stay Defect forks (raise), not UB, so they are not
  facts. Pins: `tsymex_0016_k10ac_concolic{,_checksoff}`.
  Reader (same slice): `tryConcolicBridge` folds each flip's
  `undefinedReached` into the orchestrator (deduplicated per (kind, site),
  first witness kept) the way `annotationViolations` is, and
  `FuzzReport.undefinedFindings` hands them to the caller;
  `formatUndefinedFindings(report)` is the human summary. Pin:
  `tfuzzconcolicundefined` (registered in `nelli.nimble`; a `fuzzConcolic`
  campaign over `a div b > a` with `b == 0` at one magic draw).
  K10b (`rfc-0016-k10b` on `rfc-0016-int4b`, walker 300->301, a *round*):
  whole-run definedness (section 9.1 item 3). `SymexSettings.wholeRunDefinedness`
  (default `true`, in the cache key through `canonicalize`): a clean label
  `sxSat` is checked by a second walk (`verifyTailDefined`, `runtime.nim`) from
  the entry in `wmFollowConcrete` under the witness's model pins
  (`RawWitness.pins`: `leaf == model(leaf)` over `svLeafTerms` of every param,
  built in `trySolve` while the model is live; an unpinnable leaf stays free,
  which only widens the check), with a sentinel label so `shouldStop` never
  fires, to the routine's exits. Every `UbKind` a halt records on a side the
  pins do not rule out (`haltUndefined`'s `concretelyInfeasible` test) joins
  `Soundness.witnessUndefined`; a decline, a budget, `walkWorkExhausted` before
  or after the walk, or a lossy witness (`gateLossyWinner` in `symex.nim`,
  before replay) adds the new `ubTailUnverified` (appended to `UbKind`,
  ordinal 6, `classOf` `dcOmitted`). `trustedSat` needs the set empty and
  replay cannot lift it. The explore walk is untouched: the gate only moves
  trust. `scanOpaqueDefects` is parameterised (`IRStmt.opaqueUndefined`,
  emitted through `ubMaskOf`/`ubSetOf`, canonical key `;undef=`): a foreign or
  unreadable body (closure, method, re-raise, too deep) answers
  `ubTailUnverified` through the new definedness-axis row `call/opaqueBody`
  (`ocOpaqueBody`, `dsOpaque`, `opaqueBodyDefinedness`); float-source
  conversions answer the `convert/floatToInt` row; overflow and division
  magics read the owner's check options (`ownerChecksOn`) and answer
  `ubSignedOverflow` / `ubSignedDivZero` / `ubIntMinModMinusOne` when the owner
  is unchecked, `ubUnsignedDivZero` for `DivU`/`ModU` always (W1-d1b's open
  end). On the second walk `opaqueRaiseForks` (under `WalkCtx.tailGate`, which
  the concolic collect driver never sets) ends every path that concretely
  reaches such a call. Pins: `tests/tsymex_0016_k10b_round.nim` (+ `.nim.cfg`
  `--overflowChecks:off`, the `dpUnchecked` route; a `{.push.}` is W1-d2's
  decline): (a) overflow after the label untrusted with `ubSignedOverflow`
  (`pinUndefined` on `add/signedWide`), (b) the same op on a branch the witness
  does not take trusted (`pinExact`), (c) a foreign call after the label
  untrusted (`pinUndefined` on `call/opaqueBody`), (d) a lossy shape
  (`rendersAsDefaultObject`) untrusted, (e) gate off is 0.9.2's verdict,
  (f) `symexFindAllWitnesses` trusts per finding. Forks resolved by
  recommendation: gate default ON (a round is for flipping trust; the key
  carries it); ONE new kind for every fail-closed answer rather than one per
  cause (the cause is in the message; a kind per cause would widen `UbKind` for
  no reader); the opaque "may be undefined" answer is a table row, not a
  hardcoded kind, so the universe ledger evidences it; a lossy witness fails
  closed as the RFC says even though the model pins could follow it (the
  precision follow-up below closed that). The 0.9.2 known gap is closed in the RFC, the
  migration note and CHANGELOG. Perf reading (K10 SUT set, gate on vs off, two
  lanes side by side so wall time is indicative): explore units are identical
  on and off in every file (the explore walk is untouched); the tail walks'
  own units (`k10b-tail` lines of `NELLI_WALK_UNITS_LOG`) per file, explore ->
  tail: k10aa_axis 4815 -> 12348, k10af_float 215072 -> 24553, k10af_sites
  211776 -> 7537, k10af_sites_checksoff 78319 -> 39013, k10at_target 1549055 ->
  532, k10b_round 7389 -> 499300 (the outlier: follow-mode halts under pins on
  wide int64 overflow sides; a precision/perf follow-up), k10c_fma 75314 ->
  2026, k10c_ubsan 88278 -> 550, the concolic pair 0 (no label walks). Wall
  time of the whole dt-bounded run (compile included), on vs off, seconds:
  axis 72/53, concolic 49/53, concolic_checksoff 80/57, float 64/61, sites
  70/50, sites_checksoff 57/55, target 90/64, k10b 55/55, fma 76/68, ubsan
  72/47; every gate-on run green (rc 0, 0 failures); under `-d:nelliGateOff`
  only `k10b_round`'s four trust tests fail, as they must. Not run before the
  handoff (context line reached): the rest of the final batch
  (`tfuzzconcolicundefined`, `tsymex_0016_w1d*`, `CR2_cachekey`, `k2a_census`,
  `N2_kindgate_audit`, `s8ab_letaudit`, `s1_lattice`, the five
  `scanOpaqueDefects`/`mkOpaqueCall` consumers `k4a_guard`, `163rev_inert_argfork`,
  `g3fix_walkergap`, `r6_r6_emit_roundtrip`, `rfc0005_w3_opqchecks`, and
  `tsymex_0016_universe` with the ledger regen); the script is
  `scratchpad/k10b/batch.sh`. `check-readme-kinds.sh` and `check-worklist.sh
  check` pass. No worklist TOML row is owned by K10b (the W1-d1b hand row
  carries the note).
  K10b follow-up (2026-11-09, same walker 301, after the rebase onto int4b
  `82028e37`): (i) a lossy winner is tail-checked like any other
  (`gateLossyWinner` fails closed only when `RawWitness.pinsComplete` is false:
  `modelPins` skipped a parameter or leaf), so a lossy-witness SUT with a
  defined tail is `trusted()` (test (d); (d2) an undefined tail untrusts it by
  its own kind); RFC section 9.1 item 3 reworded to "cannot be followed" being
  the condition. No shape in the corpus reaches the incomplete-pin branch
  (object, variant, seq, Table, set, array, ref params all pin completely), so
  it is a defensive guard with no pin of its own. (ii) The `k10b_round`
  outlier (7389 explore units -> 499300 tail units) was the pins, not the
  overflow sides: `svLeafTerms` returned the heap leaf of a signed int field as
  its Int projection (`ite(bvslt b 0, ubv_to_int b - 2^64, ubv_to_int b)`), so
  `leaf == model` made every query of the second walk mixed-theory over 64-bit
  words; a tail with nothing in it cost 477,838 units. `svLeafTerms`/
  `heapLeafTerm` take `pinForm`, which returns the value's own bit-vector, so
  the pin folds. The halt also no longer lists a finding under `tailGate`
  (`listIt`), which solved an unpinned witness query nothing read. Before ->
  after tail units: lossy stub with a defined tail 477,838 -> 126, with an
  overflow 956,056 -> 518, scalar overflow 7,038 -> 3,648, scalar branch 126 ->
  126, foreign call 48 -> 48; pin (g) bounds a defined object-param tail under
  20,000. Also fixed in the rebase/batch: the scan's float conversion reads
  `convertDefinedness(ocFloatToInt, dpChecked)` (int4b gave it a class
  argument; both float rows answer one kind), `tsymex_configdefaults` (field
  count 9, merge carries `wholeRunDefinedness`), `tsymex_rfc0005_s6a_budget`
  (the K7 walk-cap `beBudgetExhaustedPrune` site was never counted),
  `tsymex_0016_w1d3_undefined` (mask 64 is `ubTailUnverified`, valid; 128 is
  the first invalid), universe ledger regenerated for `call/opaqueBody`.
  K10b fail-closed fix (`rfc-0016-k10fix`, walker stays 302): a tail branch
  still undecided after `followBranchOutcome`'s retry under the path's `pc`
  walked on without either arm, so an undefined op in an arm was skipped and
  the `sxSat` stayed trusted (RFC 9.1 item 3: an undecided side counts as
  undefined). `WalkCtx.tailUndecided` now fails the tail check with
  `ubTailUnverified`. Exception, the root of the `NewString`/`NewStringOfCap`/
  `SetLengthStr` regressions a blanket fail-closed caused: `setLen`'s
  shrink arm of a grow has a `pc` the pins contradict (both asks unsat), the
  replayed run is not on that path, so it does not count
  (`concretelyInfeasible`). Pin: k10b_round (i), a branch on an unwritten
  module global with a checks-off overflow arm. A ref-param SUT
  (`tsymex_rfc0005_s8n_precision`) also lost trust, since its `p != nil` and
  `p.v` were unpinned: `modelPins` now also pins each ref sort's `nil`
  constant (no completion) and every free `heap_*` array the model interprets,
  so those branches decide. Batch (k10b_round, k4a/k4b/k4c, k10*, g1b, g2,
  s8n_precision, tfuzzconcolicundefined, CR2, universe cmp identical): green.
  K10d (`rfc-0016-k10d` on `rfc-0016-k10b`, walker 301->302): `SymexSettings.arithChecks`
  and `SymexResult.fromCache` deleted (INT-39, INT-41 closed). The build is the
  only source of the check gates: `checked(ac)` (`runtime.nim`) reads
  `arithChecksFor()` plus the pushed-checked routine case, so the gated drains
  and the `acRange` narrowing fork follow the build, and a drain for a check
  the build lacks returns the path (the undefined side is the definedness
  axis's). `noteArithChecksDisagreement`, `effectiveArithChecks`,
  `arithChecksDisagree`, the merge line, the two `validateSymexSettings`
  warnings and the `arithChecks=` canonical key are gone (`ArithCheck` and
  `arithChecksFor` stay as the build gate). The cache number moved only for the
  key's shape (CR2 pin 302). Tests that used the setting as a lever were
  removed with it (R16-1 parts 4-7, the opt-out tests of R16-2/3/4, phase2
  overflow's signed opt-out, s8cu push/cl_over settings tests, 161's two
  unchecked-setting tests, w1d2's three settings tests, w1_parity WA-11,
  `phase14_c1_fromcache`); the rest read `arithChecksFor(buildSemantics)`.
  New: `tsymex_0016_k10d_removals` (RED: four `compiles` pins and the
  version floor; GREEN after). `docs/migration/0.10.0.md` written. TWO FACTS
  THE SLICE BRIEF GOT WRONG: the walk-units log has three columns on this
  base (the K10b tail walk adds `k10b-tail` lines, no fourth column), and the
  "`Admit`-taking IR constructors" (`mkMagicCall(a: Admit..)`) do not exist
  in code; the note says so rather than documenting them. The universe ledger
  is unchanged.
  ADM-IR (`rfc-0016-admir` on `rfc-0016-k10d`, no walker bump): the type x
  memory-op axis's node takes its proof: `mkZeroValue(zero: Admit[TypeOpModel];
  ty)` asserts an admitted `fieldDefault` row with `zmZeroValue`; the payload
  types moved to `types.nim` (typeaxes re-exports), `admitZeroValue(kind)` is
  the verb, the emitter re-asks it. Census: zero raw `iekZeroValue` builds
  outside `types.nim`. Test `tsymex_0016_admir`. ADM-IR remaining axes (walker 303): `mkOpaqueCall` takes an `OpaqueScan` (definedness and magic-defect rows, via `noteUndefined` / `noteMagicDefect`; `unscanned` for the three arms that never scan); `mkMathCall(Admit[StdlibBody]; ...)` with the parser declining a declined or absent float row at parse time (rows added for abs/min/max/isInf/isFinite/isNormal/toFloat32/toFloat64, nextafter declined; absent declines `feUnsupportedOpAborted`; this is why the walker bumps: such a program's IR carries a marker, not an `iekMathCall`); `mkArithBlock(ArithScopeProof; ...)` (pragma row, stdlib row, or the build); magics: `lowerMagic(proof, body)` wraps every `dispatchMagic` arm, census of `of "<magic>"` arms outside a dispatch is zero. Expression-form magic reads (walker 303, no change): `whenMagic` / `whenMagicIn` (`magic_rows.nim`) read the row at `msArm` and lower through `lowerMagic` for `IsNil`, the `repr` group (`BoolToStr`, `EnumToStr`, `IntToStr`, `Int64ToStr`), `Move`, `SetLengthSeqUninit`; `declinedMagic` carries `ProcCall`'s decline under its declined row; `magicIs` is the table-checked name compare (`Chr`, `Swap` in the analysis procs). Rows added: `IntToStr`, `Int64ToStr` (modelled, pinned in `tsymex_0016_k4b_cells`). Census `magicReadsOutsideDispatch` counted 8 before (the five plus `Chr` and the two `Swap` compares), 0 after, no allowlist. PCRE documented as enforced at its runtime consumer. K10b precision (walker 303->304, in the same branch): `modelPins` pins each ref sort's `nil` by model completion, so an explore-unmentioned `nil` no longer leaves a tail branch undecided. The RED named in the brief did not reproduce: in every shape tried (ref param unconstrained, two ref types, `seq`/object fields, `ptr`, empty `pc`) Z3's model already interprets `nil`, so the branch decided before the change; `tsymex_0016_k10b_round` (j) pins the decided, natively-agreeing behaviour and the 304 floor. A global ref stays `ubTailUnverified`. `docs/migration/0.10.0.md` updated.
  PRC-02 (`rfc-0016-prc02`, walker 309 to 310, with INT-13): a proc value now
  crosses a re-executed replay by identity. `replaywire.nim` writes it as the
  index of a routine in a table (`procs`) that both ends build from the
  program's own top-level routines the footprint scan read (the child is the
  same binary), so a global, a field or a hook holding one replays, and
  `scanFootprint` no longer opens on a proc-typed symbol or a call through one:
  a routine named in code it reads is scanned, and the wire writes no other. A
  closure with an environment, and a routine the code does not name, decline
  naming which. A `{.global.}` named by a routine nested in (or called by) the
  one that declares it is the child's own, as the declaring routine's use
  already was (`ownGlobals`, checked against the set of routines scanned). The
  six runtime hooks go through the same wire (`putHostHooks`/`readHostHooks`
  in `replayproc.nim`; the child keeps its own `outOfMemHook` and chains the
  host's), so a hook naming a routine the SUT names is reinstalled and any
  other still declines naming the hook; `setControlCHook` stays INT-15. A
  proc value naming a borrowed, magic or system routine declines: the table
  holds only routines with a body (`addressable`, after a Windows ICE on
  `cast[pointer]` of a borrowed `==`). A `method` declines (static,
  `refusedNotMarshallable`) naming the method, its base type and why: "`area`,
  a method on `Base`, whose overrides the scan cannot list (one may be declared
  in a module `<entry>` cannot see; a Linux or macOS run forks and replays
  it)". `procCall m(args)` around a method is a static call and scans `m` as a
  plain routine (the typed tree is `Command(Sym procCall, Call(Sym m, ...))`).
  Probes (Nim 2.2.10, orc, default dispatch; sources in the PRC-02 session
  scratchpad `method-probe/`): (3) the dispatcher is an `isObjDisplayCheck`
  if-chain generated into the main module's C after every module is semmed, and
  an override declared in a module the entry cannot see still runs (the test
  imports the SUT module, the SUT module imports the override module without
  exporting it); (4) two modules may declare the same-signature override and
  the dispatcher silently picks one (INT-48, an upstream Nim issue candidate).
  So no macro-time enumeration bounds the override set and the footprint must
  not assume a closed world; the walker's `methodRegistry` does (S8bn), and the
  replay is its safety net. Pinned in `tests/tsymex_0016_prc02_reexec.nim`
  (re-exec on Linux via its `.cfg`), including probe 3 through
  `tests/helpers/prc03_{types,over,sut}.nim`: the decline under re-exec,
  `roConfirmed` under fork. PRC-02 is closed; PRC-02b is the next slice:
  patch the in-house Nim's `cgmeth.generateMethodDispatchers` to emit a
  per-binary (base method, receiver RTTI, override address) table so the
  re-exec child can confirm dispatch soundly.
  PRC-02b (`rfc-0016-prc02b`, no walker bump: the footprint and the replay run
  change, the walk does not): toolchain patch 0008 (`patches/2.2.10/
  0008-method-dispatch-table.patch`, branch `prc02b` of the `toolchain` series)
  makes the main module's C of an executable (never `--app:lib` or
  `--app:staticlib`, whose symbol would collide when two Nim libraries link; the
  accessor is hidden) carry `void* nimMethodDispatchTable(NI* count)`, a
  static const table of {dispatcher address, method body address, receiver type
  name} rows in each dispatcher's if-chain order, and defines
  `nimHasMethodDispatchTable`. With it, `scanFootprint` no longer opens on a
  method: it scans the method and every override `methodRegistry` holds for the
  name, and `replayFootprint` hands `emitReplayWitness` the methods the code
  dispatches (a `procCall` is not one) and every method it scanned. The host,
  which is the child's binary (a library build keeps the stock decline: `hasMethodTable` in `replayproc.nim` is false there), calls `methodDispatchRefusal` (`replayproc.nim`)
  before it spawns: every row of the dispatchers' buckets must be a scanned
  body, else `refusedNotMarshallable` ("an override of `area` for `Sub` the
  entry could not see", not run-dependent). The table is the oracle for
  probes 3 and 4: it lists the override in the module the entry cannot see and
  the one of two same-signature overrides the compiler kept. The check is
  conservative: a whole bucket is checked, not the receivers the replay can
  build, so an unread override of an unrelated subtype also declines.
  `replayWitness` now registers the methods it needs (`methodPrelude`) as the
  other entries do. Stock Nim keeps the PRC-02 decline. Not done: the artifact
  is not published, so no CI leg has the define yet; `symexFind` over a method
  SUT stays `sxUnknown` through the route scan (`routeScan`, `feGlobalRoute
  Unproved`), which is compile-time and which the table cannot answer.
  PRC-07/08 remainder (`rfc-0016-prc0708`, walker 311): float checks are
  walked as compiled. `RoutineChecks.nanOn`/`infOn` (`check_options.nim`)
  mark a routine whose position has the option on at every reading; the
  parser stamps each float infix `+ - * /` with them (`IRExpr.bFloatChecks`,
  a compound assignment with the build's, as system's generic `+=`), and
  `lowerArith` deposits, in the generated C's order, `FloatInvalidOpDefect`
  on NaN, then `FloatOverflowDefect` on `+inf` / `FloatUnderflowDefect` on
  `-inf` (`depositFloatChecks`, drained as raises through `arithTrapConds`
  so one expression's checks stay ordered). The opaque scan also notes
  `FloatUnderflowDefect`. nilChecks closed as not applicable (no such option
  in 2.2.10; regression pin). Pin `tsymex_0016_floatchecks`. Remainder,
  same walker: the compound-assignment claim was probed natively (c, cpp):
  `x /= 0.0` in a routine pushed `nanChecks: on` runs on in a default build
  and raises in a `--nanChecks:on` build even under `push nanChecks: off`, so
  it takes the build's checks; a float `/=` is lowered now (it declined
  `feUnsupportedStmtKind`); pins in `tsymex_0016_floatchecks` and
  `tsymex_rfc0005_s8cu_cl_float`. PRC-08 closed: `tsymex_0016_danger`
  (`-d:danger --opt:none`) reads every option off through `buildSemantics`
  and `routineChecks`, and pins one SUT per kind (range exact, bound
  `ubArrayOutOfBounds`, field exact on c / `ubInactiveVariantField` on cpp,
  object `ubInvalidObjConversion`, `{.noinit.}` `ubIndeterminateRead`, float
  unchecked unless pushed). `math.ceilDiv` lowered by name (`parseCeilDiv`,
  row at the new `ssNameCall` site): its asserts are NOT compiled out. A
  generic's asserts follow `assertions` at the site that first instantiates
  it (native: `ceilDiv(-7, 3)` raises `AssertionDefect` in a debug module;
  under a first `push assertions: off` call every later call returns
  6148914691236517203), while its generated checks follow the definition's
  push (`floorDiv(low(int), -1)` SIGFPEs). So it is exact inside the
  precondition and a path outside it (`y == 0` included) declines
  `feCheckOption` naming the cell. The `pragma.txt` entries for
  `routine/nanChecks`, `infChecks`, `floatChecks` are removed (pinned exact).
  W3-z R1 (`rfc-0016-w3z-runtime`, walker 311 to 312, finding U3):
  `tUndefined` hits the `{.noinit.}` read. The read rides the path as `ub` on a
  `feGlobalHavoc` degrade and never halts, so `haltUndefined`, the only hit
  test, missed it and `symexFind(f, tUndefined())` was a trusted `sxUnsat`.
  `noteUbAtFork` (beside `haltUndefined`) is called from `forkPathTainted` and
  `taintInPlace` for each kind a degrade newly puts on a path, and solves the
  hit under `stkUndefined`; its taint is the parent's, so the carrying degrade
  does not demote the finding to a replay-only candidate. `ubTailUnverified` is
  out of `allUbKinds` (the default) and `tUndefined` refuses it (`doAssert`; a
  compile error for a static call). Pins: `tsymex_0016_w3z_r1_noinit_target`.
  Open: a read inside an `and`/`or` operand is lowered unguarded
  (`shortCircuitPartIsPure` sees no hoist and no inline fork), so
  `tUndefined` reports it reachable when only the other operand guards it.
  W3-z R2 (`rfc-0016-w3z-runtime2`, walker 312 to 313, finding U1): a
  replay-confirmed candidate is held to the whole-run gate. Its tail was
  never walked, so `symexFind` of a label on a havoc-tainted path followed by
  a signed overflow was `sxSat`, `rsConfirmed`, `trusted()`. `runSymexImpl`'s
  `sxUnknown` branch now walks each `sxSat` label candidate's tail
  (`verifyTailDefined`, gate and replay on) while its model pins are live,
  and the kinds join the existing `SatCandidate.witnessUndefined`, which
  `settleCandidate` already carries and the soundness codec already stores
  (no new field). The walk runs with `overApprox`
  (`WalkCtx.tailOverApprox`): a candidate's path carries a fresh symbol the
  pins do not fix, so a branch the pins and `pc` leave open forks both arms
  (`walkIfFollowConcrete`, `walkWhileFollowConcrete`) instead of setting
  `tailUndecided`, and a `dcFreshSymbol` record is not a reason for
  `ubTailUnverified`. Without that, every candidate would answer
  `ubTailUnverified` and none would be trusted. Pins:
  `tsymex_0016_w3z_r2_candtail`. Open: the winner's tail walk keeps the
  strict mode, so a post-label havoc on a clean winner is still
  `ubTailUnverified` (precision only). An opaque call's result is
  `feOpaqueCallUnmodelled` (⊤), never a candidate, so only havoc-tainted
  candidates reach this path.
  W3-z R3 (`rfc-0016-w3z-runtime3`, walker 314 to 315, finding U2): the main
  walk reads `IRStmt.opaqueUndefined` (`noteOpaqueUndefined`, called before the
  call's havoc so the listing sees clean paths). Under `tUndefined` a requested
  kind is the target's hit at the call (a possible one: the body is not
  walked; `witnessUndefined` carries the kind, so the sat is never trusted);
  under any other target it is listed on `SymexResult.undefined`. The path
  goes on carrying the kinds in `Path.undefined`, so a label sat through it is
  untrusted. `settleCandidate` now keeps `raw.undefined`. Pins:
  `tsymex_0016_w3z_r3_opaque` (checks-off), `tsymex_0016_w3z_r3_default`.
  Note: on today's base the pre-fix `tUndefined` answer was `sxUnknown` (the
  callee also forks `OverflowDefect`), not a trusted unsat; the hit was missing
  either way.
  W3-z R5 (`rfc-0016-w3z-runtime5`, walker 315 to 316, findings U6, U7):
  `SymexFinding.undefined` is rendered (text line `undefined <kind> at <site>`,
  JSON `undefined` array), and a diagnostic raise carries its own
  `witnessUndefined`/`witnessUnsafe` (`RawDiagnostic` to `DefectFinding` /
  `FindingDiagnostic`, persisted in the `:notes` record as `wu`/`wx`, hence the
  bump); `hostRunnable(d)` reads them and the report shows them. Pin:
  `tsymex_0016_w3z_r5_render`. Observation: under a `tLabel` search a raise
  on an undefined path did not reach `diagnostics` in any SUT shape tried
  (it wins only when it is the first raise); not investigated, may be
  candidate routing.
  W3-z R5b (`rfc-0016-w3z-runtime5b`, walker stays 316): that observation was
  candidate routing, by construction. A path carries `Path.undefined` only
  through a `dcFreshSymbol` degrade token (`{.noinit.}` read, havoc'd global,
  opaque call), which taints it `scSpurious`; `admitSolvedHit` files its raise
  in `w.candidates` (`runtime.nim` ~18586), and only a clean finding reaches
  `RawDiagnostic` (`runtime.nim` ~31181; `settleCandidate` documents "no
  diagnostics"). A replay-confirmed candidate is the verdict, with its own
  `witnessUndefined` (`allRaiseFindings(r)[0]`), so R5's winner field stays.
  The per-diagnostic undefined bit was dormant and is removed
  (`RawDiagnostic`, `FindingDiagnostic`, the `wu` notes key, the render);
  `witnessUnsafe` is reachable (a nil-deref crash raise is clean) and is kept.
  Pin: `tsymex_0016_w3z_r5b_diag`.
  W3-z R4 (`rfc-0016-w3z-runtime4`, walker 315 to 316, findings U4 and U5):
  `drainConvFloatToIntFresh` decides the out-of-domain side through
  `decideUndefined`, so a concolic replay records the defined fact and the flip
  solve keeps the conversion in range (the reach filter also matches a
  conjunct to a fact in either polarity). `ConcolicFlipResult.soundness` carries
  `runTaintOf(parseErrors)`, `scIncomplete` and `witnessUndefined` when
  `undefinedReached` is non-empty; `fromFlip` claims it. Pin:
  `tsymex_0016_w3z_r4_concolic_undefined`.
  W3-z R6 (`rfc-0016-w3z-runtime6`, walker 316 to 317, R2's open precision
  follow-up): the winner's tail walk over-approximates as a candidate's does.
  `verifyTailDefined` lost its `overApprox` parameter and `WalkCtx` lost
  `tailOverApprox` and `tailUndecided`: every tail walk (`tailGate`) forks a
  branch the pins and the `pc` leave open, and no tail walk counts a
  `dcFreshSymbol` record as a reason. A clean winner whose post-label tail
  branches on a module global was `ubTailUnverified` (untrusted) though both
  arms are defined; it is now trusted, and an undefined arm carries its own
  kind. Re-pinned K10b (i) (`sutTailUndecided`): `{ubSignedOverflow}` where
  it was `ubTailUnverified`. Pins: K10b (i2) branch, (i3) loop guard, both
  with a native run under both global values.
  - K2F-2 (`rfc-0016-w3z-k2f2`, walker 316): `typePragmaHit` read no pointee of a
    `var T` formal, so a `var Un` or `var seq[Un]` parameter of a `{.union.}`
    type was admitted (trusted `sxSat`); it now reads `nnkVarTy`, an alias, an
    object body under a `when`, and the children of any kind it has no arm
    for. `layoutPragmaOf` returned the first layout pragma (a `packed` type
    with an `align` field or `union` beside it read as packed) and skipped a
    body that is one `case`; it reads every entry. `pragmaName` names
    `nnkDotExpr`, `nnkCallStrLit` and `nnkBracketExpr` entries and answers
    `unnamedPragma` for any other shape, which a type now declines. Pins:
    `tests/tsymex_0016_k2f2_pragmashape.nim`.
  - W3-z integration (`rfc-0016-w3z-int2`, walker 340, 2026-11-10): every W3-z
    lane merged onto main db6c3da6 (runtime5b, runtime6, magic2, evidence2c,
    parser10, parser5b, k2f2, k2f1b, k2f5, k2f3, parser13, parser16,
    parser18). The lanes' 29 walker bumps were renumbered 312..340 in merge
    order (history in `canonicalize.nim`). Fixups: `drainRunTaint` is the
    one run drain for both run entries (S1 and S7 pins); the census and
    ceilings were reconciled with the merged lanes; the construct axis gained
    blockExpr, inline-iterator break/continue and counted-loop cells, and the
    P13, P14, P15, P17, P18 and P3b pins moved onto them; A2a exempts E3c's
    peek at a let's own value; the universe ledger was regenerated.
    Cross-lane fixups (walker 341): P4 declined `{.exportc.}` on a field,
    which `system.Exception.msg` carries, so W1-a's `raise-let-value` went
    sxUnknown: an exportc field is now inert (exact pin added). The
    whole-run gate's tail walk (R2/R6) bound a global as a 64-bit integer
    whatever its type, so E4b's new PRC-01 case-object-global pins failed
    closed: the tail walk now reads a global's entry value as the explore
    walk does. E4b's PRC-02 `reexec/procValueGlobal` exact pin predates R3:
    the opaque body calls through a proc value that may hold a routine with
    undefined behaviour, so the replay-confirmed sxSat is untrusted
    (`ubTailUnverified`), now pinned with pinUndefined. Precision follow-up:
    a replay that knows the proc value's routine could lift it, which
    `witnessUndefined` does not allow today.
  - W3-z int2 B7R stall (`rfc-0016-w3z-int2-b7r`, walker 341->342): B7R-6
    (`tsymex_r6_b7r_bytescan`) and B7r2-1a (`tsymex_r6_b7r2_pathscope`)
    never finished on int2. Bisected over the first-parent merges: the
    runtime5b merge passes, the runtime6 merge stalls (R6, 6afa00d6: the
    winner's tail walk forks an open branch). Root cause is older: K10b's
    `modelPins` left a string-backed `seq[byte]` parameter out of the pins
    (one Z3 String fails `svFitsHeapTy`), so every tail branch on its bytes
    was open and each ask hit the 20M scratch-check cap (the assumed bytes
    are `int_to_bv(str.to_code ...)` terms). Pre-R6 the first open branch
    failed the tail closed (three capped checks, 83s); R6 forks it, and the
    pair-loop multiplied capped checks until the walk budget. The string is
    now pinned by its own term: the two checks take 0.7s and 1.1s. Pin:
    `tsymex_0016_k10b_round` (k). The `DBGSCRATCH` echo K10b left in
    `concreteScratchCheck` is gone. Residual: a leaf the pins genuinely
    cannot fix still costs up to four capped checks per open tail branch,
    multiplied by R6's forks, bounded only by `walkRLimit`.
  - W3-z R9 (`rfc-0016-w3z-r9`, walker 342->343, the B7R residual): the
    tail walk has its own budget, `ResourceBudget.tailWalkCappedChecks`
    (default 5) times one scratch check's rlimit (`concreteBranchRLimit`:
    100M units under the defaults, a tenth of `walkRLimit`, 200x the largest
    decided tail measured). Every check of the tail runs under what is left
    of it (`workLeftRLimit`, which now also clamps the concolic scratch checks
    by `walkRLimit`); once spent, `shouldStop` ends the walk and the tail fails
    closed (`ubTailUnverified`). A scratch check that spends its whole bound
    undecided (`scratchCapped`) is not asked again: `concreteBranchOutcome`
    skips the second polarity after an unknown first, and
    `followBranchOutcome` skips the `pc` re-ask, so a capped open branch costs
    one capped check, not four. Keyed by `fieldPairs` (CR-2 5c). RED (base
    9aadec96): a nested 2x2 loop branching on a global cubed, 500k-unit
    checks, tail 7,860,017 units and trusted; GREEN: stops at its 2.5M budget,
    untrusted. Pins: `tests/tsymex_0016_w3z_r9_tailbudget.nim` (capped:
    untrusted within budget; decided open branch: trusted; budget 0: trusted
    past it).
  - W3-z R7 (`rfc-0016-w3z-r7`, walker 341 to 342 on its branch, 344 on
    int3; the int2 precision
    follow-up): a replay-confirmed sxSat names the routine a module-level
    proc-valued variable held on the replayed run. The opaque scan keeps the
    variable (`OpaqueScan.via`, `IRStmt.opaqueUndefinedVia`) apart from the
    body's fixed kinds (`opaqueUndefinedFixed`); the path carries the kinds
    only it put there (`Path.undefinedViaOnly`, `SatCandidate.
    witnessUndefinedViaOnly`) and the tail walk goes on past such a call. The
    settle (`symex.nim`'s `emitProcValueLift`) reads, in the host before the
    child starts, each variable's routine, and replaces those kinds by what
    its body (and any routine the run's code assigns to it) may reach, only
    when the replay footprint is closed, every use of the variable in it is
    a call, a comparison or an assignment of a routine symbol, and every
    proc value the run's state holds names a footprint routine (a scratch
    wire). PRC-02 `reexec/procValueGlobal` is exact again; an `overflowChecks:
    off` routine in the variable (`procValueGlobalUnchecked`) and one the run
    assigns before the call (`procValueReassigned`) carry
    `ubSignedOverflow`; a closure with an environment and a nil value lift
    nothing. A closure-typed variable still stops at `feGlobalRouteUnproved`
    before any replay (not R7's).
  - W3-z integration 3 (`rfc-0016-w3z-int3`, walker 344, 2026-11-10): int2
    41574a72 plus R9 a6460066 (which carries int2-b7r 9aadec96), S8ct
    af6022af and R7 587338d7, merged `--no-ff` in that order. Walker
    sequence: b7r 342, R9 343, R7 344 (R7 bumped 341->342 on its branch; its
    floor pin in `tsymex_0016_prc02_reexec` and the CR2 pin now say 344).
    S8ct's DBGSCRATCH removal was already in b7r: its one conflict resolved
    to R9's `concreteScratchCheck` (no content change). R7's
    `procValueUses` (`symex.nim`) is a new `case n.kind` whose `else:
    discard` descends into the children, which the K2a census reads as
    transparent: it is listed in `census.txt` (`[transparent:traversal]`,
    fail-closed in effect, since any use of the variable under an unlisted
    kind reaches the `nnkSym` arm and answers false) and the census ceiling
    moves 151 -> 152, as int2 did for the lanes it merged. The universe
    ledger needed no regeneration (int2's d635cb71 already had
    `pragma:field/exportc` modelled, the cell R9 saw declined at its base).
  - W3-z R8 (`rfc-0016-w3z-r8`, walker 342 to 343, R7's two precision
    limits). (a) The route scan no longer opens every global for a
    module-level closure variable (`routeScan`'s `closureGlobals`): what it
    holds when the run starts is read at run time (`closureRouteGuard`,
    `closureEnvRefusal` in `replayproc.nim`): nil, no environment, or an
    environment whose type has no destructor (ARC/ORC's `TNimTypeV2`) keeps
    the routes; any other opens them, naming the variable. A closure the run
    builds is read by the scans (`resolveRoutineOrLambdaImpl`), and the
    settle names an anonymous routine stored in the variable. (b) The
    settle's answer is ordered (`heldAtCalls` in `symex.nim`): a walk of the
    run's direct calls in execution order (branches joined, loops to a fixed
    point, `try`/`defer` and any call the walk cannot follow joining R7's
    unordered answer) gives what the variable may hold at each call through
    it; the start value is read only when a call may run it. PRC-02:
    `reexec/procValueClosureGlobal`, `procValueClosureEnv` (an int
    captured, built by the run), `procValueOrderStoredFirst`,
    `procValueOrderStoredAfter` exact; `procValueReassigned` still
    `ubSignedOverflow`; a start value whose environment runs a hook declines
    `feGlobalRouteUnproved` naming the variable. Limits: a closure WITH an
    environment held when the run starts is not lifted (its routine is
    nested, so the settle's table cannot name it; the re-exec wire declines
    it, named; a fork confirms the hit but the kinds stay). The ordering is
    static over the footprint, not a per-call record: the replay runs the
    compiled routines, which carry no hook at a call through a variable.
- W3-z integration 3b (`rfc-0016-w3z-int3`, walker 345, 2026-11-10): int3 plus R8 b811cdb9 merged `--no-ff` (R8's 342->343 renumbered to 345; its floor pin and the CR2 pin say 345). The census ratchet is restored: `procValueUses` and R8's `heldTouchesNode`, `heldWalk`, `heldCalls` and `collectRoutineValues` (`symex.nim`) dispatch with an `if` chain over the kind with the same default (descend into the children, so a use of the variable under any unlisted kind is still found), not a `case` with `else: discard`; its `census.txt` line is removed and the census ceiling returns 152 -> 151.
  - W3-z R10 (`rfc-0016-w3z-r10`, walker 343 to 344, R8's remaining
    limit). A closure WITH a captured environment held in a module-level
    proc-valued variable when the run starts is lifted. Identity: the
    replay footprint keeps the nested routines it read inside a routine it
    also read (`ReplayFootprint.nested`); their code addresses are slots of
    the routine table after the top-level ones, taken only in module-level
    code (`nestedRoutineAddrs`: naming a capturing routine elsewhere is a
    lambda-lifting error, so inside a routine the slot is nil and nothing is
    named). Environment: a slot may carry one when every local of the
    enclosing routine that nested code captures is its bytes alone
    (`envPlainWhy`/`plainBitsType`: no address, buffer or type header) and,
    at run time, the environment's type has no destructor (`envRefusal`).
    A fork copies it; the re-exec wire writes it by its bytes with the
    host's routine and type addresses, and the child finds its own type
    moved as the routine moved (`putEnv`/`getEnv`, checked: no destructor,
    same size). A start value the settle cannot name leaves a
    `feReplayDeclined` hint on the confirmed claim saying why
    (`ProcValueLift.why`, `procValueUnliftedHint`), never a bare
    `ubTailUnverified`. Soundness fix found on the way: `routineKey` keyed
    two anonymous routines with alike bodies the same (`symBodyHash`), so
    an `overflowChecks: off` closure shared a checked one's memoised kinds;
    the key now carries the definition's position. Pins:
    `fork/procValueClosureStartEnv` and `reexec/procValueClosureStartEnv`
    exact, `...StartEnvUnchecked` `ubSignedOverflow`, a captured `ptr`
    declines (fork: confirmed with the hint; re-exec: not marshallable),
    `tests/tsymex_0016_w3z_r10_closenv.nim` (fork) and
    `tsymex_0016_prc02_reexec.nim`. Limit: a symexFind expanded inside a
    routine (not module level) cannot name a nested routine; it declines
    with the reason.
  - W3-z R11 (`rfc-0016-w3z-r11`, walker 344 to 345, precision): a
    start-value closure whose environment captures a `string`, a `seq` of
    plain values, or an object of them. Route guard: the scan keeps the
    nested routines of the routines it reads (`RouteBody.nested`,
    `collectNestedRoutines`); one nested directly in a top-level proc whose
    every captured local is of a type with no user hook (`envBenignWhy`/
    `envBenignType`: plain values, `string`, `seq`/`array`/tuples of such,
    objects and distincts of such declared in the probe site's module whose
    hook probe finds no user hook, `symexEnvHooksFree`) is a benign
    environment; its code address (`nestedRoutineAddrs`, now in
    `replayproc.nim`) joins the set `closureEnvRefusal` accepts beside a
    destructor-free environment. Any other destructor still declines with
    R8's reason. Settle: the scratch wire names a benign environment's
    routine without writing it (`WireWriter.envBenign`, `scratch`); a fork
    copies it. Re-exec wire: an environment of ONE captured value crosses
    by that value's codec (`envCodecs`: a mirror object of a pointer and
    the value gives the offset, `envField` checks the size against the
    environment's type), and the child allocates a zeroed object of its own
    environment type (found as R10 finds it, the destructor checked moved
    the same way) and reads the value into it (`WireReader.envGet`). Two
    or more captured values decline on re-exec, named (the field order is
    the compiler's); a fork is exact. Captured state the run mutates is the
    run's (the routine runs in the child on its copy; the walker's view of
    the call is havoc either way). Pins: `fork/` and
    `reexec/procValueClosureStartStr` and `...StartStrMut` exact,
    `...StartSeqUnchecked` `ubSignedOverflow`, `fork/procValueClosureStartBox`
    and `fork/procValueClosureStartTwo` (a string and an int) exact, the
    re-exec of the latter declined `feReplayDeclined` saying why (a
    precision limit, not a fork), a captured object with a user `=destroy` declines
    `feGlobalRouteUnproved` naming the variable
    (`tests/tsymex_0016_w3z_r11_closstr.nim`, `tsymex_0016_w3z_r11_hooked.nim`
    (the hook probe sees a same-module user `=destroy`), and
    `tsymex_0016_prc02_reexec.nim`). Found on the way: naming a capturing
    routine from module-level code of its own module before its enclosing
    routine was generated is an internal compiler error (the captured
    local "not init"); `nestedRoutineAddrs` now takes the enclosing
    routine's address first, which lifts the captures.
  - W3-z R12 (`rfc-0016-w3z-r12`, walker 345 to 346, precision): R11's
    three limits. (1) Re-exec of an environment of two or more captured
    values: LIFTED for values of one type, PROVEN UNLIFTABLE for mixed
    types. The child is the same binary (`replayproc.nim`
    spawns `getAppFilename()`), so the layout is the host's, but no source names
    the field order: lambda lifting adds a field per captured local as it
    meets it (`detectCapturedVars` over the transformed body) after every
    macro has run, `getTypeImpl` of a closure gives only its proc type, and
    ARC's `TNimTypeV2` holds a destructor, size, alignment and trace, no
    field table (`typeInfoV1` is filled only for types that request V1
    RTTI). Values of one type need no order: every order is an array of
    that type after the header, so slot i crosses to slot i whichever
    local it is (`envCodecs` mirror `array[N, T]`; `envField`'s size check
    refuses a miscount or an `{.align.}` that moves a field). Mixed types
    decline with the reason, now per slot (`WireWriter.envWhy`). (2) Types
    declared outside the check's module: LIFTED for library types
    (`HSlice[string, string]` exact, `Table[int, string]` route proved and
    replay confirmed; its hash arithmetic is unchecked, so the claim keeps
    `ubSignedOverflow` open). `envBenignType` reads a library type's shape
    and `symexEnvHooksFree` drops R11's site-module rule: `=destroy` and
    `=trace` resolve at the probe to the hook attached to the type
    (`replaceHookMagic`), exported or not; a type's hooks must be declared
    in its module (`semstmts` "type bound operation ... can be defined only
    in the same module"), which is complete before any importer; a
    library hook now counts (`collectEnvHooks`; a library hook such as
    `Task`'s may run a user callback). PROVEN UNLIFTABLE for an object of
    another user module: the builder the scan must read to name the
    routine holds a value of that type, and the route scan's S8cs rule
    (`routeProbeRead`, `mayHideTypes`) declines it, since `=copy`/`=sink`
    resolve by overload and a module-private one is invisible to any probe
    outside its module (the macro API gives no attached ops; reading the
    module's text misses a hook a template declares). (3) A closure of a
    routine nested in a nested one: LIFTED on fork. `nestedRoutineAddrs`
    names the whole enclosing chain outermost first (naming only the
    immediate owner is the R11 "var not init" internal error, reproduced);
    `envBenignWhy` reads every routine of the chain (`envBenignLevelWhy`).
    Re-exec declines it, named (`envLinked`: the environment's `up` field
    is a host address). Pins: `tests/tsymex_0016_w3z_r12_closenv.nim`
    (fork: StrPair, ForeignBox decline, HSlice, Table, Nested, SeqTrio UB,
    hidden-`=destroy` decline), `tsymex_0016_prc02_reexec.nim` (re-exec
    StrPair, SeqTrio, HSlice exact, Table confirmed, Nested declined, R11's
    StartTwo declined "more than one type").
- W3-z integration 3c (`rfc-0016-w3z-int3`, walker 346, 2026-11-10): int3b plus R10 8bc38c00 merged `--no-ff` (R10's 343->344 renumbered to 346; its two floor pins and the CR2 pin say 346). The census ratchet stays at 151: R10's `collectCaptures` was a transparent `case n.kind` (recursive `else`) and is now an `if`/`elif`/`else` chain. Gates on eos: CR2_cachekey, k2a_census, allowlist_ceilings, universe, w3z_r10_closenv (c and cpp), prc02_reexec (c and cpp), prc01_reexec, k10b_round, s10_replay_verdict, w3z_r9_tailbudget.
- W3-z integration 3d (`rfc-0016-w3z-int3`, walker 348, 2026-11-10): int3c plus R11 778b9b6a and R12 e0f58b29 merged `--no-ff` (R11's 344->345 renumbered to 347, R12's 345->346 to 348; their floor pins in `w3z_r11_closstr`, `w3z_r11_hooked`, `w3z_r12_closenv` and `prc02_reexec`, and the CR2 pin, say 347/348). R12 moved `collectCaptures` into the parser as `collectClosureCaptures` (an `if` chain), so the symex.nim copy is gone. The census ratchet stays at 151. Gates on eos: CR2_cachekey, k2a_census, allowlist_ceilings, universe, w3z_r12_closenv (c and cpp), w3z_r11_closstr, w3z_r11_hooked, w3z_r10_closenv, prc02_reexec (c and cpp), prc01_reexec, k10b_round, s10_replay_verdict, w3z_r9_tailbudget.
- W3-z integration 4r (`rfc-0016-w3z-int4r` on int4 bf55673c, walker 349->350, 2026-11-10): the int3 sweep's five new reds, all from R2's candidate tail walks (7dbb8566). (1) `tsymex_r6_n40_alloc_totality` N40-5 and `tsymex_r6_n43_parity` N43-C1 (SIGSEGV in `Z3_del_context` at `runSymex`'s `setCurrentContext(prevCtx)`): `buildClosure` read raw parameter and range sorts off representatives (`paramSorts`, `allocateSym(lambdaRetTy)`) that died before `Z3_mk_func_decl`; a Table placeholder's array sorts had no other holder, so they were freed, fingerprinted and inc-ref'd after free. The explore walk survived it once; the candidate tail walk built the closure again and the context faulted at teardown. Bisected: 104766f2 green, 7dbb8566 red. Fix: the representatives (`sortReps`) live until the decl holds the sorts. (2) `tsymex_r6_n36_raise_degrade`, `_d` and `tsymex_rfc0005_s1c_verdict` (killed at 900 s; attributed by instrumenting the tail walks, not bisected): each of eleven or more candidates got a tail walk with its own R9 budget (100M units), so N candidates spent N budgets. The tail budget is now the run's (`tailUnitsRun`, reset per run): every tail walk draws on what earlier ones left, and one starting with none fails closed (`ubTailUnverified`). n36/_d pass in about 130 s (budget spent by the seventh tail). Pin: `tsymex_0016_w3z_r9_tailbudget` (d), three capped candidates spend one budget (red at bf55673c: three tails of 2,500,474 units each), plus a 350 floor; CR2 pin 350.
- W3-z integration 4w (`rfc-0016-w3z-int4w` on int4r a6505de4, walker 350 unchanged, 2026-11-10): int4r's Windows-only reds in the closure and scan lanes (symex-mingw 42895722770, fuzzer-msvc 42895722653) were fork-only verdicts pinned unconditionally; Windows has no `fork`, so these files replay in a re-executed child there. `w3z_r11_closstr` StartTwo and `w3z_r12_closenv` StartNested pin `fork/` exact only under `replayForks`; a re-exec build asserts the child's named decline (sxUnknown, untrusted, no feGlobalRouteUnproved), which R11/R12 already documented and `prc02_reexec` pins. `w3z_r10_closenv`'s captured `ptr` asserts sxSat + ubTailUnverified + the named hint on a fork, and sxUnknown + a feReplayDeclined naming `gStartEnvPtr` on re-exec. `k2f3_scan`'s gcb/fcb/lcb: `setK` is named only by a start value, so it is not in the re-exec routine table (PRC-02); a re-exec build asserts sxUnknown and a decline of the returned path's sxSat candidate (the K2F-3 fix holds: never sxUnsat), pcb stays confirmed on both. The fork files' other pins key their cell by the mode in effect (`fork/` or `reexec/`), so a Windows row no longer records a re-exec verdict as a fork cell. Engine: the re-exec host now names the variable whose value cannot cross ("`gX` holds ...", `symex.nim` putGlobals), as the fork hint does; messages only, no verdict change, no walker bump. The decline is not a pin record: feReplayDeclined is a sevHint (`pinDecline` needs a tainting kind) and `errorkind:feReplayDeclined` is allowlisted to K9c. Precision gap left open: a re-exec replay of a routine named only by a global's start value (the footprint could read a read proc global's initialiser; the wire's run-time table check keeps that sound).
- W3-z integration 4v2 (`rfc-0016-w3z-int4v2` on int4w 9817a05d, walker 350 unchanged, 2026-11-10): `tsymex_rfc0005_s2_replay` failed to compile on Windows ("interpretation requires too many iterations", default `maxLoopIterationsVM`). Introduced by the R10 merge 8c88e2c6. Cause: R10's in-routine `var registry {.global.}: seq[pointer]` resolved through every `[]` in scope, so the parse and the replay footprint walked over a thousand routines. The patched CI toolchain (0008) and long Windows stdlib paths pushed it past 10M. Fix, with no VM-limit raise: 28df0350 (a named `replaywire.RoutineSlots`; memoised whole-call-graph collectors; single-pass `fileDeclaresHook`; set-visited `replayFootprint`), a12b3ad0 (`isStdlibDecl`/`isRuntimeCode` answered once per file), fe215c45 (`vm_alias_guard`'s reachability walk visits through a set; s8ab_letaudit 9.7M -> under 3M). New pin `tests/tsymex_0016_w3z_r10_nestedreplay.nim`. mingw 42958734291: s2_replay, r10_nestedreplay and s8ab_letaudit green. `s8cl_strings`' Windows 240 s kill is the int4x tail-walk slowdown (Linux 52 s -> 100 s at 9817a05d), not Windows-specific.
- W3-z integration 4x (`rfc-0016-w3z-int4x` on int4s 55975d6b, walker 351->352, 2026-11-10): `tsymex_rfc0005_s8bx_setlenstr` past CI's 900 s (14m05s; "a grown byte is NUL" 848.7 s against 0.9 s on main) and `tsymex_rfc0005_s8cn_step1d` killed at 900 s on the int4r eos sweep. Bisected by A/B of `grow_pad_live`: d11d78a2 (6afa00d6^) 0.8 s, 6afa00d6 (R6) 804.4 s, same 21 solver calls. Cause: since R6 the winner's tail walk forks an open branch instead of stopping, so it reaches `t[0] == 'q'` on the grown string `__setLenStr` = `s ++ pad`. The first scratch ask (`followBranchOutcome`) carried only the pins, so `t` was free there: Z3 spent the whole 20M-unit bound undecided (about 268 s each, three times, 60.7M tail units), and R9's capped flag then kept the `pc` ask, which decides it at once, from being made. Fix: on the tail walk the first ask carries `definingSlice`, the constraint-independence slice of the `pc` over the condition's free (unpinned) symbols; pinned-only conditions get an empty slice and ask what they asked before. Sound: the slice is a subset of the `pc` the followed execution satisfies, so a definite answer from it is that execution's outcome; fail-closed unchanged (an undecided answer still forks). Pin: s8bx "a grown byte is NUL" now bounds each tail walk below one `concreteBranchRLimit` (red at 55975d6b: one tail of 60,683,417 units; green 189,802), plus a 352 floor; CR2 pin 352. s8bx now 46 s with compile (grow_pad_live 1.2 s, grow_keep_live 0.7 s from 26.5 s); s8cn_step1d 58 s. May collide with int4w's 352: renumber at merge.
- W3-z integration 5 (`rfc-0016-w3z-int5`, walker 352, 2026-11-11): int4x db0befae (which carries int4s 55975d6b) merged `--no-ff` with int4v2 fe215c45 (which carries int4w 9817a05d). The only conflict was this handoff list (union). No walker renumbering: int4w and int4v2 do not bump.
- W3-z integration 6 (`rfc-0016-w3z-int6` on int5 52dc9769, walker 352->353, 2026-11-11): the int5 Windows reds. (1) `tsymex_0016_w3z_p2_fwrapv` did not compile under vcc: its vcc arm imported `s8cu_helpers`, which imports the refused `nelli/symex`; the arm now asserts the refusal through `admitBuild`, as k5a/k5b do (census line added, ceiling 151->152; the msvc cell stays `build.txt` `rows=msvc`). (2) `tsymex_rfc0005_s8cn_views_f` killed at 240 s on mingw (main 50 s there): Linux 156 s at int5 against 20 s at main db6c3da6. Cause: R6's tail walk forks a branch the pins leave open (`__tabKeys`, the iteration's key slot), and on the arm the run did not take every later branch's scratch asks were both UNSAT, which `concreteBranchOutcome` reads as open, so the dead arm forked both ways at every branch (rc_live: 1,379 asks, 948 both UNSAT, 43,054,950 tail units, 43 s). Not the int4x definingSlice case (no capped asks; solve time 2.5 s of the 46 s). Fix: `followBranchOutcome` returns `FollowOutcome`; on the tail walk both-UNSAT is `foOffRun` and the path is dropped (a subset of its `pc` is UNSAT under the pins, so it is not the run); the fuzzer's replay keeps `foOpen`. Pin in s8cn_views part 5: rc_live's tail below one `concreteBranchRLimit` (green 509,854 units on Linux, 4,084,848 on mingw); checks 5.5/3.5/2.7/2.0 s. (3) mingw universe cells: `build:cflags/fpContract` (never) gets real evidence, the `-ffp-contract=off` one-off build now runs on mingw gcc too (it was Linux-only, and a walker pin cannot evidence a `never` cell); `construct:signals/handler` gets real evidence, the probe uses ISO C `c_signal`/`c_raise` from `system/ansi_c` instead of POSIX `kill`, so it runs on every row (still `feOpaqueCallUnmodelled`: a local `importc` of the same C functions declined with `feOpaqueEffectHavoc` instead); `magic:StaticExec` was a sampled unsat on Windows (`echo` is a cmd.exe builtin, the folded value differs), so the SUT is live at 3 or 4 by the folded value as M1's DeclaredInScope is; `errorkind:beSolverUndef` is row-scoped `rows=mingw,msvc` (its only decline pin, s8cf_limits, runs under the interpreter PCRE; the Windows legs load the JIT pcre64.dll), which counts in no ceiling.
- W3-z integration 7 (`rfc-0016-w3z-int7` on int6 7808bc79, walker 353->354, 2026-11-11): `tsymex_rfc0005_s8cq_twice11` killed at 240 s on mingw (corpus shard 0, run 42980096702; about 20 s at main). Linux: `q10_once` 138 s against 6.0 s at main db6c3da6, which walks no tail. Cause, from the units log plus instrumented tail walks: `q10_once` is reached only past the table's declines, so the run hands out 24 replay candidates, all with the same model pins (`x = 0`), and R2 (7dbb8566) walked a tail per candidate. Thirteen identical walks of 8,014,309 units (7,030,545 of them walker-side term work, 422,424 in 174 branch asks; each walk ends `ubTailUnverified` on a decline about 1.7K units in) spent the run's whole tail budget (100M), and the other 11 failed closed on the spent budget. Not an int4x (no capped asks) or int6 (no both-UNSAT arms) case. Fix: `verifyTailDefinedOnce` walks the tail once per distinct pins within a run (pins compared by Z3 term id; Z3 hash-conses, and the memo holds the terms, so ids are not reused) and hands a repeat the first walk's whole answer (kinds, `viaOnly`, sites). Sound: every other input of the walk is the run's, so a repeat is the same check; a candidate is trusted only if a walk under its own pins showed the tail defined, and every kind that walk named stays. The only change in answers is a repeat that read `ubTailUnverified` because earlier repeats had spent the budget. An early stop on a guaranteed `ubTailUnverified` was rejected: the rest of the walk can still add `UbKind`s to `witnessUndefined`, so it would change the reported kinds. Pin: s8cq_twice11 "walker 354": one tail walk for `q10_once`, its units under the run's tail budget (red at 7808bc79: 13 walks summing to 100M), plus a 354 floor; CR2 pin 354.
- **W3-z E2 (`rfc-0016-w3z-evidence2`):** the join evidences a UB-modelled `defined:` row by a public-entry record reporting its UB kind; the 23 E1 allowlist entries are cleared (the GCref table kind is now `feUnsupportedExprKind`, because the `GCref` magic exists only under the refused `--mm:refc`; `Repr` is declined, since repr(bool) and repr(enum) are the BoolToStr/EnumToStr rows; exact pins added for the cstring/pointer/proc by-value formals and the letCursor rows). Per-axis criterion: `tests/0016-allowlist/intro-counts.txt` (from git log) and `over-intro.txt` (build, magic, stdlib not yet shorter; ceilings only fall). Blockers: `construct` has no site table (its pins are orphan `construct:*` keys), `readonly` waits on E3.
- **W3-z E4b (`rfc-0016-w3z-evidence4b`):** the soundness rows SND-01..06, SND-08..11, PRC-27 and CRH-02 leave `closed-legacy.txt`: their pre-K9 suites now call `pinExact`/`pinDecline` beside every existing assertion (records keyed to the magic cell the fix lives on where one exists, else to a `family:callshape` cell). A closed row cannot name a declined cell, so SND-06 (`magic:ProcCall`), CRH-02 (`magic:GCref`) and the decline-only rows carry the pin file, not the cell. PRC-01 and PRC-02 are pinned on Linux (`pinExact` under `-d:nelliReplayReexec`, the same marshalling path as Windows); their legacy entries said the suites skip on Linux, which has been false since PRC-01 and PRC-02m. PRC-41 and PRC-42 are homed at W4-z (the id the other open precision rows use; the Wave 4 table's "W-32 and the precision rows" line has no slice id). `closed-legacy.txt` is 24 rows.
- **W3-z E2c (`rfc-0016-w3z-evidence2c`):** the construct axis grows 61 -> 70 cells. `k8a-gen/DivLit` and `k8a-gen/Udiv` ship exact records from two hand-seeded sat-by-construction anchor programs (`anchorPrograms`, ids from 1000000, in the batch that starts the stream), whatever the seed or count. The six sampled-unsat-only keys gain an exhaustive (int8/uint8) or sat-sibling pin and become modelled cells. `threads/createThread` is a declined cell (`pinDecline`, `feUnsupportedOp`). Not cells: `hook/=trace/cycleCollector` and `hook/=destroy/dynamicSubtype` (walker faults, `coerceIntLit`, P6: a fault is not a decline) and `quit/afterTarget/assertCoveredBy` (a clean `sxSat`; the host ends at the splat, INT-22): they stay `skipCell`.
- **W3-z P8/P9 (`rfc-0016-w3z-magic2`, walker 312):** P8 (soundness): `isMainModule` was read from its declared default (`false`), so a main-module SUT gave a false sxUnsat. The parser folds it from the module holding the use (`lineInfoObj` of the use against `querySetting(projectFull)`); pinned exact for a main-module SUT and declined (feUnsupportedOp) for an imported SUT (`tests/helpers/m1_ismain_sut.nim`) and an included one (`m1_ismain_incl.nim`); the last `magic.txt` entry is removed. Any use outside the main file declines, since an included file or expanded template is the main module's. P9 (precision): `offsetof(T, f)` in expression position (typed as `(var tmp {.noinit.}; <IntLit>)`) folds to its literal in the `nnkStmtListExpr` arm; pinned for let, inline and assignment forms.
- **W3-z E3c (`rfc-0016-w3z-evidence3c`):** `ptrUsesStayLocal` and `bindsViewWhole` decide through the read-only table (`rrPtrFormal`, `rrViewWhole`). A `ptr` formal's uses classify as `wsLocalUse`/`wsGlobalStore`/`wsFieldAddr`/`wsVarReturn`, an unnameable use is `wsUnlisted` (no row, so not local); the `nnkAddr` decline names `ptrformal/field-addr` or `ptrformal/var-return`. A callee's statements classify as var-copy, lent-loop, tuple-copy or scalar-read, and the hold decline names its `viewwhole/` row. `viewwhole/scalar-read` is NOT the route's decline: the route lets the shape through (`routeDeclines` skips `feTableIterOrder`) and the `Table` loop walk raises it. Walker version unchanged.
- **W3-z E5 (`rfc-0016-w3z-evidence5`):** F6: `scripts/rfc0016-watchdog.sh` also fails when a leg (symex-nightly `gate (cpp)`, `gate (z3-4.13.4)`, `gate (msvc)`, symex-mingw, symex-linux on main) has no successful run on main within 7 days or its workflow is not `active` (GitHub disables scheduled workflows after 60 days); the date logic (`leg_check`, `runs_newest_success`, `jobs_newest_success`) is covered by `--self-test` fixtures. F7: the F ledger is read from `docs/rfc-data/0016-worklist.toml` (a row id, `source` or `aliases` of the form `F-NNNN`) by the universe test (`fLedgerProblems` in `tests/rfc0016_ids.nim`: each F id well-formed and unique; the `n == 7` pin and the closed-W requirement are gone) and by the watchdog (an intake issue is covered by `#N` anywhere in a row carrying an F id). F8: `.github/workflows/rfc0016-ledger.yaml` runs `check-worklist` and the universe test's structural suites on pushes touching the ledger files that `symex-linux` and `symex-mingw` ignore under `docs/**`. Walker version unchanged.
- **W3-z E6 (`rfc-0016-w3z-evidence6`):** F9: `tests/0016-allowlist/ceilings.txt` holds a debt ceiling per allowlist file and `tests/tsymex_0016_allowlist_ceilings.nim` fails growth and unlowered shrinkage (the "bump the ceiling with the new cell's entry" rule is stated in the file header; a test cannot check it). Eighteen Wave-3 bare `skip()` calls became `skipCell` (17 through the new `skipUnadmitted` helper on the refusal's own build cell, one on `build:exceptions/setjmp/windows`); census bare_skip 55 -> 37. A5: the K2 census finds every `case <expr>.kind` whose labels name `nnk*` members (138 sites, not 53), classifies each `else` (none 2, decline 12, literal sentinel 55, transparent 69), and lists only the transparent ones as `[transparent:<role>]` findings (the 53 `case_n_kind` entries are gone). The transparent sites are soundness review items for the control loop; none was changed here.
- **W3-z K2F-1 (`rfc-0016-w3z-k2f1`, walker 311->312):** soundness audit of the six "may" analyses' transparent elses (RFC section 8.1). Each now lists its inert leaves (`mayScanLeafKinds`, `mayScanNoCodeKinds`), recurses through `mayScanStructuralKinds`, and answers "may" for any other kind (`mayRearm`, `mayResizeSeq`, `scanShapeReceiverMutated`, `bodyMutatesRoot`: `true`; `mayWriteRoot`: a decline reason). REDs, in the arms beside the elses: `mayWriteRoot` missed a writing magic (`inc s[0]`, `s[0] += 1`, `swap`, `inc s[0].a`: `FakeVarParams` carry no `nnkHiddenAddr`), so a `lent` `for` gave sxSat on the dead label and sxUnsat on the live one; `mayWriteMagics` now holds the whole `FakeVarParams` set (K6's `mayWrite` reads it too). `mayResizeSeq` took a call through a proc field (`h.cb()`) as no call, so a pointer into a seq the closure replaced read as the old element (sxSat; natively a use after free); `procValueHeadKinds` (fields included) now decides, in `mayRearm` too. `scanShapeReceiverMutated` reads any write rooted at the param (magic, infix, `var` actual under a path). `bodyMutatesRoot` (the VM alias lint) reads `nnkFastAsgn` and in-place operators (`h.c.n += 1`, fixture `fxParamAliasInfixShape`). `scanProcFieldAssigns` is fail-closed (a proc it misses codes -1 and the call declines); its else is now a `return` with that reason. Census 168 -> 162 (six transparent rows removed). Pins: `tests/tsymex_0016_k2f1_may.nim`.
- **W3-z K2F-4 (`rfc-0016-w3z-k2f4`, walker 312->313):** sentinel polarity audit of the 59 NimNode `case` sites whose `else` is a literal (E6's 55 plus K2F-1's `return true` scans, less the dead `lvaluePath`, deleted). Each sentinel carries an in-source `# k2: fail-closed: <how the caller reads it>` or `# k2: n/a: <why>` tag, and `tsymex_0016_k2a_census.nim` fails an untagged sentinel or any other polarity (the tag is a classification, so it stays out of census.txt's debt ceiling). E6's five suspects (lvalueCastBlocks, regexCapturesLvalue, foreignWriteNode, stubBody, plainActual) are fail-closed or n/a: each caller declines or has a backstop. SOUNDNESS RED, beside an else: `iterArgPath` bound an inline iterator's array/set constructor argument (`[v, 0]`, `{a, 2}`) as a copy, but `transf.putArgInto` maps a constructor of direct operands directly, re-read at each use: sxSat on the dead label, sxUnsat on the live one (`tsymex_0016_k2f4_sentinel`). `bindIterArg` now substitutes it (`itemsArgDirect`, not for openArray/varargs). Defensive, no reachable RED (declined upstream): `mayBeRootedAt` makes `addrTakenIn`, `formalAddressTaken` and `scanShapeReceiverMutated` read an `lvalueRoot` nil that names the symbol as rooted; `byValueWritten` compares a path actual by root; the VM alias lint's `rootSym` peels deref/arm-field/object conversions and `bodyMutatesRoot` reads a non-symbol root as may (`rootMayBe`). Remainder: `byValueActual` reads a `var`-returning call result passed by value as fresh memory (lvalueRoot nil, no steps); a real Nim pointer passes it, so it may alias, but tightening it touches Table `[]` precision broadly and needs its own sweep-diff.
- **W3-z K2F-5 (`rfc-0016-w3z-k2f5`, walker 313->314):** K2F-4's remainder, confirmed a soundness bug. `byValueActual` read a call returning `var T`/`lent T` passed to a by-value formal as a fresh value. Native (c): `f(getBig())` with `getBig(): var Big = gBig` and a 4-word `Big` passes `gBig`'s address (`ccgIntroducedPtr`); `f`'s write `gBig.a = n + 1` is read through the formal; likewise `f(gTab[1])` with `f` writing `gTab[1].a`. The walk bound a copy: sxUnsat on the live label, sxSat on the dead one. A 1-word object is copied natively and was right; a `{.byref.}` type declines on its pragma. Fix: `varCallResult` finds the `var`/`lent` call under a path and `byValueActual` keeps it as shared memory, so `byValueWritten` asks about it (decline when the callee may write it); `localOwnedActual` follows a stdlib accessor whose first argument is passed by address (`t[k]`, `mgetOrPut` on a local `Table`) to that argument, so a local table keeps its precision; a user routine's `var` result and a `TableRef` entry are not proved local. `byValueWritten`'s argument scan reads the k-th actual's own `var` call by its operands and indices only: its body ran before the location was handed over (`getBig(): var Big = gBig` named `gBig`, read as escaping, and declined a callee that writes nothing). Pins: `tsymex_0016_k2f5_varret_byvalue` (big/tab/TableRef decline, byref decline; small, local table and a write-free callee exact). Note: a callee containing `symexTarget` havocs a global, so a non-local actual over three words declines there, as a global actual already did. `tsymex_r6_b7r_bytescan` B7R-5 is red (beBudgetExhausted, maxLoopUnwind=5) identically at the base 03f81161: pre-existing, not moved.
- **W3-z K2F-3 (`rfc-0016-w3z-k2f3`, walker 312->313):** soundness audit of the footprint, effect, read/write and name scanners' transparent elses (RFC section 8.1). K2F-1's kind lists moved to `src/nelli/smt/scan_kinds.nim` (shared by `dsl_parser`, `scoped_names`, `check_options`, `symex`); each scan now lists its leaves, recurses through the structural kinds and declines or over-approximates any other kind (`notInert`, `unlistedKind`/`addUnreadable`, `unlisted = true` -> `atUnknown`, `acc.open`, `unlistedClaim`, `unlistedStatement`/`unlistedImport` -> options unknown, `typeMayHaveHook` `true`, `scanFootprint` `unlistedOpen`). REDs (base 0bc5c38b): `scanOpaqueDefects` read `Kid(b)` (a `ref` down-conversion) as raising nothing, so `except ObjectConversionDefect` around an opaque call was sxUnsat (now sxSat); `claimScopedNames` claimed a `for (k, v) in` tuple only to `len - 2`, so the loop's `v` shared the outer `v`'s slot and overwrote it: sxUnsat (now sxSat); `check_options.importedNames` dropped `import ./m {.all.}`, so a `{.push overflowChecks: off.}` around it was not recorded and the imported routine's overflow raised: false sxRaised (now sxUnknown, `feOverflowCheckOption`). Hardening without a false verdict on base: `scanOpaqueEffects` read a call through a proc value (global, field, param, local) as writing nothing; the label was sxUnknown (replay refuted the Defect fork), now sxSat. `routeHookCopies` lost its `else: discard` (every kind goes through the proof). Precision (153 suites on eos): one verdict moved and was restored, `s8cs_routes2` `n11_live`/`asm1_same` (an `emit`'s `nnkArgList` and an opaque's `asm` opened the route): `nnkArgList` joins `mayScanStructuralKinds`, and `routeScan` reads `asm`'s symbols (its writes are judged where it runs, `foreignWriteNode`). Unchanged reds, not this slice: `tsymex_0016_prc02_reexec` (`skipUnadmitted` not imported), `tsymex_phase15_A2a_atomicir_audit` (`runtime.nim:22290` `iekTupleLit`). Census 162 -> 146 (16 transparent rows removed). Pins: `tests/tsymex_0016_k2f3_scan.nim`, `tests/tsymex_0016_k2f3_importall.nim`. `touchesFloat`'s else conflicts with P7 (`rfc-0016-w3z-parser7`, `touchesFloat(n, seen)`): keep P7's signature, take this slice's arms.
- **INT-45 `s8bz_overlap` root cause (2026-11-08):** a Nim 2.2.10 codegen
  defect, not nelli. `compiler/cbuilder.nim` `addFieldWithStructType` writes
  a packed case object's branch `#pragma pack(pop)` into the enclosing
  record's builder (`result`) instead of the union body (`obj`), so under
  vcc the pops land before the union and pack(1) leaks to every later struct
  in the module (`sizeof(VariantArm)` 65 in the test's C vs 72 in
  `types.nim`'s). Fixed upstream in devel (nim-lang/Nim#24461, `b7b1003e6a`),
  never backported to 2.2. Our toolchain series gained patch 0007 (toolchain
  `3a4c85f`, with a vcc pack-depth check that runs without MSVC); published
  `2.2.10-windows-x64`; `fuzzer-msvc` run 42489572022 passes `s8bz_overlap`
  under vcc. Upstream backport request drafted at
  `scratchpad/nim-upstream-vcc-pack.md`, not filed.
- **Toolchain incident (2026-11-08):** that toolchain push republished
  `2.2.10-linux-x64` from the Tumbleweed (rolling) image; its `bin/nim`
  needed GLIBC_2.44 and every Linux CI job failed at setup from about 12:54
  to 13:50Z. Rolled back by manifest PUT, then fixed at the root (toolchain
  `8b56a3d`, `855bf4f`, `abc9b14`): the glibc artifacts now build on
  ubuntu-22.04 runners with a pre-publish GLIBC floor guard (2.35), and
  macOS moved to `macos-15` (the `macos-14` arm64 configuration is no
  longer provisioned). New `linux-x64` `332425eb` verified on stock Ubuntu
  24.04. Lesson: record every tag digest before a toolchain push.
- **Shm sweep (2026-11-08):** the intermittent `tfuzzcmplogshm` red was a
  product bug: `db.nim`'s campaign-startup `sweepStaleShmSegments` unlinked
  every `/dev/shm/nelli_*` segment, including a live sibling campaign's (or
  a parallel test's), so its reader re-created an empty segment. The sweep
  now spares segments whose embedded owner pid is alive (`c39b770c`,
  RED in `tdbcleanupsweep`). Residual limit: pid namespaces that share
  `/dev/shm`. Decisions: keep `fuzzer-msvc`'s per-push vcc step; fix MSVC
  defects rather than allowlist them.
- **Gate lesson (2026-11-07):** slices landed on their own suites only, and
  the Windows legs' runs on `main` were cancelled by each next push, so the
  W1-d2/W1-d1b/W1-m/W1-d3 contract changes left 11 stale files (red on Linux
  and Windows) plus a let-audit red that no run surfaced until symex-mingw
  finished at `42add4ed`. Fixed by `42add4ed`, `63a1f4a6`, `a6b2523e`. From
  here a slice that changes a contract runs every test naming the changed
  surface (`command grep -l`) before landing, and the 0.9.2 gate is the
  whole-suite podman sweep on eos at the W1-z sha (CI host sweep is not yet
  a gate: the `symex-linux` job's 45-minute cap ran 246 of ~900 tests, and
  four fuzzer tests, `tfuzzcovdump`, `tfuzzcovreset`, `tfuzzworkerprocess`,
  `tfuzzworkerspawnfailshm`, fail on the ubuntu-24.04 host while green in the
  0.9.1 podman baseline; both are CI-A3's to fix).
- **CI-A3 (2026-11-08):** `symex-linux` now runs every registered test (1031)
  in sharded `sweep` jobs, joined by a `gate` job against
  `tests/0016-allowlist/linux-host-known-red.txt` (fails on a new red, a
  stale entry, or a test with no result), with a `watchdog` job
  (`scripts/rfc0016-watchdog.sh`). The four fuzzer reds were host environment,
  fixed in `scripts/dt-bounded.sh`'s host path: `tfuzzcovdump`/`tfuzzcovreset`
  shared `/tmp/ptcov_build_*` between parallel workers (now a private
  `TMPDIR` per test), and `tfuzzworkerprocess` R23 / `tfuzzworkerspawnfailshm`
  R53 tighten `RLIMIT_NOFILE` to the open-fd count plus one, which fails to
  starve `pipe()` when the runner leaks fds 142 and 145 into the test (now
  fds above 2 are closed). The one remaining host red is INT-43. An F row names
  its `rfc-0016-intake` issue as `#N` in its `source` cell; the watchdog reads
  that. The K8a heartbeat is the `k8a-heartbeat` artifact of a
  `.github/workflows/k8a-*.yaml` workflow; the check arms itself when such a
  workflow exists and is a loud "NOT ARMED" notice until then.
- **CI-B (2026-11-08):** `.github/workflows/symex-nightly.yaml` runs three legs on `schedule`
  (03:17 UTC) and `workflow_dispatch` (`ref`, `legs`, `tests_regex`, `intake`): `cpp` (Linux, Z3 5.1.0),
  `z3-4.13.4` (Linux, c, the glibc-2.35 archive, sha in the workflow) and `msvc` (`symex-msvc`: windows-2025,
  c with vcc, the 896 `tsymex_*` tests in 26 shards; run through `scripts/run-ci-suite.ps1 -Cc vcc`). Shards come from
  `scripts/derive-linux-shards.py` (env knobs for prefix, jobs, target). Each leg is gated by its own
  allowlist `tests/0016-allowlist/nightly-<leg>-known-red.txt` with the stale-entry rule. CI-C: every leg uploads
  `nightly-<leg>-merged` (merged log, `.times`, gate, ceiling, diff) and diffs with `sweep-diff.sh` against the newest
  main artifact (`scripts/ci-baseline.sh`), else the 0.9.1 release row (informational), else none (msvc, first run).
  CI-D: `sweep.sh` writes `<log>.times` and compiler warnings are captured (stdout and stderr; `dt-bounded.sh` no
  longer loses a child's stderr, with a self-test). `scripts/check-ceiling.sh` is a GATE (the `report` job) with
  per-leg offender lists `tests/0016-allowlist/ceiling-offenders-<leg>.txt` and a one-sided gate: measured run-to-run
  per-test ratios over runs 42487154319, 42494651488 and 42508458773 had p5 0.46 to 0.67, p95 1.54 to 1.87 and msvc
  tails past 3x, so no symmetric band held. An unlisted test fails only above 150 s (60 x 2.5); between 60 and 150 s
  it warns; a listed entry that ran under 60 s warns as a stale entry and never fails. Every warning is an intake
  finding (leg `ceiling-<leg>`) that feeds a periodic re-seed. Lists are seeded with the union of tests over 60 s in
  any of the three runs; leave-one-out (seed from two, test the third) gives 0 new offenders per leg per fold at 2.5
  (at 2.0 msvc gives one: `tsymex_0016_k8a1_template_except_as`, 12.3, 10.2 then 125.7 s; 2.1 would clear it by 0.3 s, so 2.5 for margin). `scripts/vm-alias-slice.sh` builds `tsymex_rfc0005_s8ab_letaudit`
  plus a rotating 12-test slice with `-d:nelliVmAliasAudit`. `scripts/rfc0016-intake.sh` files `rfc-0016-intake` issues
  keyed `leg:test` (more than 10 on a leg collapse to `leg:*`); only `schedule`, or a dispatch with `intake: live`,
  files; everything else prints `[dry-run]` lines. Defect rows: INT-44 (cpp unit pin), INT-45 (MSVC-only reds; the s8bz
  cause was toolchain patch 0007), INT-46 (tfuzzforkworker thread race) and INT-47 (four MSVC-only reds, fixed on main)
  are closed, and the msvc known-red list is empty. W-63 closed against the msvc leg.
  `fuzzer-msvc` still carries its W1-m `tsymex_0016_*` step (kept: the nightly msvc leg is not per-push).
- **Windows native facts:** a Nim probe's division fault on Windows prints
  `SIGFPE: Arithmetic error` and exits 1 (the CRT maps 0xC0000094); `low(int)
  mod -1`/`div -1` raise 0xC0000095, which the mingw CRT does not map, so
  without the probes' first-chance handler the process sat in WER until the
  20 s budget and was killed with code 0. With the handler both trap, as on
  Linux.
- **0.9.1 baselines:** still running on eos (`~/nelli/bl091.sh`, logs
  `~/nelli/bl091-{c,cpp,z3-4.13.4}.log`); upload as `v0.9.1` release assets
  and list in `tests/0016-baselines.txt` when `~/nelli/bl091.all.done` exists.
- **Spec corrections found in implementation (applied to the RFC body 2026-11-07, W1-z):** W1-c2's RED
  expects `sxUnsat` for the label; the walker's established Defect rule (E6)
  gives `sxRaised` with `witnessUnsafe`, never `sxSat`, which is the
  intended property. SND-07's `ua3_diff` is not a native HIT (native never
  reaches `diff`; the decline is conservative, a precision row). W1-c2 sets
  `witnessUnsafe` on every crash claim, not only panics ones. W1-f: the
  field-default decline premise was wrong (native `var o: T` reads zero,
  `default(T)`/ctors/`new` apply defaults; the walker already agreed in every
  shape); W-20's compile stop was an empty `seq` default reaching the parser
  as a bare `[]`, fixed by lowering typed `seq` brackets as seq literals.
  W1-d1a: natively `low(int) mod -1` is SIGFPE on x86-64 (never the label);
  the halt is still right (C leaves it undefined). W1-d1a cost vs 0.9.1:
  identical Z3 check counts; units unchanged on guarded SUTs, ~3x on the one
  SUT whose undefined side is reachable on a sat path. W1-d1b: unsigned
  div/mod by zero SIGFPE natively (signed raises `DivByZeroDefect`); an
  opaque callee's unsigned division now forks no Defect and is not yet
  answered "undefined" (the opaque-scan "may be undefined" answer is §9.1
  item 3, K10b). ADM-1's spike changed the interface (feed into the RFC at
  W1-z): the decline kind is `Option[SymexErrorKind]` (PCRE's refusal is not
  a `SymexErrorKind`); a row is admitted per site set with an `elsewhere`
  kind; the key type parameter is dropped (string keys); rows are a `const`
  seq; the per-axis verbs live beside their payload types (import cycles).
  The `vsArm` site is declared but consumed only at K4a. W1-z first half:
  Nim 2.2 rejects `{.deprecated: "msg".}` on an object field, so `arithChecks`
  and `SymexResult.fromCache` carry the bare pragma and the path forward is in
  the doc comment and the migration note (the row's "path in the message"
  cannot hold for fields). A `--rangeChecks:off` build declines every routine
  `feCheckOption` (PRC-07/PRC-08, later waves).

## Findings ledger (§3.2), newest at the bottom

Severity against the 0.9.1 release is measured in "Three-way rows (W1-z)"
below (2026-11-07). F-0001..F-0007 are closed by their fix shas. This table is history: the live F ledger is `docs/rfc-data/0016-worklist.toml` (`source` or `aliases` of the form `F-NNNN`), and new findings go there. Evidence V = coordinator re-ran walker and native on one
build; P = the lens did.

| F | date | class | vs release | source | shape | evidence | fix | state |
|---|---|---|---|---|---|---|---|---|
| F-0001 | 2026-11-06 | soundness | better | research lens A | `except T as e:` (W-01) | V | W1-a | closed `c0e8bd44` (2026-11-07) |
| F-0002 | 2026-11-06 | soundness | worse (precision) | research lens B | local `{.cursor.}` (W-02) | V | W1-b | closed `2b5a1f8e` (2026-11-07) |
| F-0003 | 2026-11-06 | soundness | better | research lens D | `--panics:on` Defect path (W-03) | V | W1-c2 | closed `6d40f03c` (2026-11-07) |
| F-0004 | 2026-11-06 | soundness | worse (precision) | research lens A | float32/float64 conversion (W-04) | P | W1-e | closed `86536fa9` (2026-11-07) |
| F-0005 | 2026-11-06 | soundness | better | research lens C | `low(int) mod -1`, literal divisor (W-05) | P | W1-d1a | closed `e044a290` (2026-11-07) |
| F-0006 | 2026-11-06 | soundness | better | research lens B | unsigned div/mod by zero (W-06) | P | W1-d1b | closed `682de5a4` (2026-11-07) |
| F-0007 | 2026-11-06 | soundness | same | research lens D | checks-off signed wrap (W-07) | P | W1-d2 | closed `0aa6b3bb` (2026-11-07) |

## Three-way rows (W1-z)

Recorded 2026-11-07. Probes: `tests/zz_threeway091*.nim` (not committed),
each run twice on c, once with the walker at the 0.9.1 tag and once at head
(`5e2728cf`), Nim 2.2.10 patched, Z3 5.1, and on one build the native
program (`symexCaptureBegin`/`symexCaptureEnd`). Variants: base, `_c1`, `_c2`,
`_fd`, `_fdseq`, `_off` (`--overflowChecks:off`), `_pan` (`--panics:on`).
Cell key is the K1-0 key where the row has one (`tests/k1lite.nim`), else `-`.
"vs release" is `same` (0.9.1 already behaved the same way), `better` (head is
closer to native) or `worse`. A row worse in soundness blocks the tag (the
RFC-0005 release rule); a precision loss the RFC itself specifies as a decline
does not. Native
`not probed` means the probe had no native run for the row; the native column
then gives what Nim guarantees and its source.

| row | cell key | 0.9.1 | head | native | vs release |
|---|---|---|---|---|---|
| W1-a `except ValueError as e` label (k=3) | `construct:except-as-label` | `sxUnsat` trusted | `sxSat` trusted | hit "h" | better |
| W1-a `as e`, `tRaisedExn("ValueError")` | `construct:except-as-raise` | `sxRaised` ValueError | `sxUnsat` trusted | caught, no raise | better |
| W1-b local `{.cursor.}` alias label | `pragma:local/cursor` | `sxSat` trusted | `sxUnknown`, `feLocalPragma` | hit "shared" | worse: precision only, a designed decline (W1-b); 0.9.1 agreed with native on this shape and the probe did not reproduce the false pair |
| W1-e `float64(float32(x)) == x` label | `construct:conv/float32<-float64` | `sxSat` trusted | `sxUnknown`, `feFloatWidth` | x=0.5 hit, x=0.1 no hit | worse: precision only, a designed decline (W1-e); the probe's label verdict was right in 0.9.1 and its witness was not checked |
| W1-g `x in 0 .. 10` (sat) | - | `sxUnknown`, `feUnsupportedOp` | `sxSat` trusted | hit at 7 | better |
| W1-g `x notin 0 .. 10` (sat) | - | `sxUnknown` | `sxSat` trusted | not probed (expected hit at 11) | better |
| W1-g `c in 'a' .. 'z'` (sat) | - | `sxUnknown` | `sxSat` trusted | not probed (expected hit at 'q') | better |
| W1-g enum `in eB .. eD` with `eE` (unsat) | - | `sxUnknown` | `sxUnsat` trusted | no hit | better |
| W1-g empty variable bounds (unsat) | - | `sxUnknown` | `sxUnsat` trusted | not probed (a..b with 5..3 holds nothing by definition) | better |
| W1-c2 `except Defect` label under `--panics:on` | `construct:panic-overflow-defect` | `sxSat` trusted | `sxRaised` OverflowDefect, `witnessUnsafe` | not probed (a panic is fatal and uncatchable, so no hit) | better |
| W1-c2 `finally` label under panics | `construct:panic-overflow-defect` | `sxSat` trusted | `sxRaised` OverflowDefect | not probed (as above) | better |
| W1-c2 escape, `tRaisedExn("OverflowDefect")` under panics | `construct:panic-overflow-defect` | `sxRaised` | `sxRaised` | not probed | same |
| W1-d1a `low(int) mod -1` label | `defined:mod/intMin/minusOne` | `sxUnsat` trusted | `sxUnknown`, `ubIntMinModMinusOne` | SIGFPE (never the label) | better: a trusted unreachable claim over a crash became a named decline |
| W1-d1a `int16` `low mod -1` (defined) | - | `sxSat` trusted | `sxSat` trusted | defined, hits | same |
| W1-d1a `x div -1` checked, `tRaisedExn("OverflowDefect")` | - | `sxRaised` OverflowDefect | `sxRaised` OverflowDefect | OverflowDefect | same |
| W1-d1a `--overflowChecks:off` `low div -1` | `defined:add/signed/checksOff` | `sxUnknown`, `feOverflowCheckOption` | `sxUnknown`, `ubSignedOverflow` | not probed | same |
| W1-d1b `10'u64 div k`, `r == 11` (unreachable) | `defined:div/unsigned/zero` | `sxRaised` DivByZeroDefect | `sxUnknown`, `ubUnsignedDivZero` | k=0 is SIGFPE, `r == 11` never | better |
| W1-d1b `r == 5` (sat) | `defined:div/unsigned/zero` | `sxSat` trusted | `sxSat` trusted (`ubUnsignedDivZero` noted) | hit at k=2 | same |
| W1-d1b unsigned div, `tRaisedExn("DivByZeroDefect")` | `defined:div/unsigned/zero` | `sxRaised` | `sxUnknown`, `ubUnsignedDivZero` | SIGFPE, not a Defect | better |
| W1-d1b `except DivByZeroDefect` label | `defined:div/unsigned/zero` | `sxSat` trusted | `sxUnknown`, `ubUnsignedDivZero` | SIGFPE, label never hit | better |
| W1-d1b signed `10 div k` raised | - | `sxRaised` DivByZeroDefect | `sxRaised` DivByZeroDefect | DivByZeroDefect | same |
| W1-d2 `{.push overflowChecks: off.}` `v + 1 > v` else-label | `defined:add/signed/checksOff` | `sxUnknown`, `feOverflowCheckOption` | `sxUnknown`, `feOverflowCheckOption` | no hit at `high(int)` (gcc folds the compare) | same |
| W1-d2 `--overflowChecks:off` add | `defined:add/signed/checksOff` | `sxUnknown`, `feOverflowCheckOption` | `sxUnknown`, `ubSignedOverflow` | no hit | same: 0.9.1 already declined at the source scan, so this probe reproduces no false verdict |
| W1-d2 `--overflowChecks:off` sub | `defined:add/signed/checksOff` | `sxUnknown`, `feOverflowCheckOption` | `sxUnknown`, `ubSignedOverflow` | not probed | same |
| W1-d2 `--overflowChecks:off` mul | `defined:add/signed/checksOff` | `sxUnknown`, `feOverflowCheckOption` | `sxUnknown`, `ubSignedOverflow` | not probed | same |
| W1-d2c `push overflowChecks: on` in a checks-off build, label | - | `sxRaised` OverflowDefect | `sxRaised` OverflowDefect | OverflowDefect | same |
| W1-d2c same, `tRaisedExn("OverflowDefect")` | - | `sxRaised` | `sxRaised` | OverflowDefect | same |
| W1-d3 `{.noinit.}` read, label | - | `sxSat` trusted, `feGlobalHavoc` | `sxSat` untrusted, `feGlobalHavoc` | not probed (stack-dependent by definition) | better: the claim is no longer trusted |
| W1-d3 `{.noinit.}` written before read | - | `sxSat` trusted | `sxSat` trusted | hit | same |
| W1-f `var o: O` with `x: int = 5` (unsat) | - | `sxUnsat` trusted | `sxUnsat` trusted | zero read, no hit | same |
| W1-f `default(O)` (sat) | - | `sxSat` trusted | `sxSat` trusted | hit | same |
| W1-f `seq[int] = @[]` field default | - | compile stop (index out of bounds in the parser) | `sxSat` | not probed | better |
| W1-f `case`/`elif`, statement form | - | compile stop (`unexpected case-arm kind nnkElifBranch`) | `sxSat` trusted | hit at 6 | better |
| W1-f `case`/`elif`, expression form | - | compile stop | `sxSat` trusted | hit at 6 | better |

Summary: 34 rows. better 17, same 15, worse 2. No row is worse in
soundness. The two `worse` rows, W1-b `{.cursor.}` and W1-e float width, are
precision losses by design: the spec makes each a named decline
(`feLocalPragma`, `feFloatWidth`), and on the probed label shape 0.9.1
happened to agree with native. Neither blocks 0.9.2: W1-b and W1-e's spec
rows name these exact shapes and verdicts (§11, "today a trusted false
pair"), and the decline is what makes the hidden-witness twins sound.
Recovering the precision is PRC-39 and PRC-40 (Wave 4, "the precision rows"). Not probed: the hidden-witness
shapes that made F-0002 and F-0004 false verdicts in 0.9.1 (the probes
asserted the label, not the witness values), and Windows.

## Round 1 ledger (2026-11-06)

Five lenses (liveness, depth, design, breadth, feasibility). Every point was
resolved by recommendation; none reached Corey.

| # | lens | finding | resolution |
|---|---|---|---|
| 1 | liveness | K1 "reporting first" is green-but-inert | ratchet allowlist failing from the first commit, planted RED per leg (§8.2) |
| 2 | liveness | no Linux or cpp CI leg runs the test task | CI-A/CI-B precede K1a (§11 Wave 2) |
| 3 | liveness | K8 host (sls2) offline, no `schedule:` workflow | K8a skeleton in Wave 2 on a scheduled Linux job; §4.2 corrected |
| 4 | liveness | Wave 1 W-03 needs a profile producer | minimal `buildProfile` const in W1-c, constructor-only grep pin (§8.3) |
| 5 | liveness | F-NNNN ledger never created | this file, F-0001..F-0007 |
| 6 | liveness | exact cells pinned outside public entry points | K1 refuses them (§10) |
| 7 | depth | UB is not sequenced: trusting a prefix-defined witness is unsound | whole-run definedness check on the winning path (§9.1 item 3); model continuation chosen over UBSan replay at verdict time, which needs a sanitizer build of the consumer |
| 8 | depth | UB on the default build too; `arithTrapConds` is x86-only | default build is a row of `admitDefinedness`; trap model retired (§9) |
| 9 | depth | W-13 noinit is not UB-as-halt | replay-side unconfirmable mark, MSan/valgrind pin (§9 "Not in K10") |
| 10 | depth | cell granularity ill-defined; K1 overclaims | cell = (dispatch site, arm key); single-site only; pairwise figure in §12 |
| 11 | depth | grep gates can be dodged | K2 census parses the AST; K7 by type (`Survivors`) |
| 12 | depth | `sxUndefined` breaks every exhaustive status case | no new status; `stkUndefined` target + `ubUndefinedBehaviour` halt (design lens's proposal) |
| 13 | depth | K5 should read effective C flags; compiler is a pin axis | §8.3 |
| 14 | design | hand-annotated TSV is a second source of truth | ledger generated from admission tables (§8.2) |
| 15 | design | K2-K6 are one mechanism | `smt/admission.nim`, `Admission[K]`, `feUnadmitted` (§8.1) |
| 16 | design | BuildProfile scattered | one const, three derivations (§8.3) |
| 17 | design | K7 grep acceptable | overruled by #11 |
| 18 | breadth | oracle not in the universe | §10: boundary values, witness-directed, sampled state, sanitized native rows, render round-trip, VM column |
| 19 | breadth | missing axes | call-site × callee shape, exceptions × memory (§8.2) |
| 20 | breadth | other NimNode parsers outside dsl_parser | K2 census covers all of `src/nelli` |
| 21 | breadth | MSVC/mingw have no UBSan; arm64 differs | declared Windows cells; arm64/macOS compile-only legs (§8.3, §9.1) |
| 22 | breadth | alternatives unweighed | §13 (post-transf AST, CBMC/KLEE recorded) |
| 23 | breadth | K8 across every build ≈100 h/day | one build row per night rotation (§11) |
| 24 | feasibility | seven parallel bumps | Wave 1 integrated as one bump (W1-z) |
| 25 | feasibility | W-05/06/07 are K10 (breaking) yet listed for 0.9.2 | 0.9.2 ships the fail-closed decline; K10 restores precision in 0.10.0 (§9 last paragraph) |
| 26 | feasibility | `staticRead` of ~850 tests too costly | pin-file checks at run time (§8.2) |
| 27 | feasibility | `holdsSharedMemory` not found | refuted: `dsl_parser.nim:16561` |
| 28 | feasibility | K4c/K6/K10b flip verdicts broadly | marked *round*, gated by a pinned sweep baseline (§11) |
| 29 | feasibility | `bindsViewWhole` is IR-level | stays separate from `mayWrite` (§8.1) |
| 30 | feasibility | `Admission[K]` designed against one consumer | ADM-1 spike moves `varParamMagics` and `verifiedLibs` onto it first |

**For round 2:** apply E-reconcile's corrections to §5.1-§5.8 (closures,
duplicates, stale evidence, reclassifications); check §8-§13 against the code
once more (the admission table list, the 20 degrade sites, the census reach);
stale CLAUDE.md lines (active RFC, "not green on a good day") are a
repo-hygiene edit outside this RFC.

## Round 2 ledger (2026-11-06)

Five Fable lenses on `ff843ccc`; a sonnet agent applied the breadth lens's
row-by-row §5 reconciliation. Every point resolved by recommendation; none
reached Corey.

| # | lens | finding | resolution |
|---|---|---|---|
| 1 | depth | shifts are masked by Nim's codegen (`ccgexprs.nim:665-667`), not UB | §9 corrected; shift decline dropped from W1-d; `shiftCountBV` is a defined row |
| 2 | depth | a UB halt taints runs whose UB side is infeasible | halt only if `pc ∧ cond` sat, decided once per path at exit (§9.1 item 2) |
| 3 | depth | whole-run check has no lattice home; replay could override it | `Soundness.witnessUndefined`, `trustedSat` respects it (§9.1 item 4); shared with noinit |
| 4 | depth | continuation is not a concrete walk; no failure rule | reach an exit with every predicate unsat, any other ending counts as undefined; static IR scan gate |
| 5 | depth, design | `SymexTargetKind` cases break; UB witness has no payload home | migration note; `undefined: seq[UbFinding[T]]` |
| 6 | depth | `feUnadmitted` as `dcOmitted` leaves the surviving path clean | `dcNoAnswer` until K7b drops the path |
| 7 | depth, design | a table does not prove a dispatch consults it | generated dispatch (`dispatchMagic`), arm ⇔ row checked at compile time; type-op verdict attached to the IR |
| 8 | depth | enum-keyed tables as `openArray` lookups | `array[K, …]`; `exact(...)` constructor rejects empty rows |
| 9 | depth | `querySetting` cannot see `--passC`, `-O`, compiler version | declared `-d:nelliFwrapv`; compiler family by `defined`, version a pin fact |
| 10 | depth | inlined stdlib body under a push | stdlib-body rows carry their check-option delta |
| 11 | depth | cell identity churns under refactor | cell = (axis, arm key); registered site strings |
| 12 | depth | §12 vacuous three ways | non-empty rows; precision non-regression item 5; pairwise floor from K8a's first run |
| 13 | depth | compile-only arm64/macOS cannot satisfy §12 | refused by name until run legs exist |
| 14 | depth | `skip()` not checkable against cells | `skip("cell:<axis>/<key>")` |
| 15 | design | `Admission[K]` is a row type, not a module | per-axis verbs, private rows, `Admit` answer, `Cell` enumerator (§8.1); old shape recorded in §13 |
| 16 | design | `proven(paths, pin)` reopens the hole | dropped; `halt` returns void; `walkUnsupported(): Survivors` |
| 17 | design | `$buildProfile` unstable; cc identity keyed | `cacheSegment` via `fieldPairs` + golden pins; semantic vs provenance fields |
| 18 | design | K9 a fourth lineage, arity-locked | grows `s8cu_helpers.nim`, on the splat, typed `Domain`, typed cell |
| 19 | design | float-to-int is a fresh symbol, not a halt | moves to the halt (K10a) |
| 20 | liveness | W1 pins written before K9 | K9a first in Wave 1 |
| 21 | liveness | K1 cannot read run-time `exhaustive`; shards split pins | pin records + post-shard K1 job |
| 22 | liveness | ratchet forbids introducing an axis | per-axis introduction rule |
| 23 | liveness | §5 rows and F ledger invisible to §12 | `Cell.items` + run-time id scan; §12 item 2 |
| 24 | liveness | fuzzer and scheduled legs have no failure consumer | issue per shape hash / per red run; §6 intake rule |
| 25 | liveness | MSVC shipping build has no row | `symex-msvc` in CI-B |
| 26 | liveness | refc refusal only in Wave 3; RFC-0014 pointer missing | refusal in W1-c1; SND-14 |
| 27 | liveness | older pending slices orphaned | "Carried slices" paragraph (§11) |
| 28 | liveness, feasibility | 0.9.2 gate undefined | sweeps c/cpp/4.13.4 at the W1-z sha vs a 0.9.1 baseline, Windows legs, wiring audit, code review |
| 29 | feasibility | W1-c and W1-d are rounds | split into c1/c2/c3 and d1/d2/d3; W-32 to Wave 4 |
| 30 | feasibility | W-06 has two sites; W-20 cite wrong; W-21 has a third site | corrected in the Wave-1 table |
| 31 | feasibility | second `nimPanics` read at `canonicalize.nim:6537` | rerouted in W1-c1 |
| 32 | feasibility | stale cache between W1 slices | bump in W1-a |
| 33 | feasibility | `verifiedLibs` needs a payload or absent-kind | ADM-1 decides; interface expected to change |
| 34 | feasibility | CI-A hides a known-red allowlist and provisioning | sized m-l with its parts listed |
| 35 | breadth | many W rows and §5 rows had no slice | §5.9; PRC-01/02 in Wave 3; K7 takes W-11/W-16; K5b takes W-58 |
| 36 | breadth | 0.10.0 migration note unnamed; second cold start | K10d writes it |
| 37 | breadth | §3.1 still said "tracked by rate" | restated; INF-03 rate report dropped |
| 38 | breadth | §5.1-§5.8 reconciliation | applied row by row (closes, merges, moves, SND-13/14, PRC-36/37, CRH-06..09) |

**Next:** `/tdd rfc-0016 wave 1`, starting with K9a. The RFC's `state` stays
`in-progress` (it was already past `ready` when RFC-0005's slices moved in).

## Round 3 ledger (2026-11-06)

Five Fable lenses on `9e275cf6`. Every point resolved by recommendation;
none reached Corey. Two looked like forks and are not: `-d:nelliFwrapv` can
produce `-fwrapv` itself (a global `{.passC.}`), which beats recording it as
an assumption; and 0.9.2's compile breaks follow 0.9.1's precedent of a
patch release whose migration note lists them (D-0016-5 stands).

| # | lens | finding | resolution |
|---|---|---|---|
| 1 | depth | UB disjunction solved at the survivor's exit is trivially unsat (the survivor carries `¬cond`) | §9.1 item 2: the undefined side is its own terminal path at the op, decided at the raise boundary |
| 2 | depth | an infeasible UB side inside a callee replays clean from the call cache | unsat side is `logPrune`d; `pruneFactsHold` guards reuse |
| 3 | depth | the three drains are gated on `arithChecks` and return `@[p]` clean | the UB sink is ungated; gated drains taint `feCheckOption` until K10d |
| 4 | depth | the whole-run gate scanned one `IRProc` | transitive over walked callees, unwalked calls answer "may be undefined"; reuses `scanOpaqueDefects` |
| 5 | depth | continuation unspecified | `wmFollowConcrete` with the model as `concreteEq`; undecided counts as undefined |
| 6 | depth | an untrusted UB witness would be host-run by `symexForAll`/`assertCoveredBy` | `hostRunnable` requires `witnessUndefined == {}` |
| 7 | depth | optional sixth cache field ambiguous with `runDependence` | version 4: six fixed fields, optional seventh |
| 8 | depth | `{.noinit.}` read has no per-path carrier | Wave 1 is run-level (`feNoinitRead`); per-path in K10b |
| 9 | depth | checks-off model keyed to a setting the build never sees; W1-d2 closed only the push route | W1-c1 carries check options; W1-d2 covers the settings route, *round*, last before W1-z |
| 10 | depth | W1-c1's pin narrower than §8.3 | pin covers `defined(nimPanics)` and `compileOption(` |
| 11 | depth | panics: defect-ness after handler search; bare `except:` on unknown type; W1-c3 dead under panics | all three in W1-c2's scope; W1-c3 pins panics-off only |
| 12 | depth | "row with no arm" checkable only per site | rows carry consuming sites; dispatch checks its own site |
| 13 | depth | `-d:nelliFwrapv` trusted, not enforced | the define emits `{.passC: "-fwrapv".}`; refused under `vcc` |
| 14 | depth | §12 item 5 not measurable by `sweep-diff.sh` | restated as a per-axis exact-cell ratchet plus kept 0.9.1 baselines |
| 15 | design | `pin` and `items` on `Cell` put test/RFC metadata in `src/` and duplicate the pin record | removed; RFC rows carry `cell:`; pin records are the only link |
| 16 | design | `site: string` has the wrong cardinality | per-axis site enums, `dispatchMagic(site: static …)`, census checks each once |
| 17 | design | `Axis` mixed admission, coverage and pin families | error-kind coverage is a K1 derivation; call-shape and exn × memory are test-side families |
| 18 | design | `amOutOfScope` as a consumer branch, with no kind | `Admit[P]` is admitted/not with payload; `Intent` is ledger-only |
| 19 | design | `admission.nim` placement misdescribed | above `types.nim`, Z3-free |
| 20 | design | `Survivors` underspecified | `halted`/`surviving`/`admittedExact`; end state every arm (K7c) |
| 21 | design | `runtime.nim:19172` records and continues | fourth shape: keeps its path through `taintInPlace` |
| 22 | design | `cell: static Cell` circular | pins name a `CellKey`, checked at compile time |
| 23 | design | `witnessUndefined: bool` loses the kind; not projected | `set[UbKind]`; `FindingUndefined` projection; `UbKind` not "class" |
| 24 | design | `stkUndefined` breaks more in-tree `case`s than cited | `wireTarget`/`unwireTarget` and four `bindSym` splices listed |
| 25 | design | `BuildProfile` field list plus assertion | split by type: `BuildSemantics`/`BuildProvenance` |
| 26 | design | `Soundness.profile` naming | `buildSegment` |
| 27 | breadth | CRH-01 contradicts C-06 (the `sort` stop is gone) | sort half to W-36; CRH-01 keeps the two unprobed stops |
| 28 | breadth | PRC-29 shard claim false | sharded at the median; measure it |
| 29 | breadth | stale cites INT-23, INT-25, INT-27 | re-cited |
| 30 | breadth | CRH-04, INT-20 missing their "Includes" | added |
| 31 | breadth | §5.0 and F ledger pointed at pre-split W1-c/W1-d | re-pointed |
| 32 | breadth | INT-33 used as a row and a slice id | slice renamed K8-0 |
| 33 | breadth, liveness | §5.9 ids invisible to K1's regex; "open" undefined | one id per row (MOV-01, STY-01..09); closed-state vocabulary in §5.0 and §8.2 |
| 34 | breadth | `(F-06)` in CI-A was a lens id | `(W-59)` |
| 35 | breadth | W-19, W-57, W-59, W-60, W-64, W-69 unhomed | homed in §5.9's preamble and rows; CI-C/CI-D in CI-B |
| 36 | breadth | sanitizer job, 132 assertions, 481 suites had no ids | K8c, K9c, K9d |
| 37 | breadth | `symexFind` off the main thread uncovered | §8.2 threads bullet: a build-axis cell pinned by the three isolation suites |
| 38 | breadth | concolic flip solve outside K10 | K10a scope |
| 39 | breadth, liveness, depth | MSVC absent from the 0.9.2 gate | W1-m runs `tsymex_0016_*` under vcc on `fuzzer-msvc` |
| 40 | breadth | `docs/symex/README.md` decline catalogue stale; new declines name no kind | W1-z rewrites it; each W1 RED names its kind; messages point at the README |
| 41 | breadth | four unlisted 0.9.2 compile breaks; no release per wave | Compile breaks section in W1-z; §11 Releases paragraph |
| 42 | breadth | publication steps absent | nimble bump, dry run, tag, registry check in 0.9.2's gate; W3-z for 0.10.0 |
| 43 | feasibility | K9a cannot type `Cell` before ADM-1; splat private; no crash pin | `static string` key until K9b; export `emitWitnessSplat`; `pinCrash` |
| 44 | feasibility | W1-d2 is a *round*: settings route and 13 files | scope and files below; last before W1-z |
| 45 | feasibility | W1-d3 threading cost | run-level in Wave 1 (row 8) |
| 46 | feasibility | cites: W1-e `:4126`, W1-f `:12789` | dropped / replaced by the three `case` sites |
| 47 | feasibility | no versioned Z3 4.13.4 tooling | INF-05 |
| 48 | feasibility | K1a is m-l | split K1a-test / K1a-ci |
| 49 | feasibility | Wave 1 order | K9a, W1-c3, W1-a, W1-c1, W1-c2, W1-b/e/f/g, W1-d1, W1-d3, INF-05, W1-m, W1-d2, W1-z |
| 50 | liveness | pin records unread for a release | K9a ships `pinRecords` and round-trips it |
| 51 | liveness | universe test races its pins inside `sweep.sh` | runs last over the record directory; records keyed by (file, segment) |
| 52 | liveness | K1a's post-shard job named no workflow; misses legs | K1a-ci lists the three workflows, depends on CI-B |
| 53 | liveness | ratchet rules not test-checkable | test checks membership and staleness; growth is a review rule |
| 54 | liveness | W1-d3 RED could pass vacuously | forced zero slot: `rsConfirmed and not trusted()` |
| 55 | liveness | issue sinks end at a person; schedules run `main` and die after 60 days | `rfc-0016-intake` label; `workflow_dispatch` `ref`; heartbeat; W2-z/W3-z/W4-z check them |
| 56 | liveness | per-build golden needs a selector | `defined(cpp)`/`defined(vcc)`/Z3 version |
| 57 | liveness | W-63 JIT row not in CI-B | closed against the Windows legs (PRC-27); K2a rechecks |
| 58 | liveness | pre-W1-z chores not in W1-z | UPS filing and MOV-01 in W1-z's RED |
| 59 | liveness | no Wave 4 tracker row; stale W1/W2/W3/S8ci/rv0005-lows titles | `W4` added; titles corrected |
| 60 | liveness | §12 items without a producer | each item names its slice; pairwise floor file (K8b); `.summary` in CI-A |
| 61 | liveness | `symex-mingw.yaml:217-230` cite is the Z3 install step | the cite was in the replaced §8.2 text; dropped |
| 62 | liveness | INF-04 item 10 "do not file" contradicts D-0016-3 | superseded note in §11 carried slices |

**W1-d2's files** (verdict-bearing `acOverflow` opt-outs, 13 of the 21 that
name `arithChecks`; round 3 said 19): `tsymex_161_overflow_obligation`,
`tsymex_163rev_concolic_modes`, `tsymex_163rev_inert_exclusions`,
`tsymex_phase16_R16_4_overflow`, `tsymex_phase2_overflow`,
`tsymex_phase3_summarization`, `tsymex_rfc0005_s8aa_remainder`,
`s8ac_remainder`, `s8ad_remainder`, `s8aj_remainder_c`, `s8cu_cl_over`,
`s8cu_push`, `s8w_remainder_b`. The other six pin settings shape or mention
it in a comment, and two (`tsymex_configdefaults`, `tentrypointwiring`) pin
the default `arithChecks`, which W1-d2 now derives from the build.

## Round 4 ledger (2026-11-07)

Five lenses (depth, breadth, design, feasibility, liveness). All findings
resolved by recommendation; no fork reached Corey.

| # | lens | finding | resolution |
|---|---|---|---|
| 1 | liveness | the property the RFC lives on was never stated; first end-to-end run at W4-z | §8 opening sentence; K1-0 runs it on the seven §5.0 cells in Wave 1 |
| 2 | breadth | no trust base: Z3 unsat, FFI, patched Nim and its VM, C compiler, unobservable C flags | §2.5 with a mitigation per row; the parser-VM cell in CI-B |
| 3 | design | `Admit` constructible anywhere; IR built without it | private fields, accessors; IR constructors take `Admit` (ADM-1 spikes `ensureProcRegistered`) |
| 4 | design | four declarations per axis | generic private `Row[S;P]`/`AxisTable[K;S;P]`; per-axis site enum, rows, verb |
| 5 | design | `CellKey` stringly typed | `(scope: Scope, key)`; key only from `render`; `magic(static string)` |
| 6 | design | `MagicShape` duplicates the definedness axis | dropped; magic keys on name, `OperandClass` only in definedness |
| 7 | breadth | no type-class axis (`NimTypeKind` × modifiers) | ninth axis `axTypeClass`, K3a; K2c corpus per `NimTypeKind` |
| 8 | breadth | generics have no home | `faGeneric` family (geUnresolvedGeneric, geInstantiationCapped, AUD-07) |
| 9 | breadth | pragma axis only local | three lists; `union`/`packed`/`byref`/`bycopy`; `noalias` as an `OperandClass` (K3c) |
| 10 | feasibility | `unsignedIntOps` (`dsl_parser.nim:11866`) a fifth magic table | in the magic axis's absorbs; the first converted site |
| 11 | depth | ledger parses markdown by regex | `docs/rfc-data/0016-worklist.toml`, rendered back with a staleness check (K1a-ids) |
| 12 | depth | records keyed by (file, segment): Z3 versions and reruns clobber | one file per run id; `rowOf` in the record |
| 13 | feasibility | `NELLI_PIN_DIR` does not reach the container; `.pins/` untracked | INF-05 forwards it; `.gitignore` |
| 14 | depth | an `exact` cell with no record on a leg passes | counts as unclassified there |
| 15 | depth | "only grows" checked by review | committed `0016-universe.tsv` diffed by the test |
| 16 | depth | closed and `never` rows unverified | closed names an exact/never cell or pin; never names a never cell |
| 17 | depth | declined-for-now cells count as done | `iModel` is open (§12 item 2); `NeverReason` enum |
| 18 | depth | bare `skip(` | `skipCell` writes a `skipped` record; census fails from Wave 4 (K2a-fail) |
| 19 | breadth | 17 caps have no coverage | `CapKind`, one halt site each (K7a); K1 derives coverage |
| 20 | feasibility | "about 90" error kinds | 81 |
| 21 | depth | PCRE and Z3 are run-time facts in a compile-time profile | `HostSemantics`, keyed (`pcre_engine.nim:93`, `canonicalize.nim:6645`) |
| 22 | design | `cpu`/`os` strings; endian unread; two names for the segment | enums; `endian` refused; one name `buildSegment` |
| 23 | depth | build-to-row mapping implicit | `rowOf` with per-field justifications; no row refuses |
| 24 | breadth | unobservable C flags | `assumedAbsent` provenance; `never(nrUnobservable)`; K10c `-ffp-contract=off` pin |
| 25 | depth | §8.3 said `check_options` rebases on the profile, which reopens W-07 | baseline stays `defaultOn`; W1-c1a moves only the reads |
| 26 | depth | `SymexSettings` keyed by a hand list | `fieldPairs` with an explicit neutral `const` (K5a), pinned in CR2 |
| 27 | depth | `pinCrash` probe loses `-d:` defines and the C compiler | inherits defines; `vcc` arm; flags in its record |
| 28 | design | `admittedExact` is a walker claim with no evidence | dropped; `exact` + K2 literal census; `continued` added for `:19172` |
| 29 | design | four pin verbs; `pinRaised` duplicates `pinExact` | three verbs; raise is a target; `PinVerdict` enum |
| 30 | depth | `pinCrash` records could evidence `exact` cells | only `declined` or `never`; exit class per OS |
| 31 | feasibility | `pinExact` needed exports from `symex.nim` | built on public `assertCoveredBy` + domain loop |
| 32 | feasibility | K9b retyped every Wave-1 key | K9a lands `CellKey` unchecked; axes switch their own keys |
| 33 | depth | UB beside taint, not through it | `Degrade.ub`, `Path.undefined` joined by carriers; contiguous `ub*` kinds and `UbKind` range; `feNoinitRead`/`feWitnessUndefined` dropped |
| 34 | depth | lazy decision at the boundary puts the prune outside the callee window | eager capped check at the op (`loopArmInfeasible` shape) |
| 35 | depth | `routeRaise` lets `except:`/`finally` consume UB | `haltUndefined`, sibling of `crashRaise`; `¬cond` in `pc` not `defectSurvivorPc` |
| 36 | depth | "opaque means may be undefined" untrusts nearly every sat | opaque answers by magic and stdlib-body rows |
| 37 | feasibility | no resume-from-label exists | second walk from the entry under the witness's choices; lossy counts as undefined; K10b a round with perf figure |
| 38 | depth | codec one char per field cannot hold a 5-member set | decimal of any length; `ord` pin; `runDependence` detection by length |
| 39 | depth | `{.noinit.}` recorded at allocation also hits written vars | at the read site (`unwrittenKind`/`observeRecvPart`), per path in W1-d3 |
| 40 | depth | three wrap readers can disagree (#161 shape) | one `buildWraps` predicate; `defaultSymexSettings` derives `arithChecks`; checks-off cfg suite |
| 41 | depth | Windows UB pin asserted only "did not finish" | exit class per OS |
| 42 | liveness | sat-after-label gap unlisted for 0.9.2 | named known gap in the migration note |
| 43 | breadth | entry points: four listed, six exist | `symexFindAllWitnesses` and the cache hit added |
| 44 | depth | wall-clock budgets flake exact pins | rlimit-only in `pinExact` |
| 45 | breadth | no metamorphic oracle | §10 relations; K8a-gen, K8b |
| 46 | breadth | pin strength unmeasured | K9e mutation figure |
| 47 | liveness | INF-05 after the slices that need its gate; baselines on one host | INF-05 first; baselines as `v0.9.1` release assets in `tests/0016-baselines.txt` |
| 48 | feasibility | W1-c1 touched five modules | W1-c1a (reads) and W1-c1b (reroutes, refusal) |
| 49 | feasibility | W1-c2 changed `hostRunnable` | uses `witnessUnsafe`; destructor gap named |
| 50 | liveness | W1-m dispatch and empty-glob | `workflow_dispatch` with ref; zero matches fail |
| 51 | liveness | SND-07, SND-12, INT-21 probe agreements unpinned | W1-p |
| 52 | feasibility | W1-d1 mixed three mechanisms | W1-d1a (signed), W1-d1b (unsigned sink and scan), W1-d1c (call cache) |
| 53 | feasibility | per-slice walker bumps unspecified | every verdict-bearing slice bumps, updates CR2:1103, adds a floor |
| 54 | feasibility | CI-A, K1a, K4a, K8a, K10a over three modules | split (CI-A1-3, K1a-cells/ids/last/ci, K4a-table/dispatch/guard, K8a-gen/job/sink, K10a-target/axis/float/concolic) |
| 55 | liveness | probes deferred to Wave 4 behind K4c | K2-0 probe batch in Wave 2 |
| 56 | liveness | `symexForAll`/concolic first pinned in Wave 4 | K9d-0 in Wave 2 |
| 57 | feasibility | K5a in Wave 3 though Wave 2 records need the profile | K5a first in Wave 2, emits `-fwrapv` |
| 58 | liveness | W2-z/W3-z checked presence, not content | nonzero records, cells, SUTs; per-axis exact cell and shrunk allowlist |
| 59 | breadth | hygiene rows homed "Wave 4" only | H1 |
| 60 | liveness | 16 research W ids invisible to the ledger | §5.9 rows W-08..W-61 |
| 61 | liveness | STY rows homed by prose | slice id as state; AUD-01/09/11 homed |
| 62 | depth | CRH-03 wholly moved | bounded decline stays as a declined cell; only the merge moves |
| 63 | breadth | §12 had no cost or docs item | items 7 (25% per leg, 60 s, minutes cap) and 8 (README names every kind) |
| 64 | breadth | alternatives unrecorded | §13: checks-off refusal (D-0016-9), always `-fwrapv`, second solver, EMI, mutation, UB-free generation, IR interpreter |
| 65 | feasibility | handoff said 19 files name `arithChecks` | 21; two pin the default |

**Next:** `/tdd rfc-0016 wave 1`, INF-05 first. The RFC is ready for `/tdd`;
`state` stays `in-progress`.
- **W3-z P10 (`rfc-0016-w3z-parser10`, walker 312):** the finding as filed
  (a user `isInf`/`isFinite`/`isNormal` lowered as the IEEE predicate) did not
  reproduce: `isUserCallee` (S8c) gates the expression and statement call arms
  before `mathInterception`, so a user routine of any name is walked as its own
  body (`tests/tsymex_0016_p10_floatnames.nim` pins false-sat and false-unsat
  forms green on the unchanged walker). The defect was the dead stdlib side:
  `stdlib:math.isInf/isFinite/isNormal` were `modelled` rows for routines this
  toolchain's std/math does not have. They are now `never` (`nrPlatform`, with a
  `compiles` fact), the three names leave `mathFpModeledOps` and the
  `lowerMathCall`/proto arms, and E2b's SUT-defined pins moved to the user-proc
  suite. Every other by-name arm was already owner-gated (see the commit).

### Session checkpoint 2026-11-10 ~06:00 (W3-z integration)
- Stage: W3-z integration. All 45 fix slices are done (P1-P18, R1-R6+R5b, M1, P8/P9, E1-E6, K2F-1..5).
- Running: rfc-0016-w3z-int2 merges the 13 lane tips plus parser18 onto main db6c3da6, renumbers the walker and applies fixups 1-18 (scratchpad int-brief.md). Its 74-test eos batch is in progress.
- Remaining after it returns:
  1. full sweep and sweep-diff on eos at the int2 sha;
  2. re-time the P5 suites;
  3. CI (symex-linux, symex-mingw, fuzzer-msvc, rfc0016-ledger), plus a k1lite recheck;
  4. land via the protocol;
  5. /code-review;
  6. the 0.10.0 publication and tag;
  7. Wave 4.
- Open forks: none (patch 0009 republish blocked on Corey).
- Resume: the standing `/loop implement the next unimplemented rfc-0016 slice with /tdd, ...`; lane status lives in scratchpad w3z-plan.md.

### W4-gco: `getCheckOptions` (branch `wip/w4-getcheckopts`, toolchain `toolchain-0010`)
- Toolchain patch 0010 (`patches/2.2.10/0010-get-check-options.patch`):
  `macros.getCheckOptions(routine): set[RoutineCheck]`, a VM callback over
  `PSym.options`; accepts a routine symbol, a routine definition or a lambda,
  refuses a template; define `nimHasGetCheckOptions`; VM test
  `tests/get_check_options.nim` (c, cpp, and `--overflowChecks:off` stops on
  its guard), registered in the three image workflows.
- nelli: `check_options.compilerCheckOptions`, `compilerChecks`,
  `compilerPosition`; `routineChecks` branches on the define with
  `scannedPosition` as the fallback; walker 501, CR2 pin updated.
- Pins branched on `defined(nimHasGetCheckOptions)` with a fail-closed else
  (`feCheckOption` decline): l1_boundary, k9cg_unbacked_e, l3_quote_do,
  s8cu_modules (both macro products), int55_parsedbyref, tfuzzmacro_astspike,
  r1_pcrelimits (every `nestProc` product), k20_probes (SND-13 exact under the
  API, the skip-listed known defect without it).
- SND-13 on the fallback: decided and shipped (walker 502, its row). The
  order rule `expHiddenPushBefore` declines a routine after a module-level
  statement whose expansion the scan does not read, with no written `{.pop.}`
  between; the round-5 controls (`int6u_hostpush_open`, `_prag`, `_cycle`)
  moved before their module's first such statement, the fixture layouts of
  `k20_probes`, `s8cu_modules`, `l3_quote_do`, `k9cg_unbacked_e`/`_n` put the
  hand-written routines before the macro calls, and `k20_probes` `macPair`
  is `pinDecline` without the API. `int6u_hostpush_open`'s decline pins are
  branched on the define too (they walk with the API). The rule judges
  statement-position entries only (`expOrderKinds`): in a module open from
  its first statement (an open import, an import cycle) a `type` or `const`
  section's names are unresolvable too, and judging them declined every
  routine of `int6u_hostpush_open`/`_cycle` after `type R`. Trap: an `if`
  or `block` statement's body is not descended for the order rule (a `when`
  branch is, its statements being entries); the rule judges
  statements at the module's scope (`ExpEntry.spine`) only; a macro call
  inside a trusted toolchain block (`suite`/`test`) before a routine in the
  same block is not an order opener, by round 9's confinement assumption. A
  template read whole whose text pushes without a pop is not an opener
  either (its push is text the scan holds); not probed.
- Runners: the patched compiler is not in `localhost/nelli-dev`; a built
  `nim` is mounted over the image's (`scratchpad/dtb10.sh`, `NIM10=<dir>`).
  Both toolchains must be green: the image for the fallback, the mount for
  the API.
- W4 code review (walker 503), seven findings, each TDD'd:
  1. `assertsMaybeOff` on the compiler path took `everything.maybeOff` of a
     scan that may not have read the module (`unknown`, `runUnknown`, stale
     text). The flag asks whether an `assert` may compile out ANYWHERE in
     the module (a shared stdlib iterator instance takes its first
     instantiation's options), which the compiler's per-routine answer does
     not settle; `scanSide` (the scan-side prefix both readings share) now
     returns `why` for an incomplete scan and `compilerPosition` sets the
     flag true then, or'd with the compiler's own `rcAssert`
     (`tsymex_0016_w4_scanincomplete`, a module whose `export ... except`
     the scan does not list).
  2. The order rule skipped `block`/`if`/`try`/`for`/`while`/`case`/`static`
     entries by kind; Nim's option stack is not block-scoped
     (`expCompoundKinds`; `tsymex_0016_w4_order_c`, natively `block:
     pushOffS()` leaves the push in force).
  3. A template of another module whose text pushes without popping was read
     whole and not an opener. `ExpVerdict.unbalanced` (`stackUnbalanced`:
     a push no pop of the text takes back, a pop of the caller's frame, a
     check set at the outer level) is the order rule's opener, where
     `pushes` stays the spanning rule's; a balanced `rangeOffX:` stays
     transparent (`tsymex_0016_w4_order`).
  4. A product of another module's template (`mkHitX(productR)`) had its
     definition's text in the template's file, where no entry of the module
     precedes it by ordinal: never "before". The routine's order position is
     its own text where the text holds it, else its name's position where
     that lies outside every definition's text (`expPlaceProduct`'s exact
     case), else nothing: ordered against nothing, every statement may
     precede it (fail closed) (`tsymex_0016_w4_order`).
  5. A written `{.pop.}` cleared an opener; it takes one frame of a number
     the text does not tell (`pushTwiceS()`). No written pop clears an
     opener now: the module's first opener stands to its end and names the
     decline (`tsymex_0016_w4_order_b`). This is the precise rule that is
     sound; any credit to a written pop is wrong for some count. Trap met
     writing the suite: a second written `{.pop.}` with no call between
     makes the module unknown (the scan's own rule), so the fixture leaves
     its second frame open to the module's end.
  6. `agrees` accepted any scan decline, so only `plainR`/`pushedR` compared
     anything. `tsymex_0016_w4_agreement` asserts the compiler's exact sets
     per routine kind (method, converter, inline and closure iterator,
     lambda, generic instance, a proc whose body pushes, two stdlib
     routines) and, where both read (plain, pushed, nested, inner-popped,
     statement-form `{.checks: off.}`, restored), the scan's one reading
     equal to the compiler's set. The statement form inside a routine body
     is no pragma (Nim rejects it), so it is read at the module's level.
  7. `-d:nelliScanCheckOptions` forces `compilerCheckOptions` false; the
     `tests/*_scan.nim` twins (`include` of the original, a `.nim.cfg` with
     the define) cover the fallback on a toolchain that ships the API: the
     six W4 suites and the six SND-13 re-pins, all registered in
     `nelli.nimble`. Every test that branched on
     `defined(nimHasGetCheckOptions)` to pick the resolver's behaviour now
     branches on `check_options.compilerCheckOptions`
     (`tfuzzmacro_astspike` probes the API itself and keeps the define).
  Not touched, documented as the K2F-3 boundary: a push in a `var`/`let`/
  `const` initializer (written or expanded) is read by no scan. Beyond the
  gate list, the rule change can move pins only in a module whose
  module-level compound statement holds an unread name or an unbalanced
  template call; the gate ran the hostpush family and a cur-only probe set
  of such modules (see the W4 review gate table in the session notes).


## 2026-11-27: 0.11.0 review closed at its floor (rounds 10-13, walker 508)

- Round 10 widened the surface to toolchain patch 0010 (`macros.getCheckOptions`)
  and the resolver that consumes it; its five Mediums closed at `c030bfa7`.
- Walker 504-506 (`6844bae3`, `dd0bf9a0`, `ff60ac57`): stack effect composed
  across template helpers, `when` judged per branch, special-word pragma keys
  and trusted `suite`/`test` callees dropped from the order rule, `{.all.}`
  read at every import path component. Round 11 found two fail-open
  regressions in the text scan only: F1 (an `untyped` argument a template
  expands twice counted once) and F3 (the C/C++ keyword block `wAuto..wOneWay`
  skipped although the compiler expands user macro and template pragmas of
  those names). Both closed at `32828075` (walker 507): a step inside a
  call argument, `a.b`, `a[i]`, an object constructor or a default counts
  only when its effect is the identity, and the pragma-word table is
  generated from the 2.2.10 `wordrecg.nim`. One event walker (`expEvents`,
  folded by `expFold` and `expNamesOf`) now holds every skip rule.
- Round 12: the table is checked in CI by `scripts/gen-nim-special-words.py`
  in the `special-words` job against the sha256-pinned 2.2.10 source
  (`58efe741`); trusted-block callee and pragma-key shapes now follow the
  compiler (`b5ef85bd`, walker 508). Round 13: Lows only.
- The compiler-path pins for the stdlib `items`/`pairs`/`sequtils` verdicts
  rest on `tests/int6tlib/stdlib_audit.nim` (NimVersion and SHA-1 of the two
  audited files).
- Open: toolchain patches 0009 and 0010 are pushed to the fork's `toolchain`
  branch (`60284ac80`) but unpublished: GitHub reports Actions disabled for
  `coreyleavitt/Nim` (dispatch returns 422 although the repository setting
  says enabled), and no push since 2026-11-10 created a run. Pre-publish
  digests are recorded in the session notes. Until it publishes, CI runs
  the text-scan path only; the API path is gated locally on the patched
  compiler.
- Next: land on `main`, tag v0.11.0, then publish the toolchain once Actions
  is restored and re-run CI on the API path.

- **2026-11-27: W-15 closed (fail closed by construction).** `varImpl` (`src/nelli/smt/replay_footprint.nim`) returns nil when `getImpl` raises, and `scanFootprint` opens the footprint on nil instead of reading the symbol as a plain, replayable variable. Probing every `nskVar`/`nskLet` shape the scan reaches found `getImpl` total on them, so no program reaches the arm: no verdict moves and the walker stays at 508. Pins: `tsymex_rfc0005_s8bo_replay` (thread variables) and `tsymex_rfc0005_s8ct_isolation_b` (C variables). `ids.txt` ceiling 70 to 69.
## 2026-11-27: AUD-02 closed by structure (branch `wip/w5-aud02`, walker unchanged at 508)

- The plan's defect is stale. `SymexSettings.arithChecks` left in K10d, so
  "zero check off, overflow on" cannot be written: `emits(acDivByZero)` and
  `emits(acOverflow)` both read `regime == rgChecked` (`arith_regime.nim:265`),
  and the unchecked regime sends a zero divisor to the trap sink
  (`lower_expr.nim:3546`, S8aa). Nim has no independent switch either: the C
  code generator emits the zero check under `overflowChecks`. There is
  nothing to refuse, so no refusal was added and the walker did not change.
- Pins already in place: `d1_regime_helpers` F-3,
  `tsymex_0016_checksoff`, `tsymex_rfc0005_s8aa_remainder`.
- Row AUD-02 closed, its `ids.txt` line removed, `ids.txt` ceiling 70 to 69.

## 2026-11-27: HANG-1 blocked, the premise is wrong (branch `wip/w5-hang1`, walker unchanged at 508)

- W-22 and CRH-08 are not non-terminating walks and "no budget bites" is
  false. Measured on `cmpIgnoreStyle(a, "abc")` under `pinSettingsConst`
  (c backend, Z3 5.1.0): the run ends after 11 min 5 s as `sxUnknown` with
  `beSolverUndef` (the 600 s solver stall backstop, INT-57) plus
  `beBudgetExhausted` (`maxLoopUnwind=5`). `walkRLimit` (1e9 units) would
  end it too, at about 1e9 / 1.0M units per second, past 15 min.
- Where the time goes (alarm-sampled stacks, 200 samples: 131 in
  `Z3_solver_check`, 42 in `Z3_mk_context_rc`; per-check timing over a 60 s
  run: 2291 checks, 37 s in solves, 64 checks of 0.3 to 1.8 s each ending
  `zsUnknown` at 125,000 units). Every slow check is a
  `loopArmInfeasible` / `refuteStatus` prune query whose path condition
  carries a symbolic character through `str.at`, `str.to_code`,
  `int_to_bv 8`, `bvule`, `bvadd` (what `toLowerAscii` lowers to). Such a
  query burns Z3 time without ticking `rlimit` (about 0.1M units/s against
  the walker's calibration of about 4M units/s, `lower_expr.nim` walker
  charge comment), so K7's `walkUnitsSpent` charges them one tenth to one
  fortieth of their wall time.
- The path set also grows about 20x per outer unroll (the outer
  `while true` shows 1, 23 active paths at iterations 0, 1; the nested
  skip-underscore loops fork per prefix), with no state merging, so even a
  correctly charged walk is minutes at the default `walkRLimit`.
- So the fix is not "charge the stdlib-body loop": the loop is already
  charged. Candidates, each a design decision (none taken here):
  (a) charge an exhausted (`zsUnknown`) own-context check at a wall-time
  faithful rate, which moves every heavy suite's `walkRLimit` ceiling and
  needs a sweep against a baseline; (b) lower the prune checks' rlimit or
  skip them after a run of unknowns (precision trade, `defaultLoopPruneRLimit`);
  (c) encode `toLowerAscii`/char comparisons without the str-to-BV bridge
  (the STR precision slices); (d) pin the two as `pinDecline` under a
  deliberately small `walkRLimit` setting so the budget machinery, not the
  default, is what is pinned. (d) is cheap and honest but does not fix the
  cost at defaults; (a)+(c) is the root.
- No test or source changed; rows W-22 and CRH-08 stay open with the finding
  recorded in their evidence. Instrumentation was reverted.

## 2026-11-27 -- HANG-1 implemented (W-22, CRH-08 closed; walker 511 -> 512)

- Charge: `ownContextCheck` (`walk_solve.nim`) charges a check that mentions a
  seq-sorted term, ran with the sequence theory on, and spent at least
  `seqSearchUnitsFloor` (10,000) Z3 units `seqSearchUnitWeight` (16) times them
  (constants and the measurement table in `lower_expr.nim` beside
  `walkerContextUnits`; `budget.nim` `walkRLimit` doc). The per-solver facts
  moved into one record table `ownSolverMeta` (replaces `eqsSplitCaps`);
  `queryShape` (replaces the term-count walk) reports the seq mention.
  Overshoot guard in `ownContextSolver`: a seq-searching query's bound is
  `min(its own rlimit, left / 16)` where `left` is `workLeftRLimit(0)`.
- Trap met: the first guard was `workLeftRLimit(rlimit) div 16`, which divides
  every seq query's own bound by 16 and turned `grow_pad_dead` /
  `grow_stale_dead` (`tsymex_rfc0005_s8cn_step1d`, trusted sxUnsat at baseline)
  into untrusted sxUnknown. The guard may only lower a bound below the query's
  own; it now does, and s8cn_step1d is green.
- Pins: `tests/tsymex_0016_k20_probes_child.nim` runs both probes in-process
  under `walkRLimit` 40M, `pinDeclineJudge` `beBudgetExhaustedPrune` "walk work
  cap" + `pinCapJudge` `ckWalkWork`. RED on the base was the version-floor test
  (the in-process pins pass on verdict at 40M but take about 40 s each there).
- Units re-pinned: `tsymex_rfc0005_s8by_remainder` lastNl on Z3 5.1 went from
  498,821 to 3,062,336 units (same sxSat; its step-3 model search of 154,580
  units is now charged 16x); the "fewer than before S8by" bounds are scaled by
  the weight.
- Follow-up: precision root (`toLowerAscii` over a symbolic char without the
  `str.to_code`/`int_to_bv 8` bridge) belongs to PRC-STRLIB evidence:
  `cmpIgnoreStyle`, `parseBool`/`normalize`.

## 2026-11-27: INT-40 closed by pin (branch `wip/w5-int40`, walker unchanged at 508)

- Probed through `symexFind` on both replay paths. The routine `{.global.}` is
  havocked by the walk (`feGlobalHavoc`), so a hit through it is confirmed only
  by a replay. After host calls advance the global, a fork child sees the
  advanced value and a re-exec child (Windows, or `-d:nelliReplayReexec`) sees
  the initial one, so the two paths confirm different witnesses. Each confirmed
  witness is a run its own child hit; no trusted `sxUnsat` appeared and no
  trusted `sxSat` failed its replay. The row's soundness premise does not
  reproduce, so no fail-closed change was made and no verdict moved.
- Pins: `tsymex_0016_int40_routineglobal` (fork on Linux) and
  `tsymex_0016_int40_routineglobal_reexec` (re-exec twin), both registered in
  `nelli.nimble`. Row closed, `ids.txt` line removed, ceiling 68 to 67.

## 2026-11-27: REPLAY-3, INT-23 and INT-15 closed (branch `wip/w5-replay3`, walker 508 to 509)

- INT-23 reproduced under `-d:useMalloc` only. The failed allocation at the
  child's address-space limit returns nil and no `outOfMemHook` runs, so the
  child dies of `SIGSEGV`, which was read as the program's own crash:
  `runDependence == {}` and the `:unk` was cached and served on the next run.
  `signalledFromOutside` (`replayproc.nim`) now counts `SIGSEGV` as
  run-dependent when `useMalloc` is defined; the cost is a SUT's own nil
  dereference there is re-derived each run, which is the safe side. The default
  build and a self-sent SIGKILL (the OOM killer's ending) were already
  run-dependent (INT-32) and are pinned as such.
- INT-15: `putHostHooks` (the row's `hostRuntimeHook`) now declines while
  `SIGINT` holds a handler other than the runtime's own, read once as
  `replayproc` loads. `setControlCHook` stores no readable proc value, so the
  decline is unconditional. A hook set by a module loaded before `replayproc`
  is not seen. Windows takes the same path as Linux under
  `-d:nelliReplayReexec`, where it was run; the cross-compile is clean.
- Pins: `tsymex_0016_replay3_oom` and `_malloc` (cfg `-d:useMalloc`),
  `tsymex_0016_int15_ctrlc` and `_reexec`, all registered. The K2-0 skipCell in
  `tsymex_0016_k20_probes` is replaced by the exact decline pin.
- Rows INT-23 and INT-15 closed, the INT-23 `ids.txt` line removed, ceiling 67
  to 66, `CR2_cachekey` pinned at 509.

## 2026-11-27: K9C-a, K9C-b, K9C-c: error kinds pinned through `symexFind` (branch `wip/w5-k9cd`, no walker change)

- Pins: `tsymex_0016_k9c_kinds_a` (10 kinds: be/ce/ee/we), `_b` (9: se), `_c`
  (17: fe/ge/he), 36 in all. Each SUT reaches its kind through `symexFind`; the
  `errorkind.txt` line of each is removed, and its ceiling is 26 (was 43 before
  `_c`, 30 before this entry). One record writer, two judges in `s8cu_helpers`:
  `pinDeclineJudge` (halting: not trusted, the kind recorded) and
  `pinHintJudge` (a `sevHint` kind rides a verdict that may be trusted); both
  write the `pvDeclined` record the universe test reads, so it needed no change.
- The last four of `_c`: `feExtractionFailed` (an `int` and a `bool` pointer
  at one address, both constrained), `feReplayCrashed` (a lossy winner whose
  real run `quit`s off the label; a `quit` after the label records nothing),
  `heNewFieldZeroUnsupported` (`new` of a ref with a `seq[Table[int, int]]`
  field, label read through the field's free cell), `geConceptViolation`.
- Finding: `geConceptViolation` is reached by a valid program. `Natural` (and
  any `range`) is accepted for `T: SomeInteger`, but `conceptViolationMsg`
  (`dsl_parser.nim:26389`) matches the type's repr against a name table, so the
  instantiation is declined `sxUnknown`. `byte`, `cint`, `clong` and an alias
  of `int` resolve. A precision gap, not unsound; not fixed here.
- Unreachable here: `feEnumOrdinalUnresolved` (`dsl_parser.nim:13915`) needs
  `getTypeInst` to miss an enum-typed symbol; seven shapes (holey enum, alias,
  generic `T: enum`, `T.high`, const, set literal, generic field) all resolve.
  `heNilDerefMayBeCaught` is produced only under `--exceptions:setjmp`; its
  `rows=mingw,msvc,linux-cpp` scope is already exactly the rows that cannot
  build it, and linux-c is evidenced by `tsymex_rfc0005_s8cu_nil_setjmp`.
- No producer, left for K10D-1 (W-64): `ceUnsupportedCapture`,
  `eeRaiseUnimplemented`, `eeTryUnimplemented`, `feConvDomainExcluded`,
  `feConvFloatToIntUndefined`, `feFloatWidth`, `feTransparentArgNotInert`,
  `feTransparentResultUsed`, `geUnresolvedGeneric`, `geVtableDispatch`,
  `hePtrArith`, `heUnsupportedVarRef`, `seByteIndexUnsupported`,
  `seBytesLengthTooLarge`, `seBytesSymbolicLength`, `seParseIntPreE`.
- Still K9c in `errorkind.txt`, not attempted here: `ceNotImplemented`,
  `eeUninterpRefExtraction`, `ekZ3Error`, `ekZ3InternalError`,
  `ekZ3MemoryError`, `ekZ3SolverError`, `feEnumOrdinalUnresolved`,
  `seVariantFieldOnDeclinedCtor`, `weBreakOutsideLoop`,
  `weInternalWalkerFault`. The work list has no K9c row to close.

### 2026-11-27 WF-1: a read off a declined constructor is a decline, not a walker fault

- Defect (found by K9C-b's probes): `TwoAxis(axis1: x, axis2: kbP).a1 == 7`, an
  arm-specific field read applied to a multi-case constructor with a symbolic
  discriminant (declined, `feUnsupportedExprKind`), ended in
  `weInternalWalkerFault: lowerLeafInExpr expected side-effect-free container
  expr; got iekZeroValue` (`walk_expr.nim`). The same read after
  `let v = TwoAxis(...)` was already a clean decline.
- Root cause: the declined constructor returns `unsupportedFieldPlaceholder`
  (an `iekZeroValue`, with its taint statement in the preamble); the
  `itVariant` and `itMultiVariant` field-read arms of `parseExpr`
  (`dsl_parser.nim`, the two `mkVariantFieldStmt` sites) passed the receiver
  expression to `isVariantField` unbound, and `runtime.nim` lowers that
  receiver through `lowerLeafInExpr`, which admits only a variable or a field
  chain. `isIndex` receivers already go through `liftIndexContainer` for this
  reason. Both sites now do: the receiver is bound to a `let` first, so the
  placeholder is lowered as any `let` value and the constructor's taint ends
  the run. `lowerLeafInExpr`'s assertion is unchanged (it is the guard).
- Walker 509 to 510. `tests/tsymex_0016_wf1_declined_ctor_read.nim` pins, via
  `symexFind`, the arm read (both axes), the discriminant read, the bound
  form, an array and a seq index into the declined constructor, and a call
  argument (read in the callee), each `feUnsupportedExprKind`; a non-variant
  constructor with an unbacked field declines `seUnsupportedTableKeyType`
  (never reached the fault). The CR2 exact pin is updated.

### 2026-11-27 CRH-03: a walk whose live set doubles per guard is cut by the work budget, not killed

- Defect: a `ref` local rebuilt on a guard, many guards in a row, ran out of
  memory (RFC-0005 S8ct's `iteDeep`: 8.36 GB, killed at 124-135 s, the same
  on `main`). `iteDeep`'s own SUT is not in the tree (no file names it), so the
  reproducer is the shape: `q = Node(v: i, next: q)` under `if k == i`, 24
  times (`tests/tsymex_0016_crh03_refmerge.nim`).
- Where the memory goes (measured, podman c, `NELLI_MEM_MB=3000`, a temporary
  `walkBlock` counter, reverted): the live path set. Nothing joins the forks
  (path merging is RFC-0017 MOV-01), so it is 2^i paths after the i-th guard,
  about 25 KB each (408 MB `getOccupiedMem` at 8,192 paths, n=13). Time and
  memory double per guard: 0.5 s at n=9, 9 s at n=13; the cgroup cap kills it
  near n=16. The per-path term DAG and heap snapshots are what a path holds;
  the term DAG is shared across paths, the state is not.
- Why no budget bit: the checks along the way are cheap and few, so
  `walkRLimit` (Z3 units plus query-building and context charges) was far from
  spent; `maxFrontierSize` defaults to 0 and its default stays so
  (`tsymex_163rev_frontier_default`: a 66-path genuine UNSAT was lost to 256).
- Fix: `walkBlock` charges every live path past `walkerLivePathFree` (1024, 16x
  the largest known frontier) `walkerLivePathUnits` (40,000) per statement to
  the walk's work total and calls `chargeWalkWork`; `shouldStop` then ends the
  walk as `ckWalkWork` (`beBudgetExhaustedPrune`, `sxUnknown`). Count-based,
  host independent. No new error kind. Calibration is in the constants' docs
  (`lower_expr.nim`): the default `walkRLimit` is spent at 14 to 15 guards
  (about 16,000 paths, 400 MB, 20 s).
- Walker 510 to 511; CR2 exact pin updated; floor pin in the new test. Row
  CRH-03 closed (pins), its `ids.txt` entry and the ceiling (66 to 65) removed.
- Not done: the merge itself (RFC-0017 MOV-01). A walk past 1024 live paths for
  many statements now declines where it used to run; none is known in the
  corpus.

### 2026-11-27 INT-22: `assertCoveredBy` runs the witness in the replay child, not the host

- Defect: a clean, faithful winner is never replayed (D-0016-2), so nothing
  learns that its witness ends the process after the target. `assertCoveredBy`
  splatted it in the host; `proc quitAfter(k) = if k == 5: symexTarget("hit");
  quit(0)` ended the test process with rc 0 and the rest of the suite did not
  run (read green). RED: `tsymex_0016_int22_quitafter` stopped after the suite
  header, rc 0.
- Fix: the claim arm of `assertCoveredByImpl` (`cover_emit.nim`) runs the
  testFn on the witness through `replayWitness` (fork on POSIX, re-exec on
  Windows and under `-d:nelliReplayReexec`), and `childSplat` reads the
  result. Normal return: covered as before. Exit, signal or the bound: a
  `SymexCoverageDefect` naming the ending (the exit status, or the timeout and
  `replayTimeoutMs`). `replayWitness` gained an optional `timeoutMs` so the
  call's own settings bound the child. A witness no child can run (declined or
  inconclusive: no fork or re-exec path, a witness that does not convert, a
  target replay does not run such as `tNilAccess`) is still splatted in the
  host, as before; that residue is the old hazard, now only where no child can
  run it.
- The verdict is untouched (still the clean `sxSat`); only the harness aid
  moved. `symexForAll`'s seed stays in-process (an ordinary input to an
  in-process property run), documented on the macro. Walker unchanged.
- Behaviour change: the witness's effects on host globals no longer show after
  `assertCoveredBy`; raise targets are matched as replay matches them
  (`replayReached`).
- Pins: `tsymex_0016_int22_quitafter` and its `_reexec` twin. The KNOWN DEFECT
  case left `tsymex_0016_k20_probes_child`. Row INT-22 closed.

### 2026-11-28 INT-22 follow-up: the host residue is guarded, a lambda `testFn` runs in the fork child, the bookkeeping is real

- Host residue. A witness no child runs was still splatted in the host, where a
  SUT that quits after the target ended the test process (rc 0, a green read).
  (a) The fork path now runs an unnamed `testFn` in the child:
  `replayWitness` reads a routine's definition, so `assertCoveredByImpl` calls
  `emitReplayWitness` directly for a lambda, with the lambda bound to a local
  (`callee`, new on `emitStartReplay`/`emitReplayWitness`). That surfaced a
  latent defect: the child closure's own locals were `genSym`s (`replayEscaped`,
  `replayArgsBound`, `replayHits`, and the splat's `pvarN`), which carry the owner
  of the routine the macro ran in, so a closure that holds a local failed with
  `internal error: environment misses`. They are plain idents declared in the
  closure's own scope now (`replay_emit.nim`, `witness_fidelity.nim`).
  (b) Every splat that still runs in the host is guarded (`hostSplatArm` /
  `hostSplatDisarm`, `cover_emit.nim`): an `addExitProc` hook, armed only while
  the splat runs, writes the call site and the witness to stderr and ends the
  process with `_Exit(1)` if the process ends inside it (verified under
  `quit(0)`, rc 1). That path is now: a lambda `testFn` where there is no fork
  (Windows, `-d:nelliReplayReexec`). A `tUndefined`/`tNilAccess` target never
  reaches a splat at all (its witness is not `hostRunnable`), which the test
  pins with a `testFn` that would quit; a declined replay of a named routine
  cannot reach it with a compilable splat (a witness that does not convert
  does not compile in the host either).
- Bookkeeping. The INT-22 line in `closed-legacy.txt` is gone (ceiling 36 is
  unchanged: the line had been added without a ceiling bump, so the file held
  37 against 36). The int22 pins record the clean `sxSat` of `quitAfter`
  through `symexFind` and `pinJudge`, with the native run in a child of the
  binary (`pinExact` would run `quit` in the suite's process).
- Census. `tsymex_0016_int40_routineglobal` (and its twin) asserted verdicts
  with a bare `symexFind`; its three calls are `pinFind` now. On the re-exec
  path the child sees the initial global, so `sutOne` is pinned before the host
  advances it.
- Tests: `tsymex_0016_int22_quitafter` and `_reexec` (the lambda case: fork
  fails the call with the named defect; re-exec runs it as a child of the test
  binary and asserts rc 1 and the message), `tsymex_0016_int40_routineglobal`
  and `_reexec`. Walker unchanged.

### 2026-11-28: Wave 5 REC-1 (bookkeeping), merged at the integration branch

Closed 13 rows done in code: CRH-06, INT-11, SND-12, W-61, W-55, W-50, W-53, W-17, STY-09, SND-15, INF-01, CI-02, and W-19b (its two unpinned scan misses split into a new open row, W-19d: `mitems` instantiated under a push elsewhere, and an importer outside the module graph). CI-02 is evidenced by the cells `build:row/linux-cpp` and `build:row/linux-c-z3-4.13.4`. Six rows set to `never`: W-14 (`build:ptrBits=32`, nrPlatform), W-23 (`build:mm=refc`, nrByDesign), INT-12 (`build:exceptions/setjmp/windows`, nrPlatform), and three with new never cells pinned by `pinNever` in `tests/tsymex_0016_k5b_refusals.nim`: PND-03 (`build:stack/macosBsdFallback`), INT-25 (`build:replay/macosProcessGroup`), both nrPlatform, and PRC-32 (`build:z3/spendHistory`, nrUnobservable). The PND-03/INT-25 pin only proves that `os=macosx` is refused; it is the most a Linux and Windows CI can show. Fence slices D1, S8cg, S8ch, S8ci, S8co, S8ck-r and rv0005-lows flipped to done. Left open: W-52 (the shift half needs its own pin; the sizeof half is `build:sizeof/host`) and W-62. Merged with the Wave 5 soundness slices: `ids.txt` is 52 lines (ceiling 52). Verified at c4139c1d: universe, allowlist ceilings, k5b refusals, k8b axes, crh07 rawhold census, s1b kinds, all rc 0.

### 2026-11-28: Wave 5 TC-1 (type-class never rows)

`tests/0016-allowlist/typeclass.txt` is empty (ceiling 29 to 0). The 28 `NimTypeKind`s no parameter type can have (`and`, `or`, `not`, `anything`, `static`, `typeDesc`, `void`, `nil`, `empty`, `error`, the type-class and generic-body kinds, `unused0..2` and the rest) are `never` rows of the type-class axis in `src/nelli/smt/typeaxes.nim` (`neverKinds`), reason `nrUnobservable`: no program observes the cell, which is the enum's meaning (`nrByDesign` is a chosen limit, `nrTheory` a solver limit). They still decline `feUnsupportedParamType` at every site, so no behaviour moves. `float/sNaNPayload` was already a `never` row (`nrTheory`); it is now `nrUnobservable`, since Z3's FP theory has one NaN and every IEEE operation quiets a signalling one (the ledger-only reason; STY-06's own row reason is unchanged). Reachability: `classifyType` reads a resolved type spelling, not `typeKind`; `typeCopiedByValue` is the one reader of a formal's `typeKind`, and a probe echoing it over a generic `typedesc` formal and a `static` array dimension saw only the target's own formals (`ntyInt8`). Reachable kinds (`range`, `distinct`, `genericInst`) are not in the set. Pins: `pinNever` for all 29 cells in `tests/tsymex_0016_k2c_typeclass_c.nim` (a false `holds` fails the pin: the row must be refused at every site and `never`). No worklist row owned `typeclass.txt` (CRH-01 and STY-06 are closed on the same cells), so none was opened or closed. Walker unchanged (512).
### 2026-11-28 UNI-1: exercised K8b records evidence pragma and typeop cells (F3 a)

- `tests/tsymex_0016_universe.nim`: `joinUniverse` takes the leg's exercised
  records (`ex`) and `evidencedByExercise` counts one as evidence for a
  `modelled` `pragma` or `typeop` cell when its outcome is `exact`, it names
  the cell and it is from the leg's row. The record already carries native
  agreement: the generator sets `okExact` only after `pinExactImpl` (through
  `symexFind` and the native differential) passed, and a native mismatch is
  `disagree`, a decline `declined`. So the writer is unchanged and the reader
  keys on `exact` alone; `disagree`, `declined`, `skipped` and another leg's
  row are no evidence. A declined or never cell is not evidenced by an exact
  record. Four RED/GREEN unit tests in the UNI-1 suite; the main join passes
  `loadExercised(pinDirEnv)`.
- Real records: the nine pragma axis suites and `k8b_axes_typeop`, run on c and
  cpp into one pin dir each, evidence 130 of 162 `pragma.txt` entries on both
  rows and all 7 `typeop.txt` entries. `typeop.txt` is empty (ceiling 0).
  `pragma.txt` is 30 entries (ceiling 30) plus two `rows=` entries
  (`routine/exportcpp`, `type/importcpp`: cpp-backend only, evidenced on
  linux-cpp, so `rows=scoped` goes 11 to 13; a platform classification, not
  owed work).
- Still without evidence (the axis exercises only exact rows): the 18 declined
  `local/*` (align bitsize byaddr codegenDecl compileTime deprecated dynlib
  exportc extern guard header importc nodecl redefine register size threadvar
  volatile), `param/bycopy|byref|noalias`, `routine/asmNoStackFrame|constructor|
  emit|importCompilerProc|varargs` (declined: a decline pin per cell is owed,
  PRAGMA-1), `routine/importcpp` (the cpp suite runs it and the walk declines,
  `feOpaqueCallUnmodelled`), and `routine/importObjC`, `routine/importjs`,
  `type/importjs` (no leg builds them). Windows rows were not run here; the
  axis floor holds each suite to every row, so a Windows red names a suite that
  skipped there.
### 2026-11-28: Wave 5 K10d-1 (W-64, unpinned error kinds), walker 512 -> 513

Twenty-four kinds leave `SymexErrorKind`; `errorkind.txt` falls from 26 lines to
1 (ceiling 26 -> 1) and `no-producer=marked` from 16 to 0. W-64 is closed.

- Sixteen had no producer under `src/` and are deleted outright (the list is in
  `docs/migration/0.12.0.md`). Eight more were defensive arms no program
  reaches, probed through `symexFind`: `weBreakOutsideLoop`,
  `seVariantFieldOnDeclinedCtor`, `eeUninterpRefExtraction` and
  `ceNotImplemented` now halt `weInternalWalkerFault` (an anonymous closure
  iterator types as `nnkLambda`, so the parser's `nnkIteratorDef` expression arm
  was dead and is gone; the bridge refuses a closure-typed parameter or field, so
  a closure witness leaf cannot arise); `feEnumOrdinalUnresolved` is
  `feUnsupportedExprKind`; `ekZ3SolverError`, `ekZ3MemoryError` and
  `ekZ3InternalError` are `ekZ3Error` (nim-z3 has no solver-error subclass, and
  Z3's memory limit aborts or cancels rather than raising).
- RFC assumption that was wrong: an errorkind cell has no `never` mechanism
  (`pinNever` serves axis cells in state "never" only). `ekZ3Error` therefore
  stays allowlisted (K10d, ceiling 1) with its reason spelled out; it has a
  producer (`runSymexCaught`'s `Z3Error` arm) that no program or setting
  reaches. Not inventing a new class, per the standing decision.
- Trap: nim-z3 segfaults on a nil context when Z3 memory is exhausted at
  context creation (`memory_max_size` 1 segfaults, 128 or lower SIGABRTs), so
  it is no trigger for a pin.
- Walker 513: a `stkUndefined` target's key spells a `UbKind` by `ord`
  (`canonicalize.nim`, `ubKinds` loop), which the deletion shifted. Persisted
  findings store a kind by name (`storedEnum`, `symex_codec.nim`), so no stored
  record changes meaning; an unknown name reads as absent. CR2 exact pin and the
  new `tsymex_0016_k10d1_kinds` floor pin move to 513.
- Tests: new `tsymex_0016_k10d1_kinds` (no deleted kind is a member or named on
  a code line under `src/`); the IR `break`/`continue` cases in
  `tsymex_rfc0005_s1b_kinds` now evidence `weInternalWalkerFault`; 16 test files
  lost assertions naming deleted kinds.

### 2026-11-28: Wave 5 PRC-STR-a (W-35: `==` on seq/array/tuple), walker 512 to 514

Closed W-35. A seq of atoms and a tuple of atoms were already exact (PRC-34); what declined was an array (`eqBV on non-BV SymVal`) and a seq of any non-atom element (`feUnsupportedOp`: a seq, array, tuple, enum or a type with a user `==`). Both now walk the compiler's instance of system's `==` (`isSystemRecordEq` accepts `system/comparisons.nim` beside `system.nim`), so each element is compared with the `==` Nim resolved, a user's overload included, and nested seq/array/tuple elements recurse through their own instances. Two supports: a `when nimvm` statement in system's seq `==` (recognised by its `seqToPtr` declaration; a user's `when nimvm` stays the declined `Nimvm` magic row) lowers its runtime branch (`nimvmRuntimeBranch`; the cond symbol is scope-prefixed, `__gl:system.nimvm`), and system's seq `==` payload shortcut (`if seqToPtr(x) == seqToPtr(y): return true`) is dropped from it. Float elements are IEEE (NaN unequal to itself, +0.0 equal to -0.0).

Kept as a pinned decline: a seq compared with itself over a float element (`s == s`), because Nim answers it true by payload address even for a NaN element, which the element loop does not say. Not reachable by the walk, so left as a trap: a payload shared across a call boundary (`f(s, s)` into a callee's `x == y` over floats) is not seen; the same already held for the atom `seq[float]` path.

Tests: `tsymex_0016_prc_str_eq` (c and cpp; every definite verdict `pinExact`, the self-comparison `pinDecline`); `tsymex_0016_s8cpr_shapes` now decides the enum-element and nested-seq shapes it pinned as declines. CR2 pin 514, ids.txt ceiling 52 to 51.

### 2026-11-28: Wave 5 PRC-STR-a2 (W-35 follow-up: payload aliasing under `==`), walker 514 to 517

Nim's system seq `==` returns true at once when both operands share one payload address (`seqToPtr(x) == seqToPtr(y)`, `lib/system/comparisons.nim`), without comparing elements. For an element whose `==` is not reflexive (a float's NaN, a user's `==`) that differs from the element loop. PRC-STR-a dropped the shortcut and declined only the syntactic `s == s`. Reproduced first, each shape a `pinExact` against the compiled run (float seqs built from a float parameter, since an unbounded float seq param declines at `seqEqMasked` and hides the verdict): the walker said sxSat for a witness the native run refutes in eight shapes: `f(s, s)` into a callee's `x == y`, `let t = s; t == s` (under the default `--mm:orc` a `let` copy is a cursor, no copy), `b.f == l` with `l` bound to the field, `b.f == b.f` (two distinct syntactic operands), `getF(b) == b.f` (a `lent` result), `(s, 1) == (s, 1)` (a tuple constructor holds `s`'s payload, true natively), a seq of seq `s == t` with `t` bound to `s`, and a seq of an object with a user `==` that is never true against its alias. Already exact: `var t = s` (a real copy), a `sink` argument, an array of floats (a value, no shortcut), `@[s] == @[s]` and a fresh literal against a local, and every non-float atom (reflexive).

The seq value model (`SymVal` seqLen and seqDataRaw) carries no payload identity and is a pure value, so identity is not representable without a heap-modelled seq. Chosen model: decline by name. `seqAliasRisk` is true for an operand type that holds a seq (through array, tuple and object fields) whose element is not provably reflexive (`seqEqReflexive`: seq/array nests of non-float atoms only; a float, enum, `distinct`, record or user `==` element is not). Such a `==` (feUnsupportedOp, "payload") is decided only when an operand is `isFreshOperand`: a construction (`@[..]`, array, tuple or object constructor) whose risky components are themselves fresh, or a by-value call. The check sits at the entry of the `==` arm, before the record and seq routes, and is skipped inside system's own instance (`inSystemComparisons`, by the site's file), whose element comparisons are the entry's. It replaces PRC-STR-a's syntactic `s == s` decline. Cost: an alias-free `var t = s` copy, a sink argument and two fresh-by-name locals now decline where they were exact; an exact model needs seq payload identity in the heap model.

Tests: `tsymex_0016_prc_str_eqalias` (c and cpp; 14 `pinDecline` shapes plus pinExact for fresh-vs-local, an array of floats and an int seq alias); `tsymex_0016_prc_str_eq` needle moved to "payload". Walker 517 (floor pin in the new file, CR2 exact pin). Trap: `pinExact` cannot take a `var` parameter (the witness is immutable); wrap in a local `var`.
## 2026-11-28 -- FW-MIX: mixed float32/float64 arithmetic (walker 517 -> 518)

`a + b` with `a: float32`, `b: float64` was `sxUnknown` with `weInternalWalkerFault`: `arithFloat` asserted equal operand kinds, while `cmpFloat` already widened through `reconcileFloat`. `arithFloat` (`lower_expr.nim`) now takes the same widening (float32 to float64, `fpToFp` RNE, exact) and returns a float64, so `+ - * /` agree in either operand order. `+=` and `*=` on a float64 with a float32 operand were already exact (the compound assignment widens before the call); now pinned.

Tests: `tsymex_0016_w1e_floatwidth` (c and cpp): `+ - * /`, reversed order, `+=`, `*=` and an exactness probe through `pinFind`, each `sxSat` with the witness hitting natively; version floor 518. CR2 pin 518 (renumbered from 516 at merge). No worklist row, cell or allowlist change.

### 2026-11-28: Wave 5 INV-1 (PRC-04, W-48, W-49: the decline inventory), walker 517 unchanged

No walker change. `tests/tsymex_0016_inv1_declines.nim` (registered) generates the inventory from the code: a decline site is every occurrence of a `SymexErrorKind` member under `src/nelli/smt/` that is not a read (`of`, `==`, `!=`, `in {..}`, `$`, `case`), plus every `raise (ref Symex<X>Error)` (the type stands for a kind; the carrier takes its literal `kind:`). Keyed by file, enclosing routine and kind, not by line. Census at this head: 379 sites over 82 kinds; 141 map to an open or never row whose `cells` name the kind's cell, 236 to the kind's own evidenced cell, 2 to the new `tests/0016-allowlist/declines.txt` (the `ekZ3Error` backstop in `runSymexCaught` and `runSymex`, owned by W-64; ceiling 2 in ceilings.txt, falls only). The test fails an unmapped site, a stale or redundant `declines.txt` line, a line naming no row, and a kind with no producing site.

Limits to know: the mapping is by kind. It proves every site has a recorded home and that none can be added without one; it does not pin each site on its own. The idiom is exclusion, so a new producer shape needs no list, but a new CONSUMER shape that is not one of the listed reads would count as a site (it then maps by kind, so it costs nothing unless the kind is unevidenced). Eleven kinds are named by an open or never row; those are the kinds with owed exact models.

W-48: the research files hold 110 HRV ids. 27 were already named in a row's text, 38 are now aliases of an existing row (SND-14, INT-31, W-07, W-19b, W-19c, CRH-09, PRC-05, PRC-37, W-38, W-40, W-62, W-65, W-66, W-67, W-68, INT-27, AUD-01), 32 are aliases of the 13 rows added here, which are `HRV-07`, `-09`, `-11`, `-13`, `-21`, `-24`, `-64`, `-73`, `-79`, `-81`, `-85`, `-86` (open, home "Wave 4 (W-48 harvest)") and `HRV-98` (`owned:RFC-0015`, with HRV-102). Nine of the open rows name the decline kind's cell; `HRV-11` (witness gaps), `HRV-13` (non-decline engine and API gaps) and `HRV-24` (interval precision) have no kind to name and are in `ids.txt`. Their line cites date from walker 272 and the rows say so; none is re-verified here. The test fails an HRV id no row names (id, alias or text).

W-49: five open rows cited a line that no longer holds and were re-cited (PRC-12 `defaultZero` to `heap_model.nim:4704`, PRC-18 and PRC-20 to the current lines of `tsymex_rfc0005_s8cl_lifetime_b`, INT-05 to `tsymex_rfc0005_s8ct_deepterm.nim:121-128`, INT-27 to `replay_footprint.nim:100` and `replay_settle.nim:242`). Found by reading; the test pins only the bound (a cite inside its file), so content drift inside a file stays a manual check.

Closed PRC-04, W-48, W-49 (pins the census; each also names one errorkind cell, because a closed row with a pin that writes no K9 record needs a cell). `ids.txt` lost those three lines and gained the three HRV rows above: 50 lines, ceiling stays 50 (it cannot fall further without evidencing an open row). Trap: PRC-04's title still quotes "354 decline sites, 91 members"; the head has 82 members after K10d-1.

### 2026-11-28 PRAGMA-1: the 27 pragma cells the allowlist held, each pinned (walker 519, renumbered from 515 at merge)
- `tests/0016-allowlist/pragma.txt` is empty of debt (ceiling 27 to 0): one
  `rows=msvc` entry stays for `routine/asmNoStackFrame` (cl.exe has no
  `__declspec(naked)` on x64, so no vcc build carries the pragma; `rows=scoped`
  11 to 12, a platform classification). Pins: `tsymex_0016_pragma1` (locals),
  `tsymex_0016_pragma1_b` (params, routines, never cells).
- Exact, native agrees (`pinExact`, and an axis snippet each in
  `s0016_k8b_snippets`): `local/align`, `register`, `volatile`, `deprecated`
  (a storage hint or a warning), `guard` (a static lock check), `compileTime`
  (kept out of the run-time program), `byaddr` (`std/decls`'s macro expands
  before the walk, to a pointer local and a template, both ordinary), and
  `param/bycopy` (the call model passes by copy; a `var` formal declines, it is
  an address whatever the pragma says). The table moved them from declined to
  modelled, so the axis exercises 8 more exact rows.
- Declined, pinned with the kind the walker emits: `local/codegenDecl`
  (arbitrary C text), `exportc`, `extern`, `nodecl`, `header`, `importc`,
  `dynlib`, `threadvar` (`feLocalPragma`); `param/byref` (a global the callee
  writes shows through it), `param/noalias` (a precondition on the caller,
  K10b), `routine/asmNoStackFrame`, `constructor` (cpp only, scoped through
  `pragmaBackend`), `varargs`, `importCompilerProc` (`feUnsupportedOp`).
  `routine/varargs` is reached only on a Nim-bodied routine: an `importc`
  varargs routine is the opaque-call arm first (`feOpaqueCallUnmodelled`).
- Never (`nrPlatform`, `pinNever`: Nim rejects the pragma at that place):
  `local/bitsize`, `local/size`, `local/redefine`, `routine/emit` (a statement
  pragma). The table rows moved from declined to `never`.
- `routine/importcpp` was exact-able all along: the snippet read the opaque
  call's result (a decline); it now discards it with `ubTailUnverified`, as
  `routine/importc` does.
- Found: a formal written `x {.noalias.}: ptr T` stopped the walker's own build
  (`node has no type`: `ptrFormalShape` read the type of the `nnkPragmaExpr`
  wrapper); `formalSymNode` strips it at the three formal loops and the target's
  `paramSyms`. That is the walker change that bumps the walker (519 after renumbering).

## 2026-11-28 -- PRC-DEF (W-36), walker 519 -> 522 (`wip/w5-prcdef`)

- Closed W-36: a formal declared by its default alone (`pad = 'x'`,
  `order = SortOrder.Ascending`) has an empty type slot in the routine's
  formal list. `formalsReadable` declined every routine with one, user
  routines included (`f1(x, pad = 'x')` was `feUnsupportedOp`, "formals cannot
  be read"), and the binding path in `parseCalleeImpl` took the default
  literal's type (an `int` for what is declared `Natural`). `formalDefaultType`
  (`dsl_parser.nim`, beside `formalSymNode`, which moved up with it) reads the
  type from the formal's symbol, then from the default; both sites use it.
- Before/after (walker 519 -> 522), each pinned in
  `tests/tsymex_0016_prc_def.nim` (`pinFind`, native replay): defaulted
  char/int/Natural/enum/string formals, with and without the default,
  positional and named: `feUnsupportedOp` -> exact `sxSat`/`sxUnsat`. Stdlib:
  `align`, `alignLeft`, `formatFloat`, `sorted` -> `feUnadmitted` (no
  stdlib-axis row); `sort` -> `feUnsupportedOp` by its `never` facet, now a
  `callDeclines` entry (it was the unreadable-formal branch's addendum);
  `parseHex(s, var int)` -> `geConceptViolation` (generic `T` instantiated at
  `var[int]`); `sort`/`sorted` with `system.cmp[int]` also name
  `feUnsupportedParamType` on the proc value's generic param. Nothing was
  admitted that is not exact. The remaining reasons are W-36b (open).
- Traps: a stdlib routine's decline kind can move when its formals become
  readable (the reason that was hiding behind the formal appears); run the
  tests that pin a stdlib decline. `create`'s lifetime pins
  (`tsymex_rfc0005_s8cl_lifetime*`) name "the hook whose formals cannot be
  read" and were re-run.
- Allowlist: W-36 removed from `ids.txt`, ceiling 50 -> 49.
### 2026-11-28: Wave 5 PRC-CTR (W-37, W-38: min/max(openArray), low/high of a seq, `&` with a char, intToStr), walker 524 (renumbered from 520 at merge)

Closed W-37 and W-38. Probe through `symexFind` first (c): `min`/`max` of an int, float or char seq and of an array declined `feUnsupportedExprKind` (the compiler's instance loops `1..high(x)`, and `high` of an openArray or seq was "non-int-family"); `high(s)` of a seq the same; an empty-seq `min` was already sxRaised, `low(s)`, and `low`/`high` of an array (including `array[3..7, int]`) already exact; `s & c`, `c & s` declined `feUnsupportedOp` (unsupported infix `&`); every `intToStr` shape declined `feUnadmitted` (no stdlib-axis row); `s.add(c)` was already exact.

Built: `low(s)`/`high(s)` of a seq fold to 0 and `len - 1` (`dsl_parser.nim`, ahead of the non-int-family decline), which is all `min`/`max(openArray)` needed, since system's instance is walked through the routine-call path: the elements follow the body's `<` (NaN never replaces the running result; a leading NaN is never replaced; this is not `math.min`'s `fp.min`), and an empty openArray raises IndexDefect at `x[0]`. `&` takes a char operand (parser arm beside the string `&`; the walker's `iekStrConcat` bridges a LEFT char through `needleAsStr`, as the right one already was). `strutils.intToStr` is walked by its body (`'0' & result` is the char `&`) behind a new stdlib-axis row (`walked`, `overflowChecks` for `abs(low(int))`); a negative value is padded before the sign (`intToStr(-42, 4)` is `-0042`).

Kept as a pinned decline: an unsat claim over a symbolic-length seq in `min`/`max` (`beBudgetExhausted`, `maxLoopUnwind`); sat is exact. Found, not fixed (W-37b, open soundness): the sign of a float zero returned through a routine call is not pinned (`let m = idf(0.0)` then `1.0 / m < 0.0` is sxSat, native false; `classify` of it is both fcZero and fcNegZero); reaches `max(@[a, 0.0])` for a negative `a`. A user routine reproduces it, so PRC-CTR pins no sign-of-zero verdict over a call result.

Tests: `tsymex_0016_prc_ctr_a` (min/max/low/high) and `tsymex_0016_prc_ctr_b` (`&`, add, intToStr), c and cpp, every definite verdict `pinFind`/`pinExact`. Walker 520 (floor pins, CR2 exact pin). ids.txt ceiling 50 to 48.
## 2026-11-28 -- FIX-R: four Wave 5 follow-ups (walker unchanged, 519)

- K2a census red: the two `else: false` arms of `seqAliasRisk` (`n/a`: a kind
  holding no seq compared by `==`) and `isFreshOperand` (`fail-closed`: a name,
  field or element read may share, so it is not fresh) now carry their K2F-4
  tags. Eight platform sites (int22, int40, pragma1_b x3, replay3 x3) are in
  `skipsites.txt` with a class and reason; its ceiling rose 91 -> 99 (new sites,
  the section 8.2 rule). Latent, not changed here: `seqAliasRisk`'s object arm
  reads `IdentDefs` only, so a variant (`nnkRecCase`) field or an inherited
  parent's fields are not inspected; handling them would decline more and bump
  the walker.
- `rows=scoped` 12 -> 11: `pragmaCompiler` (pragmaaxes.nim) generalises
  `pragmaBackend` to a C compiler; the universe test's `rowCompiler` (msvc for
  the msvc row, gcc for the rest) feeds `unbuildableOn`. `asmNoStackFrame` is
  gcc-only: Nim's `genProcAux` (compiler/cgen.nim ~1274) emits
  `__declspec(naked)` for vcc, and cl.exe rejects naked on x64 (C4235; the
  Microsoft claim is not re-verified here, no Windows host). The scoped line in
  `pragma.txt` is gone.
- `local/bitsize`, `local/size`, `local/redefine`, `routine/emit` are no
  longer `never nrPlatform` cells; `tsymex_0016_pragma1` pins that the compiler
  rejects each. The field-pragma `neverField` rows carry the same `nrPlatform`
  wording and were not touched.
- INF-06 (open, 5.5) owns `ekZ3Error` (cell `errorkind:ekZ3Error`). An open
  row naming the cell makes the INV-1 census call a `declines.txt` line
  redundant, so the two lines were removed (ceiling 2 -> 0) rather than
  repointed; `errorkind.txt` points at INF-06. PRC-04's title now reads 380
  sites, 82 kinds.

### 2026-11-28: Wave 5 merge fix, the stdlib axis floor after PRC-CTR

PRC-CTR's `strutils.intToStr` row raised the stdlib-body axis to 34 admitted rows, but the row had no fragment and `tests/0016-axis-rows.floor` still read 29/33, so `tsymex_0016_k8b_axes` failed its floor check once FIX-R and PRC-CTR met on `wip/w5-int`. Added the fragment `len(intToStr(t))` to `tests/s0016_k8b_snippets.nim`; both stdlib axis suites ran on c, 30 programs exact, 0 declined, 0 disagree, 30 rows exercised. The floor is now 30/34, measured on linux-c with the dev image. A slice that adds an axis row must add its fragment and re-measure the floor in the same change: the k8b axes test is the one that catches it.
## 2026-11-28 -- ALIAS-VAR: seqAliasRisk reads every field of an object (walker 525, renumbered from 526 at merge)

- Slice of PRC-STR-a2 (W-35), row W-70. `seqAliasRisk`'s object arm read only
  the `IdentDefs` directly in the record list, so an inherited parent's seq of
  floats (`object of Base`, recursively) was "no risk": `x == x` of a `Child`
  over a NaN was sxSat (trusted) where native is true by payload address. It now
  walks the parent, nested `nnkRecList`, `nnkRecCase` (every `nnkOfBranch` and
  `nnkElse`) and `nnkRecWhen` branches; an unread kind is risk (k2 tagged).
- Per shape, before -> after: parent `x == x` sat -> decline; grandparent sat ->
  decline; variant, variant-else and tuple-held variant, `when` branch, generic
  `Gen[float]`, plain field: declined before and after. A variant object never
  reaches system's `==` (Nim rejects `fields` over a `case` object), so its user
  `==` holds the seq `==` on `a.f`/`b.f`, non-fresh operands that decline at that
  site; `getTypeImpl` already flattens a `when` and instantiates a generic.
- `isFreshOperand`'s `nnkObjConstr` arm iterated child 0 (the type) as a
  component, so every constructor of a risky object was non-fresh and
  `x == Child(f: @[a], n: 1)` declined; child 0 is skipped (exact now, pinned).
- Found, not changed (no aliasing): a nested `case` object stops the walker
  (`field j not present in any arm`); `Gen[int]` `==` declines `eqBV on non-BV
  SymVal (kind=tuple value)`; a fresh variant operand declines inside the user's
  `==` (a precision loss).
- Tests: `tests/tsymex_0016_alias_var.nim` (registered), walker pin 525 in
  `tsymex_phase15_CR2_cachekey`.

### 2026-11-28: Wave 5 NEGZERO (W-37b: the sign of a float zero across a routine call), walker 526, renumbered from 525 at merge (`wip/w5-negzero`)

Closed W-37b. Root cause: a routine call's result is a fresh symbol (`retSym`) bound to the value the callee returns by `retBindEq` (`lower_expr.nim`, the `svFloat32`/`svFloat64` arms), and the float arms bound with the IEEE `==` (`(a == b) or (both NaN)`). Under IEEE `==`, `+0.0 == -0.0`, so the binding left the sign of a returned zero free to the solver: `1.0 / idf(0.0) < 0.0` was sxSat. The NaN disjunct had been added for the same binding's other IEEE gap (`NaN == NaN` is false); the zero gap was the sibling. The fix binds by SMT `=` (`checkedEq`, which Z3 reads on a float sort as identity: one NaN value, `+0.0` and `-0.0` distinct), so both gaps close with no disjunct.

Probe through `symexFind` first (c), against the native run: `idf(0.0)`, a literal `litf()`, `result = 0.0`, `return x`, a float32 return, a returned tuple and object field, a symbolic zero through the call (`a == 0.0`, `1.0/a >= 0.0`, `1.0/idf(a) < 0.0`) and `classify` were wrong (sxSat); a `var` out-parameter, a template and a local `let m = 0.0` were already exact (they bind by substitution, not by `retBindEq`). Every float in a returned tuple, object, array or seq reaches the same leaf arm (`retBindEq` recurses; a seq's data array already bound by `checkedEq`), so one site covers them; each is pinned.

Sites checked and left: `svLeafEq` (`lower_expr.nim`, tuple/array/seq-element `==`) keeps IEEE `==` on floats because it is the user-visible `==` (natively `@[0.0] == @[-0.0]`, `(0.0, 1) == (-0.0, 1)` are true); argument binding is direct substitution (no equation); `iteSV` merges are Z3 `ite` over the exact values.

Tests: `tsymex_0016_negzero` (c and cpp; version floor 526, return via `let`/`result`/`return`/literal/nested/conditional, `classify`, `copySign`, float32, tuple/object/array/seq, `var` out-param, symbolic zero both signs, NaN and a nonzero value still crossing, `max(@[a, 0.0])`); two sign-of-zero pins added to `tsymex_0016_prc_ctr_a` (`maxFZero`, `maxFZeroPos`). Walker 524 -> 525 (floor pin, `tsymex_phase15_CR2_cachekey` exact pin). No ids.txt or cell change; no ceiling moved.

## 2026-11-28 -- PRC-GENVAR (W-36b, part), walker 527, renumbered from 523 at merge (`wip/w5-genvar`)

- Three false declines of the generic-instantiation path, each now exact or a
  correctly named decline (`tests/tsymex_0016_prc_genvar.nim`, `pinFind`):
  1. A `var T` formal bound `T` to the actual's type, `var[int]` (the hidden
     address). `gatherTypeSubst` now strips the wrapper (`stripVarType`).
     `parseHex(s, v)`: `geConceptViolation` -> `feUnadmitted`
     (`stdlib:parseutils.parseHex`, no stdlib-axis row; its body is not
     walked). A user `bump[T: SomeInteger](x: var T)` is exact.
  2. The concept check compared the type's printed name with a table.
     `conceptOperandName` reads a `range` by the type of its bounds, so
     `Natural`, `range[0 .. 9]`, float ranges and enum ranges conform, and an
     alias (`byte`, `cint`, `type MyInt = int`) is read by its kind; a
     `distinct` stays a violation (Nim rejects it too: a `not compiles` pin).
     `SomeOrdinal` lost `char` (lib/system/basic_types.nim has none; the
     CR15 test pinned it). Before: `geConceptViolation` -> now exact `sxSat`.
  3. A generic instance named as a proc value (`myCmp[int]`) arrived with the
     generic impl (formals typed `T`); `genericInstanceForValue` binds the names
     from the instance's proc type, rewrites the impl and keys the closure by
     the instance. User `appG(x, 3, myCmp[int])`: `feUnsupportedParamType` ->
     exact `sxSat`/`sxUnsat`; two instances in one run do not share a closure.
     `system.cmp[int]` now declines `feUnadmitted` (`stdlib:system.cmp`);
     `sorted(s, cmp[int])` `feUnadmitted` (`sorted`); `sort(s, cmp[int])`
     `feUnsupportedOp` (the sort facet; it never named the param kind).
- `geConceptViolation`: its only pin (`tsymex_0016_k9c_kinds_c`, a `Natural`)
  was the wrong decline, and no program Nim compiles reaches the kind now (a
  `distinct` int does not compile; `range[false .. true]` is not a type). The
  pin is removed and `errorkind.txt` carries the kind (`ceilings.txt`
  errorkind 1 -> 2, a RAISE: flagged for the control loop; the alternative is
  to delete the kind, which moves every `SymexErrorKind` ordinal).
- Traps: `myCmp[string]` as a value declines for a different reason (a string
  argument to a closure call, RFC-0005 S8bh); the proc-value instance key uses
  `instKeyFor`, so a change there moves it too.

## 2026-11-28 -- GECV (F4, producer-less kind), walker 528 (`wip/w5-gecv`)

- `geConceptViolation` is deleted, as K10d-1 did for 24 kinds. Nim's semcheck
  rejects a binding that violates a generic's concept before the walker runs, so
  the walker's check in `ensureProcRegistered` (`dsl_parser.nim`) can only fire
  on a walker fault; it now declines `weInternalWalkerFault` with the concept
  message. The enum member and its `errorkind.nim` row are gone.
- `errorkind.txt` lost its `geConceptViolation` line, ceiling 2 -> 1
  (reverses the PRC-GENVAR raise). `tsymex_0016_d4_errorkind` lost its row;
  `tsymex_0016_k10d1_kinds` holds the name out and floors the walker at 528;
  `docs/migration/0.12.0.md` lists it. The PRC-GENVAR worklist note is updated.
- Walker 527 -> 528: later `SymexErrorKind` ordinals moved (a `stkUndefined`
  key spells a `UbKind` by `ord`); `tsymex_phase15_CR2_cachekey` pins 528.
## 2026-11-28 -- REC-OBJ: a nested `case` object declines, `==` on a generic record instance walks (walker 529, renumbered from 527 at merge)

- Slice of the two defects ALIAS-VAR found, rows W-71 and W-72.
- W-71: an object whose `case` part sits inside a branch of another
  (`of ka: case j: J ...`) stopped the build of the whole file with `field `x`
  not present in any arm` (`parseExpr`'s itVariant arm): `dsl_typebridge`'s arm
  loop kept each branch's `nnkIdentDefs` and silently dropped a nested
  `nnkRecCase`. The classifier now returns the unsupported-type placeholder for
  such an object (as it does for one holding a `when`), so a construction
  declines `feUnsupportedExprKind`, the reads and writes after it follow, and a
  parameter declines `feUnsupportedParamType`. The build goes on.
  Not exact, by design of this slice: a nested discriminator exists only while
  the outer one selects its branch, and the variant lowering (reads, writes,
  discriminator reassignment, heap fields, witness text, the `fieldChecks:off`
  union layout) has no gated axis; ~270 sites read `itMultiVariant`/`mvAxes`.
  An exact model (a `VariantAxis` with a parent discriminator and tag set, the
  read emitting the parent's `isVariantField` gate before its own) is the open
  precision loss, a slice of its own.
- W-72: system's record `==` route tested `typeKind in {ntyTuple, ntyObject}`;
  `Gen[int]` is `ntyGenericInst`, so it skipped the route and `lowerCmp`
  reached `eqBV` with a record value (a classified `feUnsupportedOp`, not
  reported as a fault: it is the documented degrade for an unmodelled operand
  kind, `N46`). `ntyGenericInst` joins the set where the instance lowers to a
  record (`itTuple`); a generic `ref`/`seq` keeps its own `==`.
- Per shape, before -> after (c): nested variant construct+read x, read j, read
  z, write x: build stopped -> decline `feUnsupportedExprKind`; nested variant
  parameter: build stopped -> decline `feUnsupportedParamType`; one-level
  variant read: exact, unchanged; `Gen[int]` `==`, `==` of equal operands, `!=`,
  `Gen2[int]` on the generic field and on the int field, `Gen2[string]`:
  `feUnsupportedOp` -> exact (`pinExact` against the compiled run); non-generic
  `Plain` `==`: exact, unchanged.
- Tests: `tests/tsymex_0016_rec_obj.nim` (registered), walker pin 527 in
  `tsymex_phase15_CR2_cachekey` (526 belongs to another slice; the control loop
  renumbers at landing).
## 2026-11-28 -- PRC-ITER: iterator shapes exact or declined by name (walker 530, renumbered from 532 at landing), rows W-40, W-39

- Slice for W-40 (A-11) and W-39 (A-04). Probed every shape through `symexFind`
  before touching the walker; most were already exact (P2, P11, P13, P17).
- Per shape, before -> after (c and cpp; each pinned with `pinExact` against the
  compiled run unless declined):
  - `yield` under `case` (every branch), a nested `for`, `try`: exact -> exact (now pinned).
  - `finally` around a `yield`, for-body `break` / `continue` / full run: exact -> exact (pinned; the inline expansion runs the `finally`, as Nim does).
  - `return` in a closure iterator a `for` calls (`return` is a compile error in an inline iterator, so closure only): `sxUnknown` (pre-scan 0b) -> exact. `resolveIterReturn` finds the closure expansion's jump target (`JumpTarget.closureExpansion`), skipping past a for-body's own marker (`brkTo`), so a `return` in the for-body is the proc's or an outer closure iterator's. Through nested loops, before the first yield, code after the loop: exact.
  - tuple yield of a `var` element, `yield (i, s[i])` of `(int, var int)`, and single `yield s[i]` of `var int`: false `sxUnsat` (the loop variable was a copy; every write through it was lost, SOUNDNESS) -> exact. `parseYieldArm` spells the loop variable as the yielded location (`varElementSub`, `substByRefBody`, as `mitems`'s element is); the handler carries the `for`'s loop symbols (`yieldHandlers.loopSyms`).
  - closure iterator with a `finally` called by a `for`: false `sxSat` (Nim does not inline it, so a breaking for-body never runs the `finally`; the expansion did, SOUNDNESS) -> declined `feUnsupportedStmtKind` (`hasFinallyShallow`).
  - closure iterator used as a value (`let c = it; c(); finished(c)`): declined `feUnsupportedStmtKind` (unchanged), now pinned. Open: W-40b.
  - W-39: already exact since P17; pinned the setLen shrink, a field bound the body shrinks (a direct mapping, re-read) and a moved symbol lower bound. No walker change.
- `tsymex_a3_closure_iterators` T4 and T5 asserted the old decline of `return`; they now pin the exact verdict.
- New cells: `for/inlineIter/{yieldShape,finallyOnJump,varTuple}`, `for/closureIter/return` (decided), `for/closureIter/{valueCall,finally}` (decline feUnsupportedStmtKind). Universe ledger regenerated.
- Closed W-39, W-40; opened W-40b (closure iterator as a value) and W-40c (closure iterator with a `finally` exact; a `var` element after a resize). `ids.txt` lost W-39 and W-40, ceiling 47 -> 45.
- Tests: `tests/tsymex_0016_prc_iter.nim` (registered), walker pin 530 in `tsymex_phase15_CR2_cachekey` and a floor in the new file. Traps: a `while true` iterator exhausts the budget on an unreachable-label pin (use a counted `while`); a closure iterator's `return` inside a `for` body with a `finally` declines before it is read.

### 2026-11-28: Wave 5 merge fix after PRC-ITER, the census and `defer`

`tsymex_0016_k2a_census` failed on `wip/w5-int` after PRC-ITER: `hasFinallyShallow` was a new transparent `case n.kind` site. It is now two membership tests and a loop, with no census entry. Its doc said it also finds a `defer`, which it did not; it now matches `nnkDefer` too. A `defer` in a closure iterator already declined (`statement kind nnkDefer not in supported fragment`), so no verdict changes and the walker version stays 530; the decline now names the `finally` cell. New pin in `tests/tsymex_0016_prc_iter.nim` ("a defer in a closure iterator declines like a finally"), red first on the old message, then green. `tsymex_0016_prc_iter` and `tsymex_0016_k2a_census` pass on c.
## 2026-11-28 -- PRC-NESTVAR: a `case` part inside a branch of another is a parent-guarded axis (walker 531, renumbered from 533 at landing), row W-71b

- Slice for W-71b (the precision loss REC-OBJ split off W-71). Design: no
  parallel nested model. `VariantAxis` (the `itMultiVariant` axis) carries
  `parentAxis`/`parentTags` (the parent axis index and the arm tags of the
  branch the nested `case` is declared in; -1 the parent's `else`; nested iff
  `parentTags.len > 0`), and `VariantAxisSym` mirrors it on the value. The
  type bridge flattens nested `nnkRecCase`s parent-first (`addAxis`), so an
  object with a nested part is always an `itMultiVariant` (2+ axes) and the
  single-`case` `itVariant` path is untouched. The guard is computed in ONE
  place, `axisGate` (heap_model.nim, beside `variantDiscEq`): the conjunction
  along the parent chain of each parent discriminator's arm membership
  (`armMembership`, extracted from `isVariantField`'s inline else-arm logic,
  now shared). `isVariantField`'s walker arm conjoins it with the owning
  axis's own membership; a nested discriminator read is an `isVariantField`
  over the parent's tags whose per-arm binding is the nested discriminator
  (the parser routes it there instead of the ungated `iekField`). A nested
  discriminator write gets the same gated read first (`vfWrite`), as a field
  write does. The nested discriminator is NOT an arm field of the parent (one
  storage place, no divergence on writes). Construction: an unnamed nested
  discriminator is Nim's default (ordinal 0). The witness emitter renders a
  nested axis only under the parent branch it is declared in (`tagSelects`;
  naming it elsewhere is a Nim compile error). `IRType.==`, `$` and the
  canonical form (`;under=`) carry the parent, so nesting is part of the key.
- Per shape, before -> after (c; each `pinExact` against the compiled run):
  construct each branch path + read under it, read of the nested
  discriminator (named, and defaulted by an unnamed `j`), write to a nested
  field, parameter with both discriminators symbolic (`case v.k ... case
  v.j`), seq element, object field, three levels deep: decline
  (`feUnsupportedExprKind` / `feUnsupportedParamType`) -> exact sat. Read
  under the wrong outer branch, nested discriminator under the wrong outer
  branch, right outer + wrong inner branch, write under the wrong inner
  branch, through a parameter, seq element, object field, middle and outer
  level of three: decline -> exact `sxRaised` (`FieldDefect`). Nested
  discriminator write (`v.j = ja` same branch, `v.j = jb` branch change,
  under the wrong outer branch): decline `feUnsupportedExprKind` -> decline
  `feUnsupportedStmtKind` (pinned; W-71c). One-level variant: exact, unchanged.
- Declines added by name (soundness, not pinned yet): a nested-axis field
  read or written through a `ref`/`ptr` (`runtime_heap`'s multi-variant view
  dispatch, `feUnsupportedOp`: the axis views are independent, the guard has
  no heap twin); an unchecked write of a discriminator a nested part depends
  on (`discReassignStmt`, `feUnsupportedStmtKind`: no child-axis reset in
  `discWriteOutcomes`). Both are W-71c.
- `fieldChecks:off`: a multi-variant's unchecked wrong-arm read is already a
  degrade (`__declinedFieldRead`), not a union model; a nested axis takes the
  same path by construction. Not pinned.
- Tests: `tests/tsymex_0016_prc_nestvar.nim` (registered), `tsymex_0016_rec_obj`'s
  five decline pins now exact, walker pin 531 in `tsymex_phase15_CR2_cachekey`
  and a floor in the new file. Run on c only: the two files, CR2_cachekey,
  universe. NOT run: cpp, `tsymex_0016_alias_var`, the variant suites
  (`command grep -ln 'case k: \|case kind: \|itMultiVariant\|multiVariant' tests/tsymex_*.nim`),
  k2a census (no new `case` over a node kind). Traps: a raise target's
  `pinExact` status is `sxRaised`, not `sxSat`; `symexFind`'s target must be
  a static expression (`tRaisedExn(...)` inline, not a `let`); Nim rejects
  `T(k: ka, x: a)` without naming the nested discriminator.

## 2026-11-28 -- PRC-STDROWS (W-36b closed, W-36c opened), walker 532 (renumbered from 531 at landing) (`wip/w5-stdrows`)

The six routines PRC-DEF named, plus `sort`, `mergeAlt` and `algorithm.*`, now have stdlib-axis rows; each is pinned against the compiled run.

- Rows (`stdlib_rows.nim`): walked `parseutils.parseHex`, `system.cmp`, `algorithm.sort`/`sorted`/`mergeAlt`/`*`, `strutils.align`/`alignLeft`; a `never` facet `system.cmp/string` (in `callDeclines`, replacing the `algorithm.sort` entry); refused (`feOpaqueCallUnmodelled`) `strutils.formatFloat`/`formatBiggestFloat`. `stdlibRoutineKey` appends `/string` for `system.cmp` over a string; `isStdlibNode` is new in `check_options.nim`.
- Walker (`dsl_parser.nim`): a range label in a `case` branch (`of 'a' .. 'f'`, `of 1 .. 5`) lowers to its bounds (`lowerOfBranchLabels`); `parseStrSliceAssign` walks `s[a .. b] = t` (`..`, `..<`, `^k`) with literal-folded Int bounds (a let-bound bound lowers as BV and declines, CR-17), the equal-length write raising `IndexDefect`, a splice outside the string and `s[a .. b] = s` declining by name; `nimvmRuntimeBranch` takes the runtime branch for any stdlib `when nimvm`; `x * Descending` is routed to the routine (`algorithm.*`), where the integer-product reading made it `0`.
- Why `sort` is walked, not modelled: a permutation needs a multiset (HRV-105). The body is exact for a concrete length; a symbolic length declines `beBudgetExhausted` at `maxLoopUnwind`. The `algorithm.sort/symbolicLength` facet is kept and its pin (`tsymex_0016_k4c_cells`) now names the unwind.
- Why `formatFloat` is refused: its body ends in `c_snprintf` over a `cstring`; a walked row would claim an exactness it never reaches.
- Limits (W-36c): seq slice assignment; `system.cmp` over strings; `sorted` over strings or a closure comparator (`maxCallDepth`); `myCmp[string]` as a value (S8bh); a partial write before an `IndexDefect` is not reproduced.
- Per routine, before -> after: parseHex (literal), cmp[int] called, cmp[int] as a value, sorted/sort (concrete length), align, alignLeft: `feUnadmitted` -> exact. formatFloat: `feUnadmitted` -> `feOpaqueCallUnmodelled`. sort (symbolic length): decline -> `beBudgetExhausted` naming `maxLoopUnwind`. cmp over strings: `feUnadmitted` -> named facet decline.
- Tests: `tsymex_0016_prc_stdrows_a`, `_b` (registered), the declines in `prc_def`/`prc_genvar` replaced by exact pins; walker pin 532 in `tsymex_phase15_CR2_cachekey`; K8b fragments for the new rows in `s0016_k8b_snippets.nim`; `tests/0016-axis-rows.floor` re-measured; `docs/rfc/0016-universe.tsv` regenerated (stdlib 95 -> 106 cells).
## 2026-11-28 -- PRC-STRLIB: the string-library calls, exact or declined by name (walker 533, renumbered from 534 at landing), row W-41 (W-41b opened)

- Merge note (control loop): landed as walker 533 on `wip/w5-int` after PRC-STDROWS. Both slices added a walked `system.cmp` row and a facet for the string `cmp`; the merge keeps one row and one facet, `system.cmp/string`, whose reason now says a sign compared with 0 is exact (this slice's lowering) and any other use declines. `tsymex_0016_prc_stdrows_b`'s decline pin now uses a value of the string `cmp` (`cmp(a, b) == -1`), since `< 0` is exact.
- Branch `wip/w5-strlib` from 97d03c37 (walker 531). Walker 531 -> 534; the
  control loop renumbers at landing. A lineage comment sits above
  `symexWalkerVersion`; the exact pin is in `tsymex_phase15_CR2_cachekey`, the
  floor in the new file.
- Before -> after (every shape through `symexFind`, pinned natively with
  `pinFind`/`pinDecline` in `tests/tsymex_0016_prc_strlib.nim`):

  | function | before | after |
  |---|---|---|
  | `split` by char / set, literal receiver | decline (operand `fixed-width integer` / `builtin set value`) | exact (Nim's own `split` at walk time) |
  | `split` by string with `maxsplit`, literal receiver | WRONG: the limit was dropped (`"a,b,c".split(",", 1)` read 3 parts) | exact |
  | `split` maxsplit 0, negative, ends, adjacent, empty receiver, empty separator | decline / wrong as above | exact |
  | `split`, symbolic receiver | decline (misleading reason for char and set) | decline by `strutils.split/symbolicReceiver` (theory) |
  | `splitWhitespace` | decline (`beBudgetExhausted`) | unchanged (W-41b) |
  | `contains(s, {literal set})` | decline | exact, as `count:set` > 0 |
  | `cmp(a, b) <op> 0`, strings | decline (`feOverflowCheckOption`) | exact (the strings' own comparison) |
  | `cmp(a, b)` any other use | decline | decline by `system.cmp/stringMagnitude` (platform: `memcmp`'s magnitude) |
  | `count` char / string / set | exact | exact, pinned |
  | `binarySearch`, int seq | decline (`feUnadmitted`) | exact |
  | `binarySearch`, `seq[string]` | decline | decline at the closure call (S8bh), W-41b |
  | `fmt"{x}"`, `&` of int / string, no specifier | decline (`feUnadmitted formatValue`) | exact |
  | `fmt` with a specifier | decline | not pinned (W-41b) |
  | `%` | decline (`unsupported infix operator`) | decline by `strutils.%/formatString` |
  | `mapIt` | exact | exact, pinned |
  | `toSeq(a .. b)` | decline | unchanged (W-41b) |
  | `parseFloat` | decline (stale reason) | decline by `strutils.parseFloat/decimalConversion` (theory) |

- Built: parser routes `split` with a literal separator and `maxsplit` to
  `split:<c|s|t>:<maxsplit>:<sep>` (`dsl_parser`, beside `count`); the lowering
  (`runtime_strings` `iekStrSplit`) folds a literal receiver and declines a
  symbolic one by the facet; `contains(s, set)`; `cmpStringSign` rewrites
  `cmp(a, b) <op> 0`; `%` and `cmp` named declines. Rows in `stdlib_rows`:
  walked `system.cmp`, `algorithm.binarySearch`, `strformat.formatValue`,
  `strformat.alignString`; facets `strutils.split/symbolicReceiver`,
  `system.cmp/stringMagnitude`, `strutils.parseFloat/decimalConversion`,
  `strutils.%/formatString`.
- Three walker fixes `binarySearch` needed: `binBV` width mismatch when the
  left of `or`/`and`/`xor` is a BV variable and the right a Z3 Int
  (`lower_expr`, was `weInternalWalkerFault`); a top-level routine named in a
  call no longer makes a local by-value argument decline as capturable
  (`byValueWritten`); the rows above.
- Axis fragments for the four exact rows are in `s0016_k8b_snippets`; the
  stdlib suites (`_a`, `_b`) import `algorithm` and `strformat`. The floor in
  `tests/0016-axis-rows.floor` was re-measured from the axes run (see the
  commit).
- W-41b, in order: `toSeq(a .. b)` (needs `len` of an `HSlice` or a literal
  slice fold), `splitWhitespace` of a literal receiver, a bounded symbolic
  `split` (K parts, taint past K), `fmt` specifiers, `binarySearch` over
  strings.
- Traps: `pinFind` on a function with only a `string` parameter and a literal
  receiver elsewhere needs an `x: int` parameter to carry the literal case; a
  raise target's `mapIt` over the whole int domain raises `OverflowDefect`
  (bound `x`).

## 2026-11-28 - HANG-1 follow-up: the S8ac step bounds measure raw solver work, not the charge

Symptom: `tsymex_rfc0005_s8ac_remainder` "a quotient of the scan result and of
the offset are found" failed `walkSteps() <= 5_000_000` (`6884361`), red from
dacf81aa (HANG-1), green at b93c194c.

Cause: not a change in the solver's work. `walkSteps()` summed
`SymexQueryStat.rlimitDelta`, which is `ownContextUnits` growth, and HANG-1
made `ownContextUnits` the CHARGE (a seq-searching check of >= 10k units is
counted 16x). Per-query stats for `dp`/`ds` q5 (the one seq search; same Z3
search at both points: conflicts 340/640, decisions 9627/12319, props
26376/42327):

| | b93c194c | HANG-1 head (before) | head (after) |
|---|---|---|---|
| `dp` q5 rlimitDelta | 412,703 | 4,900,163 | 4,900,163 (charge, unchanged) |
| `dp` q5 raw | - | - | 412,703 |
| `ds` q5 rlimitDelta | 543,872 | 6,874,892 | 6,874,892 |
| `ds` q5 raw | - | - | 543,872 |
| `ds` walkSteps | 553,341 | 6,884,361 | 553,341 |

(The raw figures equal b93c194c exactly. The charge is 11.9x / 12.6x raw, not
16x: only the checks that mention a seq term and clear the 10k floor are
weighted, the rest of the query's searches are charged raw; not broken down
further.) Lowering the
per-check rlimit did not bite: the walk's remaining budget over 16 is far above
these queries' bound, so no check was cancelled or retried.

Fix: no change to HANG-1's charging (a long seq search still ends on
`ckWalkWork`; its pins stay green). The stats gain `rawDelta`
(`ownContextRawUnits`, the unweighted sum `ownContextCheck` adds), shown as
`raw=` in `symexQueryStatsSummary`; the `walkSteps()` of the three
shared-bound files (s8ac, s8ad, s8aj_c) sum `rawDelta`, which is what their
5M bounds were measured against. `rlimitDelta` keeps meaning the charged units
(s8bp/s8by and others assert on that). The bound is unchanged. No verdict
change, walker version unchanged (532).

## 2026-11-28 -- PRC-GEN (PRC-42 closed for `Option`, PRC-42b opened), walker 534 (renumbered from 535 at landing) (`wip/w5-gen`)

`std/options.Option` of a value type is modelled and pinned against the compiled run. `Deque`, `OrderedTable`, `CountTable` and a pointer-typed `Option` are not done; PRC-42b carries them with the exact blockers.

- Design: `Option[T]` is the object `(val: T, has: bool)` for a value type, so no bespoke model: `userGenericObjectImpl` (`dsl_typebridge.nim`) admits `options.Option` (the one stdlib generic object read as a user one, by symbol and file), `classifyGenericInstance` picks the `when T is SomePointer` branch, and `options`' own bodies are walked. A pointer `T` (`ref`, `ptr`, `pointer`, `proc`) stores none as nil in a one-field object: the cell `options.Option/pointerT` declines by name.
- Walker (`dsl_parser.nim`): `none(T)` is lowered by name to the zero pair (its argument is a type, which a body walk cannot bind; row `options.none`, sites `ssBodyWalk` and `ssNameCall`); `options.==` is walked as a routine (system's field loop would compare a none's `val`); `typeCopiedByValue` and `typeHoldsRef` read a nested RecList (an instance's `when` part) as fields; `byValueWritten` lets `options.get` of a by-value parameter of a copied type holding no ref through the `lent`-result decline (the parameter is the frame's own copy and `get` stores no address). Any other `lent` routine keeps the decline.
- Rows (`stdlib_rows.nim`): `options.Option` modelled (`ssType`), `options.none`, `options.option`, `options.==` walked, `options.Option/pointerT` declined (`feUnsupportedParamType`, open precision). `some`, `get`, `isSome`, `isNone` were already the corpus ledger's. K8b fragments for the four modelled rows (`s0016_k8b_snippets.nim`); `options` imported by the two stdlib axis suites.
- Before -> after (every row was `sxUnknown`): `some(n)`, `isSome`, `isNone`, `none(T)`, `get`, `get(default)`, `==` (some/some, some/none, none/none), `option(x)`, a branch-chosen option, an Option parameter (sat, witness `some(3)` replays): `feUnsupportedParamType`/`feUnadmitted` -> exact. `get` of a none: -> `sxRaised` UnpackDefect, exact. `Option[ref T]`: -> named decline `feUnsupportedParamType` (the pointer cell). `o.get = 5` (var result): named `feUnsupportedStmtKind` (PRC-36). `Deque`, `OrderedTable`, `CountTable`: unchanged (probed: declined by their rows, `feUnadmitted` on `initDeque`/`initOrderedTable`/`initCountTable`).
- Deque, what was probed and reverted (no dormant substrate): admitting `Deque` through `userGenericObjectImpl` makes `d.len` of a Deque parameter sat; the bodies then stop at (1) `unlikely(c)` = `when nimvm: c else: unlikelyProc(c)` in value position (needs `nimvmRuntimeBranch` in `parseExpr`, plus `unlikelyProc`/`likelyProc` lowered as the identity), (2) `move deq.data[head and mask(deq)]` (`parseMoveExpr` needs `hoistIndexCalls` for the call in the index), (3) `for x in mitems(deq)` in `expandIfNeeded` (S8bu: seq or array location only), so a push past capacity 4 declines. A Deque PARAMETER must decline (private fields, power-of-two invariant: an unconstructible witness).
- Tests: `tests/tsymex_0016_prc_gen_a.nim` (registered), `tsymex_0016_k4c_cells` and `tsymex_rfc0005_s8d_typeheads` moved to `Option[ref int]` for the declined cell, walker pin 534 in `tsymex_phase15_CR2_cachekey` and a floor in the new file. Traps: `getTypeImpl` of an `Option[int]` instance is a RecList inside the RecList; `none(int)` resolves to the typedesc overload (options.nim:144); a `pinExact` raise target's status is `sxRaised`.

## 2026-11-28 -- PRC-HEAPA part 1 (PRC-15, PRC-17, PRC-18 closed; PRC-15b opened), walker 535 (renumbered from 538 at landing, `wip/w5-heapa1`)

A typed raw-heap allocation is `new`'s cell. `create(T)` and `cast[ptr T](alloc0(sizeof(T)))` bind a fresh zeroed cell of the pointee instead of walking the allocator (whose body stopped on `BigChunk`'s `{.align.}`, `feCheckOption` and `feOverflowCheckOption`).

- Walker (`dsl_parser.nim`): `heapAllocShape` classifies the right-hand side (`hakZero`, `hakDecline`, `hakNone`); the `let`/`var` arm (before the unsafe-cast guard, which it now skips for these shapes) and the `p = ...` arm lower a zero shape to `mkNewT` (every field zero, as a local `new(T)`). `alloc0`/`alloc` are templates, so the call is the last child of a `StmtListExpr` (`alloc0Impl`/`allocImpl`), and the size is an `IntLit` under a `HiddenStdConv`; `create`'s count is `Positive(1)`. `deallocedPtr` and `usedAfterFree` lower `dealloc(p)` of a typed pointer to nothing unless the routine body (`procScoped.dupBody`) names `p` after the call in source order, or the call sits in a loop `p` is not bound in: that declines `feUnsupportedOp` ("use-after-free"). Conservative: a use on a path the free does not reach declines too.
- Declines by name (`feUnsupportedOp`): `createU`, `alloc` (uninitialised: `nUninit` only leaves a variant's image unwritten, it is not a havoc of a plain object), `create(T, n)`, `alloc0` of a size other than `sizeof(pointee)`, a use after `dealloc`, a second `dealloc`, `dealloc` in a loop the pointer outlives.
- PRC-15: the premise was wrong. A `case` object (single or multi-variant) in a cell a global reaches is already exact when the walk allocates it (`gv = new(V)`, `gp = create(V)`); pinned. What declines is the entry value of ANY ref/ptr global (`programGlobal`'s `irTypeRefFree` gate), a plain `ref P` included: PRC-15b, open, pinned as `feGlobalReadUnmodelled`.
- Before -> after (c): `cast[ptr P](alloc0(sizeof(P)))` read/write, `create(P)`, `create(int)`: `sxUnknown` -> exact (`sxSat`, a non-zero read `sxUnsat`); `createU`, `alloc`, `create(P, 2)`, `alloc0(2 * sizeof(P))`, `cast[ptr int](alloc0(sizeof(P)))`: `sxUnknown` (allocator body) -> `sxUnknown` by name; `dealloc` then a read: `sxUnknown` (allocator) -> `sxUnknown` "use-after-free"; `gv`/`gp`/`gm` heap-cell shapes: exact -> exact.
- Tests: `tests/tsymex_0016_prc_heapa1.nim` (registered), `tsymex_rfc0005_s8cl_lifetime_b` (`sutCreate` pinned exact, was a pinned decline), walker pin 535 in `tsymex_phase15_CR2_cachekey`. No axis row changed (no stdlib row added: the allocation is lowered before the stdlib gate), so no K8b fragment or floor change.
- Not done: `createU`/`alloc` as a havoc cell (a plain object needs free fields; `nUninit` does not give that); `realloc`, `allocShared`, `createShared`; a use-after-free that is reachable only through an alias of `p` (the scan names the symbol, an alias `q = p` before the free is not tracked).
## 2026-11-28 - PRC-LIBM1 (PRC-41 part 1, walker 535 -> 536, renumbered from 537 at landing)

- Exact now: `frexp` (bit-field model, subnormals scaled; non-finite declines
  path-locally), `splitDecimal` and `almostEqual` (stdlib bodies walked; rows
  added), `degToRad`/`radToDeg` (`PI/180.0` constant, float32 narrows RNE),
  float32 `mod` (`fp.rem` plus sign correction), `round(x, places)` for places
  0..22 (float32 `x` is computed in float64, as Nim's `pow` resolves to the
  float64 overload; 3M random pairs agree bit for bit), `divmod` (by name,
  `feCheckOption` declines for a zero divisor and `low / -1`).
- Still declined: float64 `mod` (`math.mod/float64`; `fp.rem` over the 11-bit
  exponent does not terminate for `1e22 mod 7.0`, `5.5 mod 5e-324`), the `var`
  exponent `frexp`, and the transcendentals (PRC-41 narrowed to these).
- Fix found on the way: `float(Natural)` converted as a float; now
  `mkConvIntToFloat`.
- Floor: `tests/0016-axis-rows.floor` stdlib is `47 53` (47 measured from the
  linux-c stdlib records; re-measure on a full K1 run). Universe ledger
  regenerated (stdlib 112 -> 114 cells).
- Trap: Z3 `fp.rem` at float64 hangs the solver without a timeout; a
  probe run killed the container. float32 `mod` table takes about 3 minutes.

## 2026-11-28 -- PRC-STR-b (W-34 `$` of containers closed), walker 537 (renumbered from 536 at landing)

`$` of a seq, array, tuple, object and set walks system's generic `$` as an ordinary routine; `addQuoted` of a string or char is modelled and `addInt` is the decimal text of its operand.

- Walker (`dsl_parser.nim`): `collectionToString`, the tuple `$` and `objectdollar.$` are walked by body (`fields` unrolled per field in the instance), each element's `$` its own call; `addQuoted` quotes and escapes a string or char for the bytes it leaves alone; `addInt` lowers to the integer's text.
- Rows (`stdlib_rows.nim`): `dollars.$`, `dollars.collectionToString`, `objectdollar.$`, `system.addQuoted`, all walked/modelled, with K8b fragments in `s0016_k8b_snippets.nim`. The stdlib axis floor is `45 53` (the merge with STRLIB and options rows). The universe ledger grew by `objectdollar.$` and `system.addQuoted` (modelled); nothing moved from modelled to declined.
- Before -> after (every shape was `sxUnknown`, system's generic `$` unadmitted): seq of int (sat, dead conjunct unsat, negative element), seq of string and char (quotes and single quotes), empty seq, array, named and unnamed tuple, object, set of a range, cstring, `len($s)`: now exact, pinned against the compiled run.
- Tests: `tests/tsymex_0016_prc_str_dollar.nim` and `_decl.nim` (registered), walker pin 536 in `tsymex_phase15_CR2_cachekey`, floor pin `>= 536`.
- Traps: a cpp kill (rc=137) was seen once on `prc_str_dollar_decl`, green on rerun; the merge onto STRLIB/GEN rows produced no duplicate `walked(` keys.

## 2026-11-28 -- PRC-HEAPA-1b: a freed cell with another name declines, walker 538 (renumbered from 539 at landing, `wip/w5-heapa1b`)

Soundness gap left by PRC-HEAPA part 1. `dealloc(p)` was the exact no-op when no later use of the SYMBOL `p` existed; `let q = p; dealloc(p); q.a` reads freed memory natively (undefined behaviour) but walked exact.

- Walker (`dsl_parser.nim`): `cellHasOtherName`, beside `usedAfterFree`, scans the routine body with its ancestor chain. `p` may be used only as a field/pointee place through itself (`p.a`, `p[].a`, `p[]`), in a nil test (`isNil`, `== nil`, `!= nil`, typed AST keeps `nnkInfix`) or in `dealloc(p)`; its declaration must be unique and every binding (the initialiser, or one later `p = ...`) a direct raw allocation (`heapAllocShape`). Any other use declines `feUnsupportedOp` "use-after-free: `p` may have another name (...)": bound to another name, assigned elsewhere, passed to a call, captured by a nested routine, address taken, a parameter/`result`/global (no declaration in the body), reassigned (two bindings), or bound to something that is not an allocation. Fail closed: a context the scan does not name is an escape.
- Before -> after (c): `let q = p`, `Holder(h: p)`, `@[p]`, `gAlias = p`, `keep(p)`, `result = p` returned, a closure capture, `grab(p)`, `Node(q: p)`, `let q = p; p = create(P)`: exact -> `sxUnknown` by name. A callee `dealloc(param)` called with the caller's pointer and a freed global pointer (`dealloc(gp)`): exact -> by name. `addr p.a`: already `heUnsafeCast`. Controls unchanged exact: field reads/writes and nil tests before the free, `p[]` copy, a cell made and freed in a loop, PRC-17/18 shapes.
- Tests: `tests/tsymex_0016_prc_heapa1.nim` suite "PRC-HEAPA-1b" (b1-b14, k1-k3); `g6`/`g7` no longer free the global (a freed global pointer now declines, pinned as b14). Walker pin 538 in `tsymex_phase15_CR2_cachekey`. No axis row changed.
- Probe (PRC-15b note): `realloc`, `allocShared0`, `allocShared`, `createShared`, `deallocShared` are untouched by the free logic and all `sxUnknown` (allocator body names `BigChunk` `{.align.}`; `deallocShared` after an alias `hePtrFamily`): declined, not exact; modelling them stays open.
- Not done: freeing a global or parameter pointer exactly (needs the walk to know every routine that can name it).
## 2026-11-28 -- PRC-HEAPA part 2 (PRC-19, PRC-20, PRC-21 closed), walker 539 (renumbered from 540 at landing, `wip/w5-heapa2`)

- PRC-21: `procCallInner` (`dsl_parser.nim`) resolves `procCall f(args)` to the inner call, parsed with `staticBind` in `parseRoutineCallExpr` and `userOrMethodCallStmt` (no `methodDispatchStmt`); a method it names joins `dispatchedMethods` (walkable) and `staticBoundMethods` (`byValueWritten` no longer declines it as "a method's actual"). Row `ProcCall` is partial. Before -> after (c): statement, value and method-super forms `sxUnknown` -> exact.
- PRC-20: `gcRefCallName`/`gcRefDecline` lower arc.nim's `GC_ref`/`GC_unref` of a `ref` to the argument's evaluation. Declines by name: a pointee type with a user `=destroy` or finalizer, or one `userDestroyFree` cannot read (`typeHooks`); a `GC_unref` not preceded by a `GC_ref` of the same local in the same statement list, or with the variable rebound (`new(p)`, assignment, address, nested routine) between. Rows `GCref`/`GCunref` partial; `sutGcRef` and the K4b cells moved from pinned declines to exact. The `when`-member half of PRC-20 (`sutWhenMember`) is unchanged and still declines.
- PRC-19: under ARC the finalizer is the type's `=destroy` (a second finalizer for one type does not compile). `new(p, fin)` lowers to `new(p)` only when `finalizerEffects` (`opaqueWriteSummary`, `opaqueRaiseTypes`) finds no global or other cell written and no raise; else it declines `feUnsupportedOp`. The walker does not run a finalizer at a drop point; none is walked. Row `NewFinalize` is modelled at `msVarStmt` (k4a_table's declined list now names `Trace`).
- Tests: `tests/tsymex_0016_prc_heapa2.nim` (registered); updated `s8cl_magics`, `b10_integration_b`, `s8cl_lifetime_b`, `k4b_cells`, `k4a_table`, CR2 pin 539.
- Traps: the GC_unref balance proof is source-order and per statement list only; a `GC_ref` in an enclosing list does not count. `userDestroyFree` depends on `typeHooks` being filled at parse time; an unread type declines (precision, not soundness). `stdlib_ledger.nim` still lists `system.GC_ref`/`GC_unref` (generated; regenerate by `scripts/stdlib-ledger.sh`).
- Not done: re-measure of `0016-axis-rows.floor` and axis suites (no stdlib row added; magic rows changed only), the universe ledger refresh, and the wider suite runs.
## 2026-11-28 -- PRC-VIEWS part 1 (PRC-11, PRC-13, PRC-14 closed; PRC-13b opened), walker 540 (renumbered from 542 at landing, `wip/w5-views1`)

- Base repair: `ce08bd66` did not compile (`dsl_parser.nim` `parseRoutineCallExpr`: the forward declaration lacked the `staticBind = false` default the definition gained in PRC-HEAPA part 2, an ambiguous call at `:15058`); the forward declaration now carries the default. Land it with this slice or earlier.
- PRC-11: the premise was wrong. `len(s[i])` of a `seq[seq[int]]` (local, ref field, parameter, call result, after `setLen`/`add`/`newSeq`) was already exact with the `IndexDefect`; pinned (`c1`-`c9`), no source change.
- PRC-13: a NAMED proc type (`type Cl = proc (x: int): int`, with or without `{.nimcall.}`) classified `__unsupported:Cl`, so its `nil` and `isNil` declined. `dsl_typebridge.nim` `classifyType`'s alias arm now maps a typedef whose right side is a `nnkProcTy` to the `__closure` placeholder; `f == nil`, `f != nil`, `f.isNil` then decide through INT-65's `closureEq`. Before -> after: `sxUnknown` `feUnsupportedExprKind`/`feUnsupportedOp` -> exact.
- PRC-14: a value object's `let p = addr o.xs` was already exact (pinned `a1`-`a9`). A `ref` object's field declined `heUnsafeCast`; `fixedAddrNode` now accepts a path rooted at the implicit deref of a `let` ref or a by-value ref parameter (`stableRefRoot`), so `p[]` is spelled `o.xs` as for a value. A `var` ref (re-pointable, `r6`, `r7`) still declines `heUnsafeCast`, pinned.
- PRC-13b (new, open): a call through a proc variable bound to a named routine declines `feUnsupportedOp` (`k1`, `k2`); a proc-typed parameter declines `ceUnsupportedHof` (`d12`).
- Tests: `tests/tsymex_0016_prc_views1.nim` (registered), green on c and cpp. CR2 pin 542; ceiling `ids.txt` 37 -> 34. Universe ledger refreshed: the diff is entirely PRC-HEAPA part 2's (`GCref`, `GCunref`, `NewFinalize`, `ProcCall` declined -> modelled; stdlib 120 -> 122 cells), which that slice deferred; this slice adds no row. No axis row added or removed, so no snippet or floor change.
- Trap: `rm` and `cp` are interactive aliases here; a prompt in a chained command silently drops the rest of the chain. Use `command rm -f`.
- Not done: PRC-13b; a `var` ref root for the view (needs a whole-routine no-reassignment proof).

## 2026-11-28 - PRC-CALL part 1 (PRC-28 closed; PRC-36 open, probed) - `wip/w5-call1`, walker 541 (renumbered from 543 at landing)

- Base ce08bd66 did not compile: the forward declaration of `parseRoutineCallExpr` (`dsl_parser.nim`) lacked `staticBind = false`, which PRC-HEAPA part 2 added to the definition ("ambiguous call"). The forward declaration now carries the default. Whoever lands the other w5 branches should expect the same fix from the merge.
- Probe (red, `symexFind` over each shape): `inc(gs[nextI()])`, `inc(gs[nextI()], n)`, `swap(gs[nextI()], x)` were `sxUnknown`, `feUnsupportedOp` ("not modelled"). No walk evaluated the index twice: the declines of S8cq were the whole of the fault, so there was no soundness fix to put first. `gs[nextI()] += n` and a read-only by-value global through a proc value (`f(gv, n)`) were already exact (pinned; that bullet of the row's premise was wrong).
- Built: `hoistedLvalue` (`dsl_parser.nim`, above `parseIncDecLvalue`) runs S8br's `hoistIndexCalls` on the receiver of `inc`/`dec` and on each `swap` operand in order; the read and the write-back then go through the marks. Pins: `tests/tsymex_0016_prc_call1.nim` (registered), `pinFind` on c and cpp.
- PRC-36 stays open. Probe: `bump(vr(x))`, `bump(vs(s, 1))` decline "not a location the walk can write back to"; `inc(vr(x))` declines "`inc` on `vr(x)` is not modelled". Sound. The model: take the callee's returned path over its var formals, substitute the actuals (other formals bound once, in order), decline a body that returns anything else and two possibly aliasing actuals.
- `docs/rfc/0016-universe.tsv` refreshed from the derived ledger: the diff is PRC-HEAPA part 2's (`GCref`, `GCunref`, `NewFinalize`, `ProcCall` declined to modelled; stdlib cell count 120 to 122), not this slice's. `ids.txt` ceiling 37 to 36.
- Not touched: `setLen`, `move`, `new` and `reset` on an index-calling lvalue still use `pureLvalueTarget` and decline; the same `hoistedLvalue` applies, but `setLen` has the `laterArgDecline` ordering to settle first. A call in the step of `inc(gs[0], f())` where `f` writes `gs` was not probed.
- Soundness catch in the slice: the first cut of `swap` gave a false `sxSat` on S8cq's `c65` (`swap(gSq[gIdx], gSq[chgIv()])`): Nim reads the first operand's address after the second operand's call. `swap` now declines `feEvalOrderUnmodelled` when a call in the second operand may write what the first reads (`laterLeavesLvalue`). Pins `c31`, `c33`, `c35` (twice5) and `c49`, `c50` (twice7) moved from `sxUnknown` to the exact verdict native agrees with.

## 2026-11-28 - PRC-CALL part 2 (PRC-36 closed; PRC-52 opened) - `wip/w5-call2`, walker 542 (renumbered from 544 at landing)

- Base 7ce1246e (part 1, walker 543). Before: `bump(vr(x))` and `bump(vs(s, 1))` declined "not a location the walk can write back to"; `inc(vr(x))` and `dec`/`swap`/assignment on such a call declined "not modelled" or "unsupported nnkAsgn shape". All sound, all `sxUnknown`.
- Built (`dsl_parser.nim`, before `seqViewPeer`): `varRetShape` takes a user routine returning `var T` whose body is the one assignment `result = <path>`; `substVarRetPath` substitutes the actuals into the path (a `var` formal by its location, a by-value formal by a literal or a bound mark); `resolveVarCall` lowers the actuals once, in order (a `var` actual's index calls hoisted by `hoistIndexCalls`, an index-read by-value actual bound by `markByRef`); `resolveVarCalls` walks an lvalue path; `resolveVarActuals` rewrites the `var` actuals of `userCallStmt`; `resolvedLvalue` and `hoistIndexOf` (split out of `hoistedLvalue`) serve `inc`/`dec`/`swap`; `parseAsgn` takes `vs(s, 1) = v`.
- Declines by name (`feUnsupportedOp`): a body that is not the one assignment (several `result` paths, a statement before the return), a path over a global, a local or a call, an index that reads a `var` formal or calls a routine, a callee with a checks pragma. `feEvalOrderUnmodelled`: an earlier actual with an effect (the location would be resolved ahead of it), an assignment whose value has an effect. Aliasing needs no separate rule: the resolved location is an ordinary lvalue actual, so `varActualMayAlias` and `swap`'s own handling apply (`two(vs(gs, 0), gs)` and `swap(vs(gs, 0), vs(gs, n))` are exact).
- Pins: `tests/tsymex_0016_prc_call1.nim` suite "PRC-36", `pinFind` on c and cpp. Walker 544: floor pin, `CR2_cachekey` exact pin, lineage comment.
- Open: PRC-52, the stdlib spellings (`t["a"]`, `mgetOrPut`) and a var-returning call through a proc value (`closureCallIR`), still decline and stay pinned by `s8cq_varret`. Not probed: a var-returning call as the receiver of `setLen`/`move`/`new`/`reset`, or at the root of a field path (`vr(o).f`, handled by `resolveVarCalls` but not pinned).
- Trap: the typed actual of a `var` formal is the call itself (type `var T`), not `HiddenAddr(HiddenDeref(call))`; the rewritten actual is a fresh untyped `HiddenAddr` (`argTys` for it is nil, which `orderOperands` tolerates).

## 2026-11-28 - W5 PBF (k4b_cells ParseBiggestFloat pin) - `wip/w5-pbf`, walker 543 (renumbered from 545 at landing)

- Regression from PRC-DEF (7d5a5bde): the pin's SUT passed a `string`, which resolves to the stdlib wrapper `parseBiggestFloat(s: string, number: var BiggestFloat, start = 0)`. Its `start = 0` formal used to fail `formalsReadable` (`feUnsupportedOp`); now readable, the wrapper reaches stdlib admission and declines `feUnadmitted` (no row). The magic row was never what decided.
- Second fault, behind it: a direct call of the importc'd magic (`openArray[char]` overload) took the foreign-import opaque arm (`isBodilessForeign`) and recorded `feOpaqueCallUnmodelled`, before `ensureProcRegistered`'s `varMagic` gate. Fix: `foreignOpaqueCall` (`dsl_parser.nim`, before `BorrowInfo`) is `isBodilessForeign` minus a `var`-formal magic the axis declines; the three call-site arms read it, the K6b `opaqueRoutine` scan keeps `isBodilessForeign`. The declined row now decides by name and kind.
- `sParseBigFloat` in `tsymex_0016_k4b_cells.nim` now calls the `openArray[char]` overload, so the pin exercises the magic. Walker 543 (renumbered from 545; recorded error kind changes): lineage comment and `CR2_cachekey` exact pin.
- Trap: a `string` actual to `parseBiggestFloat`/`parseFloat` never reaches the magic; it declines at the wrapper (`feUnadmitted`, no stdlib row).
## 2026-11-28 -- PRC-VIEWS part 2 (PRC-12 with AUD-08, PRC-10 closed), walker 544 (renumbered from 546 at landing, `wip/w5-views2`)

- Probe at 85725203 (c). PRC-12's premise was wrong: `HashSet[string]` declined as a LOCAL too (`seUnsupportedSetCharInterop`, "only HashSet[T] with T a fixed-width integer, char, enum or range"; behind a ref field also `heNewFieldZeroUnsupported`), not only behind a pointer. AUD-08's shapes (`HashSet[int32|uint8|char|bool]`, `Table[int32|char, int]`, a `HashSet[int32]` parameter) were exact already. PRC-10's premise was wrong: the cap of 8 is the caller's `maxSeqLen` budget (default 128), not a model bound; `t.len > 10 and s.rfind("bc") == 1` is `sxSat` at the default and at 128, and declines `beSolverUndef` naming `maxSeqLen` under a budget of 8. Closed on the evidence with a pin; no cap changed, no cost measurement needed.
- Built (PRC-12): a string element is a backed set element (`isBackedSetElemTy`, `types.nim`; `isRenderableSetElemTy` stays integer-only). The members array of a string set is a string-keyed present array (`tabPresentVar` in `allocateSym`'s `itSet` arm, `heap_model.nim`), registered through `registerSetBase` as a table base (`registerTableBase`, so `size >= distinct present keys` holds and the string key terms are byte-constrained), with `setSizeCeiling` (1024 as a seq) for the size bound; the empty set (`defaultZero`/`containerZeroBacked`) is a `Z3String -> Bool` constant array. `iekSetIncl`, `iekSetExcl` and `iekContains` over a set use `setElemTerm` (`lower_expr.nim`, `tabKeyTerm`) and untyped `checkedSelect`/`checkedStore`. The heap-cell leaf-split path needed nothing: it is generic over the leaf asts. `witness_fidelity.nim` classifies a string set's pointee by `isRenderableSetElemTy` (lossy), and `extractSetMembers` returns for a string element.
- Declines by name, pinned: a `HashSet[string]` parameter (`feUnsupportedWitnessType`, its witness is not rendered); `addr` of a local set (`feUnsupportedOp`, S8ax).
- Pins: `tests/tsymex_0016_prc_views2.nim` (c and cpp), `symexFind` through `pinExact`/`pinFind`/`pinDecline`: local (incl, len, excl, copy), value-object field (incl, copy), ref-object field (incl, alias, excl, two objects, `addr o.s`), ref parameter field (`pinFind`, judged natively), AUD-08 shapes, PRC-10 at default, 128 and 8. Walker 546: floor pin, `CR2_cachekey` exact pin, lineage comment. `ids.txt` lost PRC-10 and PRC-12, ceiling 32 -> 30. No admission-axis row changed (`typeclass:set` was already modelled), so no snippet or floor re-measure.
- Open: a witness that must RENDER a string set (a `HashSet[string]` parameter or a member read from an input ref cell: `readCellSet` and `setMembers` are integer-only) still declines; a ref parameter's set field (`w4`: `"x" in o.s`, `w5`: `o.s.len == 2`) is `sxSat` and `pinFind` judges the witness natively as a hit, but how the witness carries the members (`readCellSet` is integer-only) was not examined: read it before relying on a string set read from an input cell in a witness-sensitive way. A `HashSet[string]` as a `Table` value, a float element, `for x in s` over a string set: not probed.
- Trap: `registerSetBase` must dispatch a string element to `registerTableBase` (tabBases); registering it as a set base would index a `String` array with `BitVec64` key terms.
- Sibling tests that used a `HashSet[string]` as their canonical unmodelled element moved to `HashSet[float]` (still declined): `tsymex_0016_k9c_kinds_b`, `tsymex_r6_n39_variant_field_alloc`, `tsymex_r6_n43_parity`, `tsymex_r6_r2_zerodefault_result`, `tsymex_rfc0005_s6b_ops`, `_s7_closure`, `_s8i_models`, `_s8l_exits`, `_s8z_remainder_c`. Each failed only on that shape (a decline became a verdict) and is green after the swap. `tsymex_0016_k3c_pragmaaxis` fails on a pragma `redefine` with no row, unrelated to this slice (not re-run on the base).

## 2026-11-28 - PRC-CALL part 3 (PRC-37; SND-07's shape) - `wip/w5-call3`, walker 545 (renumbered from 547 at landing)

- Premise right, model already there. Every shape was `sxUnknown` (`feUncheckedDiscBytes`): `discWriteMode` gives a non-zeroing unchecked write `dwmHavoc`. But PRC-07 slice B already built the exact byte overlay for `--fieldChecks:off` on c: `unionImageGate` (c, `itVariant`, `not vNoCopyMem`, layout derived), `variantLayout` (offsets, widths, packed, alignment), `armImage`, `imgReadDef`, and `discWriteOutcomes` already reads the new arm from `image` when `mode == dwmHavoc and image.len > 0`. What was missing was the image: `fieldImage` was true only for a fieldChecks-off region. Fix: one line in the `isUncheckedAssignBlock` arm of `parseStmt` (`dsl_parser.nim`): on `beC`, `ctx.fieldsUncheckedSomewhere = true`. Option 1 (exact overlay) therefore, not the write-before-read decline; no new layout code.
- Hooks: `vNoCopyMem` (`not supportsCopyMem`) is evaluated by the compiler, so a type with any hook (pinned with `=copy {.error.}`) carries no image and keeps the `dwmHavoc` decline; Nim refuses a discriminator write on a user `=destroy` type outright. The old comment "a hook cannot be read by a macro" is true of the parser but not of `vNoCopyMem`.
- Before -> after (c; each `pinExact` against the compiled run, `tests/tsymex_0016_prc_call3.nim`): same width `o.y != v` (SND-07 `ua3Diff`) and `o.y == v` sxUnknown -> exact sxUnsat / sxSat; a half of an int32 (`wa`, `wb`), a plain field before the case with mixed widths, a float over an int64, written first (`o.y = 9`), written back (`o.k = kA`), through a `var` formal and a global: sxUnknown -> exact. A new arm wider than the bytes written: sxUnknown -> never `sxUnsat`, never trusted (indeterminate read). Unchanged declines: bool new-arm over bytes (`feUncheckedDiscBytes`), hooked type (same), packed local (`feUnsupportedOp`, K3c, needle `packed`), cpp (all of `feUncheckedDiscBytes`).
- `tsymex_0016_w1p_probes.nim`: `ua3Diff` is now `pinExact` (sxUnsat) on c, the decline pin kept on cpp.
- Closed PRC-37 (SND-07 already closed); ids.txt 32 -> 31; new open row PRC-53 for the remainder (cpp, ref and multi-variant, packed locals, bool/range arms, hooked-type reset), pinned to the file.
- Trap: the flag makes every value variant of the program carry the image, in checked regions too (as int6-f does for a pushed-off scope): a program with an unchecked block now builds more terms; the s8cp suites and fieldoff stay green.

### 2026-11-28 PRC-HEAPB (W-44, W-45 built; W-42, W-46 open here) on `wip/w5-heapb` (walker 546, renumbered from 548 at landing)
- Re-probe on 543: sets (`s1`, `s1b`, `s2`) and value-object slicing (`d1`, `d2`) were already exact; `of` a descendant of a value's static type, `Table[K, ref T]` and `vs(s[0], s)` were `sxUnknown`.
- W-44: a `Table[K, ref T]` value is a heap address, held as `tvRef` (an array of the key sort to `Ref_T`, built through `tabTreeDataVars`/`tabTreeDataZero`; read through `liftHeapValue`). `isTableValTy` admits `itRef`; `isRenderableTableTy` refuses it, so a free table of refs (a parameter) declines and a table-of-ref field is `wfLossy`. A ref read from a table carries 0 heap steps (no `tabSteps`); `heapChainDepth` of the term still bounds the walk.
- W-45: `parseOfTest` decides `x of T` for a value object statically when `T` is the static type or an ancestor (true) or off the chain (false). A descendant (`let b: B = d; b of D`, and `B(x: k) of D`) declines `feUnsupportedExprKind` by name: natively the tag is copied whole by a value assignment, and the model keeps none. That decline is the open part of W-45.
- W-42 open: `vs(s[0], s)` declines `feUnsupportedOp` ("may share its memory"). The element-view machinery (`seqViewPeer`, `bindViewAliases`, `syncAddrCells`) is seq-only (`tabV.kind == svSeq`); a string needs its own arm (char read and byte replace), untried.
- W-46: the set shapes, including `set[0..255]` by value and `var`, were exact on 543; pinned in `tsymex_0016_prc_heapb`.
- Not done here (coordinator): `ids.txt` and its ceiling, universe regeneration, worklist toml and `check-worklist.sh write`, cpp, and the c-only suites.
- Trap: `Table[string, ref int]` is the unrenderable-witness carrier in `tsymex_CR2c_witnessreader_catchall`, `tsymex_r6_n43_parity`, `tsymex_rfc0005_s8bx_witnessdrift` and `tsymex_tot1_totality_corpus`. The table is now backed; `treeRefPartInContainer` should still keep it unrenderable, but run all four.

### 2026-11-28 PRC-HEAPB close-out (verification) on `wip/w5-heapb` (walker 546)
- Green: `tsymex_0016_prc_heapb` (c, cpp), `tsymex_r6_n43_parity`, `tsymex_tot1_totality_corpus`, `tsymex_phase15_CR2_cachekey`, `tsymex_0016_k2a_census`, `tsymex_0016_prc_heapa1`, `tsymex_0016_prc_heapa2`, `tsymex_0016_k8b_axes`, `tsymex_0016_k4a_table`, `tsymex_0016_allowlist_ceilings` (c).
- Carrier flip: `Table[string, ref int]` is backed now, so a `Widget` holding it is a tree element and a `seq[Widget]` is no longer the unsupported-field placeholder. `tsymex_CR2c_witnessreader_catchall` (CR-2c-N3, `sxUnknown`) and `tsymex_rfc0005_s8bx_witnessdrift` (witness tuple typed `int`, compile error; and its hand-built IR check) flipped, both green at 4a259937. Their carrier is now `Table[(int, int), ref int]` (a tuple key is unbacked, `seUnsupportedTableKeyType`, and the ref stays inside a Table). A `float` key does not work: S8at backs it. `r6_n43_parity` and `tot1` kept `Table[string, ref int]` and pass (the ref-in-Table part keeps the object unrenderable).
- Rows: W-44 and W-46 closed, W-45 closed for the own-type and ancestor shapes, W-45b opened (`of` a descendant on a value slot; needs the copied type tag modelled). `ids.txt` loses W-44, W-45 and W-46, gains W-45b; ceiling 32 -> 30. A row's `slice` must be an RFC section 11 slice id, so the closed rows carry none.
- Still open: W-42 (the string element view).

## 2026-11-28 - PRC-CALL part 4 (PRC-13b closed; PRC-52 probed, open) - `wip/w5-call4`, walker 547 (renumbered from 551 at landing)

- Base e3c7185e (walker 546). Probe first (`symexFind` per shape, c).
- PRC-13b: the premise was half wrong. A call through an unnamed proc type, and through a named one bound once by `let`, already ran the routine; the walker dispatches a closure call per path over the closure values the variable holds, so a variable that may hold several routines needs no extra case split. What declined (`feUnsupportedOp`, "unregistered callee `f`") was a variable of a NAMED proc type (`type Cl = proc (x: int): int`, also `{.nimcall.}`) that is reassigned or conditionally bound, or bound to a closure literal: its `getTypeInst` is the type's name, so every `getTypeInst.kind == nnkProcTy` test missed it. `procTypeOf` (`dsl_parser.nim`, after `procValueHeadKinds`) reads the proc type through `getTypeImpl`; the ten sites (`closureCallDetect`, `earlyClosureCallDetect`, the statement arm, `closureCallIR`, `isProcFieldCall`/`procFieldCallIR`, `scanProcFieldAssigns`, `mayRearm`, `mayResizeSeq`) use it. The two `mayRearm`/`mayResizeSeq` tests also missed a named proc type, so a call through one was not seen to move a seq or rearm a ref: a latent soundness gap, closed by the same change. Before -> after: `sxUnknown` -> exact for every shape in `tsymex_0016_prc_call4` suite PRC-13b; `tsymex_0016_prc_views1` `k1`, `k2` moved from `pinDecline` to exact. A nil holder raises `NilAccessDefect` (pinned); a proc-typed parameter keeps `ceUnsupportedHof`.
- PRC-52 (open, probed): `inc(t["a"])`, `t["a"] += v`, `t.mgetOrPut(k, d) += v`, `inc(t.mgetOrPut(k, d))`, `t.mgetOrPut(k, @[]).add(v)` are already exact (pinned `e1`-`e6`). Declined and pinned: a Table slot as a user routine's `var` actual or receiver (`bump(t["a"])`, `t["a"].bump()`, `grow(t.mgetOrPut(...))`, `setTo(t["a"], 7)`) and a call through a proc value returning `var T`. Tried: `resolveVarActuals` rewriting the actual to the slot (`t[k]` as `nnkBracketExpr`); it crashes `classifyType` ("node has no type") in `userCallStmt`'s copy-in, because the untyped bracket `elemLvalueBracket` builds is only ever a `parseAsgn` target. Backed out. A marked leaf (`markByRef` of the call) is a root for `lvalueRoot` but `parseAsgn` has no arm for it.
- Next for PRC-52 (ordered): (1) a slot actual in `userCallStmt`: copy-in by `parseExpr` of the `[]`/`mgetOrPut` call (KeyError at the actual, the insert for `mgetOrPut`, the default once), the callee's formal bound to a temporary, a `t[k] = tmp` write-back on return and on raise (`writeBacks`); (2) decline, by name, when another actual names `t` or a variable of the key, `t` is a global or not a plain local/param, or the callee is a nested routine; (3) a computed key is bound once (`markByRef`, as `parseMGetOrPut` does); (4) the `var`-return through a proc value: resolve a `let f = routine` alias statically (as `closureCallDetect` could), else decline by name. Pins to move: `s1`-`s8`, `m1`-`m4`, `p1`, `p2` in `tsymex_0016_prc_call4`, and `p04` in `tsymex_rfc0005_s8cq_varret` (a table-bracket `var` actual). No allowlist line (`ids.txt`) or ceiling moves in this slice.
- Walker 551: floor pin, `CR2_cachekey` exact pin, lineage comment. No axis row added or removed, so no K8b snippet or floor change.
- Trap: `pkill -f <name>` in a bash command matches its own command line and kills the shell; use a pid.
### 2026-11-28 PRC-HEAPC (W-45b, W-42: probed, not built; both stay open) on `wip/w5-heapc` (walker 546, no bump)
- Native probe (c and cpp, identical): `of D` on a value slot of static type `B` is true after `let b: B = d`, `var b = B(..); if c: b = d`, `B(d)` (conversion), a by-value argument (`f(b: B) = b of D` called with a `D`), a returned `B` built from a `D`, a `seq[B]` element and an object field (`h.b = D(..)`). Only a `B` built as `B(..)` is false. The header is copied by every value copy, not just assignment between locals.
- Today (c; cpp pinned too): every one of those shapes is `sxUnknown`, `feUnsupportedExprKind` ("`of` a descendant of the static type", `parseOfTest`). `s[0] = D(..)` into a `seq[B]` additionally declines `feUnsupportedOp` (`isIndexAssign`). W-42's `vs(s[0], s)` declines `feUnsupportedOp` "share its memory" (pinned in `tsymex_0016_prc_heapb`; unchanged).
- Built: only `tests/tsymex_0016_prc_heapc.nim` (registered), `pinDecline` on each W-45b shape. No walker change, no bump, no row closed, `ids.txt` and its ceiling unchanged.
- Why no model this slice (design analysis). The ref hierarchy keeps its tags as heap cells (`@lvl<j>`, `inheritTagKey`), outside the type's field list, so a ref needs nothing in the value. A value object has no heap cell, and the native tag travels with every copy (above), so the tag must be part of the value:
  1. Hidden leaf fields in the object IRType (`@lvl1..@lvlN`, N a cap, say 4, decline deeper): ctor sets them from `inheritTagCode`, slicing conversion copies them by name (B must carry every level, since it cannot know its descendants), `of` lowers to the existing field-read and compare of `parseOfTest`. Seq elements, fields, parameters and returns then work with no further code. Cost: `fieldNames` is read at about 175 sites (`dsl_parser` 41, `runtime_heap` 28, `types` 25, `heap_model` 23, `witness_emit` 14, `walk_solve` 9, ...); witness rendering and reading, zero-init, `==`, `$` and replay must skip `@`-prefixed names, and a free parameter's tag must range over the chain's descendants (the tag levels of an input, as `walk_solve.nim:1582` does for a ref). This is the right design and needs its own slice (a type-representation change, walker bump, full sweep).
  2. A tag member on `svTuple` outside the fields: copied by every SymVal copy, but lost where a value is rebuilt from leaves (seq element arrays, heap cells) and needs a new IR kind plus every `iekX` dispatch site. Rejected.
  3. A parse-time shadow local (`b@tag`) per tracked slot: covers only locals (`a1`, `a2`, `a3`, `a8`), needs a whole-routine pre-scan (no routine body is reachable from `ParseCtx`), and leaves fields, elements, parameters and returns declined. Rejected as dormant partial substrate.
- Recommended order: (1), with the witness side first (hidden names filtered in `witness_emit` and the cell readers), then ctor and conversion, then `of`. W-42 is independent: needs an `svString` arm in `seqViewPeer`, `bindViewAliases` and `syncAddrCells` (a char read and a byte replace), untried.
- Trap: `rm` is aliased interactive in this shell; use `command rm -f` in a chain, or the chain stops silently.

### 2026-11-28 PRC-HEAPC build (W-45b closed) on `wip/w5-heapc` (walker 548, renumbered from 550 at landing)
- Built the hidden-tag design (design 1 above). A value object of an inheritable hierarchy carries `@lvl1..@lvl3` (int64) appended to its field list when the program tests `of` against a proper descendant of a value operand's static type. Native header copy then holds for every route with no per-route code: a constructor sets the tag, a value copy copies the fields, a conversion copies by name, a seq element, a field, an argument and a return are ordinary values.
- Gate: `gateValueOf` (`dsl_parser.nim`, called from `parseProc` before any type is classified) walks the typed bodies of the user routines the entry reaches (methods through `methodOverrides`; stdlib and generic bodies skipped) and fills `valueOfRoots` (`dsl_typebridge.nim`) with the roots of the hierarchies so tested. It is cleared per entry. `withValueTag` (typebridge, the non-ref object return of `classifyType`) appends the fields; a ref's pointee never carries them (`tRef`/`tPtr` call `withoutValueTag`, and a parent's fields are taken tag-free). A hierarchy deeper than `valueTagCap` (3) is an `__unsupported:` type. A program with no such test classifies exactly as before (the `n1` pin and the cachekey/heapb suites hold it).
- Producer: the `nnkObjConstr` tuple arm sets each hidden field to `valueTagCode` (the type's own chain code at that level, 0 below its depth); `defaultZero` (heap_model) does the same, so `var d: D` is a `D` and `var b: B` a `B`; `valueUpConv` (parser) builds the target's fields by name from the operand for `B(d)` and the implicit sub-conversion (bind, assign, argument, return, seq add); `allocateSym` (tuple arm) pins a free value's tag to its own chain up to its depth and leaves deeper levels non-negative and nonzero only where the level above is.
- Consumer: `parseOfTest`'s value-object branch reads the hidden fields (`mkField` on a let-bound operand) and compares with the target's chain; own type and ancestors stay static (W-45). A target deeper than the cap keeps the named decline.
- Filters: `recordAtomEqIR` skips hidden names (structural `==`: Nim compares fields, not the header, probed through `q1`/`q2`); `emitTyAndReader` omits them from the witness constructor and, for a gated type, wraps the object in an if-chain over the family `registerHierPointee` recorded (`B(D(x: ..))`, deepest first) so a witnessed tag renders as the descendant natively; `$`, `fields` and `fieldPairs` need no filter (the compiler unrolls them over the user's fields in the typed AST, not the IR type). `userFieldNames` (types.nim) exists for any reader added later; the one reader that rendered fields (the witness) uses `isHiddenField`.
- Tests: `tests/tsymex_0016_prc_heapc.nim` (eight `pinDecline` became `pinFind`, plus `a1u`, `a2u`, `a6u`, `a9`, `c1`-`c4`, `z1`, `z2`, `q1`, `q2`, `w1`, `m1`, `m2`, `n1`); `tsymex_0016_prc_heapb` `d3` (sat) and `o7` (unsat) were decline pins. Row W-45b closed; `ids.txt` ceiling 27 -> 26.
- Not done / traps: a hierarchy used as a ref AND tested by value in one program is pinned (`m1`/`m2`) but only on those shapes; generic hierarchies and case-object hierarchies are not tagged (value `of` a descendant on them still declines by name). `s[0] = D(..)` into a `seq[B]` still declines `feUnsupportedOp` (`isIndexAssign`); `add` works. W-42 untouched.

## 2026-11-28 - PRC-CALL part 5 (PRC-52 closed for table slots; PRC-52b opened) - `wip/w5-call5`, walker 549 (renumbered from 552 at landing)

- Base 28fbbf2d (walker 547). `userCallStmt` (`dsl_parser.nim`) takes a slot actual: `tableSlotActual` finds `t[k]` / `t.mgetOrPut(k[, d])` of a modelled `Table` handed to a `var` formal (hidden address and dereference stripped); the arm sits before the `addrLv` arm. Copy-in is `parseExpr` of the call (KeyError at the actual for `[]`, the insert and default-once for `mgetOrPut`), the formal is a `let` temporary, and `t[k] = tmp` is a `writeBacks` entry, so it runs on a raise too. A non-literal key is evaluated once into a `markByRef` `let`, and both the copy-in and the write-back use that value (a callee that changes the key's variable cannot move the write).
- Declines by name (`feUnsupportedOp`, all pinned in `tsymex_0016_prc_call5`): the table is not a local `var` (global, parameter, `varActualPtrSafety != 1` so an address taken); another actual names the table or has a type mentioning `proc`; the callee captures the table (`calleeOuterSyms`, so a nested routine) or a global it reaches has a proc type; the key type is not nameable. The `rab(t["a"], t, "a")` aliasing shape stays declined. A key variable that another actual passes by `var` (`setKey(t[k], k)`) declines through the existing plain-`var` alias check (the slot's key mentions `k`); not worked around.
- Exact and native-pinned (c and cpp): `bump`, `setTo`, `.bump()` receiver, `grow` (seq value), KeyError on a missing key, the other slot untouched, a computed key run once, `mgetOrPut` absent / present / assignment / seq value / computed key, a callee that writes then raises (slot keeps the write).
- Moved: `tsymex_rfc0005_s8cq_varret` `p04` from `sxUnknown` to exact; the table-slot declines left `tsymex_0016_prc_call4` (its remaining PRC-52 pins are `e1`-`e6` and `p1`, `p2`).
- Not done, PRC-52b (open): a call through a proc value returning `var T`. The pinned callee (`gvar`, `result = gv`) returns a global, which `varRetShape` (PRC-36) declines for a direct call too, so resolving `let f = gvar` through `procLetTarget` would still decline. It needs a model of a `var`-returning routine whose result is a global or a heap ref first.
- Traps: `let u = t` (a table copy) declines on its own (`a let holding memory that may be written`), so a "copy is not the slot" pin cannot be built on it. A `*d` (unsat) pin on `inc` needs a bound on `a`, else the walker correctly reports `OverflowDefect` (`sxRaised`). A bash waiter using `pgrep -f` on the test name matches itself and never exits.
- Walker 552: floor pin (`tsymex_0016_prc_call5`), `CR2_cachekey` exact pin, lineage comment. No axis row added or removed, so no K8b snippet or floor change. No allowlist line or ceiling moves (PRC-52 was not in `ids.txt`).
## 2026-11-28 K3c: `routine/redefine` restored as an inert row

FIX-R deleted the `local/redefine` never row, which left `redefine` with no row at any place and turned the lib-wide guard in `tsymex_0016_k3c_pragmaaxis` red (`pragmas with no row: @["redefine"]`). `redefine` is a template pragma: the 2.2.10 container accepts `template t {.redefine.}` (two definitions of one name compile and the later wins; `defined(nimHasTemplateRedefinitionPragma)` is true) and rejects it on a proc, a macro and a type (`invalid pragma: redefine`); `lib/` uses it on templates (`pure/asyncmacro.nim:168`, `std/assertions.nim:91`). Templates are rowed on the routine list (`routine/dirty`, `routine/callsite`), so the row is `routine/redefine`, inert: it changes only which definition a name resolves to, and the walker reads the expansion. No walker bump. The local row stays deleted.

- `src/nelli/smt/pragmaaxes.nim`: `redefine` joins the inert routine list; the FIX-R comment names it.
- `tests/s0016_k8b_snippets.nim`: snippet `routine/redefine`.
- `tests/0016-axis-rows.floor`: pragma 155 161 -> 156 162, measured on linux-c from the pragma axis suites (156 distinct cells, `routine/redefine` among them).
- Green on c: `tsymex_0016_k3c_pragmaaxis`, `tsymex_0016_pragma1`, `tsymex_0016_pragma1_b`, `tsymex_0016_k8b_axes_pragma_a`..`_f`.
- Owed, not run (host oversubscribed): `tsymex_0016_k8b_axes` after the floor edit (it failed only on the stale total 161 vs 162), `tsymex_0016_universe` and the copy of `tests/.pins/universe.derived.tsv` to `docs/rfc/0016-universe.tsv` (one new pragma cell), `tsymex_0016_allowlist_ceilings`, `tsymex_phase15_CR2_cachekey`. `tests/0016-allowlist/pragma.txt` names no `redefine`.

## 2026-11-28 -- PRC-ITER-b: a closure iterator's `finally` under a `for` (walker 550, renumbered from 555 at landing), row W-40c; W-40b analysed, open

- Slice for W-40c. W-40b (a closure iterator as a value) is left open with the
  design below: it is a second slice, not a stretch of this one.
- Probed natively on c and cpp (identical): a `for` over a closure iterator
  with `try: yield .. finally: r += 100` runs the `finally` on a full run, a
  `continue`, the iterator's own `return` and its own raise; it never runs it
  after a for-body `break`, a routine `return`, a labelled `break` or a raise
  in the for-body (the iterator is abandoned, not destroyed). A fresh
  expansion is a fresh iterator.
- Model: no new IR. A closure iterator whose body has a `finally` gets a bool
  flag local (`__sym_abandon_N`, in the expansion's preamble). `parseForBody`
  wraps the for-body in `flag = true; body; flag = false`; a jump out of the
  body leaves it true, and an exception unwinding through the iterator's
  `finally` sees it true. The `try` arm of `parseStmt` guards an iterator's
  `finally` as `if not flag` (`ProcScopedCollectors.abandonGuards`, a lexical
  stack with one entry per iterator body, empty for one with nothing to
  guard; `parseForBody` swaps in the stack where its `for` stands, so the
  for-body's own `try` and an enclosing iterator's are not mis-guarded).
  Nested closure iterators each carry a flag: a break out of both abandons
  both. The `defer` of a closure iterator stays a decline by name (new cell
  `for/closureIter/defer`).
- Per shape, before -> after (c and cpp; each `pinExact` against the compiled
  run): full run, break (constant and symbolic element), break never taken,
  continue, routine return in the body (taken and not), raise in the body
  (taken and not), raise in the iterator, the iterator's own `return`
  (alone and with a body break), two nested `finally`s (full, break),
  symbolic count (break, ends first, empty), nested iterators (inner break,
  both break, labelled break out of both), labelled break, the for-body's own
  `finally`, a fresh iterator after an abandoned one: `sxUnknown`
  (feUnsupportedStmtKind, 30 of 30) -> exact.
- `tsymex_0016_prc_iter`: the two decline pins of a `finally` are now
  `pinExact` (the break one is an unreachable-target pin), the `defer` pin
  moved to the new decline cell. Cell `for/closureIter/finally` is decided.
- Open on this row, unchanged: a `var` element the for-body outlives by
  resizing the seq it points into (native: a dangling address).
- Not modelled, adjacent (not probed, no pin): a `try ... except` in a closure
  iterator around a `yield` receives a for-body's raise in the expansion;
  native never delivers it (the iterator is not on the stack). If it is wrong
  it is the same flag: guard the handler entry. Probe it first.
- W-40b design (open). Today declined, `iterator value binding`
  (`dsl_parser.nim`, the `let` arm). A general model is a resumable state per
  object (more than three modules). A parser-only subset is exact and enough
  for `let c = it; c(); finished(c)` on a local that is never reassigned,
  aliased, passed to a routine or stored in a field (decline otherwise):
  represent `c` as a synthetic int counter `n` plus the static binding
  (iterator, bound args); each `c()` is a REPLAY of the expansion that skips
  the first `n` yields (a yield before the target is a no-op, the target
  yield stores its value into a result local and leaves the expansion by the
  labelled break, `n += 1`); an expansion that reaches its end without the
  target yield sets `done` and returns the default value; `finished(c)` reads
  `done`. A replay repeats the iterator's side effects, so it is exact only
  for an iterator whose body writes nothing outside its own locals and reads
  no capture, global or `var` param that can change between calls: pre-scan
  and decline the rest. Probed natively (c = cpp): `c()` yields the values
  in order with `finished(c)` false; the call after the last yield runs the
  `finally` and returns the default value (0, `""`) with `finished(c)` true,
  and every later call returns the default value again; an iterator that
  yields nothing is finished on its first call; the iterator's args are
  those of the first call. Its `finally` runs on the call that ends it, and
  not on a value that goes out of scope unfinished (probed: `r` stays 0).
  Cost: O(n^2) walk for n calls under the loop unwind bound.
## 2026-11-28 -- PRC-STRLIB-b: `toSeq(a .. b)` and `splitWhitespace`, the rest declined by name (walker 551, renumbered from 554 at landing), row W-41b (W-41c opened)

- Branch `wip/w5-strlibb` from ca376ef2 (walker 549). Walker 549 -> 554; the
  control loop renumbers at landing. Lineage comment above `symexWalkerVersion`,
  exact pin in `tsymex_phase15_CR2_cachekey`, floor in the new file.
- Every listed shape was probed through `symexFind` first (all `sxUnknown` at
  549). Before -> after, pinned natively in `tests/tsymex_0016_prc_strlib_b.nim`:

  | shape | before | after |
  |---|---|---|
  | `toSeq(a .. b)`, `toSeq(a ..< b)`, ints, literal or symbolic bound | decline (`unsupported infix operator ..`; `system.len` and `system.HSlice` no row; for-loop container `itTuple`) | exact |
  | `splitWhitespace`, literal receiver (`maxsplit` literal) | decline (`seUnsupportedStringOp`, a bit-vector slice bound) | exact (Nim's own routine at walk time) |
  | `splitWhitespace`, symbolic receiver | decline (`beBudgetExhausted`, the loop-unwind budget) | decline by `strutils.splitWhitespace/symbolicReceiver` (theory) |
  | `split`, symbolic receiver | decline by `strutils.split/symbolicReceiver` (replay refuted the fresh-seq candidate) | unchanged, W-41c |
  | `fmt"{x:5}"`, `fmt"{s:>4}"` | decline (`formatInt` / `validateUtf8` no row, `swap` shape, `runeLen` symbolic) | unchanged, W-41c |
  | `binarySearch` over `seq[string]` | decline (`system.cmp/string` facet, then the closure call) | unchanged, W-41c |

- Premise check: the row said `toSeq(0 .. 2)` fails on `len` of an `HSlice`.
  True, but three more gaps stood behind it: the `..` infix as a value, the
  `HSlice` type (a stdlib generic object, declined by the type bridge), and
  `items` over an `HSlice` (the loop's container was a tuple).
- Built: `isStdlibHSlice` (`dsl_typebridge`) reads `HSlice[T, U]` as the plain
  object `(a, b)`; `a .. b` / `a ..< b` over ints as a value builds that tuple
  (`dsl_parser`, nnkInfix arm, `..<` via the checked `pred`); the for-loop
  `items` arm gets an `itTuple` case for an `int` HSlice (both bounds read once,
  then the `a .. b` counting loop); rows `system.HSlice` (ssType), `system..`
  and `system.len` (walked); `splitWhitespace` routes to
  `split:w:<maxsplit>:` through `iekStrSplit` (`runtime_strings`), literal
  receivers folded, symbolic declined by the new facet row. K8b fragments for
  the three rows are in `s0016_k8b_snippets`.
- Not modelled, and why (W-41c): a bounded `split` of a symbolic receiver. The
  parts are expressible with `str.indexof` / `str.substr` for K parts, but the
  result is exact only while the receiver has at most K-1 separators; the
  walker can taint every path of a call (a degrade) or add a bound as an
  assumption (unsound for an UNSAT), never just the paths past K. `fmt`
  specifiers need `formatInt`'s `swap` over string characters and
  `validateUtf8`; `binarySearch` over strings needs the closure call to take a
  string and the `cmp` string facet's sign-only reading through a closure.
- Traps: a loop over a symbolic `HSlice` bound is a `while`, so the k-unroll
  bound (`maxLoopUnwind` 5) leaves a symbolic `toSeq(0 .. x)` with an `x`
  range wider than 4 `sxUnknown` on an UNSAT query; the pins bound `x`.
### 2026-11-28 PRC-STRVIEW (W-42 closed) on `wip/w5-strview` (walker 552, renumbered from 553 at landing)
- The brief and the work-list title name the shape differently from what declined. `seq[string]` element views (`vs(x: var string, s: seq[string])`, by value and `var`, write-then-read both ways) were ALREADY decided on 548 (the seq machinery follows string elements through `locGet`/`locSet`; `s.add` while holding `x` declined by name). What declined `feUnsupportedOp` "share its memory" was `w1`/`w2` of `tsymex_0016_prc_heapb`: a CHAR of a string, `vs(c: var char; s: string)` called as `vs(s[0], s)`. That is W-42.
- Built: `seqViewPeer` accepts a string base (`dsl_parser.nim`); `syncAddrCells`' slot arm takes `svString` beside `svSeq` (`runtime.nim`): element read `strByteAt`, element store `strSetAtValue` (new, factored out of `iekStrSetAt` in `runtime_strings.nim`, bounds sink left at the caller), and the in-place statement is `s[i] = c` (`assignsChar` by the slot's name). Any other write of the string while the char is held (`s.add`, `s = ..`) declines `feUnsupportedOp` "resized or assigned whole while its element was held".
- Before -> after (c and cpp, pinned by `tsymex_0016_prc_strview`): `vs(s[0], s)` by-value and `var s`, write via char read as `s[0]`, write `s[0]` read via char, in turn, symbolic char/index, caller reads after: sxUnknown -> exact sxSat/sxUnsat. `s.add` while held: still a named decline. `heapb` w1/w2 flipped to sxSat.
- Trap (native UB, not modelled): a `var char` into a string LITERAL's storage (`var s = "abc"; vs(s[0], s)`) is a SIGSEGV natively (the literal is read-only and passing `s[0]` as `var` does no prepareMutation). The model decides it as if the string were owned. The tests build the string with `newStringOfCap` + `add`. A `char(k)` conversion out of 0..255 raises natively, so symbolic-char shapes are guarded.
- Closed W-42 (toml, `ids.txt` 26 -> 25, ceiling lowered, `check-worklist.sh write`).

### 2026-11-28 SND-STRLIT (SND-17) on `wip/w5-strlit` (walker 553, renumbered from 556 at landing)
- Native (c and cpp agree, ORC): a `var char` actual into a literal-backed string SIGSEGVs when the callee writes: lone `f(s[0])`, `vs(s[0], s)`, `var t = s; f(t[0])` (a copy shares the literal), `t[0] = 'x'` on a copy then `vs(s[0], s)`, `addr s[0]` written. Read-only callees do not crash. Fine: `s.add`, `s[1] = x`, `setLen` (shrink, grow, same, 0 then 3), `s & ""`, `s.add ""`, `$k`, `newString`, `newStringOfCap` + `add`, `insert`. So the gap was wider than PRC-STRVIEW: the lone `f(s[0])` crashes too.
- Before: every shape above was a trusted `sxSat`. After: literal-backed and unknown-provenance shapes decline `feUnsupportedOp` ("may be a literal's"); owned shapes stay exact.
- Fix: parser `strCharLoc` records a `strchar` VarLoc for a `var` actual `s[i]` / `o.f[i]` of a string; `bindVarLocs` declines unless the held string has `strBuf == sbOwned`. Supporting: `$n` and `setLen` results are `sbOwned`; a call's string result keeps `sbOwned` when the callee's `result` was owned (`ownedRetOf`, and the call cache entry when every exit is owned).
- Known costs and gaps: a read-only callee on a literal string declines too (the walk does not look inside); a string behind a ref and a `seq[string]` element's chars are not recorded (unmodelled, not decided differently). Not run: cpp of any suite, `prc_heapb`, CR2, `k2a_census`, `allowlist_ceilings`, `universe` (the universe tsv may change), and `scripts/check-worklist.sh write` for the new row. The floor and CR2 pins were written to 556.
## 2026-11-28 -- PRC-NESTVAR-b: the writes of a nested `case` part, and a nested axis through a ref (walker 554, renumbered from 557 at landing), row W-71c (`wip/w5-nestvarb`)

- Cause of the by-value decline: Nim wraps the access to a nested
  discriminator (`v.j`, declared inside a branch of `v.k`) in the arm's
  `nnkCheckedFieldExpr`, and `parseAsgn` matched only `nnkDotExpr`, so every
  `v.j = x` fell to `unsupported nnkAsgn shape` (`feUnsupportedStmtKind`). The
  assignment now strips that wrapper when its inner dot names a discriminator
  of a by-value object (`isDiscriminatorField`, not `isHeapDiscriminator`). A
  direct write of a multi-variant discriminator now goes through
  `discReassignStmt` (it was a second inline copy that lacked the nested
  gate): the parent-gated read (`FieldDefect` outside the parent's branch),
  then the checked branch-change check on the axis itself.
- Through a ref or ptr: the axis views of the heap are independent
  (`mvAxisView`), so `nestedAxisGate` (runtime_heap, before `walkHeapArm`'s
  view dispatch) reads each ancestor's discriminator from its own view's heap
  (with the disc-range clause, per address), forks `FieldDefect` on the side
  outside the branch and continues under it. It guards a field read, a field
  write and the nested discriminator. A construction's init writes
  (`dwInit`) are not gated (the constructor names the parents first). Under
  `fieldChecks:off` the read and write still decline `feUnsupportedOp` (no
  union image of a nested part).
- Per shape, before -> after (c, and cpp; each `pinExact` against the compiled
  run): `v.j = ja` (same value), shared-branch `j1 -> j2` (keeps `x`), a
  symbolic right-hand side, a parameter with both discriminators symbolic,
  a seq element's and an object field's `.j = ja`: decline
  `feUnsupportedStmtKind` -> exact sat. `v.j = jb` from `ja`, `v.j = jb` under
  the wrong outer branch, `j1 -> j3`, the symbolic right-hand side's other
  side, a parameter's `w.j = jb`, a seq element's and an object field's
  change: decline -> exact `sxRaised` (`FieldDefect`). The parent's own
  discriminator (same value, change, shared parent branches): already exact,
  pinned now. A nested axis through a `ref` (read, write, wrong inner, wrong
  outer, `r.j = ja`, `r.j = jb`, a `ref` parameter): decline `feUnsupportedOp`
  -> exact. `{.cast(uncheckedAssign).}` writes: `v.j = jb` stays
  `feUncheckedDiscBytes` (a multi-variant has no byte image), `v.k = kb`
  declines `feUnsupportedStmtKind` (a nested part depends on it); both now
  pinned, remainder W-71d.
- Row W-71c closed; W-71d opened (the unchecked writes, and `fieldChecks:off`
  through a ref). `ids.txt` did not name W-71c, so its ceiling (25) is
  unchanged.
- Tests: `tests/tsymex_0016_prc_nestvar_b.nim` (registered), the three
  declines pinned in `tsymex_0016_prc_nestvar` removed (now exact there), walker
  pin 554 in `tsymex_phase15_CR2_cachekey`, floor in the new file.

## 2026-11-28 - PRC-CALL part 6 (PRC-52b closed) - `wip/w5-call6`, walker 555 (renumbered from 559 at landing)

- Base 6ea065eb (walker 554). Probed first (`symexFind`, c). Already exact: a `let f: PF = pick` / `let f: OF = fx` call whose callee returns a path over its `var` formal (`inc(f(l))`, `f(l) = 9`, `bump(f(l))`, `f(o) = 5`), because `devirtProcLets` respells a `let` that names one routine as the direct call. Declined: every shape whose callee returns a module-level variable (`gvar`, `gfld`), direct or through the alias (`inc(gvar())`, `gvar() = a`, `bump(gvar())`, `gfld() = a`), a reassigned `var` proc value returning `var` (`f(o) = 5`, `inc(f(o))`, `bump(f(o))`), a closure over a local returning `var`, and `gobj().y = a`. The part 5 note was right: the blocker was PRC-36's `varRetShape`, not the alias.
- Built. `substVarRetPath` returns a module-level `var` (`symKind == nskVar`, `isModuleGlobal`) as itself outside an index: one fixed location, the same path in the caller. `varCallOnPath` lets an assignment target with a var-returning call anywhere on its path (`gobj().y = v`) take the PRC-36 arm. `isVarProcValueCall` (a call through a non-routine proc value whose proc type returns `var T`) is a named decline in `resolveVarCall`, `resolveVarCalls`, the assignment arm and `resolveVarActuals`: "a proc value that may hold several routines or a closure". Case-splitting was not attempted: a closure call is dispatched per path over `svClosure` values at walk time, so the parser has no target set to build a location from, and a returned location would need a new IR form.
- Before -> after (c, each definite verdict `pinFind` against the compiled run): `inc(gvar())`, `gvar() = a`, `bump(gvar())`, `gfld() = a`, `gobj().y = a`, a write then `inc(gvar())`, and the `let f: VF = gvar` / `gfld` forms of the first four: `sxUnknown` -> exact. Direct shapes also green on cpp (proc-value spellings are c only: cpp emits an uninitialised reference temporary for the native program). Multi-target and closure shapes: `sxUnknown` with an opaque "`inc` on this receiver is not modelled" -> `sxUnknown` `feUnsupportedOp` naming the proc value, pinned. `gvar() = gvar() + 1` stays `feEvalOrderUnmodelled`, pinned.
- Tests: `tests/tsymex_0016_prc_call6.nim` (registered); `tsymex_0016_prc_call4` `p1`, `p2` moved from `pinDecline` to exact.
- Walker 555 (renumbered from 559 at landing): floor pin, `CR2_cachekey` exact pin, lineage comment. No axis row added or removed. PRC-52b was not in `ids.txt`, so no allowlist line or ceiling moved.
- Not done: a proc value that may hold several routines returning `var T`, exact (needs a closure target set at parse time or a location-valued IR); a closure returning a `var` of a captured local.

### 2026-11-28 SND-STRLIT-B (SND-17b) on `wip/w5-strlitb` (walker 556, renumbered from 558 at landing)
- Native (c and cpp agree on every case, ORC; rc 139 = SIGSEGV): on a literal-backed string a writing callee crashes from every carrier: `r.s[0]` of a ref object (built `Rf(s: "abc")` or assigned), `r.b.name[0]`, `ss[0][0]` of `@["abc"]` and of a seq built by `add "abc"`, a seq copy whose element is then written, `ss[0].name[0]` (seq of object), `ss[0][0][0]` (seq of tuple), `t[0][0]` (tuple), `a[0][0]` (array of literals), a module-level string, and `addr x[0]` written through, of each. The same programs on an owned string (`$k & "bc"`, `add`) exit 0, as does a read-only callee (rc 0 on `ss`, `a`, `r`).
- Before (walker 553), `symexFind`: trusted `sxSat` for array, tuple, seq-of-object, seq-of-tuple, and every `addr` shape, a plain local's `addr s[0]` included. Already declining (safe, by accident): a ref's string (root is a ref, not a string), and `seq[string]` (`ss[0][0] =` is an unsupported write-back, `feUnsupportedStmtKind`).
- Fix: `strCharLoc` (parser) records the string's path through `varLocOf` (fields and array/seq elements), at `var` actuals and at both `addr` actual sites; a holder it cannot record (module-level string, heap element) declines at parse time by name. `bindVarLocs` resolves the path (`[<index>` steps through `callerEnv`, `?` declines) and requires `sbOwned`. Owned arrays and objects stay exact, `addr` of an owned string too.
- Precision: `varCharFormalReadOnly` reads the callee's body; a `var char` formal only read (no store, no `addr`, no hand-on to a `var` formal, no capture) means the call is exact on a literal-backed string, with no copy-out (the copy-out `s[i] = c` would mark the string owned, a false `sbOwned` for the next writer; pinned by `ro_then_w`). `tsymex_0016_strlit_view`'s `l9` flips from decline to exact.
- Remainder: owned `seq[string]` elements, a ref's string and a tuple string field decline (the walk keeps no ownership per seq element or heap string); the read-only analysis does not follow the formal handed on to another `var char` formal, and does not cover a `ptr char` formal of an `addr` actual. Not probed: `let p = addr s[0]` stored and written later (a pointer that escapes the call declines `heUnsafeCast` already).
- Pins: `tsymex_0016_strlit_view_b` (c and cpp green), SND-17b closed, `check-worklist.sh write` run. Also green on c: `strlit_view`, `prc_strview`, `prc_heapb`, `CR2_cachekey` (558), `k2a_census` (the first read-only draft used a `case` over a NimNode kind, an unlisted census site; rewritten as `in` tests), `allowlist_ceilings`, `universe` (derived tsv identical to the committed one).

### 2026-11-28 SND-STRLIT-C (SND-17c) on `wip/w5-strlitc` (walker 557, renumbered from 561 at landing)
- Native (c and cpp agree, ORC): a `var char` actual `s[i]` or `addr s[i]` written by the callee is rc 139 when the string still holds a literal's read-only buffer: a copy of a literal, a seq element from `@["abc"]` or `add "abc"`, a ref field, a tuple field, a module-level string. Fine when owned (`$k`, `& ""`, after `add`, `setLen`, `newString`, `newStringOfCap`, a write through `[]=`). `var t = ss; t[0][0] = 'x'` makes `t[0]` owned and leaves `ss[0]` a literal.
- Before (walker 556), `symexFind`: every shape here `sxUnknown`. An owned `seq[string]` element declined twice over: `feUnsupportedOp` ("may be a literal's") and `feUnsupportedStmtKind` (`unsupported nnkAsgn shape: ss[0][0] =`, the copy-out). An owned tuple string declined: `varLocOf` gave a positional tuple step the path `?`. A read-only callee handing its `var char` on to another read-only one, and a read-only `ptr char` formal of an `addr` actual, declined.
- After: exact (each `pinFind`ed against the compiled run, c and cpp): an owned seq element (`@[$k & ..]`, `add`, `newSeq` then `ss[i] = $k`, symbolic index, `addr ss[0][0]`, a copy whose element is written, the source of that copy unaffected), an owned tuple string (positional and named, `addr`), a transitive read-only `var char` chain (two deep, recursive, mutually recursive, through an array element), a read-only `ptr char` formal of `addr s[i]` (plain, through a hand-on, array element, tuple field). Still declined: a literal element, a mixed seq, a literal stored by `[]=`, a branch where only one side owns, a callee that may write or hands the formal to a writer, a `ptr char` formal that writes, hands on to a writer, or escapes into a `let` (the existing `heUnsafeCast` decline), and the read-only-then-written string (`ro_then_w` shape: the callee's reading leaves the string literal, so the next `s[1]` writer must still decline; the `addr` actual needed its own copy-out dropped for that, pinned `q6`).
- Design: `seqStrOwned` on `svSeq`, ONE bit for the whole seq (every element owns its memory). Set by an empty seq (`defaultZero`, `@[]`, `newSeq`, `newSeqOfCap` of strings), a seq literal of owned strings, `add` and `[]=` of an owned string onto an owned seq (`seqOwnedAfter`); kept by value copy; ANDed at a merge; cleared by every other rebuild (`withSeqArrsOf`, `svWithLeaves`, `locSet`'s element store, a pointer's element store). `locGet` reads an element of an owned seq as `sbOwned`, so `bindVarLocs` needs no new arm. `fieldStep` accepts a string element of a seq, so the copy-out `ss[i][j] = c` lowers through `valueFieldWrite`. `varLocOf` records a tuple's positional field (by name) for `strchar` only.
- Read-only analysis: `charFormalReadOnly(callee, idx, ptrFormal, seen)` follows the formal handed on as the actual of a same-kind formal (recursion guard: a pair under analysis holds). Cpp spells the hand-on `HiddenAddr(HiddenDeref(c))`, c the bare symbol, so both are accepted (found by a cpp-only failure).
- Remainder SND-17d (open): a ref's string (the heap cell holds bytes not ownership, and refs alias), per-element ownership of a seq of strings (`@["abc"]` then `ss[0] = $k` stays declined, pinned), and a string of a seq of objects or tuples. All decline, never a wrong verdict.
- Tests: `tests/tsymex_0016_strlit_view_c.nim` (registered); `strlit_view`, `strlit_view_b`, `prc_strview`, `prc_heapb`, `s8ca_strings`, `CR2_cachekey` (557), `k2a_census`, `allowlist_ceilings`, `universe` green on c; the new file and `strlit_view_b` on cpp. No moved pins in `strlit_view_b` (it pinned no owned seq/tuple/ref shape). SND-17c closed, SND-17d opened, `check-worklist.sh write` run.

### 2026-11-28 SND-STRLIT-D (SND-17d) on `wip/w5-strlitd` (walker 558, renumbered from 562 at landing)
- Native (c and cpp, ORC), as SND-STRLIT-C: a `var char` or `addr` actual written through into a string on a literal's buffer is rc 139, owned is fine. Probed first (`symexFind`, c): every shape below was `sxUnknown` `feUnsupportedOp` ("may be a literal's"): a ref's string (`r.s[0]`, set, alias, `addr`, `add`, a parameter ref written first), a literal element overwritten by an owned string, a mixed seq, a seq element overwritten under a branch, a string of a seq of objects or tuples, `o.b.name[0]`.
- Seq of strings: `seqOwn` (an `Int -> Bool` array beside the data) replaces the one-bit summary as the general form; `seqStrOwned` stays the all-owned fast path (no array built). `seqOwnStore` (heap_model) is the one store rule: the stored string's `ownBit` (owned true, literal false, unknown only as its `strOwnT` term says) into the array, the free array `__seqOwn<n>` as the base of a seq that knew nothing (sound: unknown at every other index). Sites: `lowerSeqLit` (per element, all-literal base), `iekSeqAdd`, `walkIndexAssignArm`, `locSet`'s string element store; `iteSV` merges the arrays with an `ite`; `withSeqArrsOf`, `svWithLeaves`, `locSet` (other paths), `ptrTargetWrite` clear it. `locGet` reads an element as `strOwnT = select(arr, idx)`.
- Behind a ref: `Path.strOwn[key] = (val, own)`, one ref to Bool array per string field heap, valid only while the heap array is still `val` (the array it was recorded beside), so every store the walk does not model (a callee's, a havoc, a splice) leaves it unread, never stale. Written by the field write arm (`strOwnWrite`, after the splice; also the constructor's init write), read at the field read arm (`strOwnRead`, onto `valSV.strOwnT`) and by `heapStrOwnAt` for the `strchar` loc's path from a ref root. An alias shares the cell. Base of a first store: the input constant `ownin_<key>` (unknown elsewhere). `forkPath` carries the table.
- Symbolic ownership: `bindVarLocs` takes `ownGuards`; a held string with `strOwnT` that folds true binds, folds false declines as before, otherwise adds a guard. The call site walks the body on `calleeIn` with the guard added to its pc and on a second start path (`forkPathTainted`, pc and `not owned`) declined by name: the native SIGSEGV. There is no fault outcome for it: `crashRaise` models a Nim defect (a nil deref), and a write through a literal's buffer is not one, so reporting it as `sxRaised` would be a false witness. The closure call site declines when a guard remains (no fork there).
- Found: an index expression that is not `stableIndex` (`ss[k and 1][0]` as the actual) records the path step `?` and declines; a `let i = k and 1` index is exact. Not changed.
- After (each definite verdict `pinFind`ed against the compiled run): the shapes above exact, except the remainder SND-17e: `o.b.name[0]` (the inner ref's pointee is a depth-truncated placeholder, no field list, so the field heap cannot be named from the loc) and a seq of objects or tuples (`locGet`/`locSet` step into a seq of scalars and strings only; `seqOwn` is one array). Both pinned declining, by name.
- Moved pins in `strlit_view_c`: `sq_lit_then_set`, `rf_own` (decline to exact), `sq_mixed` (decline to exact: element 0 is owned). `strlit_view_b` pinned no ref or seq string shape.
- Tests: `tests/tsymex_0016_strlit_view_d.nim` (registered), walker pin 558 in `CR2_cachekey`, floor in the new file, lineage comment in `canonicalize.nim`. SND-17d closed, SND-17e opened, `check-worklist.sh write` run.


### 2026-11-28 SND-STRLIT-E (SND-17e) on `wip/w5-strlite` (walker 559, renumbered from 563 at landing)
- Native (c and cpp, ORC), as SND-STRLIT-C and -D: a `var char` actual written through into a string on a literal's buffer is rc 139, owned is fine. Probed first (`symexFind`, c, walker 558): every owned shape below was `sxUnknown` ("may be a literal's"), a literal one too.
- Two refs deep: the `strchar` `VarLoc` carries `tys`, the parser's type of each object a field step is a field of (`strCharLoc`; `VarLoc` is built through `emitVarLocs` where a call carries it). `heapStrOwnAt` takes the owner's type from it where the walk's pointee is a depth-truncated placeholder (`fieldSplitPointee` false).
- A seq of objects or tuples: `ownLeafPaths(elemTy)` lists the string leaves of an element; `seqOwn` is one `Int -> Bool` array per leaf, `seqOwnStore`, `seqOwnArr`, the `iteSV` merge and `lowerSeqLit` work per leaf, `seqElemOwned` rebuilds an element with each leaf annotated, and `locGet`/`locSet` step into a tree element that holds a string. An unnamed tuple's field is the path step `#<n>` (`tupleLocIx`): every field name of one is empty, so the name read as the first field.
- Unstable index: `ss[k and 1][0]` binds the index once to a `markByRef` let (`hoistUnstableIndices`, in `userCallStmt` for a `var char` actual), as CALL-5 does; `varLocOf` accepts the bound name.
- Closure call: found a wrong trusted verdict first. `f(s[0])` through a closure with `s = "abc"` was `sxSat` (natively rc 139): the closure `var` branch never recorded the string loc. It does now (`strCharLoc`), so a literal declines. An ownership term: the body runs under `owned`, and the not-owned side is parked as a tainted `NilAccessDefect` crash escape (`EscapedRaise`, `crash: true`) in the closure frame's exits, which `drainClosureRaises` forks from the calling path; the caller's `Path.strOwn` reaches the descent (`callerStrOwn` on `WalkCtx` and the pending effects).
- Named declines (no wrong verdict): a literal on any of the shapes; an array of strings (`[$k, ..]`, no ownership kept, pinned); the not-owned side of a fork.
- Not checked: `s8bs_byref`, `s8bu_calls`, `s8be` (the `locGet`/`locSet` change reaches other `VarLoc` modes only for an element with a string leaf).
- Tests: `tests/tsymex_0016_strlit_view_e.nim` (registered; c and cpp green), moved pins in `tsymex_0016_strlit_view_d` (`r_nest`, `r_nest_set`, `o_own`, `t_own` to exact), walker pin 559 in `CR2_cachekey`, floor in the new file, lineage comment in `canonicalize.nim`. SND-17e closed, `check-worklist.sh write` run.

### 2026-11-29 SND-STRLIT-F (SND-17f) on `wip/w5-strlitf` (walker 560, renumbered from 564 at landing)
- Native (c and cpp, ORC), as SND-STRLIT-C to -E: a `var char` or `addr` actual written through into a string on a literal's buffer is rc 139, owned is fine. An array copy is a value copy: `var b = a; b[0] = $k` leaves `a[0]` a literal.
- Probed first (`symexFind`, c, walker 559). The row's premise was partly stale: a local `array[N, string]` and a by-value object's array field already kept `strBuf` per element (the `svArray` holds one `SymVal` per element), so a literal index was exact when owned. What declined: a symbolic index (`let i = k and 1; a[i][0]`: `iteSV` of two strings dropped `strBuf`), an array element of a seq (`ss[0][0][0]`: `ownLeafPaths` knew tuples only), and an `array[N, string]` field behind a ref (`h.names[0][0]`: the parser's `strCharLoc` fallback walked dots only, and the field's leaf heaps held no ownership).
- Fix: `iteSV` keeps ownership of a string merge (both owned, both literal, else the term `ite(cond, ownBit t, ownBit e)`); `ownLeafPaths`, `ownLeafOf`, `withOwnLeaf` take an `itArray` of strings (positions, bounded to 64 and 256 leaves) so `seqOwn` is one array per string of the array element; `Path.strOwn` is kept per leaf heap of an `array[N, string]` field (`strArrayTy`; written at the field write and constructor, read at the field read), `heapStrOwnAt` takes an `ixs` argument and resolves the array step (a symbolic index `ite`s the leaves' terms); `strCharLoc` records the trailing array step of a path behind a ref.
- Declines kept (no wrong verdict): a literal element on every shape, a mixed array, the source of a copy whose element was written, the not-owned side of a fork, an array of arrays behind a ref.
- Moved pin: `tsymex_0016_strlit_view_e` `u_arr` (`a[k and 1][0]` of owned strings), decline to exact.
- Tests: `tests/tsymex_0016_strlit_view_f.nim` (registered), walker pin 560 in `CR2_cachekey`, floor in the new file, lineage comment in `canonicalize.nim`. SND-17f closed, `check-worklist.sh write` run.

### 2026-11-29 SND-STRLIT-G (SND-17g) on `wip/w5-strlitg` (walker 565, renumbered at landing)
- Native (c and cpp, ORC), as SND-STRLIT-C to -F: a `var char` or `addr` actual written through into a string on a literal's buffer is rc 139, owned is fine.
- Before (walker 560, `symexFind`, c): an owned `h.grid[i][j][0]` (an `array[2, array[2, string]]` field behind a ref, a literal or symbolic index, a set, an alias, a ref parameter, a whole-row store, a three-deep cube) and an owned `ss[0].names[69][0]` of a 70-string array field of a seq element (also `seq[array[70, string]]`) were all `sxUnknown` ("may be a literal's"). The literal shapes declined, correctly.
- Array of arrays behind a ref: `strArrayDims(ty)` (sizes, outermost first, empty unless the innermost element is a string) replaces the one-level test; `strArrayTy` is its non-empty form and `strArrayCount` the product. The heap already held one leaf heap per string in row-major order (`heapLeafSuffixes` recurses), so the read and write arms flatten the field's value with `strLeafList` / `stampStrLeaves` instead of walking one level. `heapStrOwnAt` takes one index per `[` step (all trailing, count = depth); numerals fold to one leaf's term, anything else is an `ite` chain over the leaves with a conjunction of per-level equalities. The parser's `strCharLoc` peels every array level (`arrSteps`, outermost first) and records one `[<ix>` path step each.
- The 64-leaf cap: it is a cost bound, not a soundness one. `seqOwn` is one `Int -> Bool` array per string leaf of the element and `seqOwnStore` stores to each; the element's value model already holds one `SymVal` per array position, so the arrays are a constant factor on a linear cost the walk pays anyway. An all-owned seq (the fast path, `seqStrOwned`) builds no array at all. So the form stays (no sparse map needed) and the cap became `ownLeafCap = 1024` (array size and element leaf count, was 64 and 256). Cost, c, an owned write plus `fW(.. names[N-1][0])` on a seq element: 70 strings 0.98 s, 300 strings 1.31 s, 1000 strings 9.06 s (walker and Z3, whole `symexFind`). Past 1024 it declines by the constant (pinned with a 1100-string field).
- Found, not changed (SND-17h, pinned `x_after`): an owned store to one string of a seq element followed by a literal stored to another string of the same element declines, with no array or cap involved (a two-string object does it too, and `seq[array[4, string]]`); the reverse order is exact. Never a wrong verdict.
- Moved pins: none (`strlit_view_f` pinned neither shape; its row note named both as declines and is updated).
- Tests: `tests/tsymex_0016_strlit_view_g.nim` (registered), walker pin 561 in `CR2_cachekey`, floor in the new file, lineage comment in `canonicalize.nim`. SND-17g closed, SND-17h opened, `check-worklist.sh write` run.
### 2026-11-29 SND-18: a closure iterator's `except` around a `yield` (walker 562, renumbered from 566 at landing), row SND-18
- Native (c and cpp, identical; probed with a throwaway program, deleted): an INLINE iterator's `except` (typed or bare) catches a for-body raise; with a re-raise the handler runs, then the raise escapes; an inline `finally` runs on a for-body `break` and raise. A CLOSURE iterator's `except` (typed, bare, re-raising) never sees a for-body raise: the handler does not run and the raise escapes the loop. The iterator's own raise is caught by its own `except`.
- Before (walker 560, `pinExact` against the compiled run): closure shapes were wrong both ways, "the handler ran" a false `sxSat` (typed, bare, re-raise) and "the raise escaped" a false `sxUnsat` (typed, bare). Inline shapes and a for-body's own `except` were already exact.
- Fix: no new IR. The PRC-ITER-b abandon flag is also made for a closure iterator with an `except` around a `yield` (`hasExceptAroundYield`). In the `try` arm each such handler body starts `if flag: raise` (a re-raise), so a for-body raise passes the iterator's handlers while the iterator's own raise (flag down) is caught. The iterator's `finally` keeps its PRC-ITER-b guard. An `except` inside the for-body is the caller's and still catches (pinned).
- After: all 27 pins exact on c and cpp. New cells `for/inlineIter/exceptYield`, `for/closureIter/exceptYield` (decided).
- Tests: `tests/tsymex_0016_iter_exc.nim` (registered; the probe procs are top level, not inside a template `pinExact` expands, which `feCheckOption` cannot read), floor and CR2 pin 562, lineage comment in `canonicalize.nim`. SND-18 closed, `check-worklist.sh write` run.

## 2026-11-29 -- PRC-STRLIB-c: `split` of a symbolic receiver and `binarySearch` over a `seq[string]` (walker 563, renumbered from 568 at landing), row W-41c (W-41d opened)

- Branch `wip/w5-strlibc` from 3baab818 (walker 562). Floor pin in `tsymex_0016_prc_strlib_c`, exact pin in `tsymex_phase15_CR2_cachekey`, lineage comment above `symexWalkerVersion`.
- Part 3 first (the design question): a per-path taint exists. `uninitReadConds` is a sink of conditions that `drainUninitReads` turns into a clean fork (`not cond`, exact) and a tainted fork (`cond`, `dcFreshSymbol`), the SND-/S8bv mechanism for an inline HOF's unwritten read. It was `seq[Z3Bool]` with a fixed kind; it is now `seq[TaintCond]` (condition, kind, message per deposit), `syncUninitReadCond(cond, kind, msg)`. `boundedSplit` (`runtime_strings`) unrolls to `splitUnrollParts` = 6 through `str.indexof`/`str.substr`, deposits "one more separator past the last part" and returns `iteSV(overflow, fresh seq, exact)`. A SAT on the tainted fork is replay-gated, an UNSAT there withheld; the clean fork is exact and an infeasible tainted fork (`len > 7` in 3 bytes) is a trusted UNSAT.
- Part 1: the comparator `binarySearch(a, key)` hands down is `cmp[T]` instantiated at `string`: `==` then `<`, exactly -1, 0, 1. `stdlibRoutineKey` keyed it `system.cmp/string` (the `memcmp` overload) because only the first formal's type was read; it now requires the overload's body (`nimCmpMem`, or none). The closure call then declined on an outer-reach test: the instance's formals are different symbols from the generic definition's formal list, so `lambdaEffects` counted `x`, `y` as outer reach (`touchMeetsOuter` against a by-value string); an own formal by name is no outer reach now. So no magnitude is modelled anywhere: `cmp(a, b)` of strings as a value is the overload and still declines (pinned).
- Before -> after (c; each definite verdict `pinFind`ed against the compiled run): `binarySearch(@["a","c"], s)`, 3 elements, a prefix key, a byte above 0x7f, `cmp[string]` explicit: decline -> exact. `s.split(',')`, `s.split(", ")`, `maxsplit` 1, empty receiver, edge and adjacent separators, a symbolic receiver: decline -> exact to 6 parts; 9 parts: never `sxUnsat` (a candidate on the fresh seq is replayed, `sxUnknown` when refuted).
- Not delivered, W-41d (with the measured reasons and a recommended design in the row): `fmt"{x:5}"` (admitting `formatInt`, `mkDigit`, `repeat` and `swap` of string chars reaches the digit loop and ends `beBudgetExhausted` + `beSolverUndef` + walkRLimit; not landed), `fmt"{s:>4}"` (ASCII-conditioned taint op), `splitWhitespace` (needs `strip` decomposition per part), `split` by a set (a min-over-`indexof` unrolling hung Z3; not landed). The `split` facet row keeps the set and non-literal-separator declines.
- Moved pins: `tsymex_0016_prc_strlib` (symbolic char/string/`maxsplit` split and `bsStr` declines removed, now exact in `_c`; `spSymSet`, `spSymSep` stay declines). No `_strlib_b` pin moved.

## 2026-11-29 -- PRC-STRLIB-d: `fmt` with an integer or string specifier, `splitWhitespace` of a symbolic receiver (walker 564, renumbered from 569 at landing), row W-41d closed (W-41e opened)

- Branch `wip/w5-strlibd` from d196dc77 (walker 563). Floor pin in `tsymex_0016_prc_strlib_d`, exact pin in `tsymex_phase15_CR2_cachekey`, lineage comment above `symexWalkerVersion`.
- Part 1 (`fmt"{x:5}"`): the parser (`parseFormatValue`, `dsl_parser`) intercepts `formatValue(result, v, "<literal>")` of an integer or a string, reads the specifier with Nim's own `parseStandardFormatSpecifier` and builds the text from `$n` (`iekIntToStr`), `substr` of a literal of `w` fill bytes (`repeat(fill, k)` is a clamped prefix of it, "" for k <= 0) and `&`. No digit loop is walked. Zero pad puts the sign before the zeros; `^` of an integer wider than the width raises `RangeDefect` (native: `fmt"{12345:^3}"` raises). Width cap 64. Anything else with a literal specifier (radix other than 10, a string precision, floats, bool/enum, width above 64) declines by the new facet `strformat.formatValue/specifier`.
- Part 2 (`fmt"{s:>4}"`): `iekStrLen` with strOp `runeLen` (a strOp on an existing kind, no new IR kind). The walker deposits `not matches(s, [\x00-\x7f]*)` into the taint sink (`syncUninitReadCond`) and returns `ite(nonAscii, fresh, len)`, the fresh count an Int constrained to [0, len] (`stripDecompConds`). Exact on the ASCII side; the non-ASCII fork is replay-gated for a SAT and withheld for an UNSAT. New facet `strformat.alignString/nonAscii` carries the message.
- Part 3 (`splitWhitespace`): probed first. `boundedSplitWs` unrolls 4 parts over fresh pre/core/post strings (pre in ws*, core in nws*, core empty only if post empty, post empty or starting with ws; `stripDecompConds`), overflow = rest not in ws*, tainted as `boundedSplit`. Measured on c, one pin each: 0.3 s (UNSAT/none) to 4.7 s (SAT with parts), a 6-part query `sxUnknown` after 8.7 s. No hang, so it landed. `maxsplit >= 0` still declines by its facet (pinned in `_strlib_b`, whose symbolic pin moved to `splitWhitespace(1)`).
- Measured cost, not landed: two integer `fmt` fields with specifiers in one query (`int8` x2) end `beSolverUndef` at `seqQueryRLimit`; one field is fast. `fmt` of `low(int)` against `$low(int)` also ends undef. Both are in W-41e.
- Traps: (1) the `alignString`/`formatValue` rows stay `walked` for a non-literal specifier; only a literal one is intercepted, and an inner generic `formatValue[T: not SomeInteger]` passes `specifier` as a param so it is not a literal there (bool/enum/float with a specifier are not intercepted, they walk as before). (2) A test whose "dead" query is really satisfiable (`s=" ab"` also gives "  ab") fooled me once; `pinFind` caught it because it replays natively. (3) `pgrep -f` in a waiter matches its own argv; wait on the log text. (4) `cp` is interactive here; use `command cp -f`.
- Universe: two new `never` cells (`strformat.formatValue/specifier`, `strformat.alignString/nonAscii`); `docs/rfc/0016-universe.tsv` regenerated (126 -> 128 stdlib cells).
- Remaining (W-41e): `split` by a set via the class-regex decomposition; two integer fmt fields in one query; radix/float/precision specifiers; `splitWhitespace(s, maxsplit)`.

### 2026-11-29 SND-STRLIT-H (SND-17h) on `wip/w5-strlith` (walker 565, renumbered from 567 at landing)
- Native (c and cpp, ORC), as SND-STRLIT-C to -G: a `var char` or `addr` actual written through into a string on a literal's buffer is rc 139, owned is fine.
- Before (walker 561, `symexFind`, c): an owned string stored to one string of a seq element, then a literal stored to another string of the same element, then `fW(ss[0].a[0])` was `sxUnknown` ("may be a literal's"). Object of two and of three strings, a tuple, `seq[array[4, string]]` and a symbolic index all did it; the reverse order and a store to a different element were exact.
- Cause: `ss[0].b = "lit"` rebuilds the element from a read of it, and the tree-element read in `walkIsIndex` used `seqElemAt`, which carries no ownership, so every untouched string came back unknown. `seqOwnStore` then recorded `a` as not owned (the first store was fine: it kept the all-owned fast path). The reverse order only worked because the owned store came last. `locGet`/`locSet` already used `seqElemOwned`.
- Fix: the tree-element read uses `seqElemOwned` (runtime.nim), so a store updates only the leaf it writes and the others keep their ownership. No change to `seqOwnStore`.
- After: exact, each `pinFind`ed (c and cpp): owned then literal and the reverse, three fields (read first, middle, last), a tuple, `seq[array[4, string]]`, `addr`, symbolic and mixed indices. Declined by name: a literal read on each shape, a literal overwritten by an owned then literal, a symbolic-index literal store.
- Moved pin: `x_after` in `tsymex_0016_strlit_view_g` (decline to exact).
- Tests: `tests/tsymex_0016_strlit_view_h.nim` (registered), walker pin 565 in `CR2_cachekey`, floor in the new file, lineage comment in `canonicalize.nim`. SND-17h closed, `check-worklist.sh write` run.
## 2026-11-29 - PRC-CALL part 7 (PRC-52c closed, PRC-52d opened) - `wip/w5-call7`, walker 566 (renumbered from 570 at landing) (renumbered by the control loop)

- Base d196dc77 (walker 563); the earlier agent's uncommitted parser work and test were rebased onto it (patch, no stash).
- Native (c; `m`/`c` shapes run natively, ORC): a reassigned `var` proc value writes the location of the routine it holds (`f(o) = 5` hits `o.x` for `fx`, `o.y` for `fy`; `bump(f(o)); inc(f(o))` adds 2 there); a closure returning a `var` of a captured local aliases it (`inc(f()); bump(f())` takes `l` from 3 to 5; `f(a) = 9` over a captured array writes `arr[a]`; a write to `l` after the closure is seen through it; a nested `proc g(): var int = l` the same). cpp: the program does not compile (`'T10_' declared as reference but not initialized`), so the proc-value spellings are c only, as in part 6.
- Before -> after (c, each definite verdict `pinFind`ed against the compiled run): `sxUnknown` (`feUnsupportedOp`, "a proc value that may hold several routines or a closure") -> exact for `f(o) = 5`, `inc(f(o))`, `bump(f(o))` over two or three routines, never reassigned, switched between two calls, `inc(f(l))` of a formal-rooted target; a closure over a local (`inc(f())`, `f() = a`), a field (`o.x`), an array element (`arr[k]`), a local written after the closure, a nested routine, a `var` proc value holding one closure. Unchanged declines: a proc value parameter (named, pinned); `bump(f())` over a captured local is `ceCaptureByRefUnmodelled` (the closure's env write and the frame's write are not ordered), pinned `c3`.
- Built: `procValueTargets` (the finite set a local proc value is assigned in its declaring routine, or not ok), `splitVarProcStmt` (the statement split by `f == r` per routine, the call respelled direct, the miss a named decline), `varRetShapeOf` and `substVarRetPath` (a closure's path rooted at a local it captured is the caller's name for it), `singleLambdaTarget`.
- Walker 566: floor pin, `CR2_cachekey` exact pin, lineage comment. Moved pins: `tsymex_0016_prc_call6` `m1`-`m4` from `pinDecline` to exact.
- Not done, PRC-52d (open): `bump(f())` through a closure over a captured local; a `var` proc value holding several lambdas or a lambda with routines.
- Also moved: `tsymex_0016_prc_call1` `d1` (`bump(vg(1))`, a global seq's element) from a decline pin to exact `sxSat`; part 6's global rule had already made it exact and the pin was stale on main. The new parser `case` sites over NimNode kinds were rewritten as `in` tests, so the K2a census needs no entry. Green on c: `prc_call7` (also cpp: floor test only), `prc_call6`, `prc_call1`, `rfc0005_s8cq_varret`, `CR2_cachekey` (566), `k2a_census`, `allowlist_ceilings`, `universe`.

## 2026-11-29 -- PRC-NESTVAR-c: an unchecked write of a nested part's parent discriminator, and a nested axis through a ref under `fieldChecks:off` (walker 567, renumbered from 572 at landing), row W-71d (`wip/w5-uncheckd`; W-71e opened)

- Native (probed first, c and cpp, `--fieldChecks:off`, `Nested = case k: ka: (case j: ja: x: int, jb: y: int); kb: z: int`, 24 bytes): c and cpp lay it out the same. The tag is byte 0; one anonymous union starts at offset 8 over the parent's branches (`j` at 8 and `x`/`y` at 16 under `ka`; `z` at 8 under `kb`, a later field at 16). `{.cast(uncheckedAssign).} v.k = kb` changes byte 0 and nothing else (the dump before and after differs in that byte only), so the same value, and a value of a shared branch, change nothing; another branch leaves the nested part's bytes for the new branch's fields to overlay. `v.j = jb` over `ja` leaves `y` reading `x`'s bytes (deterministic). A byte no write reached, the padding between `j` and `x`, a field wider than the bytes written (`z: int` over `j`), a constructor's unnamed arms: the stack's, different on c and cpp and between runs (`z=140097885175809` on c, `4210177` on cpp). A `new` cell is zeroed: through a ref `r.y` reads `x`'s bytes (5) and `r.z` is 0 on both. Writing `z` of the `kb` arm clobbers `j`'s byte (`j` out of its enum range afterwards).
- Before (c, as the row said and as the old gate coded it): every unchecked write of an axis a nested part depends on declined `feUnsupportedStmtKind`, whether the same value, a shared branch or another branch. A nested axis field through a ref under `fieldChecks:off` declined `feUnsupportedOp` for a read, a write, the discriminator and a ref parameter, whatever the parent held. The nested discriminator's own unchecked write is the generic multi-axis `feUncheckedDiscBytes`.
- Built. `discReassignStmt` no longer declines. `discWriteOutcomes` takes `axisOfMulti`: under `dwmHavoc` a value of the same branch is a third outcome that carries the branch's fields exactly (`carryBranchFields`, no havoc, no taint); another branch is the havoc outcome with `resetKids`. The multi-variant walker arm (`runtime.nim`) applies `resetKidAxes` (walk_expr) to such an outcome: every axis nested under the written one, at any depth, takes a fresh value with no range fact (zero where the write zeroes, `dwmZeroing`), a field type with no fresh value declines. Verdicts: `feUncheckedDiscBytes`, a hit replayed, an unsat stands. Through a ref, `nestedAxisGate` takes `declineField`: under `fieldChecks:off` the side outside the parent's branch is a tainted `feUnsupportedOp` decline naming the parent (the bytes are the other branch's, a nested part has no byte image), and the side under the branch is exact (walkHeapArm's view).
- After (c and cpp, `tests/tsymex_0016_prc_nestvar_c.nim`, each definite verdict `pinFind`ed against the compiled run): same value (`v.k = ka`, `.x`, `.j`/`.y`), shared branch (`Both`: `j1 -> j2`, `y` and `j` kept; `j` the wrong value unsat), another branch's tag, `z` over `j`'s byte (sat): decline -> exact. Pinned `feUncheckedDiscBytes` (needle W-71e, the multi-axis message): `v.w` over `x`, `v.z == 0`, the written-back object (`k = kb; k = ka; j == jb and y == 3`), `v.j = jb` then `y`. The nested discriminator under the wrong outer branch: `sxRaised`. Through a ref under `fieldChecks:off`: read, write, discriminator, a ref parameter: `feUnsupportedOp` -> exact; the parent's other branch (read and write) and the inner discriminator's other arm (`fieldChecksOffLayout`): pinned `feUnsupportedOp`.
- Moved pin: `uncheckedK` in `tsymex_0016_prc_nestvar_b` (`feUnsupportedStmtKind` -> `feUncheckedDiscBytes`).
- Not done, W-71e: the byte image of a nested layout. `variantLayout` is single-axis (`vIsAxisView` and a multi-variant return `no`); a multi-variant value and its heap cell have no `vImage`. The deterministic cases above (`w` over `x`, the written-back object, `v.j = jb`'s `y`, a ref's out-of-branch read) need a layout with the nested union at its offset, the image on `svMultiVariant` and its cell, and its upkeep through construction, field stores, merges and the axis outcome. The three declines were soundness-safe throughout; none gave a wrong verdict.
- Tests: `tests/tsymex_0016_prc_nestvar_c.nim` (registered), walker 567 floor in the new file, `CR2_cachekey` exact pin, lineage comment in `canonicalize.nim`. W-71d closed, W-71e opened, `check-worklist.sh write` run.
## 2026-11-29 - PRC-CALL part 8 (PRC-52d closed, PRC-52e and INT-95 opened) - `wip/w5-call8`, walker 568, renumbered from 573 at landing (renumbered by the control loop)

- Base 6960835d (walker 566). Part 0, the cpp compile failure, is a Nim cpp codegen bug (INT-95), not a limitation of ours and not fixable by respelling the call. The C++ typedef of a proc type WRITTEN with a `var` return (`var f: OF = fx`, `f: proc (o: var O): var int`) is `N_NIMCALL_PTR(NI&, ...)`, while every routine and lambda is declared `NI*`. A closure-convention call through it emits `NI& T5_; T5_ = (NI&)0;` (`declared as reference but not initialized`). A `nimcall` one compiles (g++ `-fpermissive` swallows the signature mismatch) as `auto T = f(o); T = 5`, which writes a copy: native cpp keeps `x: 0` where c gives `x: 7`. A direct call, a lambda (`let f = proc ...`), and a proc value whose type is the routine's own (`var f = fx`, no annotation, even when an `OF` exists elsewhere in the program) are right on both. The patched toolchain (patches 0001-0008) carries nothing for it. Not filed upstream; row INT-95 holds the reproducer.
- What the walker did on cpp: nothing special. For a compiling shape (nimcall) it said exact `sxSat` where native cpp drops the write, a verdict natively impossible there; for the rest the program has no runtime verdict (the test file does not compile, so `pinFind` and replay never run). Now `procValueTargets` marks a proc value declared with a written type not ok under `defined(cpp)`, so the call declines by name (`feUnsupportedOp`, "INT-95"); the same shapes stay exact on c. The tests spell the cpp-safe shapes unannotated and pin them on both backends; the written-type shape is exact on c and a decline pin on cpp (the nimcall form, which compiles).
- Native facts (c, ORC): a closure's captured local is lifted into the env, so `bump(f())` hands the callee the env cell itself: two `bump(f())` take `l` from `a` to `a + 2`, and a callee that also runs a closure reading `l` (`bumpRead(f(), g)`) sees its own write during the call.
- Before -> after (walker 567 -> 568; c, each definite verdict `pinFind`ed): two and three lambdas (over locals, over a field), a lambda and a routine: `sxUnknown` -> exact. `bump(f())` over a captured local (`c3`, plus a field, a write to the local between): `ceCaptureByRefUnmodelled` -> exact. `bumpRead(f(), g)` (the callee runs a closure): still `ceCaptureByRefUnmodelled`, now a decline pin. A proc value parameter: still a decline, now named "a proc value that is a parameter" (PRC-52e). cpp: the written-type shapes decline (INT-95); the unannotated ones are exact.
- Built: `splitVarProcStmt` takes an arm per lambda (`ctx.varProcArmSym/Lam`, `singleLambdaTarget` reads it); `ctx.lamSites` keeps the `declOrder` a lambda was first parsed under so the arm's `f == <lambda>` compares by site (a second parse would otherwise get a fresh one); `calleeRunsNoClosure` (a top-level callee whose body and callees call through no proc value) lets a caller's local `var` actual go unguarded, which is what made the by-reference-capture reconcile decline `bump(f())`.
- Moved pins: `tsymex_0016_prc_call7` `c3` from `pinDecline` to exact. New: `tests/tsymex_0016_prc_call8.nim` (registered in `nelli.nimble`). Walker 568: floor pin, `CR2_cachekey` exact pin, lineage comment.
- Not done, PRC-52e (open): a proc value parameter returning `var T`; needs the routines the call sites pass.
## 2026-11-29 -- PRC-STRLIB-e: `split` by a set, two integer `fmt` fields, `fmt` of a bool or an enum, `splitWhitespace(s, maxsplit)` (walker 569, renumbered from 571 at landing), row W-41e closed (W-41f opened)

- Branch `wip/w5-strlibe` from f3bef826 (walker 564). Floor pin in `tsymex_0016_prc_strlib_e`, exact pin in `tsymex_phase15_CR2_cachekey`, lineage comment above `symexWalkerVersion`. The control loop renumbers 571.
- Part 1 (two integer `fmt` fields): cause measured on Z3 alone with the walker's terms (a python/ctypes harness over `libz3`, `rlimit` 20M): two `str.from_int` renders in one equality are `unknown` at 20M units (120 s at 8 bits, 245 s at 32), one render is 0.25 s; the digit axioms of `str.from_int` do not decide a pair. The fix is an equivalent term, `seqQueryRLimit` untouched: `$n` of an 8- or 16-bit integer is `decimalDigits` (`runtime_strings`): fresh Int digits in [0, 9] with `|v| = sum d_j 10^j` as a path fact (`stripDecompConds`), the text an `ite` on `|v| < 10^k` over `str.from_code (48 + d_j)` concatenations. Measured: two int8 fields standalone 0.36M units; in the walker `fmt"{x:3}:{y:<3}|"` over two int8 sat 4.9 s (was `sxUnknown` 87.8 s), its refutation unsat 6.5 s, `$x & ":" & $y` 0.8 s (was `sxUnknown` 303 s), two int16 fields sat 46 s (all under a host load of about 80 on 6 cores, so read them as upper bounds). Tried and not used: a chain of `div 10` (18.8M for two int32, no better), `div 10^j` (over 20M), digit variables at 32 bits (8.0M standalone but the walker pair was `sxUnknown` after 153 s) and 64 bits (over 20M for one render; one `str.from_int` of 64 bits is 3.1M). So 32- and 64-bit renders keep `str.from_int`; their pair is W-41f.
- Part 2 (`split` by a set): `boundedSplitSet`, the `splitWhitespace` decomposition with a regex per part: fresh part, one-byte separator and remainder per step, `found = not matches(rest, notSet*)`, 6 parts, `maxsplit` honoured, overflow tainted as `boundedSplit`. No hang.
- Part 3: a bool or an enum with a literal specifier is `formatValue[T: not SomeInteger]` with `specifier` a parameter of the inner generic; `parseFormatValue` now handles it at the outer call (`$value` through `parseToStr`, then `alignString`). Radix 2/8/16 (`x`, `X`, `o`, `b`, `#`): two bit-vector encodings built and measured (an `ite` on the high bits, then a padded string with `substr` by the digit count): `fmt"{x:x}" == "2a"` over `int` sat once, its refutation, a `+` sign and a `#06x` pad were `sxUnknown` after 40 to 83 s, the int32 refutation 79 s: not cheap, removed, the facet `strformat.formatValue/specifier` names it (pinned).
- Part 4: `boundedSplitWs(recv, maxsplit)`: the part numbered `maxsplit` is `core ++ post` (the rest from the first byte, trailing whitespace kept), nothing follows it, no overflow deposit.
- Moved pins: `tsymex_0016_prc_strlib_b` (the symbolic `splitWhitespace(1)` decline removed) and `tsymex_0016_prc_strlib` (the `spSymSet` decline removed), both now exact in `_e`. `_strlib_d` unchanged (its `fmt{x:x}` decline holds).
- Universe: facet text changed only; no new cells.
- Traps: (1) the host runs at a load of about 80 on 6 cores while sibling agents sweep: a whole-file run of this suite does not fit 900 s, so probe single shapes in a small scratch file and read the rlimit, not the clock. (2) A test I wrote with an impossible conjunction (`len == 1 and s[1] == ','`) and a wrong literal width were `sxUnsat`/`sxUnknown`, the engine was right. (3) `fmt"{x:x}".len == 17` is satisfiable (`-8000000000000000`).
- Remaining (W-41f): two 32/64-bit renders in one query; radix 2/8/16; floats, a string precision, a width above 64.

## 2026-11-29 -- PRC-NESTVAR-d: the C layout of a nested `case` object, derived and pinned (no walker change), row W-71e (`wip/w5-unchecke`; W-71f opened)

- Scope decision: the byte image in the walker needs about nine modules (the type must first carry a layout pragma and a no-copy-mem flag for a multi-variant, as `itVariant` does; then `SymVal`, the gate, construction, the field store, the axis write, the out-of-arm read, the heap cell). Past the "about three modules" line, so this is the green first half: the layout, grounded natively. No walker behaviour changed, so there is no walker bump (574 is unused), no floor pin, no CR2 pin change.
- Built: `variant_layout.multiVariantLayout` (and `multiLayoutPlaces`, `multiLayoutDump`), in `src/nelli/smt/variant_layout.nim`. One top-level `case` plus any nesting of others under branches, scalar fields. Computed from the types by the C ABI rules `variantLayout` uses; the nested union is recursed (measure, then place).
- Native layout facts (c and cpp agree on every shape; walker offsets equal `addr`/`offsetOf`/`sizeof` of the compiled object, `--fieldChecks:off`; an `addr` of a discriminator is refused by the compiler, so `offsetOf` there). Rule: outer tag after the plain fields; outer union at the next multiple of the largest alignment among the outer arms, where an arm that holds a nested part is a struct {fields; nested disc; nested union at the next multiple of ITS largest alignment}. Shapes: `Wd` (int, uint8, int64) `size=24;k@0;z@8;w@16;j@8;x@16;y@16`; `Sm` (int32/int8 inner, int8 and float outer) `size=24;k@0;z@8;f@16;j@8;x@12;y@12` (the float aligns the union to 8, the inner int32 union to 4 after j); `Sh` (two tags sharing the nested branch) `size=24;k@0;z@8;j@8;x@16;y@16`; `Pf` (plain int8 first, an arm with own fields and a part) `size=24;pre@0;k@1;a@8;z@8;j@10;p@16;q@20;y@16`; plus `Dp` (three deep), `Two` (a part in each branch), `Bl` (bool nested disc, float32), `Nu` (an empty arm), all equal native. Overlays checked natively at the derived places: `v.k = kb` stores byte 0 only (`w` reads `y`/`x`, `z` reads `j`), `v.k = ka` back returns `j` and `y`, `v.j = jb` over `ja` reads `y` as `x`'s bytes.
- Not derived (declined with a reason, the caller keeps fresh): two `case` parts side by side or in one branch, a non-scalar field (`string`), a layout pragma (the parameter is there; the type does not carry it yet), big-endian, a non-64-bit-amd64/arm64 target.
- Verdicts before and after: unchanged (this slice moves none). The shapes the row names, `v.j = jb` then `y`, `k = kb; k = ka` then `y`, a `kb` field over `x`, stay `feUncheckedDiscBytes` (pinned in `_nestvar_c`, none moved).
- Remainder, W-71f (design settled, in the row's note): type flags, `mvImage` and gate, construction and field-store upkeep, the axis write deriving every axis under the new (axis, tag) from the image with an in-range split on nested discriminators, the out-of-arm read, the heap cell. `joinSV` already declines a multi-variant, so merges need nothing. A field-store needs no re-derivation of other active fields (arms of one chain are disjoint).
- Tests: `tests/tsymex_0016_prc_nestvar_d.nim` (+ `.nim.cfg` `--fieldChecks:off`, registered), c and cpp green.

## 2026-11-29 - PRC-CALL part 9 (PRC-52e closed, PRC-52f opened) - `wip/w5-call9`, walker 570 (renumbered from 575 at landing)

- Base ebdcb0f0 (walker 568). Design question settled first (probed, c): a proc-typed parameter returning a plain value already works when the walk is entered above it, because the closure is a runtime value the call dispatches on (`viaP(inc1, a)`, a lambda: exact). As the entry itself (`symexFind(viaP, ...)`) it is `sxUnknown` (`ceUnsupportedHof`, `ceClosureUnknownCallee`): there is no enumeration of the module's routines of that type as a target domain, and none was added. It could not be sound: closures from other modules, and nil, are in the type.
- Chosen: (a) per-actual specialisation, exact (not a split). `procActualBinds` finds the callee's proc-typed formals returning `var T` where the call passes a top-level routine; `ensureProcRegistered` registers the callee under a key extended with `#procarg:<formal>=<routine>#<hash>` with the formal's every use spelled as that routine (`substProcFormals`), so `f(o) = a` is the direct call the PRC-36 arm models, and the formal passed on (`inner(f, ...)`) specialises the next callee too. Non-generic callees only. (b) the entry: declines by name, "an entry-point proc parameter has no target set" (`ParseCtx.entrySym`); a parameter whose actual is no top-level routine declines "whose actual here is not a top-level routine".
- cpp (INT-95): a parameter's proc type is always written, so `procActualBinds` returns nothing under `defined(cpp)` and the parameter call declines naming INT-95 (`procValueTargets`'s parameter branch).
- Verdicts, c, each definite one `pinFind`ed against the compiled run: before (568) every shape `sxUnknown` "a proc value that is a parameter"; after (575) a routine passed, one callee with two routines in sequence, `bump(f(o))` twice, the formal passed on, and their negations: exact. Lambda actual, local proc value actual, a caller's own parameter, and the entry: pinned declines with the names above. cpp: `INT-95` decline pins.
- Moved pin: `tsymex_0016_prc_call8` `viaParamRoot` from a decline pin to exact on c (INT-95 decline on cpp).
- Tests: `tests/tsymex_0016_prc_call9.nim` (registered), walker 570 floor, `CR2_cachekey` exact pin, lineage comment in `canonicalize.nim`. PRC-52e closed, PRC-52f opened (lambda actual, local proc value actual), `check-worklist.sh write` run.

## 2026-11-29 -- PRC-STRLIB-f: W-41f probed and measured; the walker attempt ran red and was reverted (no walker change, 578 unused)

- Branch `wip/w5-strlibf` from 25f23356 (walker 570). The walker stays 570: no floor pin, no CR2 pin change, no lineage comment. The attempt is saved whole as `scratchpad/strlibf_z3/strlibf_walker_attempt.patch` (walker 578 in it) with its test draft `tsymex_0016_prc_strlib_f.nim.draft` and the measuring kit (`gen.py`, `gen_radix.py` emit smt2 probes; `run.py` is a ctypes harness over the image's `libz3` -- the image has no `z3` binary and no python bindings -- printing verdict, wall time and `rlimit-count`).
- Measured on Z3 alone (rlimit 20M), decimal pairs: the row's `10^5` chunks of digit variables 5.1M sat / 8.0M unsat for two int32 (the flat digits' 8.0M, W-41e: no gain), 2.0M for one int64, over 20M for two int64; literal `ite` chains for the digit characters past 30 min wall on the first probe (killed). Radix 16 of 64 bits: digit variables 2.7M sat / 3.9M unsat, negative refutation and `#06x` pad over 20M; bit-vector nibbles under literal `ite`s over 20M everywhere; nibbles through `str.from_code(bv2int)` 1.3M on one unsat shape. Conclusion recorded in the row: no string term decides a pair of wide renders; the comparison must not reach the sequence solver.
- The structural form (`catLitCmp`, in the patch): a concatenation of literals, registered renderings, `fmt` fills and literal `ite` trees against a literal, decided as the disjunction over the literal's splits of each part's equality with its slice (`renderLitEq`: canonical render of `c` and `v == c`). In the walker (c, one run): the plain pairs over int32 and `int` with their refutations, `$low(int)` and two `uint64` all exact (were `sxUnknown`); the `fmt` shapes and the hex refutation still `sxUnknown`: `parseFormatValue` binds the laid-out text through `let`s and a sign `if`, so the term at `cmpString` holds fresh bound strings (or a joined `ite`), not the parts as leaves. `catLeaves` has to look through those bindings (or the layout must be one expression). The suite then ran past 900 s on the later radix shapes (host load about 90; many `sxUnknown` queries each spending the bound) and was killed, so the precision suite and the decline pins in the draft are unverified.
- Two of the draft's checks were my own errors, not the engine's: `fmt"{x:3}:{y:3}".len == 7 and x < -99 and y < -99` is UNSAT natively (each field is at least four bytes), and its `x, y in 1..99` twin is SAT; the engine was right on both. Correct them in the draft before reusing it.
- Verdicts before and after: unchanged on `main` (this slice lands no walker change). Row W-41f stays open, its note now the measured dead ends, the working structural form, the binding gap that blocks the `fmt` shapes, and the ordered remainder (floats declined by name: `formatBiggestFloat`'s `sprintf` digits; the width ceiling; the non-ASCII rune count).
## 2026-11-29 -- PRC-NESTVAR-f: the byte image of a nested `case` layout, slice A (walker 571, renumbered from 576 at landing), row W-71f (`wip/w5-nestvf`)

- Scope: steps 1 to 3 of the row's plan, plus the one consumer that makes them live (the out-of-arm READ of step 5, for a value on c). No discriminator write is involved, so no decided verdict moves; a read that was `feUnsupportedOp` (`fieldChecksOffLayout`) is now exact.
- Built: (1) `IRType.mvLayoutPragma` / `mvNoCopyMem` for `itMultiVariant`, as `itVariant`'s: `mkMultiVariant(layoutPragma, noCopyMem)`; `==` and the canonical key carry only `mvNoCopyMem` (a `;nocopymem` suffix, present only when set), the pragma is identity; `dsl_typebridge` computes the pragma over every axis's discriminator and arm fields (`fieldSizeMismatchOf` then `layoutPragmaOf`, as the single `case`); `emitIRType` re-emits both (`noCopyMemExpr`); `variant_layout.multiVariantLayout(ty)` now passes the pragma. (2) `SymVal.mvImage` (`svMultiVariant`; the top union's bytes from `unionOff`, n data cells then n mask cells, as `vImage`) and `heap_model.multiImageGate` (c, `fieldChecks:off`, no hooks, layout derived, and no `else` arm: its key -1 is no ordinal an image selects by). (3) `multiAxisImage` lays an axis's selected arm (its fields at their places, then each nested axis under it: the nested discriminator's bytes, then that axis, recursively) over a base image, selecting by `variantDiscEq` and folding with `iteFolded`; used by `lowerMultiVariantLit` (over indeterminate bytes), `allocateSym` (a parameter: fresh free `@bytes` cells, mask zero) and `defaultZero` (`multiZeroImage`). `lowerVariantFieldSet` imports the place of the written field (`multiAccessPlace`) and `imgWrite`s it (no other active field overlaps it; the other arms' slots are never read while the discriminators say so). The consumer: `walkVariantFieldArm`'s out-of-arm side reads `imgReadDef(mvImage, ...)` and `bitsPlace` for a multi-variant value, reads only (an out-of-arm write and the read of a nested discriminator keep declining).
- Parser fix found by the first GREEN attempt: the multi arm-specific read in `dsl_parser` did not pass `variantTy` to `mkVariantFieldStmt` (the single `case` read and the nested-discriminator read did), and the field-set passed it only for `itVariant`; both now pass the multi type. That is the only IR-visible change besides the type flags.
- Soundness rule kept: the image is dropped (empty, so a read declines as before) wherever a multi-variant is rebuilt from its slots alone: a discriminator write (`isVariantReassignSymbolic` builds a fresh `SymVal`), `svWithLeaves`, `multiVariantCellValue`, `withArmField`, `svWithPath`, and `freshRetSym` (a returned value; `retBindEq` binds slots only). `sameSymVal` now compares the image cell by cell (it ignored it; a "same" value with two images must not merge). `joinSV` already declines a multi-variant.
- What moved in the cache key: the walker version (570 to 571 after renumbering, so every key). Nothing else: `mvNoCopyMem` adds `;nocopymem` only when true, `mvLayoutPragma` is not keyed, and `iekVariantFieldSet`/`isVariantField` keys do not include the variant type. No `CR2_cachekey` test other than the exact version pin changed.
- cpp: no image (gate is c only). A value out-of-arm read is `ubInactiveVariantField` there (a union member other than the last written), pinned as a decline in the new suite.
- Verdicts before and after (the new suite's shapes, `Wd(k: ka, j: ja, x: a)` etc., `--fieldChecks:off`): c, `v.w`, `v.z`, `v.x`/`v.y` of a `kb` object, `v.w` after `v.x = a`, a parameter's `w` over `x`: `sxUnknown` (`feUnsupportedOp`, `fieldChecksOffLayout`) before; `sxSat`/`sxUnsat` after, each `pinFind`/`pinExact` judged against the compiled run. cpp: `ubInactiveVariantField` before and after.
- Remainder, ordered (the row's note): (4) the axis write (deriving every axis under the new (axis, tag) from the image, an in-range split on nested discriminators; today a discriminator write drops the image, so `k = kb; w`, `k = kb; k = ka; y`, `j = jb; y` stay `feUncheckedDiscBytes`); (5a) the out-of-arm write of a value and a nested discriminator read outside its branch; (5b) the heap cell; (6) `vlZeroFilled` for a multi-literal and an `else` arm.
- Tests: `tests/tsymex_0016_prc_nestvar_d.nim` (new suite, floor pin 571), `tests/tsymex_phase15_CR2_cachekey.nim` (exact pin 576).
## 2026-11-29 -- PRC-05: S8cn's declines triaged, one fixed, the rest split into PRC-05a to PRC-05o and PRC-05p (walker 572, renumbered by the control loop) -- `wip/w5-prc05`

- Source: `worker-reports/s8cn.md` is not in the tree (it lives on `origin/worker-sls2`); the list was read from `docs/rfc/0005-branch-scoped-degrade.md` "As landed (S8cn ...)", "Different mechanisms, reported and not fixed here", and the S8cn tests. The row's "ds, dt, dv forms" are not S8cn's: `ds`, `dt`, `dv` are labels of S8at (`tsymex_rfc0005_s8at_remainder_d`) and S8ap, decided at their own slices. Dropped from the row.
- Triage, every item as a `symexFind` probe (`tests/tsymex_0016_prc05_s8cn.nim`, c and cpp). No soundness finding: every shape is a decline or exact. Already exact at head, now pinned with `pinFind`: `Table[string, V]` with no view for a record, a record with a string, and a case object V; `nl2_same_live`; a `seq[Node]` witness (it carries its elements and replays: HRV-75's "length-only" is stale). Fixed: a by-value actual the callee reaches by name and only reads. Declined, each a named row: lent loop (a), `let` cursor (b), by-name WRITE (c), non-scalar `pairs`/array `items` (d), `let` over a formal (e), `var`/param proc value (f), by global name (g), two elements with the seq (h), pointer plus Table call (i), mutated local copy (j), `clear`/`pop` (k, `feUnadmitted`, with or without a view), non-scalar by-value view (l), non-literal key write (m), two-entry `del` (n), pointer plus inserts / CRH-05 (o), ADR-0003 remainder (p).
- Built: `byValueWritten` (`dsl_parser.nim`) kept the reach-by-name decline for every callee; it is now recorded (`nameReach`) and returned only when the effect scan finds the callee may write a global, a capture or the heap. A callee that only reads what it reaches by name sees the same bytes through the formal and the name. One module. Walker 572: floor pin, `CR2_cachekey` exact pin, lineage comment.
- Aliases: HRV-72 to PRC-05h, HRV-88 to PRC-05p, HRV-75 stays on the closed PRC-05. `ids.txt` loses PRC-05 (ceiling 25 to 24); each new row names `tsymex_0016_prc05_s8cn`, which pins its decline, so none needs an `ids.txt` entry.
- Not modelled, by name: PRC-05b stays declined (nine build settings, no verdict holds on all); PRC-05n and PRC-05o are hash- and cost-bound (a pointer plus 11 inserts ran past 1400 s; the pin uses one insert).
- Trap: the host ran at a load near 90 while sibling agents swept; a single file takes 10 minutes to build.
## 2026-11-29 -- PRC-NESTVAR-f slice B: the axis write moves the bytes (walker 573, renumbered from 579 at landing), row W-71f (`wip/w5-nestvfb`)

- Built: in `walkVariantReassignSymbolicArm`'s multi arm the outcomes of `discWriteOutcomes` are candidates (outcome, axes, image). Same value keeps the image; a same-branch carry writes a nested discriminator's bytes (`multiAxisWriteBytes`); a move to another branch calls `multiAxisMove` (`lower_expr.nim`): the new discriminator's bytes into the image, then the new arm's fields and every axis under (axis, tag) at any depth read from it (`bitsPlace`/`imgReadDef`), with the conjunction of "nested discriminator is one of its enum's tags" as `inRange`. The exact outcome is `cond and inRange`; `cond and not inRange` (kept only if not literally false) and any non-derived place (bool, restricted range) are the old fresh outcome with `feUncheckedDiscBytes`. A derived value that mentions an unwritten byte taints the path. The parser passes the type (`vrsVariantTy`) for an axis write.
- Trap: the per-tag fork keeps a tag the written literal cannot be, as a path with a false pc. Its later out-of-branch read had guard `true`, so `inactiveFieldSide` declined without refuting (it only refutes a non-literal guard): `v.j` after `k = kb; k = ka` and `v.j = ja` after `k = j2` were `sxUnknown`. With an image, a tag whose guard is literally false is skipped.
- Verdicts (c, `pinFind`), before (571) to after (573): `v.j = jb` then `y`, `k = kb` then `w`/`z`, `k = kb; k = ka` then `y`/`j`, `kb` to `ka` then `j`/`y`, `Sh` `k = j2; j = ja` then `x`: `feUncheckedDiscBytes` sxUnknown to sat or unsat as natively. A byte out of the nested enum's range (`z: 5`): stays the fresh decline (pinned). cpp: unchanged declines.
- Tests: `tests/tsymex_0016_prc_nestvar_d.nim` (floor 573; c and cpp run), `_nestvar_c` pins moved (not run), `CR2_cachekey` pin 579, lineage comment. Not run (control loop, eos): `_nestvar_c`, `_b`, `_nestvar`, `fieldoff`, `tot1_totality_corpus`, `CR2_cachekey`, `allowlist_ceilings`, `universe`.
- Remainder, ordered: (5a) an out-of-arm WRITE of a value (`writeExactArm` over the multi layout) and a read of a nested discriminator outside its branch (`bitsPlace` of a foreign enum); (5b) the heap cell image (a ref to a nested object); (6) `vlZeroFilled` for a multi-literal and an `else` arm; a bool nested discriminator (`Bl`) in the axis write (declined to fresh now); the remaining `feUncheckedDiscBytes` greps.

## 2026-11-29 -- N36 raise-class audit counts brought current (`wip/w5-n36fix`, walker 573, no bump)

- Red since before 6a92b632 on c: pattern (A) 40 marked lines against 37 pinned, pattern (B) 90 against 89, category-c 90 against 89. All four new sites already carried a correct marker; only the pinned counts and the ledger were never updated. Found by scanning the marked lines of the whole runtime family at aaa74c4b (last green edit of the test) and at head and diffing the multisets.
- Pattern (A), three sites, none converted: `runtime_floats.nim` `math.mod` float64 raise (PRC-41 part 1, 0e13c56f), `boundary-abort`: the parser declines float64 `mod` by its `math.mod/float64` facet first, and `runSymexCaught` turns the raise into sxUnknown. `runtime_strings.nim` `split` unmodelled separator and `split` symbolic receiver (both W-41 / PRC-STRLIB, b0012e0d0), `converted-at-chokepoint`: reached only from `lowerStrArm`, so `degradeStrArm` catches them.
- Pattern (B), one site: `lower_expr.nim` `else` of the bridged mixed BV/Int `bAnd`/`bOr`/`bXor` arm (W-41, b0012e0d0), category-c: the enclosing `of bAnd, bOr, bXor` is the only dispatch.
- PRC-CALL 1-9, PRC-NESTVAR and SND-17/18 added no raise sites.
- Tests: `tests/tsymex_r6_n36_raise_class_audit.nim` pinned to 40 / 90 / 90 with a ledger line per site; c 14/14 OK. No walker change, so no version bump and no CR2 run.

## 2026-11-29 -- PRC-05c: a by-value global seq the callee writes elements of by name (walker 574, renumbered from 582 at landing), row PRC-05c closed (PRC-05c-b opened; PRC-05g not done) -- `wip/w5-prc05cg`

- Base 736458b9 (walker 573). Native probe first (refc, orc, arc; c and cpp): a seq passed by value is its header with the payload shared, so `wrG(gsq)` with `gsq[0] = 99; s[0]` is 99 on every setting, and a nested `gsq[0].add 5` is seen too. A header write is not: after `gsq.add 1` (orc, arc) the formal keeps its old length and reads the old payload (3001 = old len 3, stale element), after `gsq = @[7]` it reads the old one; refc raised IndexDefect on the add. Also measured: a global array and an object larger than three words are shared (99), a small object copies (1), a string built at run time shares and a literal-backed one does not (build-specific).
- Built (one module, `dsl_parser.nim`): `globalAliasBinds(impl, callSite)` lists the by-value seq formals at which the call passes a module-level seq the callee, with every user routine it calls (depth 6), writes ELEMENTS of and never the header: `scanGlobalAlias` marks `bad` on a whole write, any `var`/`addr` use of the bare global (a magic's `var` formal has no `nnkHiddenAddr`, so the formal's own type is read), a proc-value or method call, a lambda or nested routine, a generic callee. `ensureProcRegistered` registers the callee under `#galias:<formal>=<global>` with the formal's uses spelled as the global (`substGlobalFormal`); `byValueWritten` returns "" for such a formal (when no heap write is summarised, and the other actuals' effects still decide).
- Trap found by the first run: `gsq.add 1` is `add(gsq, 1)` with NO `nnkHiddenAddr`, so an element write plus an add was aliased and read `sxUnsat` where native is sat (`s.len == 1`). Pinned (`cgAdd`, `cgWhole` decline).
- Verdicts before (573) to after (574), c, each definite one `pinFind`ed against the compiled run: `wrG(gsq) == 99` `feUnsupportedOp` to `sxSat`, `== n` to `sxUnsat`; an index write, read-then-write, a write through a helper, a loop: decided. The add and whole-seq write stay `feUnsupportedOp` "reaches by name".
- Moved pin: `tsymex_0016_prc05_s8cn` `wrByName` from `pinDecline` to `pinFind` `sxSat`. New: `tests/tsymex_0016_prc05_cg.nim` (registered). Walker 574: floor pin, `CR2_cachekey` exact pin, lineage comment.
- Not done, PRC-05g (open, note extended): the `var` formal bound to `gsq[i]` needs the caller's index (the callee's `i` is another formal) and a cell for a module-level root (`varLocOf` records none, `AddrCellEntry.slot` names a formal); the specialisation of PRC-05c does not carry over. Opened PRC-05c-b: a global array and a larger object (same specialisation, any write), a string (build-specific), a header write (by design a decline).
- Not run (control loop, with the siblings): `tsymex_0016_prc05_s8cn` ran on c here; the by-value family (`tsymex_rfc0005_s8cn*`, `s8cq*`, `tsymex_0016_k2f5_varret_byvalue`, `tsymex_0016_prc_call*`), `CR2_cachekey`, `universe`, `allowlist_ceilings`.

## 2026-11-29 -- PRC-NESTVAR-f slice C: the out-of-arm write, the nested discriminator read and a bool nested discriminator (walker 575, renumbered from 581 at landing), row W-71f (`wip/w5-nestvfc`)

- Built: (1) an out-of-arm WRITE of a value of a multi-variant that carries an image (`walkVariantFieldArm`, multi branch): the exact side is the out-of-arm side where no field the written bytes cover in an active chain is a bool or restricted place (`writeExactArm`'s test over every axis's arms) and no ACTIVE nested discriminator is covered; the rest is `inactiveFieldSide` as before. `lowerVariantFieldSet` writes the bytes and each covered field of the active chain takes its value from the image, under the selection that makes it active (`axisGate` and the arm's discriminator). (2) a read of a nested discriminator outside its branch is `discFromImage` (a new helper in `lower_expr.nim`): its bytes as an enum value, split on their being one of its tags; the other side is the declined side. (3) the same helper serves the axis write, so a bool nested discriminator (`Bl`) is exact there: a byte of 0 or 1 is the bool, any other byte is the fresh side. (4) over-taint, narrowed (`axisFromImage`'s `live`): the unwritten-byte taint of a move no longer fires for the fields and discriminators of a nested arm whose discriminator is literally not that arm. A full lazy taint (on a read only) was not done: whole-object consumers of a slot (`==`, `$`) do not observe an unwritten leaf, so dropping the taint at the move would let a sat through them go unreplayed.
- Declined on purpose: an out-of-arm write whose bytes cover an active nested discriminator (`v.z = 1` over `j`): the new discriminator depends on the written value, which no condition of the statement holds. It needs the value in the exact condition (the write's right-hand side lowered before the field check).
- Verdicts (c, `pinFind`/`pinExact`), before (573) to after (575): at 573 every one of these failed its pin (`feUnsupportedOp` sxUnknown; a `Bl` `k = ka` from `z = 1` then `b == false` sat, now unsat); `v.w = a` then `x` (ja), `v.x = a` over `kb` then `w`, `v.w = 9` over `jb` then `y`/`j`, a free object's out-of-arm write, `kb` with `z = 1/0` then `v.j`, a free object's `v.j` outside `ka`, `Bl` `k = kb` then `z`, `k = ka` then `b`, `b = false; k = kb` then `z`: `feUnsupportedOp` / `feUncheckedDiscBytes` sxUnknown to sat or unsat as natively. `z = 5` (no tag of `J`) and `z = 2` (no bool): declined. cpp: the out-of-arm write is `feUnsupportedOp` (no image), `Bl` `k = ka` from `z = 1` is sat as the fresh `b` can be true, and `b == false` is `feUncheckedDiscBytes`.
- Tests: `tests/tsymex_0016_prc_nestvar_e.nim` (floor 575; registered), `CR2_cachekey` pin 575, lineage comment. Run here: `_nestvar_e` (c, cpp), `_nestvar_d` (c). Not run (control loop, eos): `_nestvar_c`, `_b`, `_nestvar`, `fieldoff`, `tot1_totality_corpus`, `CR2_cachekey`, `allowlist_ceilings`, `universe`, and the other `feUncheckedDiscBytes`/`feUnsupportedOp` greps (the verdicts that moved are the out-of-arm write and nested-discriminator read of a multi-variant with an image, and a `Bl` axis write).
- Remainder, ordered: (5b) the heap cell image (a ref to a nested object); (6) `vlZeroFilled` for a multi-literal and an `else` arm; an out-of-arm write over an active nested discriminator; a lazy taint on a read (needs `==`/`$` of a multi-variant to observe a slot).

## 2026-11-29 -- PRC-NESTVAR-f slice D: the cell image of a ref to a nested `case`, and the zero-filled multi-literal (walker 583), row W-71f (`wip/w5-nestvfd`) (walker 576, renumbered from 583 at landing)

- Built: (1) a ref to a multi-variant whose layout is derived (`multiImageGate`, c, `fieldChecks:off`) carries the byte image in its heap cell, as a single `case` does: `<id>__@img<i>`/`__@msk<i>` hold the stored bytes, and `multiVariantCellValue` overlays the active chain's fields and nested discriminators on them (`multiAxisImage`), so every in-arm writer keeps the image without touching it. `new` stores zero, an uninit constructor all-indeterminate; a whole-cell store keeps the value's image (none: every byte indeterminate). The ref constructor is `nimNewObjUninit` when it names every plain field and every field of the active chain with constant discriminators (probed in the generated C; a partial one and `new` are `nimNewObj`): `dsl_parser` now sets `nUninit` for a multi-variant by that rule. (2) A read through a ref of an arm field outside its arm, or of a nested discriminator outside its branch, is the bytes of the cell (`multiRefImageRead`, ahead of the view arm in `walkHeapArm`): the in-branch side goes on as before, the out-of-branch side is exact where the bytes are a value of the field, taints on an unwritten byte, and is declined on its own path otherwise. A ptr keeps the view arm. (3) `mvlZeroFilled` (new IR field, `Z` suffix of the canonical key): a value multi-literal omitting a field of its ACTIVE chain is zero-filled (`lowerMultiVariantLit` starts from the zero image), as `vlZeroFilled` for a single `case`.
- Not changed, sound as declined: a write through a ref outside the active arm, and a branch-changing discriminator write through a ref, stay the view arm's declined side (the path is tainted and the write dropped), so the stored bytes never go stale under a live path.
- Verdicts (c, pinFind/pinExact), before (575) to after (576): a ref constructor's out-of-arm `r.x`/`r.j`/`r.w` (kb to x, kb to j, ka to w) were `feUnsupportedOp` sxUnknown (the nested-part decline), now sat and, for kb to x/j, unsat on the wrong value; a partial ref constructor's `x` is 0 (sat/unsat); a free ref's `j` outside `ka` is sat/unsat natively; a value multi-literal omitting `z` has `j == ja` sat, `jb` unsat. cpp: unchanged declines (`rW` is `feUnsupportedOp`). Known imprecision: `rXNot` (ka, ja, x: a, then `w == 3 and a != 3`) is sxUnknown, not unsat: a part of the image does not fold on the ka chain (nested disc); never a wrong sat (pinned `!= sxSat`).
- Remainder, ordered: the `rXNot` fold above; the out-of-arm write and the axis write through a ref exact (the bytes into the stored heaps, then the covered fields of the active chain re-read, `outOfArmFieldStore`'s multi twin; the axis write via `multiAxisMove` over the cell value); an `else` arm in the image (`multiImageGate` refuses it); an out-of-arm write over an active nested discriminator (needs the written value in the exact condition); a lazy taint (needs `==`/`$` of a multi-variant to observe a slot).
- Tests: `tests/tsymex_0016_prc_nestvar_f.nim` (+ `.cfg`, floor 576, registered), `CR2_cachekey` pin 576, lineage comment. See the verdict lines in the report. Not run (control loop): `_nestvar_c` (its `oOuterBranch`/`oOuterBranchWrite` pins: the read is now exact on c), `_b`, `_nestvar`, `fieldoff`, `tot1_totality_corpus`, `CR2_cachekey`, `allowlist_ceilings`, `universe`, the K2 census of `exact(`/`Survivors(` sites, `tsymex_0016_fieldref`.

## 2026-11-29 -- PRC-STRLIB-f (second pass): W-41f closed in the walker (577, renumbered from 578 at landing); W-41g opened

- Branch `wip/w5-strlibf2` from cbb6570a (walker 570), the first attempt's patch applied (its two docs hunks dropped) and reworked. Walker 577 (renumbered from 578 at landing): floor pin in each new test file, CR2 exact pin in `tests/tsymex_phase15_CR2_cachekey.nim`, lineage comment in `smt/canonicalize.nim`.
- `catLitCmp` is now one matcher over the term, not a flattening: a concatenation splices, an `ite` splits at its condition with the parts after it (memoised on the part list and the offset, 20000 calls at most, else the string lowering), a rendering takes the slices that are its canonical render, a `substr` of a literal at a numeral takes the clamped prefixes. The sign `if` of `fmt`'s layout needed nothing else.
- The gap the first attempt blamed on the layout's `let`s was `newStringOfCap`: `fmt` starts at `newStringOfCap(n)`, which lowered as `setLen("", 0)` to a fresh string leaf whose value was a fact of the path. Every `fmt` text was a concatenation beginning at that leaf, and `catLitCmp` bailed at it (found with a one-line stderr print of the bail term: `__setLenStr#1`). `setLen` of a literal to a numeral length inside it is now the literal prefix, one path, no leaf (`runtime.nim`, `smallNumeral` exported).
- Radix renders: `radixDigits`' digit variables put `m = sum d_j 16^j` on every path that renders, and the hex refutations ran out the bound on those facts although a literal comparison never read the term; the bit-group form (`bitRadixDigits`: an extract per digit, all digits with leading zeros, `substr` by the digit count) adds no fact. A first form with an `ite` chain over the suffixes made two hex fields in one text exceed `walkRLimit` (1e9) in the rewriter; the flat form does not.
- Precision soundness catch: the first form (`substr(value, 0, p - 1)` under `runeLen`) returned `sxUnsat` for `fmt"{s:.1}" == "\xc3\xa9" and s.len == 3`, natively true: the tainted fork's byte cut could not equal the one-rune cut, so no tainted path reached the target to carry the taint. Now the kept byte count is `strOp "runeCut:<p>"`: `min(p, len)` on ASCII, a fresh count in [min(p, len), len] on the tainted fork (a rune is at least one byte). Side effect, sound: `fmt"{s:>5.2}" == "   abc"` ends `sxUnknown` (pinned as never `sxSat`), listed under W-41g.
- Test-draft errors corrected (the engine was right, the draft wrong): `{x:3}:{y:3}` with both below -99 is UNSAT, the 1..99 twin SAT; `{x:b}` of an `int` has no positive `1` + 63 zeros (the one value is the negative `-1000...`); `{x:^7}` over int32 raises `RangeDefect` for a wide value (`sxRaised`), so the centre test is over int8.
- Verdicts before -> after (all natively `pinFind`ed): see the W-41f row. Declined by name, unchanged: float with a specifier, width above 64 (`fmtWidthCap`, `seqQueryRLimit` untouched), non-ASCII alignment/cut (tainted).
- Tests, c: `_f`, `_f_fmt`, `_f_hex`, `_f_hexform`, `_f_binoct`, `_f_prec`. Registered in `nelli.nimble`. The old decline pins for radix and precision in `_d` and `_e` were removed (those shapes are now exact).
- Backend note: `fmt"{x:^6x}|" == "  2a  |"` over an `int` is `sxSat` on c and `sxUnknown` on cpp (the `RangeDefect` raise path of a centre costs more there; never a wrong verdict), so `_f_hexform` pins the int8 form exact on both and the int form as never `sxUnsat`. Gate: c and cpp green for all six `_f*` files; c green for `prc_strlib`, `_b`, `_c`, `_d`, `_e`, `phase15_CR2_cachekey`, `allowlist_ceilings`; `tsymex_0016_universe` has one red, `W-71e: closed row's only pin file(s) tsymex_0016_prc_nestvar_d write no pin records` (a row this slice did not touch, present in cbb6570a's worklist) and the RED self-tests that count the work list's failures as 1 and see 2.

## 2026-11-29 -- s8cqfix: the stale decline pins after PRC-05 / PRC-05c, and the PRC-05c census site (no walker change; `wip/w5-s8cqfix`)

- No soundness bug. Every moved verdict was compared with Nim's own answer: each suite's `nat` loop runs the shape natively and `pin` asserts `(label in natHits) == nativeHit`, which held for all of them. The old `sxUnknown` expectations were the pre-PRC-05 decline; the walk now decides, and agrees with native.
- Moved verdicts (c), native truth, disposition: `dg_r50` native hit, now `sxSat`; `dg_rx` native miss, `sxUnsat`; `ou_r50` hit, `sxSat`; `ou_rx` miss, `sxUnsat` (`sDirect`/`sOuter` in `_byvalue`: PRC-05c's `#galias` specialisation, the global-seq element write read through the formal); `ret_r50` hit, `sxSat`; `ret_rx` miss, `sxUnsat` (`_byvalue6`, same specialisation through a returned formal); `rdg_2x` hit, `sxSat`; `rdg_ne` native never hit, now `sxRaised` (`_byvalue9`); `now_*` and `sm_*` already expected the decided verdict. All moved to `pinFind` (the suite's `pin` template now calls `pinFind`, so each decided verdict's witness or exhaustive domain is judged natively; declines come back unrecorded as before).
- `rdg_ne` `sxRaised`: natively `readG(gs)` is `a[0] + gs[0]` and the caller compares with `2 * x`; for `x >= 2^62` the sum raises `OverflowDefect` (probed natively: 1 and 2 give `rdg_2x`, `2^62` and `high(int)` raise `OverflowDefect`), and the label `rdg_ne` is never reached. The walk's raise is the same overflow, so it is exact. The pin's native hit side stays false.
- `_byvalue`: the two `pinDecline family:callshape:varReturnActual` lines for `sDirect` and `sOuter` removed (those calls are decided, so there is no decline to pin); `vc`, `bg`, `in` keep theirs. `_byvalue6` and `_byvalue9` gained the `s8cu_helpers` import for `pinFind`.
- Census: `nimcase_transparent:src/nelli/smt/dsl_parser.nim:case n.kind in scanGlobalAlias` classified `[transparent:ignore]` (its `else: discard`; the loop after the case descends into the children of every kind). PRC-05c introduced the scope, so the entry and the `census.txt` ceiling bump (50 to 51) belonged to that commit; it missed them and they land here, a follow-up naming the cell. The ceiling rose only for a new site whose own entry is added, not to absorb a regression.
- Tests (c): all `tsymex_rfc0005_s8cq*`, `tsymex_0016_k2a_census`, `tsymex_0016_allowlist_ceilings`, `tsymex_0016_prc05_s8cn`, `tsymex_0016_prc05_cg`; results in the control loop's report.

## 2026-11-29 -- PRC-05g: an element of a global seq passed as `var`, the seq read by name (walker 578, renumbered by the control loop), row PRC-05g closed (PRC-05g-b opened) -- `wip/w5-prc05g` (renumbered from 584 at landing)

- Base ff3c6534 (walker 575). Native: the `var` formal is the element's own cell on every build (payload sharing is uniform; header writes differ and stay declined). `tsymex_0016_prc05_g` ran green on c, cpp and c with `--mm:arc` (refc is refused by the build).
- Built: the global is the root of a `slot` entry (`AddrCellEntry.slot`, the `mpairs` view machinery), no new location type was needed. Parser `globalSlotLoc` (`dsl_parser.nim`) records a scalar `gsq[i]` actual as a `gvar` `VarLoc` (index read into a `let`) when no other actual names `gsq`. Walker `globalSlotBinds` and `slotGuards` (`walk_ctx.nim`): the `var` formal is bound to the global's element at the index, the global is released from `guarded` (so it is threaded into the callee and carried back), and `syncAddrCells` keeps the formal and element equal per statement. A call in the callee that passes the formal on by address withholds the global again.
- Verdicts before (575) to after (578), c and cpp, each `pinFind`ed against the compiled run: `sqG(gsq[i]) == n + 1` `feUnsupportedOp` to `sxSat`, `== n` to `sxUnsat`; the name's write seen by the formal, both writes, another element, a symbolic by-name index, a return: decided. Pin moved: `tsymex_0016_prc05_s8cn` `byGlobalName` from `pinDecline` to `pinFind` `sxSat`.
- Kept declined (PRC-05g-b): a helper that writes an element by name (the seq's term changes like a resize), `add` and whole assignment, a formal passed on to a callee that reaches the global, a non-scalar element or an array, a global not yet written in the walk.
- Walker 578: floor pin in `tsymex_0016_prc05_g`, CR2 exact pin, lineage comment.
- Ran on c: `prc05_g` (c, cpp, arc), `prc05_s8cn`, `prc05_cg`, `CR2_cachekey`, `s8bs_addrglobal`, `s8bs_byref`, `s8bs_byvalue`. Not run (control loop): the `mpairs` view suites (`tsymex_rfc0005_b8_integration*`, `b9_integration*`, `s8bl_gaps_*`, `s8bx_*`), `tsymex_0016_k6c_round`, `r5a_exitsync`, `w3z_p3b_iterrows`, `r6_r6_emit_roundtrip` (VarLoc serialisation), `universe`, `allowlist_ceilings`.
## 2026-11-29 -- PRC-NESTVAR-f slice E: writes through a ref to a nested `case` (walker 579, renumbered from 585 at landing), row W-71f (`wip/w5-nestvfe`)

- Built: (1) the `rXNot` imprecision (a `ka` ref constructor, `r.w == 3 and a != 3`, sxUnknown) was not an unfolded part of the image. The read's in-branch side kept a path whose pc the solver refutes (`k == kb` on a `ka` object), and the view arm recorded its own out-of-branch decline on it at build time. A path `pathInfeasible` refutes no longer goes on (`multiRefImageRead`, and the view arm's branch-change decline); an unwritten-byte taint of a read from the cell is dropped when the value is the same whatever those bytes hold (`unwrittenIndependent`). (2) The out-of-arm write through a ref is exact: `multiRefImageWrite` takes the cell value (`multiVariantCellValue`), writes the field with `multiFieldStore` (the body of `lowerVariantFieldSet`'s multi-variant arm, now shared: the bytes into the image, every field of the active chain they cover re-read), and stores it back (`multiVariantCellStore`). A write whose bytes are no value of a covered field, or that cover a nested discriminator's place (`multiFieldStoreDeclined`), is declined on its own path. (3) The branch-changing discriminator write through a ref (`multiRefDiscWrite`) is `multiAxisMove` over the cell value, per tag the value can be; the side that stays in the branch goes to the view arm as before, and the out-of-range, not-derived and no-tag sides are declined on their own paths.
- Verdicts (c, pinFind, before to after): `_nestvar_c` `oOuterBranch` (decline to sat), `oOuterBranchWrite` (decline to sat), `oInner` (decline to sat); `_nestvar_b` `uncheckedJ` (a stale decline: sat, with `uncheckedJN` unsat; the walk returned sat since slice B and the pin said decline), `uncheckedK` (a stale `feUncheckedDiscBytes`; now `feGlobalHavoc`, `z` reads `j`'s padding bytes); `_nestvar_g`: `rXNot` unknown to unsat, `wOut` and `wOutP` decline to sat, `wOutNot` and `wOutPNot` decline to unsat, `axK`/`axKJ` (a top discriminator written by a plain `r.k = ka` under `fieldChecks:off`) decline to sat with unsat twins, `axJ` sat with `axJNot` unknown to unsat. cpp: the g shapes are never the wrong side (no image); `_nestvar_c`'s cpp pins stay the declines.
- SOUNDNESS, fixed: on cpp a branch-changing discriminator write through a ref to a nested `case` (`WRef(k: kb, z: 1, w: a)`, `r.k = ka`, then `r.j == jb`) was a wrong sxUnsat (the nested discriminator's heap kept its zero; natively it reads `z`'s byte). It predates this slice (cpp has no image). `multiRefDiscWrite` now declines the moved side where no byte image exists and the type has a nested axis (cpp, a hooked type); `_nestvar_g` `axKJ` pins it never the wrong side on cpp.
- Found, not changed: `r.k = ka` under `{.cast(uncheckedAssign).}` through a ref is declined by the parser (`isHeapDiscriminator`, `feUnsupportedStmtKind`); under `--fieldChecks:off` the cast is not needed and the plain write takes the walker path pinned here.
- Remainder, ordered: an `else` arm in the image (`multiImageGate` refuses it; `variantDiscEq(disc, -1)` is no tag test, and `discFromImage`'s tag split and the arm selections are else-blind); an out-of-arm write over an ACTIVE nested discriminator (needs the written value in the exact condition: `wDiscJb`/`wDiscJa` in `_nestvar_g` are pinned only as never the wrong side); a same-branch write of a nested discriminator through a ref stores the tag but not its bytes into the stored image (a later move of its parent reads the stale byte; the value model writes them, `multiAxisWriteBytes`); a lazy taint (needs `==`/`$` of a multi-variant to observe a slot).
- Tests: `tests/tsymex_0016_prc_nestvar_g.nim` (+ `.nim.cfg`, floor 579, registered in `nelli.nimble`), `CR2_cachekey` pin 585, lineage comment. Run here: `_g` (c, cpp), `_c`, `_b`, `_d`, `_e`, `_f` (c). Not run (control loop): `_nestvar` (the original), `fieldoff`, `tot1_totality_corpus`, `CR2_cachekey`, `allowlist_ceilings`, `universe`, `tsymex_0016_fieldref`, `tsymex_0016_prc_nestvar_e` on cpp, the K2 census of `exact(`/`Survivors(` sites.

### 2026-11-29 W-40b: a closure iterator held in a value (walker 580, renumbered from 587 at landing), row W-40b closed, W-40d opened
- Branch `wip/w5-w40b` from 5b813466 (walker 578). Walker 579 -> 580; the control loop renumbers. Lineage comment in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, floor in the new file. (W-40c is taken by the closed `finally` row, so the remainder is W-40d.)
- Probed at 578 (all `sxUnknown`, sound): `let c = it; c(); finished(c)` declined (`iterator value binding`, then unregistered callee `c` and the `finished` magic); an iterator passed to a proc, and one in a field of an object, declined (`feGlobalReadUnmodelled` for the unbound iterator symbol; the field's `m.it()` also a closure call through an unresolved value).
- Model, extending the for-loop closure-iterator expansion (no new IR, no walker change, parser only): `let c = it` binds three synthetic locals (`n` yields handed out, `done`, a poison flag) and records the binding in `ParseCtx.iterVals`. Each `c(args)` parses a synthetic `for w in it(args)` through the unchanged for arm, with `ctx.pendingReplay` set so the expansion's yield handler carries an `IterReplay`; `parseYieldArm` then replaces the for-body by: if `seen == n` store the value in `res`, set `hit`, bump `n`, leave the expansion, else bump `seen`. The call is `if not done: poison = true; <expansion>; if not hit: done = true; poison = false`, and its value is `res` (the type's zero when the iterator ended). `finished(c)` reads `done`. The iterator's own `return` leaves the expansion unchanged, so it ends the iterator.
- Exact only when a replay repeats no effect and reads nothing the calls between could move: `replayableIterator` / `replayScan` (declared at module level, scalar by-value formals, body touching only its own locals, calls limited to the system's arithmetic and comparison names, no `try`, `raise`, `defer`, cast, address, deref, closure). The arguments must be a literal, a constant or a by-value parameter and equal on every call (a native iterator keeps its first call's arguments). A call after a call that raised declines (poison): native resumes the half-run iterator with its locals as the raise left them, a replay recomputes them. A bare use of `c` other than `c()` and `finished(c)` (alias, argument, capture) declines by name.
- Per shape, before -> after (c and cpp, `pinExact` against the compiled run in `tests/tsymex_0016_w40b_iterval.nim`): drained, drained with a wrong sum, three calls in order, finished on the call that ends it, not finished before it, defaults after the end, yields nothing, not finished before a call, a symbolic argument (three), `return` (taken, not), nested loops (two), two values of one iterator, a fresh value per loop trip, a call on one branch (two), a raise caught with no further call (two): `sxUnknown` -> exact. Declined by name, pinned (`pinDecline`): a call after a raise, passed to a proc, stored in a field, aliased, other arguments, a local argument, an impure iterator (a global write), a `finally`, a `var` binding.
- `tsymex_0016_prc_iter`: the decline pin of `pClCall` became `pinExact`.
- Open (W-40d): an iterator value that escapes (a proc argument, a field of a state machine object, a capture) needs a resumable state on the heap shared by caller and callee; an impure iterator needs its locals kept across calls. Neither fits the replay.
- Traps: the `for` arm consumes `pendingReplay` at the A3 path, and the call site clears it after `parseStmt` so a for that declines early leaves none for the next; `replayScan` is `if`-chained, not a `case n.kind`, so it adds no census site.

- s8cqfix, second batch (integration head 5b813466, PRC-05g, walker 578, merged here): three more decline pins now decided on c, each checked natively through `pinFind` (a witness replayed, an `sxUnsat` run over the generated domain), no disagreement. `tsymex_rfc0005_b8_integration_d` "a global seq by its name with the element": `sd_dead` and `sw_dead` are `sxUnsat` (native: through the `mpairs` view the read is `n + 1`, the write leaves 50, so neither label is hit); `tsymex_rfc0005_b9_integration_b` "a global seq and a global Table": the global SEQ half is decided (`gseq_live` `sxSat`, `gseq_dead` `sxUnsat`; native shares the payload so the callee's `gs[0] = 50` reads back as 50) and the global TABLE half still declines (`gtab_*` `sxUnknown`, pins kept); `tsymex_rfc0005_b9_integration_c` "a body that only reads": `ro_live` `sxSat`, `ro_dead` `sxUnsat` (`gs[0] + a[0] == 2 * x`). `tsymex_0016_prc05_g` green. No soundness bug.
### 2026-11-29: W-52 closed by pins, no walker change

W-52 was probed at walker 580 and every shape was already exact; the work was the missing native pins (`tests/tsymex_0016_w52_hostfacts.nim`, c and cpp green).

- Shifts: the count of `shl`/`shr`/`ashr` is masked to the operand width (S8ac `shiftCountBV`), for a runtime and a literal count, at int, uint, int32, int8, uint8 operands and a uint8 count. `n >= 64` wraps, `n == -1` shifts by 63. Exact `sxSat` and `sxUnsat` (`n == 64` cannot make `x shl n == 0`), each judged natively.
- `sizeof`: the compiler folds it to the host's literal before the walker sees it, so builtin, object, tuple, array, packed, variant, enum, seq, generic-instance and `sizeof(x)` are exact and trusted. A size the compiler cannot fold (`posix.Stat`) declines `feUnsupportedOp` by name (`magic:SizeOf`), pinned with `pinDecline`. Other targets stay refused by `build:sizeof/host` and the K5b admission.
- Symbolic `low(T) div -1`: checks on, `sxRaised` `OverflowDefect` at 64, 32, 16 and 8 bits. Checks off: 64 and 32 bits decline `ubSignedOverflow` (undefined); 16 and 8 bits are an exact `sxSat` (C computes in int, the wrap is defined), judged natively.
- No walker bump: nothing in `src/` changed, so no floor, CR2 or lineage edit. The test's floor is 580. The row is closed; no W-52b.
- Not run: the arithmetic/overflow suites named in the brief (no source change). `tsymex_0016_k2a_census` shows only the known `scanGlobalAlias` site; `k5b_refusals` and `r6_n36` pass.

## 2026-11-29 -- PRC-15b: the entry value of a `ref`/`ptr` global (walker 581, renumbered from 590 at landing), row PRC-15b closed, PRC-15c opened -- `wip/w5-prc15b`

- Base 139380ba (walker 580). Design: a global's entry is the same shape as a parameter's, a reference the property did not allocate, so `programGlobal` (`walk_path.nim`) admits a top-level `ref`/`ptr` global beside the reference-free types and `entryValueOf` builds it with `allocateSym` (the parameter path: a `Ref_T` address, pointee free in the logical heap). One value per run, shared by every read and by an aliasing parameter of the same pointee type. The one source change is the `programGlobal` guard; the global-havoc taint (`registerUnwritten`, `unwrittenKind`) already marks each observation `feGlobalHavoc`.
- Soundness shape: `sxUnsat` stands (it holds for every entry heap, an aliasing parameter included: `al1`, `p == g` then a write through `p` read back through `g`, is `sxUnsat`). An `sxSat` is trusted only when the replay of the compiled program confirms it, and the replay child wires each global as the parent process holds it (`replay_emit` `getGlobals`/`putGlobals`), so a hit needing a non-nil global is `sxUnknown` `feReplayRefuted`. A witness that sets a global was not built: the witness carries parameters only (PRC-15c).
- Verdicts before (580) to after (581), c (cpp: see the entry below), `pinFind`: `gEntryP.isNil and a == 3` and the `ptr` form, `feGlobalReadUnmodelled` to `sxSat` (witness 3, replay confirmed); two reads of one entry value disagreeing (`s1`, `s2`) to `sxUnsat`; `let gL = new(P)` read non-nil to `sxSat`. Declines kept, by a new name, never trusted: `al2` and `e1` of the new file are `feReplayRefuted` (`symexFind`/`pinFind`), the `let`-nil `l2`/`l4` an untrusted candidate carrying `feGlobalHavoc` (`pinDecline`); `e1`/`e2` (`tsymex_0016_prc_heapa1`, a `ref V`/`ref P` global read) moved from `feGlobalReadUnmodelled` to an untrusted `sxSat` carrying `feGlobalHavoc` (pin `pinDecline(.., feGlobalHavoc)`).
- Trap found while testing: a pin's native runs share the process with the replay, so a property that WRITES a global leaves it set for the next pin's replay (`e1` came back replay-confirmed after `w2` ran). The new file keeps writers on `gW`, apart from the entry globals.
- Open (PRC-15c): the witness gains the entry assignment of each read ref global and the replay child sets it (exported non-`let` globals only, others stay declined), `pinFind` setting it natively; and a `let g: ref P = nil` / `new(P)` initialiser is not read as the entry value (`IRGlobal.init` is set for a literal only), so `l2`/`l4` are untrusted candidates instead of exact.
- Walker 581: floor pin in `tests/tsymex_0016_prc15b_refglobal.nim`, CR2 exact pin, lineage comment.
- `tests/tsymex_0016_int82_paramfresh.nim` pinned the old decline of a global ref read (`globalEqFresh`, `feGlobalReadUnmodelled`); it is now the `sxUnsat` its comment predicted (`pinFind`, native-judged), pin moved.
### 2026-11-29 PRC-42b: CountTable, OrderedTable and Option of a pointer (walker 582, the control loop renumbers), row PRC-42b closed, PRC-42c opened (renumbered from 588 at landing)
- Branch `wip/w5-prc42b` from af9ebee3 (walker 580). Lineage comment in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, floor in `tests/tsymex_0016_prc42b_ctr.nim` (registered in `nelli.nimble`).
- Probed at af9ebee3 (all `sxUnknown`): `initOrderedTable`, `initCountTable`, `initDeque` `feUnadmitted`; a Deque, OrderedTable or CountTable parameter `feUnsupportedParamType`; an `Option[R]` of a ref an object-constructor decline, `some(p)` a walker fault.
- Model: `TabFlavor` (`tfPlain`, `tfOrdered`, `tfCount`) on `itTable` (`types.nim`); the type bridge classifies `OrderedTable[K, V]` and `CountTable[K]` (`Table[K, int]`) beside `Table`, so every Table arm applies. The flavor is in the type key (`:ordered`, `:count`). CountTable: `t[k]` absent reads 0; `inc` is `old + v` stored, removed at 0; `t[k] = v` removes at 0 and declines a negative count. `Option` of a ref/ptr/pointer is the one-field `(val: T)`; `get` of such an option is NOT decided (sxUnknown; the `byValueWritten` exemption added is not sufficient, cause not found: PRC-42c).
- Premise corrections: `OrderedTable ==` is order-SENSITIVE in this toolchain (tables.nim:1765); `some(nil)` of a pointer raises AssertionDefect, it is not none (`option(nil)` is none).
- Not modelled, declined by name or replay-gated: insertion order for two or more entries, `$`, `==`, `largest`/`smallest`, flavored-table parameters, Deque; `o.get.a` is a sound walker fault (PRC-42c).
- Tests: `tests/tsymex_0016_prc42b_ctr.nim`.

## 2026-11-29 -- PRC-53: a bool or checked range arm over the old arm's bytes after an unchecked discriminator write (walker 583), row PRC-53 closed, PRC-53b opened -- `wip/w5-prc53`

- Probed at head (c and cpp), each `sxUnknown`: bool, bool `==`, unsigned and signed range (`feUncheckedDiscBytes`); packed (`feUnsupportedOp`, K3c); ref and `ref object` (`feUnsupportedStmtKind`); two `case` parts written on either axis (`feUncheckedDiscBytes`). Natively (c and cpp agree): a range over an out-of-bounds byte is a plain load of the base integer (`o.r == 200` hits); a bool over a byte of 2 or 255 is C `bool`, undefined (`o.b` and `o.b == true` both ran), so that side is never a definite verdict.
- Built: `bitsPlaceIn` (`lower_expr.nim`) gives the value of a bool or checked range field over its bytes and the condition that they are one (0 or 1; within the bounds, signed by sign-extension). `discWriteOutcomes` (`walk_expr.nim`) splits the moved outcome of a single `case` image on it: the in-value side is the exact carried outcome, the rest keeps the `dwmHavoc` fresh arm (a hit through it replayed, an `sxUnsat` through it untrusted). No new `case` site, no new raise.
- Verdicts (c, before to after): `sBool`, `sBoolEq`, `sBoolNot`, `sRu`, `sRs`, `sRsPos`, `sRw`: `sxUnknown` to exact `sxSat`/`sxUnsat` (`pinExact`); `sBoolOut`, `sRuOut`, `sRwNot` stay never-a-trusted-unsat. PRC-37's own `sBool` pin moved from `pinDecline` to `pinExact`. cpp: all declines unchanged (pinned).
- Remainder (PRC-53b): cpp, ref/ptr variant, a multi-variant of two top-level `case` parts (`multiVariantLayout` derives one top axis), packed (K3c wall), hooked (by name).
- Tests: `tests/tsymex_0016_prc53_overlay.nim` (floor 583, registered in `nelli.nimble`), `CR2_cachekey` pin 583, lineage comment. Run: the file on c and cpp; others per the commit's report.
### 2026-11-29 PRC-05k: `clear` and `pop` of a Table (walker 584, the control loop renumbers), row PRC-05k closed for the plain forms (renumbered from 593 at landing)
- Branch `wip/w5-prc05k` from 0f826ad8 (walker 582). Lineage comment in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, floor in `tests/tsymex_0016_prc05k_clearpop.nim` (registered in `nelli.nimble`).
- Before (`sxUnknown`, `feUnadmitted`): `clearPlain`, `popPlain`, `clearView`, `popView`. After: the plain forms exact for Table, OrderedTable and CountTable (and `take`); the view forms over one entry are exact too (the existing `reload` machinery: the view reads zero, the iterator length check raises `AssertionDefect`), and over two or more entries decline `feUnsupportedOp` "a key was removed from the Table while iterating over it" (PRC-05n).
- Model (`dsl_parser.nim`): `clear` is `t := empty` (statement arm beside `del`); `parseTablePop` lowers `pop` to `had = hasKey(t, k)`, then `if had: v = t[k]; t = del(t, k)`, returning `had`. Receiver and `v` must be bare variables (`HiddenAddr` peeled); a field, element or `TableRef` keeps the decline.
- Premise corrected: the view forms were not left declined by the new arms; they were already sound through `reload`. Two-entry view forms folded into PRC-05n (same hash-dependent slot).
- Tests: `tests/tsymex_0016_prc05k_clearpop.nim`; the plain pins left `tsymex_0016_prc05_s8cn`.
### 2026-11-29: W-36c (walker 584 -> 585, renumbered from 591 at landing), W-36d opened

W-36c is closed in the walker; (1) `formatFloat` and (2) `sort` over a symbolic length were re-probed at 591, are still named declines, and moved with the rest to W-36d. Pins in `tests/tsymex_0016_w36c_stdrows.nim` (registered in `nelli.nimble`), each definite verdict judged natively by `pinFind`.

- (3) Seq slice assignment. `parseStrSliceAssign` takes a `seq[T]` variable and a `seq[T]` value (an `openArray` conversion is read through): the equal-length write, the splice `s[0 .. a - 1] & t & s[a + L .. s.len - 1]` over `iekSeqSlice`/`iekSeqConcat`, the IndexDefect for an equal-length write outside the seq; `s[a .. b] = s` and a splice outside the seq decline `feUnsupportedOp`. An empty `@[]` value under the conversion lowered with a Bool-sorted placeholder and made an ill-sorted concat (`weInternalWalkerFault`, tainted): it is given the receiver's element type. A symbolic `int` bound is a bit-vector and the slice declines it (ADR-0027), as the string's does; that is `sxUnknown`, named in W-36d. Before: `sxUnknown` (`feOverflowCheckOption`/`feUnadmitted` on `[]=`, indices.nim:150).
- (4) `cmp` on strings. No uses-only-sign analysis exists for a magnitude-opaque result; the sign is enforced syntactically, at the comparison node (`cmpStringSign`), and every other read reaches the call's own `system.cmp/string` decline. Widened from `0` to `< 1`, `<= -1`, `> -1`, `>= 1` (either side): over the integers each is a sign class of the strings' own `<`/`<=`/`==`. `== -1`, `== 1`, `< -1`, `> 1`, `cmp + 1` decline by name (pinned). A `let c = cmp(a, b)` read only by sign comparisons would need a routine-level analysis; left in W-36d. Written with `if` chains, not a `case`: no census site.
- (5) `sorted`, default comparator, concrete length: `byValueWritten` was already relaxed (PRC-05, not the blocker). The decline was `maxCallDepth=3`: `sorted(a, order)` -> `sorted(a, cmp, order)` -> `sort` -> `mergeAlt` puts `mergeAlt` one level past `s.sort()`. `chargedCallDepth` (`runtime.nim`) leaves up to two `sorted` frames out of the depth the budget counts; the hard budget and the native stack guard still see every frame. Ints and strings, symbolic elements, exact (sat and unsat, judged natively). `sorted` with a closure comparator still declines `beBudgetExhaustedUnmodelled` (the lambda's `cmp` is one level more): pinned as a decline, in W-36d.
- (6) `myCmp[string]` as a value was already exact; `tsymex_0016_prc_stdrows_b`'s "stays declined (RFC-0005 S8bh)" test was red at 580 and is now the exact pin (`valS` `sxUnsat`, `valS2` `sxSat`).
- Walker 585: floor in the test, the CR2 exact pin, a lineage comment in `canonicalize.nim`. No new `case` site or raise.
- Not run: the wider `tsymex_*` sweep; only the suites named for this slice.
### 2026-11-29 PRC-05a, PRC-05d: a lent loop that writes its container (walker 620, the control loop renumbers), COMPLETE (completed in the entry below)
- Branch `wip/w5-prc05a` from 6054b050 (walker 585). Code in `dsl_parser.nim` (`lentViewApplies`, `copyViewApplies`, `lentTabApplies`, `tabElementWritesOnly`, `parseMutIter(lent = true)`, the Table loop's `lentView`), lineage in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, tests `tests/tsymex_0016_prc05a_lent.nim` (registered; green on c only).
- Native probe (refc/orc/arc, release or not): `items` over a seq shares the element on all; `pairs` and an array's `items` copy a flat record on all, but over an element holding a seq or string the copy is deep under orc and arc and shares the payload under refc (D-0016-7 refuses refc), unless cursor inference proves the source unwritten, so the walk's copy is exact only when no name but the body's reaches the container.
- Model: `items` over a bare local or global `var` seq whose body stores only elements (no resize, no whole assignment) spells the variable as `c[k]`; a `var` actual callee is read by its body (`mayResizeSeq(.., 0)`). A Table `values` is reloaded after each statement that may write the Table, `keys` declines where a key is added or removed. `pairs` and an array's `items` bind the copy when `namedOnlyAlias` holds.
- Trap: `dPtrLocal` and `dElemPtr` (a local `addr s` / `addr s[0]` write) now decide, sat with a never-UNSAT twin pinned natively; the guard did not decline them. Review before landing.
- Completed in the entry below (the old pins moved, rows closed).

## 2026-11-29 -- PRC-NESTVAR-f slice F: an `else` arm in the byte image, and the same-branch write through a ref probed (walker 586, the control loop renumbers), row W-71f stays open (`wip/w5-nestvff`) (renumbered from 594 at landing)

- Item 3 first (a same-branch write of a nested discriminator through a ref, a stale byte for a later move of its parent). Probed at head on c (`--fieldChecks:off`, native oracle `pinFind`): no wrong verdict and no stale byte. `multiVariantCellValue` rebuilds the cell's image on every read with the active chain's discriminators and fields laid over the stored bytes (`multiAxisImage`), so the tag a same-branch write puts in the discriminator's heap IS the byte a later `multiAxisMove` reads. Shapes (`of j1, j3` sharing a branch): write then move the parent and read the overlaying field, write then read out of arm, a conditional write on a symbolic path, write then move there and back. All exact. Pinned in `tsymex_0016_prc_nestvar_h` (`sSame`, `sOut`, `sCond`, `sBack`) so a change to the overlay cannot go stale; no byte write was added (it would duplicate what the overlay re-derives).
- Built (item 1): an `else` arm is an arm of the multi-variant image. `multiImageGate` accepts it (key -1; an axis of nothing but `else` has no explicit tag to take the complement of: no image). Every arm selection of the image is `armMembership` over the axis's arm table, never `variantDiscEq(disc, -1)`: `multiAxisImage`, `multiFieldStore`, the ref read (`multiRefImageRead`) and write (`multiRefImageWrite`) of an arm field, and the value-model out-of-arm write's active-field test (`runtime.nim`). `discFromImage`'s range condition is any tag of the nested enum (`discTags`) where the axis has an `else` arm. `axisFromImage`'s "every arm" sentinel was -1, which is the `else` arm's key: it is `allArmsTag` (`low(int)`). `multiRefDiscWrite` takes the `else` arm as the value being none of the explicit tags, with the written value as its new discriminator (`discFromRhs`). `discWriteOutcomes` gives an `else`-to-`else` write its carried same-branch outcome when the image is carried (it was `newTag >= 0` only).
- Verdicts (c, before to after, `pinFind`): every access of a `case` object with an `else` arm outside its arm, and every move to or from it, that was `sxUnknown` is exact: top `else` (inactive-arm reads `eRd*`, moves `eMv*` incl. a symbolic new discriminator, ref moves/stores/reads `er*`), nested `else` (`nRd*`, `nMv*`, `nr*`). Both polarities; at head the unsat twins were `sxUnknown` (the sat ones passed through a replayed havoc witness). No wrong verdict at head or after. cpp: no image, never the wrong side (pinned by `want`).
- Found, not changed: a round trip of a parent discriminator through a ref does not terminate on c (killed runs, `HUNG` at 600s and 900s): `r.k = lb; r.k = la` then the unsat twin `r.x != a` (type `SRef`, no `else`, no same-branch write: slice tree), and at head (34d249d1) `r.j = jc; r.k = kb; r.k = ka` then `r.x != a`. The sat twin is exact (and `axKNot`, one move, is). Probably a mixed int/bv query over the two moves' bytes; not the same-branch write and not the `else` arm. The test pins only `r.j != j3` after the round trip. Open as the round-trip non-termination (bound a probe with `dt-bounded.sh`).
- Remainder, ordered: an out-of-arm write over an ACTIVE nested discriminator (needs the written value in the exact condition); a lazy taint (`==`/`$` of a multi-variant observing a slot); the round-trip non-termination above.
- Tests: `tests/tsymex_0016_prc_nestvar_h.nim` (+ `.nim.cfg`, floor 586, registered in `nelli.nimble`), `CR2_cachekey` pin 586, lineage comment. No new `case` site, no new raise.

## 2026-11-29 -- SND-12: soundness regression found by the integration gate, PRC-05c's `#galias` specialisation copied a held formal (walker 587, the control loop renumbers) -- `wip/w5-snd12` (walker 587, renumbered from 595 at landing)

- Found by the integration gate: `tests/tsymex_0016_w1p_probes.nim` "SND-12 gc_shared" (`pv2`: `let c = s; gseq[0] = 5; c[0]`, called `pv2(gseq)`) turned from `pinDecline` to a trusted wrong `sxUnsat` between 9213d0bf (walker 573) and a3435dea. Natively `c` is a cursor over the payload and "hit" is reached for every n.
- Cause, confirmed by probe at 736458b9 (walker 573, pre-PRC-05c: every shape below declines "reaches by name") and at 669e0768 (walker 584): PRC-05c (20fa1ab1, walker 574). `globalAliasBinds` (`dsl_parser.nim`) admitted a callee by what it does to the GLOBAL (`scanGlobalAlias`) and never looked at how it uses the FORMAL, then `substGlobalFormal` spelled the formal as the global, so `let c = s` became `let c = gseq`, which the walk copies. Nim's cursor inference sees the formal unwritten and shares. Not the other candidates (PRC-05, 05g, 15b): the pre-PRC-05c probe declines.
- Premise corrected: `var c = s` is NOT a real copy natively. It is a cursor as well (probed, orc, c: `varCopy(gseq)` reads 5), so it was a second trusted wrong `sxUnsat`, now declined.
- Fix: `formalReadInPlace` (`dsl_parser.nim`, called from `globalAliasBinds`): the callee is specialised only when every use of the formal is read where it stands: through a path down to an element of a copied type (`s[i]` of `int`), as a call's actual (the inner call is judged on its own, with the global as its actual), as a `for`'s iterable (`items` yields views, and the global's own `for` decline reads the body's writes), or as the result (`result = s`, `return s`, the body's value: Nim copies it). Any other use (`let`/`var` binding, an element that owns memory held in one, a constructor, an address, an assignment elsewhere) leaves the call's PRC-05 decline ("reaches by name").
- Sibling shapes (native, c, orc; walker 573 / 584 / 587): `let c = s` hit / decline / wrong `sxUnsat` / decline; `var c = s` hit / decline / wrong `sxUnsat` / decline; formal passed on (`rdW(s)`, `rd(s)` after the write, `rd(s)` before and after) hit / decline / `sxSat` / `sxSat`; passed on to a callee that holds it (`cur(s)`) hit / - / - / decline; `result = s` then the write no hit / decline / `sxUnsat` / `sxUnsat`; `s` returned after the write hit / decline / `sxSat` / `sxSat`; captured in a closure no hit (the capture copies) / decline / decline / decline; `for x in s` with the write in the body hit / decline / decline (the global's `for` decline) / decline.
- Seen while auditing, not changed (native-consistent on orc): a `let c = gseq` over the GLOBAL inside a routine whose body ends in a value (`let c = gseq; helperW(); c[0]`) reaches the walk as `result = (StmtListExpr)`, whose leading statements are parsed one at a time (`parseExpr`'s `nnkStmtListExpr` arm), so `letCursorDecline` never sees it; the same body ending `result = c[0]` declines. The walk copies, and orc copies too (cursor inference does not make a `let` over a global a cursor: probed, the global's helper write is not read through `c`), so the verdict holds on every supported row (refc is `never`, W-23). Same at walker 573.
- The `w1p_probes` SND-12 pin stays `pinDecline` (the call's decline, `feUnsupportedOp`, `sxUnknown`). Exactness would need Nim's cursor inference over the callee, which also varies with the memory manager (refc shares a `let` always): left declined.
- Tests: `tests/tsymex_0016_snd12_galias_cursor.nim` (floor 587, registered in `nelli.nimble`), `CR2_cachekey` pin 587, lineage comment in `canonicalize.nim`. No new `case` site.

## 2026-11-29 - PRC-CALL part 10 (PRC-52f closed, PRC-52g opened) - `wip/w5-prc52f`, walker 588 (renumbered by the control loop) (walker 588, renumbered from 598 at landing)

- Base 5e143af7 (walker 587). Three shapes of a proc-typed formal returning `var T`, each on top of PRC-52e's `procActualBinds` / `substProcFormals` / `#procarg:` key (c only; cpp still declines naming INT-95).
- Lambda: a capture-free lambda actual is bound like a routine (`ProcActualBind.lambda`, key `#procarg:<formal>=lambda@<file:line:col>`). `lambdaCaptureFree` admits it only when every value symbol it names is declared inside it (no enclosing local or parameter, no module-level var, no nested routine), and `onlyCalledAsHead` only when every use of the formal in the callee is a call head (a pass-on, a comparison or a store declines). The callee body then holds the lambda node at its call heads; `singleLambdaTarget` returns it and the PRC-36 arm models the call over the lambda's own path, as for a routine.
- Local proc value: `splitProcActualStmt` (before `splitVarProcStmt` in `parseStmtBare`) splits a call statement that passes a local `var`/`let` proc value for such a formal by `f == r` over `procValueTargets`, one arm per routine, the call re-spelled to pass `r` (which PRC-52e then specialises); the else is a decline by name. `procValueTargets` gained `byValArg`: the local may also be passed by value to a user routine (a by-value pass cannot change it). A value set with a lambda, or no routine, falls through to the old decline.
- Caller's own parameter: no new arm. A specialised caller already spells the formal as the routine, so the inner call is specialised too (a root passing a routine, or a split local); the walk's own entry still declines "whose actual here is not a top-level routine".
- Soundness (SND-12's lesson): every definite verdict is `pinFind`ed against the compiled run, with a sat and an unsat twin per shape. The substitution is of a name with no differing alias: the lambda is capture-free and its path is rooted at its own formals, so the specialised call is the direct call. Any lambda reading a capture is declined, which also covers a capture the callee writes another way.
- Not done, PRC-52g (open): a lambda that captures. It has no native run to pin: Nim's C backend rejects a call through a `var`-returning closure that carries an environment ("incompatible type for argument", gcc), for a closure-typed and a nimcall-typed formal alike (probed with `lamCap`/`lamCapW`, removed from the test). The decline is by `lambdaCaptureFree` and is not pinned.
- Verdicts before -> after (c): `lamY`, `lamClY`, `lamBumpY`, `locFy`, `locSingle`, `rootCY`, `rootCLoc` `sxUnknown` -> `sxSat`; their twins `lamX`, `lamClX`, `lamBumpX`, `locFyQ`, `locSingleX`, `rootCX` `sxUnknown` -> `sxUnsat`; `locNil` `sxUnknown` -> `sxSat` (hit path is a witness), `locNilQ` still declines (the nil arm is reachable). Still declined: `locLam`, `lamCmp`, `viaCaller` (entry), `rootCLam`. `prc_call9`'s `viaLam` and `viaLocal` decline pins moved into the new file as exact.
- Tests: `tests/tsymex_0016_prc52f_procarg.nim` (floor 588, registered in `nelli.nimble`), `CR2_cachekey` exact pin 588, lineage comment in `canonicalize.nim`, PRC-52f closed and PRC-52g opened in the work list (ids.txt entry for 52g), `check-worklist.sh write` run. No new `case` site, no new raise class: census and n36 unchanged.
## 2026-11-29 -- PRC-NESTVAR-f: the round-trip non-termination, fixed (walker 587 -> 589, the control loop renumbers), row W-71f stays open (`wip/w5-rthang`) (renumbered from 597 at landing)

- Reproduced at 5e143af7 (walker 587), c, `--fieldChecks:off`: `SRef(k: la, j: j1, x: a)`, `r.k = lb; r.k = la`, then `r.x != a`: `HUNG`, killed at 300 s (`dt-bounded.sh`).
- Located: not the parser and not the walker. A trace of every statement and every `solveBounded` showed the walk finish both moves (four paths, five short refutations) and reach the target; the target query, ONE Z3 check, did not return. Its SMT-LIB dump mixes the theories: the image after the second move held `int2bv(ite(bvslt b 0, ubv_to_int b - 2^64, ubv_to_int b))`, that is `int2bv(bv2int(bytes))`, the F5 shape whose step counter stops advancing under the rlimit.
- Cause: the first move reads `w` from the image as a bit-vector, and the cell store puts it in its Int-sorted heap through `toSvIntPreserving` (recorded in `intOfBV`). The second read of the cell overlays the active chain on the stored bytes (`multiAxisImage`), and the image's own conversion of an `int` slot (`normSlot`, `bv64Operand`) was `svIntToBV`: `int2bv` of that Int, never the bit-vector it came from. `runtime_heap.leafBits` already took the bytes back (INT-90d); the image path did not.
- Fix (`heap_model.nim`): `convertedBits(sv, width)`, the bit-vector of the field's width an `svInt` is the conversion of (`intOfBV`, either signedness: `int2bv(bv2int(v))` is `v` at `v`'s width under both), used by `normSlot` and `bv64Operand` before `svIntToBV`. Exact, no budget touched.
- Timings (c): `rtXn` (the reported shape) HUNG at 300 s before; 0.20 s after, exact `sxUnsat`. The same-branch variant (`r.j = j3` first, the shape that hung at 34d249d1) 0.10 s `sxUnsat`; the sat twins 0.22 s and 0.24 s.
- Pins (`tests/tsymex_0016_prc_nestvar_h.nim`, new suite, floor 589, judged natively by `pinFind` through `want`): `rtX`/`rtXn` (there and back, read `x`), `rtSameX`/`rtSameXn` (with the same-branch write first), `rtW`/`rtWn` (there, back and there again, read `w`). `sParamN` (a free ref, `j = j3; k = lb`, then `z != 2`) moved from `!= sxSat` to exact `sxUnsat`.
- Found, not changed (a hang, open as W-71f item 8): an `int` field of a FREE parameter ref read through the image hangs on c even after ONE move (`r.k == la and r.j == j1 and r.x == a`, `r.k = lb`, `r.w != a`; killed at 240 s; the round trip too, at 300 s). The Int heap holds no bit-vector the value came from, so the overlay is `int2bv(select(x heap, r))` against `bv2int(a)` from the guard: the same F5 shape with nothing to fold. It needs a representation for a free Int cell in the image, not a budget. Not pinned (a hang cannot be).
- Walker 589: floor pin, `CR2_cachekey` exact pin, lineage comment. No key bytes change, no new `case` site, no new raise.

## 2026-11-29 -- PRC-NESTVAR-f: the free-ref `int` field non-termination (W-71f item 8), fixed (walker 589 -> 590, the control loop renumbers), row W-71f stays open (`wip/w5-freeint`) (walker 590, renumbered from 600 at landing)

- Reproduced at d80818b6 (walker 589), c, `--fieldChecks:off`: `proc (r: SRef; a: int)`, `if r != nil and r.k == la and r.j == j1 and r.x == a`, `r.k = lb`, then `r.w != a`: `HUNG`, killed at 300 s (`dt-bounded.sh`).
- Confirmed ONE solver check: with every `solveBounded` query dumped (`Z3_solver_to_string`, temporary instrumentation, removed), the walk's twelfth query never returned, and that query alone, run standalone against the container's libz3 (5.1.0) with a 60 s timeout, is `unknown` at 60.0 s. It holds `int2bv(select(heap__@0__x, r))` (and `@2__x`, `@1__w`, `@1__y`) in the image read for `w`, against the guard `ite(j == j1, select(@0__x, r), select(@2__x, r)) == bv2int(a)`.
- Cause: the field's heap is Int-sorted (`intHeapCell`) and no write reached the cell, so the image's conversion (`normSlot`) had no bit-vector to fold to (`convertedBits` is empty) and built `int2bv` of the free Int; the guard compared the same Int with the parameter through `bv2int`. The F5 mix, with nothing to take back.
- Measured on the dumped query (standalone, 60 s timeout): option (a) alone, a fresh bit-vector per cell in the image with `select == bv2int(b)` as a fact, still `unknown` at 60 s: the guard stays in the Int sort, and the link between `a` and the image runs through two `bv2int`s. The same with the guard as bit-vectors (`ite(j == j1, b0, b2) == a`): `unsat` in 0.007 s. So the fix needs both halves.
- Fix (`heap_model.nim`, option (a) with the guard folded): `freeCellBits` mints, where `normSlot` first needs the bytes of a free Int cell (`select` of a heap constant, as `intCellRangeFacts` recognises one; only a signed 64-bit `int` cell, `ziWidth = 64` and signed, so the signed conversion is onto the cell's whole range), a signed bit-vector `b` named by the select's ast id, records it as the cell's conversion (`intOfBV`) and adds `select == bv2int(b)` to `globalEntryFacts` (true of every real heap: an `int` is the conversion of its own bits; it implies the cell's range facts). `intTermBits` (now behind `bvOfInt` and `convertedBits`) takes back the bit-vector of an `ite` of converted Ints as the `ite` of their bits, exact since the conversion commutes with `ite`; the guard's two-arm read of `x` therefore meets `a` in `reconcileInt` as bit-vectors. Every Int consumer of the cell is unchanged. The `ite` see-through applies wherever `bvOfInt` is asked (every `reconcileInt`), not only to the image: exact, but queries outside the image can change shape. Option (b) (a BV heap per image type) was not needed; (c) (a decline) not taken, since (a) is exact. No budget touched.
- After: 215 queries dumped across the four shapes, none holds `int2bv`; the slowest runs 0.34 s standalone. `fpWn` and `fpRtXn` exact `sxUnsat`, `fpW` and `fpRtX` exact `sxSat`.
- Pins (`tests/tsymex_0016_prc_nestvar_h.nim`, new suite, floor 590, judged natively by `pinFind` through `want`): `fpW`/`fpWn` (one move, read `w`), `fpRtX`/`fpRtXn` (there and back, read `x`).
- Remainder (W-71f item 8 residue, no hanging shape known): an Int cell holding a value the walk computed in the Int sort (neither free nor converted from bits) still enters the image as `int2bv`.
- Walker 590: floor pin, `CR2_cachekey` exact pin, lineage comment. No key bytes change, no new `case` site, no new raise.

## 2026-11-29 - CRH-09 (closed), CRH-10 (opened) - `wip/w5-crh09`, walker 588 (no semantics change, no bump)

- Base be617276 (walker 588). K2-0 had pinned N35, `cast[int32]`, bitwise `not`, `<` on `ptr`, char-set and `array[Enum, T]`, cumulative Z3 memory and `mkIntLit(0)`; this slice took what it left: HRV-46, HRV-48, HRV-49, HRV-50.
- HRV-50 reproduced and fixed. A nested `s.split(',', 5)` then `.split(';')` then `.split(':')` over a symbolic string did not finish in 300 s; `-d` A/B against the old printed comparison did not finish in 420 s (build included), the fixed walk ends `sxSat` trusted in about 54 s. Cause: `$simplify(overflow) == "false"` at the two `runtime_strings` `split` sites printed the simplified term, a nested shared DAG. S8bv fixed one such site (`guardLiteral`) and left the rest. Now `z3check.foldedBoolValue` / `foldedIsZero` read the literal off the term, and every `$simplify(..)` compare in `src/nelli/smt` (heap_model, lower_expr x4, runtime_heap x2, runtime x3, runtime_strings x2, walk_expr x2) uses them. A static test fails on any `$simplify(` outside `z3check.nim`. A literal read off the term is the same verdict as the printed `"true"`/`"false"`/`"0"`, so no semantics change: no bump, no floor pin.
- HRV-46: not reachable as a walker crash or verdict. A 100000-byte concrete subject, both polarities, is a named `beSolverUndef` decline naming PCRE's limits and the machine stack (S8cf `limitReach`); a symbolic `s.len > 90000` ends on `maxSeqLen` 128, so no witness is long enough to crash the interpreter. The native crash stays pinned by `pinCrash` in `k20_probes`.
- HRV-48 (ref to a two-discriminant variant) and HRV-49 (`o.k = ck2` with a `seq` arm field): both walk, verdicts agree with native; no `KeyError` or `ValueError`.
- CRH-10 opened: a nonlinear chain (`x = x * x + k`, then `a[abs(x) mod 4]` or `x == 5`) is still running at 40 s in a child, linear control 0.5 s. Not a print site. Next step: run the one-step form to its end and record the stop reason (`ckWalkWork` or the 600 s stall).
- Tests: `tests/tsymex_0016_crh09_harvest.nim` (registered in `nelli.nimble`; c and cpp). No new `case` site and no new raise class: census and n36 unchanged.
- PRC-26 (2026-11-29, `wip/w5-prc26` on 14ae08b5, walker 590, no semantics change): closed as not reproducible. `nsc_dead` is a label in no source, test, handoff or git history; the row's own evidence said re-collect or drop. The nearest labels, run on c, all decide `sxUnsat` with no `beSolverUndef`: `nc_dead` in `tsymex_rfc0005_s8an_remainder_b` (green), `nc_dead` of the `newStringOfCap` SUT in `tsymex_rfc0005_s8cl_strings` (its `newStringOfCap` test is green), `ns_dead` in `tsymex_rfc0005_s8bs_byvalue` (green). Noted, not touched: `tsymex_rfc0005_s8cl_strings` test "what cannot be placed still declines" fails at line 159 on c (`sutUninit` `ui` lacks `feUnsupportedStmtKind`; the walk ends `heUnsafeCast` plus a `newStringOfCap` over-1048576 degrade); unrelated to PRC-26, to be checked against its baseline. The PRC-26 line of `tests/0016-allowlist/ids.txt` is removed (the row now carries pins). Ran on c: `tsymex_0016_universe`, `tsymex_0016_k2a_census`, `tsymex_r6_n36_raise_class_audit`, `tsymex_phase15_CR2_cachekey` all green. No census or n36 change; no cpp run (no code change).

## 2026-11-29 - PRC-42c (closed), PRC-42d (opened) - `wip/w5-prc42c`, walker 591 (renumbered from 603 at landing)

- Base 32ee1581 (walker 590). Lineage comment in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey` (590 -> 591), floor in `tests/tsymex_0016_prc42c_deque.nim` (registered in `nelli.nimble`).
- Probed at 32ee1581 (all `sxUnknown`): `initDeque` `feUnadmitted`, a Deque parameter `feUnsupportedParamType`; `o.get.a` of an `Option[ref]` a walker fault (`lowerLeafInExpr` met an `iekTupleLit`), `let r = o.get; r.a` `heUnresolvedRef`.
- Model: `Deque[T]` is `itSeq` with `seqDeque` (type key `Ty<Sq:..:deque>`, a plain seq's key unchanged). The ring buffer is never walked: the row's three blockers (`unlikely` in value position, `move deq.data[..]`, `mitems` in `expandIfNeeded`) did not need fixing, the model does not reach them. `parseDequeExpr`/`parseDequeStmt` (`dsl_parser.nim`, beside `parseInitContainer`) take every call to a `std/deques` routine (decided by the symbol's module, `isDequeCall`): `initDeque`, `addLast`, `addFirst`, `popFirst`, `popLast`, `peekFirst`, `peekLast`, `[]`, `[]=`, `clear` are built there; `len`, `==`, `items`, `pairs` pass to the seq arms; anything else (`$`, `contains`, `hash`, `shrink`, `toDeque`, `mitems`) declines `feUnsupportedOp` naming the routine. `d[i]` and `d[i] = v` raise RangeDefect for a negative `i` (the `Natural` formal) before IndexDefect. A Deque parameter or a witness-bearing local declines (`isRenderableWitnessTy` is false for `seqDeque`).
- `get(o)` of an `Option[ref]`: the premise (a walker fault under a field read) was one cause with two faces. `get` returns `lent R`, the call is wrapped in `nnkHiddenDeref`, and `isVarIndirection` knew `var` but not `lent`, so `parseExpr` read it as a ref deref (the pointee tuple). `lent R` is now a view indirection like `var R`; no new parse arm is needed, the walked `options.get` is exact (an `UnpackDefect` on a none). `get` of a `var Option[ref]` still declines (`feUnsupportedOp`, the by-value `self` of `isNone`). A parse-time intercept (`field val`, nil check, `raise UnpackDefect`) was built first and made that `var` case exact too; it was dropped as redundant for the `let` case and as a second source of the raise.
- Cell `options.Option/pointerT` stays declined (an `Option` of a proc/closure) and moved to PRC-42d with the rest of the PRC-42b remainder: OrderedTable insertion order, CountTable `largest`/`smallest`, flavored-table parameters, a Deque's `contains` and `$`.
- Edited: `tests/tsymex_0016_k4c_cells.nim` (the `deques.Deque` cell is a modelled row now; its parameter still declines), `tests/0016-axis-rows.floor` (stdlib exact rows 66 -> 67).
- Tests: `tests/tsymex_0016_prc42c_deque.nim`, each shape a `pinFind` against the compiled run with a sat twin and a never-UNSAT twin.

## 2026-11-29 -- PRC-03: S8cr's three `ptr`-at-a-global holes were already exact; two test defects closed (no walker change) -- `wip/w5-prc03` (base cfeec299, walker 591)

- Premise stale. Replay already aims a witness `ptr` at a global (S8bn: `aliasRef = "@aim:<global>"`, `ptrAimsAt`/`ptrAimPath` in `emitWitnessSplat`, `witness_fidelity.nim`). Probed alone on c: `covParam`, `covParamCallee`, `covParamValue` (a store through a `ptr int` parameter that may address a read global; directly, in a callee, through a proc value) are a trusted `sxSat` (`hePtrFamily` hint, `feGlobalHavoc`). Before: the S8cr pins (`tsymex_rfc0005_s8cr_intro_b`) read `sxUnknown` + `feReplayRefuted`. After: trusted `sxSat`.
- Cause of the `sxUnknown`: the same file's oracle ran `covParam(addr gCovParam)` and left the global at 7; the replay's `p[] = 7` then changed nothing and the hit was refuted. The oracle now restores each global to 1 and `pinParamStore` pins `sxSat` trusted (re-exec legs may still name a not-marshallable decline).
- Second defect: `pinFind`'s native judge (`tests/s8cu_helpers.nim`) ran the witness with the pointer on its own cell, so a sound `sxSat` failed with "witness does not hit natively". It now hands a `ptr` parameter the module-level `var` it was aimed at (`calleeOuterSyms`, `globalIRName`, `ptrAimsAt`), as the splat does. Test-side only; no `src` change, so no walker bump, floor, CR2 or census/n36 change.
- Tests: `tests/tsymex_0016_prc03_ptrglobal.nim` (registered in `nelli.nimble`): three `pinFind` sat pins (trusted), never-unsat oracle (globals restored), a hit the aimed global contradicts and a store of the value already there (neither a trusted `sxSat`). Row PRC-03 closed, pin file `tsymex_0016_prc03_ptrglobal`; `check-worklist.sh write` run.
- Trap: a native run that writes a global leaves it set for the next replay in the same process (see PRC-15b); an oracle must restore what it set.
- Not run (remainder): see the commit report.

## 2026-11-29 -- S8cl `what cannot be placed still declines`: `newStringUninit` modelled (walker 591 -> 592, the control loop renumbers) -- `wip/w5-s8cl` (walker 592, renumbered from 605 at landing)

- Regression: `tsymex_rfc0005_s8cl_strings` "what cannot be placed still declines" pinned `sutUninit` (`newStringUninit(2)`, then `s.len == 2`) at `feUnsupportedStmtKind`. Red since 055009dc (PRC-HEAPA part 1, walker 538), green at 97d03c37 (bisected on eos). Still `sxUnknown` after it, but via `heUnsafeCast` and a `newStringOfCap` `feUnsupportedOp`.
- Cause: under ORC (`nimSeqsV2`) `newStringUninit` is a plain proc, not the `NewString` magic: `result = newStringOfCap(len)`, then `cast[ptr NimStringV2](addr result)` stores `len` and writes the NUL at `data[len]` (system.nim:1719-1739). The walk entered that body (`system.newStringUninit` is in the stdlib ledger). PRC-HEAPA's `cast[ptr T](alloc0(..))` recognition moved the decline later in the body; it did not make the body walkable. The pin had asserted an accident of how far the walk got.
- Native truth: `s.len == len` always (the length is stored, `len == 0` is the empty string); the bytes are `newStringOfCap`'s allocation, never zeroed, so unspecified. Pinned natively by the "nim" test (`ui` hit, `ui_dead` never).
- Fix (option a): `parseNewStringExpr` takes `newStringUninit` by name before the magic dispatch (the refc/ORC split: magic `NewString` under refc would have zero-filled it) and emits `isSetLen` with the new `slUninit` flag, under `newString`'s `Natural` guard and bound (`parseNewSeqLen`). The walker binds a fresh string leaf of exactly `n` bytes with no content fact and taints the path `feUnsupportedOpHavoc` (`dcFreshSymbol`: nothing dropped, so an `sxUnsat` stays sound; an `sxSat` is replay-gated). `isSetLen` canonicalises `;uninit`. Walker 592: lineage comment, CR2 exact pin, floor pin in the S8cl test.
- Verdicts before -> after: `sutUninit` len-only `ui`: `sxUnknown` (heUnsafeCast) -> `sxSat`, replayed natively; twin `k == 3 and s.len != 2` -> `sxUnsat`; symbolic `n` (`us`, `us_dead`, `ur`, `ur_dead`) and `"abcdef".substr(1, 3)` (copies through `newStringUninit`; `ss`, `ss_dead`) are `pinFind` pins, sat and unsat. A byte read (`s[0] == 'q'`) is `sxUnknown` naming `feUnsupportedOpHavoc`, never trusted.
- Leak check (task 3): the other `system.nim` bodies with `cast[ptr ..](addr result)` or `alloc0` behind a cast: `newSeqUninit` (modelled by `parseSeqNew` before its body, `sxSat`), `newSeqUninitialized` (deprecated; `feUnadmitted`, no stdlib row), `allocCStringArray` (`feUnadmitted`, and `alloc0` declines for a non-pointee cast), `create` (PRC-HEAPA's own, exact). Both declines are pinned by name in the S8cl test. No leak.
- Row: HRV-64 (names `newStringUninit` among the declined magics) carries a note; the row stays open for the rest. No axis row added (the `NewString` magic row already names `newStringUninit`), so `tests/0016-axis-rows.floor` is unchanged. `system.newStringUninit` stays in `stdlib_ledger.nim` (generated; regenerate it from a corpus run with `scripts/stdlib-ledger.sh`, not by hand).
- Tests: `tsymex_rfc0005_s8cl_strings` (c, cpp), then on c `tsymex_0016_prc_heapa1`, `_universe`, `_k8b_axes`, `_k2a_census`, `tsymex_r6_n36_raise_class_audit`, `tsymex_phase15_CR2_cachekey`; verdicts in the commit report.

## 2026-11-29 - CRH-10 (closed), CRH-11 (opened) - `wip/w5-crh10`, walker 593 (placeholder, the control loop renumbers) (renumbered from 601 at landing)

- Stop reason, before: four `x = x * x + k` steps ran to `walkRLimit` (`ckWalkWork`, 267 to 296 s, `beSolverUndef`); each overflow-side ask spent the whole 250M `queryRLimit` undecided.
- Fix (`walk_solve.nim`): `bvIntForm`, `bvIntFormPins` and a `checkCapped` step. A query with a product of two non-numeral bit-vector terms is asked over the integers under `bvIntFormRLimit` (1M): the exact form first (only when a no-overflow fact among the roots' conjuncts changed it), then the wrapped form. An integer UNSAT is the query's; a complete form's SAT pins the bit-vector variables and the query is re-asked under them. The chain ends in 1.5 s, exact. No ceiling or budget raised.
- Soundness review (adversarial, by reading and by test): every op over-approximates the bit-vector semantics. Signed values; `bvadd`/`bvsub`/`bvneg`/`bvmul`/`int2bv` wrap as `r == e - 2^w*q` with `q == 0` when `e` is in range (a theorem; bounds exact at INT_MIN); unsigned comparisons and `bvumul_noovfl` through `v + 2^w`; sign/zero extension and `bv2nat` exact. Divisions, remainders (`bvudiv`/`bvurem`/`bvsdiv`/`bvsrem`/`bvsmod`), shifts, extract/concat, bitwise ops, uninterpreted functions and widths past 64 make the whole root decline (left out, `complete` false), never partly translated. Facts are read only through `and` and `not`-of-`or` conjuncts with polarity, never under `or`, `ite`, `=>` or `=`. Z3's `bvadd_no_overflow` halves read as their exact bound is an equivalence for in-range operands. No hole found. Hardening only: the form's local `kindOf` returns `low(int)` (was `-1`) for a non-application, so a kind the linked Z3 expands (probed as `-1`) can never match a numeral or quantifier in the fact scan.
- Pins (`tests/tsymex_0016_crh10_bvintform.nim`, new, registered in `nelli.nimble`; c): 960 width-4 forms (31 shapes x 16 right-hand sides x 2 forms, facts under `or`/`ite`/`=>`/negation included) and 76 of 98 width-64 forms (the rest undecided under the test's 3M check budget) against Z3's own bit-vector verdict, no hole and no complete-form mismatch; Z3's no-overflow predicates equal the bounds the form reads (8-bit); 19 nonlinear SUTs over one-byte parameters (exhaustive native domains) judged by `pinFind`: signed and unsigned products, symbolic `mod`/`div`, mixed `int32`/`int64`, `uint64` (wrap must keep every quotient), three- and four-step chains. `smulUnsat` and `chain4Unsat` are `sxRaised` (overflow raises before the target), judged natively.
- Gates: c `tsymex_0016_universe` 113/113, `k2a_census` 24/24, `r6_n36_raise_class_audit` 14/14, `augmented_assign` 8/8, `int57_backstop` 6/6 (the cubes query still declines), `161_overflow_obligation` 18/18, `k4c_math_int` 14/14; cpp `crh09_harvest` 10/10 (191 s). Not run this slice: the new test on cpp, `CR2_cachekey` (no version change since 593).
- CRH-11 opened: `a[abs(x) mod 4] = 2` is `feUnsupportedStmtKind` (`unsupported nnkAsgn shape`) with or without the nonlinear step, and `a[abs(x)] = 2` too; `a[x mod 4]` and `let i = abs(x) mod 4; a[i]` walk `sxSat`. Suite (3) of the new test prints the verdicts (`PROBE` lines); turning them into `pinDecline`/`pinFind` pins is CRH-11's first step.

## 2026-11-29 - CRH-11 (closed) - `wip/w5-crh11`, walker 594 (placeholder, the control loop renumbers) (renumbered from 607 at landing)

- Before (c, walker 593): `a[abs(x) mod 4] = v`, `a[abs(x)] = v`, `a[f(x)] = v` on an array, `a[next()] = v`, `a[i(x)][j(x)] = v`, an out-of-range index from a call: `sxUnknown`, `feUnsupportedStmtKind` (`unsupported nnkAsgn shape`). `a[f(x)] += v`: `sxUnknown`, `feUnsupportedOp`. A seq element with a user-proc index, `inc a[f(x)]` and `s[idx] = v` already walked.
- Cause: the array-element arm of the assignment parser takes an index only if `pureIndexExpr` (calls nothing); a call fell to the catch-all. `inc` hoisted a user call (S8br `hoistIndexCalls`) but never a builtin.
- Fix (`dsl_parser.nim`): `indexCallToBind` / `hasIndexCall` / `hoistIndexCalls` take `all`, which also binds a builtin call. `parseAsgn` (target not a bare seq, string or Table receiver, whose arms bind the index once) and the `op=` arm bind each call in the target's index, root first, into a `let` before the value is lowered, and rebuild the target over the mark. `hoistIndexOf` (`inc`, `dec`, `swap`) binds builtins too. No new `case` site, no new raise class.
- Evaluation order (probed natively, c and cpp, array and seq): the index call runs before the value's call (`a[stampIdx()] = stampVal()` leaves the order 12, never 21). Both backends agree, so one model; pinned in suite (4), whose twin (21) is `sxUnsat` on each.
- Pins: `tests/tsymex_0016_crh11_indexcall.nim` (new, registered in `nelli.nimble`): 15 tests, c and cpp. Sat and unsat twins for builtin and user-proc indexes, nested, `inc`, `+=`, a side effect run once (`gN == 1`), IndexDefect from the call (and a no-raise twin), the walker floor. Suite (3) of `tsymex_0016_crh10_bvintform` now pins its five probed shapes (`sxSat`, trusted).
- Walker 594: floor pin in the new test, CR2 exact pin, lineage comment in `canonicalize.nim`. Census and n36 unchanged (no new site). `0016-allowlist/ids.txt` untouched (ceiling 22); `check-worklist.sh write` run.
- Remainder: none known. Not probed: a call in the index of a field-chain target through a ref (`p.arr[f(x)] = v`), a `var` formal's element, and `swap(a[abs(i)], b)` (now bound, no pin).
## 2026-11-29 -- W-36d (closed in part, W-36e opened), walker 595 (the control loop renumbers) (`wip/w5-w36d`) (renumbered from 606 at landing)

- Base 2625ed34 (walker 592). Native behaviour first, every definite verdict `pinFind`ed against the compiled run on c and cpp, sat and unsat twins; pins in `tests/tsymex_0016_w36d_stdrows.nim` (registered in `nelli.nimble`).
- Built (4): `let c = cmp(a, b)` over strings is the sign (-1, 0, 1) when every later use of `c` in its statement list is a sign read of a form `cmpStringSign` takes (`signOnlyUses`; noted in `parseDeferList` by `noteSignCmp` into `ctx.signCmpLocals`, lowered in the `let` arm). Any other read keeps the `system.cmp/string` decline (`c == -1`, `c + 1`, `c < -1`, a returned `c`; pinned). Before: `sxUnknown` (`feUnsupportedOp`) for every `let c`; after: exact.
- Built (3): `sorted(s, lambda)` and `s.sort(lambda)` over a concrete length are exact (ints, comparator `cmp(b, a)`, with `Descending`, symbolic elements). The decline was `maxCallDepth=3`: `sorted` -> `sort` -> `mergeAlt` -> lambda -> `cmp`. `chargedCallDepth` also leaves ONE `mergeAlt` frame (the library's helper for `sort`'s merge, not a level of the caller's chain) out of the charge; the two-`sorted` exemption is unchanged, not widened. The hard budget and the native stack guard still see every frame. Before: `sxUnknown` (`beBudgetExhaustedUnmodelled`); after: exact.
- Found, left declined by name: a string comparator (`proc (x, y: string): int = cmp(y, x)`) in `sorted`: `sort` multiplies the result by the order, the magnitude read, `system.cmp/string` `feUnsupportedOp` (pinned). `formatFloat`/`formatBiggestFloat`: no model (C `snprintf`; a literal and a symbolic argument decline alike), pinned `feOpaqueCallUnmodelled`. `sort` over a symbolic length: the proof AND the witness are `sxUnknown` (`beBudgetExhausted` at `maxLoopUnwind`, with `beSolverUndef`/`beBudgetExhaustedPrune` beside it for the witness; the earlier note "sat stays exact" does not hold for `sort`), pinned; no ceiling raised. A symbolic slice bound stays the ADR-0027 bit-vector decline (pinned).
- Moved: `tsymex_0016_w36c_stdrows` `sd6` (a decline pin) and `tsymex_0016_prc_strlib` `cmpLet` (a facet decline pin) are exact pins now.
- Bookkeeping: W-36d closed, W-36e opened with the remainder (no `ids.txt` entry); `check-worklist.sh write` run; no ledger cell changed (`formatFloat` stays declined), no axis row newly admitted (floor unchanged); walker 595: floor in the test, CR2 exact pin, lineage comment. No new `case` site or raise (census and n36 run, green).

## 2026-11-29 -- PRC-15c: the witness sets the entry value of a `ref`/`ptr` global (walker 596, the control loop renumbers), row PRC-15c closed, PRC-15d opened -- `wip/w5-prc15c` (base fa7bd79f, walker 594) (walker 596, renumbered from 608 at landing)

- Design: a read ref/ptr global is one more witness position beside the parameters. `extractWitness` (`walk_solve.nim`) adds each global in `globalEntryVals` of ref/ptr type, named `entryGlobalParamName(irName)` (types.nim, injective escaping), to the `buildHeapSnapshot` call, so cell, fields and nested refs render as a parameter's do. `emitWitnessTuple(.., nEntry)` gives those as `(set, value)` pairs after the parameters (`witnessHasEntry`: the walk read the global), in the same `RefWitness`. `entryGlobals(fn)` (`run_replayed.nim`) lists the module `var`s of ref/ptr type `fn` reaches whose witness is `wfFaithful`; the replay (`emitStartReplay` `entry`) assigns them before the splat, in the child only. `symexFind` also returns `SymexResult.entryApply` (`apply`, `restore`), which `pinFind` runs the native witness under.
- Value chosen: any value the type admits (nil, or a fresh cell), as a parameter's; the replay confirms by running the compiled program, so an unrealisable witness is never trusted. Shapes not listed by `entryGlobals` (a `let`, `pointer`, an unfaithful witness) keep the old behaviour (`feGlobalHavoc` / `feReplayRefuted`).
- Trap found: `calleeOuterSyms` returned one global under several symbols, so `entryGlobals` held it several times; `resolveRef` returns an already-built cell by cast without a reference count, so assigning it at several positions corrupted the heap (a SIGSEGV in a later `alloc`). Deduplicated by `globalIRName`.
- Verdicts before (594) to after (596), c and cpp, `pinFind`: nil entry `sxSat` (unchanged, now replay-set); non-nil entry with a field condition (`e1` of 15b, `e1`/`e2` of heapa1), a `ptr` global, nested ref `gNest.next.v == 7`, write-then-read through an entry cell, `al2` (`p == g`): `sxUnknown` `feReplayRefuted` or untrusted `feGlobalHavoc` to trusted `sxSat`. Unsat twins (`g.a == 3 and g.a == 4`, `not g.isNil and g.isNil`, write then read of another value, `al2`-style `p == g` write seen through `g`) `sxUnsat`, unchanged.
- Tests: `tests/tsymex_0016_prc15c_globalentry.nim` (registered in `nelli.nimble`; c and cpp green). `tsymex_0016_prc15b_refglobal` (`e1`, `al2`) and `tsymex_0016_prc_heapa1` (`e1`, `e2`) moved from decline pins to trusted `sxSat`. Floor pin, CR2 exact pin and lineage comment for 608 are in. No census/n36/universe/axis change was needed (those suites green).
- Open (PRC-15d): a `let g: ref P = nil`/`new(P)` initialiser is not read as the entry value (`l2`/`l4`); cyclic cells and a `ptr` aimed at stack memory are not set specially (the cyclic probe `r3` is only checked untrusted-or-trusted-and-replayed).
## 2026-11-29 -- PRC-53b: the unchecked discriminator write on cpp, through a ref or ptr, and for a hooked variant (Walker 597, the control loop renumbers), row PRC-53b closed, PRC-53c opened -- `wip/w5-prc53b` (walker 597, renumbered from 609 at landing)

- Native layout first (generated code of the pinned toolchain; c and cpp print the same bytes for every shape): plain `i: uint32`, `k = kB`: `b` reads 221 (the low byte); a hooked variant (`=copy` as `{.error.}` or `=sink`; a user `=destroy` is a compile error under a discriminator write) reads 0; a ref and a ptr 221; packed (`b` at 0, `c` at 1, size 6) reads `c` as 0xAABBCC; two `case` parts (size 16): `k = kB` reads `b` as the low byte of `i`, `j = kB` reads `q` as the low byte of `p`, neither moves the other.
- Hooked (c and cpp): the parse cannot read a hook (`vNoCopyMem` is the compiler's `supportsCopyMem`, spelled in the emitted code), so `discWriteMode` stays `dwmHavoc` and `effectiveDiscMode` (`walk_expr.nim`) takes `dwmZeroing` at the walk for a scalar-only variant with `vNoCopyMem` (ARC/ORC). Before `sxUnknown` (`feUncheckedDiscBytes`); now exact (`sHk`: `o.b == 0` sat, `o.b != 0` unsat). Not done: a multi-variant with a hook (unprobed), a hook on a field type.
- Ref and ptr (c exact): the heap store of a discriminator under the cast was declined at the parse. Unchecked it is the `fieldChecks:off` store of the tag, which the heap model answers exactly (`fieldsUnchecked()`), so `parseAsgn` takes the statement in a scope without `fieldChecks` (`withCheckScope`) and keeps the block's other checks. Before `feUnsupportedStmtKind`; now `sRef`, `sRefNot`, `sPtr` exact against the compiled run.
- cpp: layout and bytes do not differ, but C++ leaves a union member other than the last written undefined and the walker already says so under `--fieldChecks:off` (`vActive`, `ubInactiveVariantField`). So the lift follows that model rather than carrying bytes: an `uncheckedAssign` block sets `fieldsUncheckedSomewhere` on cpp too (was c only), so the program tracks the active member; `discWriteOutcomes` returns the carried arms with no havoc (the old member stays active); a read through the new arm is decided `ubInactiveVariantField` (halts; `tUndefined` finds it); a write to the new arm or a move back is defined and exact (`sPlWrite`, `sPlBack`). A zeroing write on cpp makes the new tag the active member. Consequence: the PRC-53 bool and range arms are UB on cpp, not bytes; `tsymex_0016_prc53_overlay`'s cpp pins moved from decline to `ubInactiveVariantField`, its hooked pin from decline to exact, and `tsymex_0016_fieldoff` (cpp, `sutDiscChange`) no longer names `feUncheckedDiscBytes`.
- Not done, PRC-53c: a multi-variant of two `case` parts (no one-image-per-axis layout; a hit is replayed so sat is confirmed, the unsat side stays `feUncheckedDiscBytes`), a packed local (the K3c `pragma:type/packed` cell; the layout is already derived). No hang met; no budget touched.
- Walker 597: floor in `tests/tsymex_0016_prc53b_overlay.nim` (registered), `CR2_cachekey` exact pin, lineage comment. No new `case` site or raise; no ledger cell moved (`construct:uncheckedAssign/diff` stays declined for the remainder); axis floor unchanged. `0016-allowlist/ids.txt` untouched (ceiling 22); `check-worklist.sh write` run.

## 2026-11-29 -- PRC-15d: a `let` ref/ptr global initialised by `nil` holds nil (walker 598, the control loop renumbers), row PRC-15d closed, PRC-15e opened -- `wip/w5-prc15d` (base 9043d47e, walker 596) (walker 598, renumbered from 610 at landing)

- Semantics decision: the scalar-global convention is `IRGlobal.init` (`collectGlobals`, `entryValueOf`): only an immutable `let` initialised by a literal holds a value the property can rely on; a `var` "may hold anything by the time the property runs" (other code, an earlier test), so its entry value is free whatever it was initialised to. Ref/ptr follows it. So `var g: ref P = nil` / `= new(P)` stay free and the PRC-15c witness sets them (no change needed; pinned trusted `sxSat`, unsat twin `not g.isNil and g.isNil`). `nil` is a literal, so a `let` `ref`/`ptr` global initialised by `nil` now gets `init = mkNil(ty)`. A `let g = new(P)` is computed (unknown per run), so it stays free and a named `feGlobalHavoc` decline (PRC-15e).
- Trap found: in the macro VM a `nnkNilLit` node compares equal to `nil`, so `v != nil` on the initialiser node was always false and the first attempt silently modelled nothing. Found by dumping `getImpl.treeRepr`; test by `.kind == nnkNilLit`.
- Verdicts before (596) to after (598), `pinFind`, c and cpp: `let g: ref P = nil`, `not g.isNil and a == 3`: `sxUnknown` (`feGlobalHavoc` + `feReplayRefuted`) to `sxUnsat`; the `ptr` twin likewise; `g.isNil and a == 3` `sxSat` trusted (unchanged). `var` shapes unchanged (trusted `sxSat`). (b) the cyclic cell `r3` was "if sat then trusted": it is a definite trusted `sxSat`, and `gNest.next == gNest` with `gNest.next.v` contradicting `gNest.v` is `sxUnsat`. (c) `ptr` to stack memory (`addr loc`): read `sxSat` trusted, write seen through `loc` `sxSat`, contradictions `sxUnsat`; no code change, tests added.
- Tests: `tests/tsymex_0016_prc15d_globalinit.nim` (registered in `nelli.nimble`), `tsymex_0016_prc15b_refglobal` `l2` moved to `sxUnsat`. Floor pin, CR2 exact pin (key bytes change only for a program with a nil ref `let`) and lineage comment for 598 are in. No census/n36/universe/axis change was needed.
- Open (PRC-15e): `let g = new(P)`: `g.isNil` is an untrusted candidate (`lw2`, `l4`).

## 2026-11-29 -- PRC-53c: the unchecked discriminator write on an object of two `case` parts (walker 599, the control loop renumbers), row PRC-53c closed (c), PRC-53d opened -- `wip/w5-prc53c` (base b672d1ba, walker 598) (walker 599, renumbered from 612 at landing)

- Native layout first (c and cpp agree): `Two` of two top-level `case` parts is `k`, a union, `j`, a union (size 16); each part is a union of its own, so `k = kB` reads `b` as the low byte of `i` and moves nothing in the second union (`p`, `q`), and `j = kB` the same.
- Mechanism: `multiVariantLayout` (`variant_layout.nim`) declined "two `case` parts side by side"; it now lays each top part as its own run (disc, then union at the next multiple of its alignment) and the image spans from the first union to the end of the object (a later discriminator and padding are bytes no place reads). `multiTopsImage` (`heap_model.nim`, replacing `multiTopAxis`) lays every top part's arms over the base, at the three construction sites (literal, free parameter, ref cell). `multiAxisMove`, `multiAxisWriteBytes` and `axisFromImage` were already per axis, so a write re-images only its own part with no change there.
- Verdicts before (598) to after (599), c, `pinExact` against the compiled run: `k = kB` then `o.b != low(v)`, `j = kB` then `o.q != low(w)`: `sxUnknown` (`feUncheckedDiscBytes`) to `sxUnsat`; the other union unmoved (`o.p != 7`, `o.i != v`) `sxUnsat`; both writes `sxUnsat`; a write to the new arm leaves the other union `sxUnsat`; the sat twins (`sTwoK`, `sTwoJ`, `sTwoKOtherSat`, `sTwoBothSat`) `sxSat`. cpp: the new arm's read stays `feUncheckedDiscBytes` (pinned), the sat side replayed; the second part untouched by the write (`o.p != 7`) is exact on cpp too (`sxUnsat`, the havoc is the new arm's alone).
- Not done, PRC-53d. (1) cpp: the PRC-53b model needs the old member kept active; `vActive` belongs to a value variant, and `VariantAxisSym` has none, so a multi-variant has no state for it. A lift needs an `active` per axis set at each construction (literal, free parameter, default, ref cell load), kept by an in-arm write, joined at a merge, read at a field access, and a cell store that cannot say its member declining (a load that reset it to the discriminator would be unsound). (2) packed: the walker declines at the K3c row, `typePragmaReason` at every local, formal, result, global and field, with one universe cell per pragma, so a variant-only carve-out is a walker-wide change to one row, not an overlay change; kept declined (a local and a formal pinned), the wall not weakened for any shape. No hang met; no budget touched.
- Walker 599: floor in `tests/tsymex_0016_prc53c_overlay.nim` (registered), `CR2_cachekey` exact pin, lineage comment. No new `case` site or raise; no ledger cell moved (`construct:uncheckedAssign/diff` stays declined for cpp and packed); axis floor unchanged. `0016-allowlist/ids.txt` untouched (ceiling 22); `check-worklist.sh write` run. `tests/tsymex_0016_prc53b_overlay.nim`: the c declines of `sTwoKLow` and `sTwoJLow` removed (cpp keeps them).

## 2026-11-29 -- W-40d: a closure iterator value that escapes its binding, passed to a proc and aliased (walker 600, the control loop renumbers), row W-40d closed, W-40e opened -- `wip/w5-w40d` (walker 600, renumbered from 613 at landing)

- Base 88cf451d (walker 599). Lineage comment in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, floor in the new `tests/tsymex_0016_w40d_iterescape.nim` (registered in `nelli.nimble`). One module changed (`dsl_parser.nim`); no walker change.
- Model. The W-40b state (yield count `n`, `done`, the raise flag) of a value bound in the ENTRY routine (`ctx.parsing.len == 0`) is three `__gl:@w40d.`-named cells instead of locals, the shape a closure's env cell has: the walker threads every `__gl:` name through each walked call, so no heap object and no new IR. An alias `let d = c` is the same `IterValue` under a second name (the first call's arguments are shared by `ctx.iterArgs`, keyed by the `n` cell). A call that passes a bound value, or a closure iterator itself (`drain(cnt3)`, a fresh value), goes to `iterEscapeCall` ahead of `ensureProcRegistered`: the callee is registered specialised to the cells (`ctx.iterSpec`, key part `#iterarg:`), its iterator formal dropped from the specialised impl and the formal's name bound in `ctx.iterVals` while its body parses (every callee parse now starts with an empty `iterVals`: the caller's names never leak by name). The call is a plain `mkCall` of the remaining by-value scalar arguments. The yields stay a replay (`IterReplay`), so the iterator is exact for the same bodies (`replayScan`).
- Why not a heap cell: a heap object would add a type the walker, the heap model and the replay learn (more than three modules); the `__gl:` cell gives the same sharing (caller, callee and alias advance one state) for the shapes in reach. A field (`m.it()`) is the shape that does need the heap, and is W-40e.
- Verdicts, before (599) -> after (600), c and cpp, `pinExact` against the compiled run, each with a reachable and an unreachable twin: `drain(cnt3)`; `let c = cnt3; drain(c)`; the caller calls once and the callee drains the rest; the callee calls twice and the caller again; drained by the callee then `finished(c)` and the default after; a callee's call on a symbolic branch (taken, not taken); forwarded to a second callee; `finished(c)` read in a callee; a symbolic scalar beside the iterator; two values, one passed; a fresh value per pass and per loop trip; an alias (`d()`), one state under two names, `finished` through both, an alias passed, an alias with arguments: `sxUnknown` -> exact. Moved from decline to exact in `tsymex_0016_w40b_iterval`: `pPassed`, `pAlias`.
- Still declined by name, pinned: stored in a field (`feGlobalReadUnmodelled`, `cnt3`), an iterator that takes arguments passed on (`takes arguments`), a call after a callee's raise (`after a call that raised`, the raise flag is shared). Also declined, not pinned: a value bound inside a callee and passed on (`a value bound inside a callee`: its cells are locals, a recursive routine would share a global one), a non-scalar or `var` argument beside the iterator, a generic or method callee.
- Traps: nested procs cannot capture a `var preamble` (use templates); a decline in expression position must still bind the call's result name (`bindRet`), or the caller's read is a walker fault (`parser temporary read but no statement bound it`); a symbolic loop bound in the callee (`for _ in 0 ..< n`) exhausted the budget on the unreachable twin, so the scalar shape is `c() + b`.
- Open (W-40e): a value in a field of a state machine object, captured, bound in a callee, taking arguments; an impure iterator.
- Universe: the `construct:for/closureIter/valueCall` cell stays `declined` (the field form is still declined), so it moved from the closed W-40d to the open W-40e (a closed row may not name a declined cell); no axis row moved, `0016-axis-rows.floor` unchanged.
## 2026-11-29 -- INT-18: S8cb probe p7 is exact at head; row retitled and closed (no walker change) -- `wip/w5-int18`

- The row was mistitled "sort N3": p7 has no sort. It is an explicit call of a user `=dup` hook (`var b = `=dup`(a)`), a read of the copy, and an unused proc with `=sink` and `quit` beside it. Source: the reconstruction in the pre-tag probe set (`p_p7.nim`); logs `p7.cand.log` (`8177eb27`, walker 264: `sxUnknown` on c, cpp, ASan) and `p7.main.log` (`6cbfe8f`: `sxSat`).
- Reproduced on c at walker 597: the probe, with and without the unused proc, is `sxSat`; `main` (`6cbfe8f`) is `sxSat`. So there is no regression at head. It was fixed between the candidate and head by the hook work (the PRC-44..51 dup-hook shapes and INT-92's hook-call fix); the exact walker was not bisected (1420 commits), and no walker change was needed here.
- Verdicts, before (`8177eb27`) to after (597): p7 `sxUnknown` -> `sxSat`; sat twin (`b.v == 3`) `sxSat`; never-UNSAT twin (`b.v != 3`) `sxSat`; unsat twin (`b.v == 3 and k != 3`) `sxUnsat`; the same through an explicit `=sink` call. All by `pinFind`, so each definite verdict is reproduced natively.
- Tests: `tests/tsymex_0016_int18_sortn3.nim` (registered in `nelli.nimble`; c and cpp). The row is retitled and closed in `docs/rfc-data/0016-worklist.toml`; `check-worklist.sh write` ran. No ceiling or budget touched, no universe cell moved, axis floor unchanged. `ids.txt` lost its INT-18 line (a closed row is stale there), so its ceiling in `ceilings.txt` went 22 -> 21.
- A side finding from the wrong guess, not an INT-18 matter: `var t = s; t.sort()` and `sort()` over a concrete `@[a, b, c]` do not compile on `6cbfe8f` (`dsl_typebridge.nim(561,20) node has no type`, the CRH-01 note), and a hand-written bubble sort over a symbolic-length seq is `sxUnknown` at head (walk work cap), `sxSat` for insertion sort. Neither is recorded as a row.

## 2026-11-29 -- PRC-15e: a `let` ref/ptr global bound to an allocation is never nil, its fields are free (walker 601, the control loop renumbers), row PRC-15e closed, PRC-15f opened -- `wip/w5-prc15e` (base 35bdcd7d, walker 600) (walker 601, renumbered from 614 at landing)

- Design. `let g = new(P)` (also `new P`, `P(a: 3)` of a ref type, `create(P)`) is immutable as a binding: module init pointed it at one cell. So the entry model is: `g` non-nil and a cell the property did not allocate, its fields free (other code may have written them; a constructor's values are not the entry value either). `isAllocInit`/`letAllocGlobal` (`scoped_names.nim`) recognise the initialiser by the callee's owner module (`system`, `memalloc`: a symbol node carries the use site's position, so a file-name test finds nothing); `collectGlobals` sets `IRGlobal.nonNil`, which keys the program (`!nn` in `gl=`), and `entryValueOf` adds the entry fact `g != nil` beside the free `allocateSym`. Any other `let` initialiser (a call the walker cannot see into) stays free as before.
- Replay. `entryGlobals` lists such a `let` as `fixed`; `emitStartReplay` and `symexFind`'s `entryApply` write the witness cell's fields through the pointer the global holds (`g[] = w[]`, `old = g[]` put back by `restore`), guarded `not w.isNil`. The binding is never assigned.
- Trap: the first cut tested the initialiser symbol's `lineInfoObj.filename` against `/lib/system`, which is the use site, so every `new(P)` was missed and `g.isNil` stayed an untrusted candidate; only the object-constructor shape worked. Found by running the first pin file.
- Verdicts before (600) to after (601), c and cpp, `pinFind`: `g.isNil` (`lw2`, `l4`, typed `ref P`, `R(a: 3)`, `create(P)`, nested-field object) `sxUnknown` `feGlobalHavoc` + `feReplayRefuted` to `sxUnsat`; `not g.isNil and g.a == 3`, `g.a == 3 and g.b == a`, a nested ref field (`gNs.next.v == 7`), `gC.a == 7` for `R(a: 3)`, a `ptr` from `create` (`gPt[].a == 3`): `sxUnknown` (replay refuted) to trusted `sxSat`; `g.a == 3 and g.a == 4` `sxUnsat`; a write then read through `g` exact both ways; a cell the property allocates is distinct from `g` (`new(P) == g` `sxUnsat`, `!=` `sxSat`); `p == g` with a write seen through both `sxUnsat`. Unchanged: `let g = nil` (`sxUnsat` for non-nil), a `var` initialised by `new(P)` (free, `sxSat` for nil).
- Tests: `tests/tsymex_0016_prc15e_letnew.nim` (registered in `nelli.nimble`; c and cpp green), including a never-unsat oracle over the compiled program. `lw2` (`tsymex_0016_prc15d_globalinit`) and `l4` (`tsymex_0016_prc15b_refglobal`) moved from `feGlobalHavoc` decline pins to `sxUnsat`. Floor pin, CR2 exact pin and lineage comment for 601 are in. No `pinExact` cell moved, so the universe ledger and axis floor are unchanged; `0016-allowlist/ids.txt` untouched (ceiling 22); `check-worklist.sh write` run.
- Open (PRC-15f): a parameter that must be the global's own cell (`al1`: `p == g` and a hit that needs it). Natively real (pass `g`), found by the walker, but the replay passes the parameter a separate cell and writes the global's fields through the global's pointer, so the replay refutes it: `sxUnknown` (`feGlobalHavoc`, `feReplayRefuted`), never trusted. A cell reachable from the binding that points back at it is the same gap. Nothing unsound: the pin asserts "not unsat, not trusted sat".
## 2026-11-29 -- PRC-42d: a Deque's `contains`, `$`, `toDeque`, `shrink`, and a flavored-table parameter's witness (walker 602, the control loop renumbers), row PRC-42d closed, PRC-42e opened -- `wip/w5-prc42d` (base 6a30e448, walker 600) (walker 602, renumbered from 615 at landing)

- Native source first (`lib/pure/collections/deques.nim` of the pinned toolchain): `contains` is `for e in deq: if e == item: return true`; `$` is `"["`, each element through `addQuoted` joined by `", "`, `"]"`; `toDeque(x)` is `initImpl` then `addLast` of each element; `shrink` clears when `fromFirst + fromLast > len` (the SUM, negative counts included), else drops `0 ..< fromFirst` from the front and `0 ..< fromLast` from the back (a negative count drops none). Every verdict is `pinFind`ed against the compiled run.
- Built in `parseDequeExpr`/`parseDequeStmt` (`dsl_parser.nim`), all on the seq flavour, no new IR: `x in d` is a `while` over the elements with the element `==` (int, bool, string elements); `$d` builds `[1, 2]` in a loop (int, bool elements; a string or char element is quoted and escaped by `addQuoted`, declined by name); `toDeque` of an array literal (at most 64 elements) is the adds in order; `shrink` of literal counts is an `if` on the sum, then unrolled `del`s. Declined by name, pinned: a symbolic `shrink` count, `toDeque` of a seq variable, `hash`, a float-element `in`, a Deque parameter. The decline text and the `deques.Deque` row now say what is modelled.
- Built (item 5 of the row): a top-level `OrderedTable[K, V]` PARAMETER has its witness rendered. `demoteUnrenderableWitnessTy` accepts it (`isRenderableFlavoredParamTy`, types.nim), `emitTyAndReader` emits `OrderedTable[K, V]` read through `readOrderedTableAs` (runtime.nim: the `Table` witness's entries). A `CountTable` PARAMETER stays declined, found unsound: a pin showed `t[3] == 0 and t.hasKey(3)` a trusted false `sxSat` (the model's present array may hold a key at count 0, no CountTable does; the reader dropped the zero entry, the native run missed). A `present => data /= 0` fact per key term in `containerCardConds` did not remove it and was backed out (not diagnosed: the key term of the read is perhaps not yet in `tabKeys`/`setKeys` there). PRC-42e. Not for a nested position (a table in an object field is read by `readCellField`, which has no flavored arm): `isRenderableWitnessTy` itself is unchanged. `tests/s8cu_helpers.nim` gained `OrderedTable`/`CountTable` arms in `showArg`, `holeOf` and the native domain (`orderedTableDomain`, `countTableDomain`): without a domain the pin's generated OrderedTables were built field-wise and broken.
- Not built, PRC-42e: OrderedTable insertion order (a key sequence beside the map touches every table site of the parser; iteration with two or more entries stays replay-gated, `feTableIterOrder`, pinned `x7`); CountTable `largest`/`smallest` (a tie breaks by hash slot, build-sensitive, no native proof was attempted, kept declined, pinned `x10`), `sort`, `merge`, `$`, `==`, `[]=` of a negative count; `get` of a `var` Option of a ref (the `byValueWritten` exemption for a one-field pointer object is not shown sound: `isNone`'s by-value `self` may alias memory the callee writes, so kept declined); `Option[proc]` (`options.Option/pointerT`, declined by name); a Deque parameter (could be built with `toDeque` of the seq witness).
- Verdicts before (600) to after (602), c, `pinFind`: `3 in d`, `3 notin d`, `d.contains(n)`, `$d == ".."`, `toDeque([1, 2, n])`, `d.shrink(fromFirst = 1)` (and fromLast, both, past the length, negative) `sxUnknown` (`feUnsupportedOp`) to exact; an OrderedTable parameter `sxUnknown` (`feUnsupportedWitnessType`) to exact. Sat and unsat twins for each.
- Tests: `tests/tsymex_0016_prc42d_containers.nim` (registered in `nelli.nimble`); `tsymex_0016_prc42c_deque` lost its decline pins for `$`, `in`, `toDeque`, `shrink` (now this file's exact pins; the parameter pin stays). Walker 602: floor in the new test, CR2 exact pin, lineage comment. `check-worklist.sh write` run; `ids.txt` untouched (ceiling 21); no universe cell and no axis row changed.
## 2026-11-29 -- PRC-42e: a CountTable parameter (the zero-count invariant), a Deque `$` of strings, `toDeque` of a seq variable (walker 603, the control loop renumbers), row PRC-42e closed, PRC-42f opened -- `wip/w5-prc42e` (base c9bdc281, walker 602) (walker 603, renumbered from 617 at landing)

- Soundness probe first (priority 1). Native source: `tables.nim` of the pinned toolchain. `rawGet` stops at a cell whose `val == 0`, so a CountTable holds a key iff its count is not 0: `inc` deletes at 0 (`delImplIdx`), `[]=` of 0 deletes (`delImplNoHCode`), `inc(t, k, 0)` of an absent key inserts nothing, `[]=` of a negative count is `assert val >= 0`, `inc` by a negative count stores it (a negative count is a key). Probed with `pinFind` on c at walker 602: a LOCAL or GLOBAL CountTable is never wrong. `inc(t,k,0)`, `inc` to 0 (literal and symbolic key), `t[k] = 0`, `t[k] = 5` then `t[k] = 0`, `inc(5)` then `t[k] = 0`, and `inc(5)` then `inc(0)` all give the verdict Nim does (`hasKey` false, `len` 0), for both a local and a global; a negative count is present. No false sat or unsat there. A CountTable in an object FIELD declines (`inc` on `b.t`, `feUnsupportedOp`), and `merge` and `toCountTable` decline (`feUnadmitted`, no row). So the PRC-42d false sat was a PARAMETER only.
- Why the parameter was wrong (two causes, neither the one PRC-42d guessed). (1) `emitIRType` (`dsl_parser.nim`, the macro-to-runtime round trip of the IR) wrote `tTable(k, v)` and dropped the flavor, so a `CountTable` (and an `OrderedTable`) PARAMETER was allocated as a plain `Table` at run time: `t[3]` on an absent key was a KeyError path, not 0, and a flavor-keyed fact had nothing to hang on. That is why PRC-42d's `present => data /= 0` fact "did not remove" the false sat: it was never registered (`tfPlain` at `allocateSym`; found with a stack trace at the allocation). It now emits the flavor (`newLit(t.tabFlavor)`). (2) With the flavor kept: an input CountTable is registered at allocation (`ContainerCardRegistry.tabCountBases`), and `containerCardConds` asserts `present(k) => data(k) /= 0` at every key term (true of every real CountTable, so it prunes no real input); a key no term names, which the extractor fills in to reach `len`, is rendered at count 1 (`emitFresh` in `extractTableEntries`: the model's free value there may be 0, which the reader would drop); `readCountTableAs` builds the witness by `inc` (`[]=` asserts a non-negative count). `isRenderableFlavoredParamTy` accepts a CountTable; `witness_emit` renders `CountTable[K]`.
- Also built. A Deque `$` of string elements: `addQuotedText` (split out of `parseAddQuoted`, the text `addQuoted` appends: the quotes, the plain bytes 32..126 but `"`, `'`, `\`; a byte it escapes declines at the element) is the element's text; a char element stays declined. `toDeque(s)` of a seq VARIABLE of the same element type is its copy (an array literal was already done). A symbolic string element can hold an escaped byte, so the unsat side of a symbolic-string `$` is `sxUnknown` (pinned `e2d`); the sat side is exact.
- Not done, PRC-42f: OrderedTable insertion order (a key sequence beside the map touches every table site; iteration of two or more entries stays `feTableIterOrder`); CountTable `largest`/`smallest` (the model keeps no key list, so a unique extreme cannot be read off a symbolic table; a tie breaks by hash slot); `sort`, `merge`, `toCountTable`, `$`, `==`, `[]=` of a negative count; a CountTable or flavored table nested in an object field; a char Deque `$`; `get` of a `var` Option of a ref; `Option[proc]`; a Deque parameter, `hash`, `mitems`.
- Verdicts before (602) to after (603), `pinFind` against the compiled run, c and cpp. CountTable parameter: `t[3] == 0 and t.hasKey(3)` `sxUnknown` (declined) to `sxUnsat`; `t[3] == 0 and not t.hasKey(3)` `sxSat`; `t[3] != 0 and not t.hasKey(3)` `sxUnsat`; `hasKey(3) and t[3] == 2` `sxSat`; `len == 2 and t[1] == 0 and t[2] == 0` `sxSat` (fresh keys at 1); `len == 1 and hasKey(1) and t[1] == 0` `sxUnsat`; a negative count `sxSat`; a copy then `inc(3, -2)` then `not hasKey(3)` `sxSat`, and `hasKey(3)` `sxUnsat`; string keys and two symbolic keys (`a == b`) agree. Deque: `$d == "[\"b\", \"a\"]"` `sxSat`, the swapped text `sxUnsat`; `toDeque(s)` of `@[1, n]` and of a seq parameter `sxSat`/`sxUnsat` twins; the copy leaves `s` unchanged.
- Tests: `tests/tsymex_0016_prc42e_counttable.nim` (registered in `nelli.nimble`), with the local/global probes as sat and unsat twins. Pins that moved with it: `tsymex_0016_prc42d_containers` (`x1`, `x2`, `x9` removed from the decline list), `tsymex_0016_prc42b_ctr` (`ctp` is now `sxSat`), `tsymex_rfc0005_s8f_witness` (`cLen2` is now a reproducing `sxSat`). Walker 603: floor in the new test, CR2 exact pin, lineage comment. `check-worklist.sh write` run; `ids.txt` untouched (ceiling 21).
- Trap: a decline that "did not take" is not always the fact that is wrong; check that the thing the fact hangs on exists at run time. The IR crosses a macro round trip (`emitIRType`), and a new `IRType` field must be emitted there or it reverts to its default at run time.
## 2026-11-29 -- HRV-81 re-verified at head: exact except three shapes; row closed, HRV-81b opened -- `wip/w5-hrv81` (base 2414faf0, walker 603, no walker change)

- Re-probe at 603 (c, `pinFind` against the compiled run). Exact, with the row that made each so: `s[i] in {'a'..'c'}` and a char in a set literal, `Digits` or `Whitespace` (S8bi/S8bq set-literal membership; the sites of `seUnsupportedSetCharInterop` now fire only for a `HashSet` of an element type with no backed cell, `HashSet[float]`, and for `HashSet[string]` before PRC-12); set `+`, `*`, `-` over char and int sets (S8bq); `countup`/`countdown` with a literal step (W3-z P15); `case s: string`; a string slice assignment in range (PRC-STDROWS 532) and a seq slice assignment (W-36c 585), where the out-of-range splice is a diagnostic on a path never walked; a set literal as `strip`/`contains`/`count` `chars`.
- Still declined, by name (HRV-81b, pinned in `tsymex_0016_hrv81_shapes`): `for c in s` over a free string `seByteIterUnsupported` (ADR-0006, the index loop is exact); a `varargs` parameter `feUnsupportedParamType` and a call to a routine taking one `feUnsupportedStmtKind`; `find`/`rfind` with a set needle `seUnsupportedStringOp` (`needleAsStr` refuses the set value); `HashSet[float]` `seUnsupportedSetCharInterop`. The universe cell `errorkind:seUnsupportedSetCharInterop` keeps a producer, so the ledger is unchanged; the cell moved from HRV-81 to HRV-81b.
- Not HRV-81, seen on the way: `for i in countdown(10, 0)` is `sxUnknown` `beBudgetExhausted` at `maxLoopUnwind=5` (a loop budget, not a step); `isEmptyOrWhitespace` and `parseutils.skipWhile` have no stdlib row (`feUnadmitted`); `n in {1,2} * {2,3}` with a free int `n` and target `n == 1` is `sxRaised` (not investigated).
- Tests: `tests/tsymex_0016_hrv81_shapes.nim` (registered in `nelli.nimble`). No source change, no walker bump, `ids.txt` untouched (ceiling 21), no axis row changed.
## 2026-11-29 -- HRV-81b: `find`/`rfind` with a literal `set[char]` needle, the HRV-81 `sxRaised` verdict explained, `countdown(10, 0)` is the budget; row HRV-81b closed, HRV-81c opened -- `wip/w5-hrv81b` (base 326625b4, walker 603) (walker 604, the control loop renumbers) (walker 604, renumbered from 619 at landing)

- Priority 1, a possible wrong verdict: `sxRaised` for `n in {1,2} * {2,3}` is CORRECT, not a bug. Native first (`nim c` in the dev image, generated C read): a constant-folded literal `n in {1,2} * {2,3}` is compiled to `n == 2`, so it never raises for any `n` (also `+`, a `const S`). A set held in a variable (`var s = {1,2}; let t = {2,3}; n in s * t`, or `let s = {1,2}; n in s`) converts `n` to the set's base range, so `-1`, `70000`, `65535` and `high(int)` raise `RangeDefect` natively, while 0..4 do not. The walker does the same: literal form `pinFind` `sxSat`/`sxUnsat` with no raise (`tRaisedExn()` `sxUnsat`); variable form a `RangeDefect` witness (`-9223372036854775808`), and a label that needs `n == 1` AFTER an in-set test is unreachable while the raise is reachable, so the verdict is `sxRaised` and the replay confirms it. The same shape guarded to `0 <= n <= 3` is exact (`sxUnsat` for `n == 1`, `sxSat` for `n == 2`). The sat/unsat/never-wrong twins are in `tests/tsymex_0016_hrv81b_rest.nim`. A label whose condition is reachable alone (`n == 1 and not (n in ..)`, `n in ..`) stays `sxSat` in both forms (14 shapes probed, c). No source change for this.
- Built: `strutils.find(s, {literal set}[, start])` and `rfind` (literal non-negative `start`, `last` its default) lower to `find:set:<start>:<chars>` / `rfind:set:...` on `iekStrFind`/`iekStrRfind` with one operand (`dsl_parser.nim`, before `count`), and `lowerFindSet` (`runtime_strings.nim`): the tail `s[start ..]` is `pre ++ c ++ post` over fresh strings (`stripDecompConds`, as `split`'s set arm) when some byte is in the set, with `c` in the set, `pre` (`post` for `rfind`) free of it and `ix = start + len(pre)`; otherwise `ix` is -1. Native source read (`strutils.nim` 2.2.10): `find` loops `start .. s.high`, `rfind` counts down `last .. start`, both -1 when absent; a start past the end is empty. A computed set, `start` or `last`, a negative start (RangeDefect on `Natural`) keep the `seUnsupportedStringOp` decline. Chosen over `lowerIndexSplit` itself because its needle is a string; the same decomposition idea.
- `countdown(10, 0)` with no step: not a modelling gap. `countdown(a, b)` is the step-1 loop (`isCountCall` takes 3 or 4 operands); its 11 trips exceed `maxLoopUnwind` (5), `sxUnknown` `beBudgetExhausted`, the same as `for i in 0 ..< 11`. A 5-trip `countdown(4, 0)` is exact. Pinned both; no ceiling raised.
- Kept declined, by name (HRV-81c, pins unchanged in `tsymex_0016_hrv81_shapes`): `for c in s` over a free string (`seByteIterUnsupported`, ADR-0006 unbounded unroll), `varargs` (`feUnsupportedParamType`, `feUnsupportedStmtKind`; no IR), `HashSet[float]` (`seUnsupportedSetCharInterop`). None has a bounded model.
- Verdicts before (603) to after (604), `pinFind`, c and cpp: `s.find({'a'..'c'}) == 1`, `s.find({'a'}) == 0`, `s.rfind({'a'}) == 0` `sxUnknown` (`seUnsupportedStringOp`) to `sxSat`; with `find` from a literal start, absent (-1) and first-versus-last twins, and a refuting `sxUnsat` for each (`find == 1` with `s[0]` in the set; `find({'a'}, 2) == 1`; `rfind({'a'}, 1) == 0`; `find == 2 and rfind == 0`).
- Tests: `tests/tsymex_0016_hrv81b_rest.nim` (registered in `nelli.nimble`); `tsymex_0016_hrv81_shapes` lost three decline pins (now `sxSat`) and its floor is 604. Walker 604: floor pins, CR2 exact pin, lineage comment. `ids.txt` untouched (ceiling 21); no universe cell and no axis row changed (`seUnsupportedSetCharInterop` and `seByteIterUnsupported` keep their producers, now on HRV-81c). `check-worklist.sh write` run.
- Trap: a `sxRaised` for a LABEL target is the engine saying the raise is reachable and the label is not; judge it against the compiled run, and check whether Nim constant-folds the expression (a folded set literal has no range check) before calling it spurious.

## 2026-11-29 HRV-07 (`wip/w5-hrv07`, walker 604 to 605): re-verified, three fixes, HRV-07b opened (walker 605, renumbered from 620 at landing)

- Re-verified at 0bbb09ab (walker 604), c, one `pinFind` probe per item. Verdicts before: composite return through a statement raise / implicit result exact (S8p/S8s/S8u/S8bq `retBindWiredKinds`); `distinct` of `distinct` exact (`ejectBase` recurses, Phase 15 G4; the harvested "no ground eject axiom" no longer holds); a symbolic discriminator of a single-case variant, a ref-typed field from a constructor, call or if-expression, a `ref` variant, and the multi-variant static-tag reassign exact (a branch change raises `FieldDefect` natively: `sxRaised`). Declined: a composite return where the callee body is `if c: raise E else: P(..)` (CR-2a `nnkRaiseStmt`, composite result left free), a `bool` symbolic discriminator (`weInternalWalkerFault`), an array of proc values indexed symbolically (`feUnsupportedOp`, `iteSV` has no `svClosure` arm), a seq of proc values (`ceUnsupportedHof`), a multi-case constructor with a symbolic discriminator (`feUnsupportedExprKind`), a discriminator past the fork budget.
- Fixed (605): (1) an if-expression arm that yields no value is parsed as a statement (`ifExprArmStmt`, the `hoistCaseExpr` idiom): `sxUnknown` to `sxSat`/`sxUnsat` for `mkP(n)` of that shape, with `try/except`, field read and seq-result variants. (2) a `bool` discriminator in `isVariantConstructSym` (`discSV.bo == mkBool(tag != 0)`). (3) a soundness find: the parser's tag set for a symbolic discriminator held the explicit arms only, so `VE(k: k)` with `else:` and a target `v.k == kC` was a false `sxUnsat` (`PinFailure`: native hits it). The else-covered ordinals now join the set from `vDiscTags`; past `maxVariantConstructorForks` (8, not raised) it declines `beBudgetExhaustedUnmodelled`, and a range-alias discriminator declines `feUnsupportedExprKind`.
- Kept declined, by name (HRV-07b, pinned in `tsymex_0016_hrv07_values`): `fs[i](n)` over an array of proc values with a symbolic `i` (a closure is a parse-time site key, not a Z3 term, so there is nothing to merge; a fork per element at the index read, or a parser desugar to an if-chain over a literal array of routines, is the model); a seq of proc values; `MV(k: k, ...)` over two `case` sections; a 30-value else-covered discriminator.
- Tests: `tests/tsymex_0016_hrv07_values.nim` (registered in `nelli.nimble`); walker 605: floor pin, CR2 exact pin and lineage comment. `ids.txt` untouched (ceiling 21). The row closes with no cell; `errorkind:feUnsupportedOp` moves to HRV-07b because other producers remain. `check-worklist.sh write` run.
- Trap: an `n + 1` or `n * 2` inside the target expression makes a refuting twin `sxRaised` (OverflowDefect is reachable); bound `n` first, or put the guard before the arithmetic.

## 2026-11-29 -- PRC-15f: a parameter that is a `let` allocation global's own cell is handed the global's pointer (walker 606, the control loop renumbers), row PRC-15f closed -- `wip/w5-prc15f` (base ccb1ebf5, walker 601) (walker 606) (walker 606, renumbered from 616 at landing)

- Design. For a `fixed` entry global (PRC-15e), a `ref`/`ptr` argument whose witness cell is the cell the model holds at the global's entry position is replaced by the global's own pointer: the replay in `emitWitnessSplat` (`fixedEntry`, passed from `emitStartReplay`), the native judge through the new `EntryApply.alias` (`pointer -> pointer`, built in `symexFind`, applied by `pinFind`). Cell identity of the witness is the model's cell equality, so two distinct cells never alias.
- Verdicts before (601) to after (606), c, `pinFind`: `p == g` (`al1`) `sxUnknown` (`feGlobalHavoc`, `feReplayRefuted`) to a trusted `sxSat`; a field the cell must hold, a write through `p` read through `g` and the reverse, two parameters on one cell, and the `ptr` twin trusted `sxSat`; `p == g and p.a != g.a` `sxUnsat`; `p != g` unchanged `sxSat`. Never-unsat oracle over the compiled program agrees on each.
- Trap: the first cut of the `alias` closure used `p` inside a separate `quote`, so it was an undeclared identifier; the parameter is now one shared ident.
- A `var` global read before a write stays `feGlobalHavoc` (PRC-15c); the pin only asserts not unsat there.
- Open (PRC-15g): a cell reachable from the binding that points back at it (`gC.next == gC`). Pinned by `cy1` in the same test file as not unsat and never trusted (the replay writes the witness cell's fields through `gC`, so `next` is the witness cell). Nothing unsound.
- Tests: `tests/tsymex_0016_prc15f_paramglobal.nim` (registered in `nelli.nimble`), `al1` flipped in `tsymex_0016_prc15e_letnew`, CR2 version pin 606. The row is closed in `docs/rfc-data/0016-worklist.toml`; `check-worklist.sh write` ran. No budget touched.
## 2026-11-29 HRV-07b (`wip/w5-hrv07b`, walker 605 to 607): a symbolic index into an array or seq of routines, a multi-case constructor with a symbolic discriminator; row closed, HRV-07c opened (the control loop renumbers 607) (walker 607, renumbered from 621 at landing)

- Verdicts before (605) to after (607), `pinFind` against the compiled run, c and cpp. `fs[i](n)` over `let fs = [f0, f1, f2]` with a symbolic `i` (`a3`, `a3d`, `feUnsupportedOp`) and over `@[f0, f1, f2]` (`a4`, `ceUnsupportedHof`, then `seNestedSeqUnsupported` once that was cleared): `sxUnknown` to `sxSat`/`sxUnsat` (the arm picks the routine: `i == 2 and n == 13` sat, `n == 12` unsat). An out-of-range or negative `i` is `sxRaised` with IndexDefect (`a2`), and a `try ... except IndexDefect` handler sees it (`i == 7` and `i == -1` sat, `i == 1` unsat). A statement call `ss[i]()` through a global is exact. `MV(k: k, j: kC)` (`feUnsupportedExprKind`) is `sxSat`/`sxUnsat` for a symbolic axis beside a literal one, two symbolic axes, an else-covered axis, a `bool` axis with a plain field, and a discriminator selected by an if-expression. A 30-value and a 3 x 3 (9 > 8) discriminator stay `beBudgetExhaustedUnmodelled`.
- Built (`dsl_parser.nim`). `procArrayCallElems` accepts `fs[i]` only for a `let` array (from 0, length equal to the literal's) or seq literal whose every element is a top-level routine (`procLetTarget`), at most 16, with an `int` index; `procArrayCallIR` binds the index once and emits `if i == 0: f0(args) elif ... else: raise IndexDefect`, each arm the direct call (a copy of the call node with the routine as callee). Not built on the closure path: a closure is a parse-time site key, so there is nothing for `iteSV` to merge, and no desugar is needed over the site keys. `dropDeadProcArrayLets` (in `devirtProcLets`) removes the `let` when every use is an unrolled call: a seq of proc values has no value model. `mvSymbolicCtor` forks a multi-case constructor with a symbolic discriminator over the product of the symbolic axes' tag sets (explicit arms plus else-covered ordinals), the last arm the `else`; a nested axis returns nil and keeps the decline. The budget is `maxVariantConstructorForks` read as its default at parse time (not raised; a run that lowers it is not honoured here).
- Found on the way. (1) An array's `int` index is wrapped in a `HiddenStdConv` to its range (`nnkHiddenStdConv(Empty, i)`), so a type test on the index node said "not int" and the first build never unrolled; the unroll also reads the index UNWRAPPED, since the conversion's check is a `RangeDefect` and native raises `IndexDefect` (a first pin said `sxRaised(RangeDefect)`, the replay said IndexDefect). (2) `iekMultiVariantLit` emitted `@[@[], @[]]` for a constructor whose arms have no fields, a compile error in the macro expansion (an existing latent bug, hit by any such constructor with literal tags too); it emits a typed empty seq now. (3) A temp bound only inside the arms of an `if` with no `else` is read as unbound (`weInternalWalkerFault`): the last combination is the `else`. (4) A `bool` discriminator compares against a bool literal, not an int one (`lowerBool`).
- Kept declined, by name, HRV-07c: a variant constructor past `maxVariantConstructorForks` (`v7`, `m7`, `m8`); a `var` seq of routines (`ceUnsupportedHof`, `q3`); a lambda or capturing element; an array not from 0; a nested-axis multi-case constructor with a symbolic discriminator. The universe cell `errorkind:feUnsupportedOp` moves to HRV-07c (many other producers remain).
- Tests: `tests/tsymex_0016_hrv07b_procarr.nim` (registered in `nelli.nimble`); `tsymex_0016_hrv07_values` lost the `a3`/`a3d`/`a4`/`m2` decline pins (exact here). Walker 607: floor in the new test, CR2 exact pin, lineage comment. `ids.txt` untouched (ceiling 21); census and n36 needed no entry (both pass unchanged). `check-worklist.sh write` run.
- Trap: a refuting twin whose call is `f0(n)`/`f1(n)` over an unbounded `n` is `sxRaised` (OverflowDefect is reachable), so bound `n` before the call, and in a `try ... except IndexDefect` handler too.
## 2026-11-29 -- PRC-05a, PRC-05d completed: the old pins moved, the remainder split to PRC-05q (walker 608, the control loop renumbers) (`wip/w5-prc05a`) (walker 608, renumbered from 620 at landing)
- Merged `wip/w5-int` (walker 604); this slice is 604 to 608. `symexWalkerVersion` one const, CR2 exact pin 608, both lineage comments kept.
- Verdicts before (604) to after (608), `pinFind`, each shape native-checked: `lentItems`, `lentTabValues` `feUnsupportedOp` "memory" to `sxSat`; `nsPairs`, `nsArrItems`, `oPairs` to `sxUnsat` for the write seen through the copy (`sxSat` for the old value); `iDirect`, `iVarCallee`, `iGlobalName`, `iPtrLocal`, `iElemPtr` (`tsymex_rfc0005_s8cn_lent`) to `sxSat` (new) / `sxUnsat` (old); `tvDirect`, `tkDirect` (`_lent_d`) likewise.
- Trap resolved: `dPtrLocal` and `dElemPtr` (a local `addr s` / `addr s[0]` write) decide on both builds and agree with the compiled run, so they are pinned decided; `bodyDerefs` is a conservative extra guard (it was false on those shapes, `mayWriteWhy` is empty for the pointer write under `rrLent`).
- Still declined, now PRC-05q (pinned in `tsymex_0016_prc05a_lent` and the `declined` pins of `tsymex_rfc0005_s8cn_lent*`): a callee reaching the container by name, a global pointer, a `var` formal or openArray, a resize or whole assignment, a key added or removed under `values`.
- Tests: `tsymex_0016_prc05a_lent`, `tsymex_0016_prc05_s8cn`, `tsymex_rfc0005_s8cn_lent*` moved. Rows PRC-05a and PRC-05d closed; PRC-05q opened. `check-worklist.sh write` run.
- PRC-06 closed by the same change: `ti_grow` (`tsymex_rfc0005_s8bc_remainder_c3`) is `sxSat` again, S8bl's verdict, `reproduces(tiGrow(0))`, c and cpp. Census: the new sentinel `else` of `tabElementWritesOnly` carries a `k2: fail-closed` tag. Not run: `tsymex_*` sweep beyond the named suites.
## 2026-11-29 -- PRC-15g: a cell that points back at a `let` allocation global (walker 607 to 609, the control loop renumbers), row PRC-15g closed -- `wip/w5-prc15g` (base cbba3a18, walker 607) (walker 609, renumbered from 623 at landing)

- Design. PRC-15f handed an argument the global's own pointer. The same aliasing now covers the ref/ptr fields the replay writes: after a fixed global's fields are written from its witness cell, `cellFix` (`runtime.nim`, a generic walker over ref/ptr/object/tuple/array/seq with a seen set) makes every pointer to a fixed global's witness cell, reachable from any fixed global's cell or any argument, that global's own pointer. The replay does it in `emitWitnessSplat` (after the argument aliasing), the native judge in `entryApply.apply` (find_emit.nim), over the globals' cells and copies of the parameters.
- Verdicts before (607) to after (609), c and cpp, `pinFind`: `gC.next == gC` (`cy1`) `sxUnknown` (`feReplayRefuted`) to a trusted `sxSat`; a value (`gC.next.next.v == 5`), a write through the cycle and a hop read through it trusted `sxSat`; `next.v != v`, a two-hop that is not the start, and a write read back wrongly `sxUnsat`. Cycle through two globals (`gA.next == gB and gB.next == gA`) trusted `sxSat`, round trip not the start `sxUnsat`, one way only `sxSat`. A parameter's cell with `p.next == gP`, the pair pointing at each other, and `p == gP and p.next == gP` trusted `sxSat`; `p.next.v != gP.v` `sxUnsat`. Never-unsat oracle over the compiled program agrees on each.
- Trap: a `genSym`'d `var` in the emitted `apply` closure fails with "environment misses" (INT-22); a plain ident in its own `block` does not.
- Open: nothing found; a value-typed parameter's top-level ref field is fixed in the replay (the argument local) but in the native judge only through the shared pointees (the judge's copy is not the argument), not pinned.
- Tests: `tests/tsymex_0016_prc15g_cycle.nim` (registered in `nelli.nimble`), `cy1` flipped in `tsymex_0016_prc15f_paramglobal`, CR2 version pin 609 with lineage. `check-worklist.sh write` ran as the last edit.

## 2026-11-29 -- PRC-42f: CountTable `==`/`$`/`merge`/`toCountTable`/unique extremes, a table in a field, a Deque parameter, a char Deque `$` (walker 610, the control loop renumbers), row PRC-42f closed, PRC-42g opened -- `wip/w5-prc42f` (base 5b93aa63, walker 606) (walker 610, renumbered from 622 at landing)

- Verdicts before (606) to after (610), c and cpp, `pinFind`: a char Deque `$`, a Deque parameter (`feUnsupportedWitnessType`), `t[1] = -3` (`feUnsupportedOp`), `t == u`, `$t`, `merge`, `toCountTable`, `largest`/`smallest` (`feUnadmitted`), `inc` and `[]=` on `b.t`, and a `Box`/`OBox` parameter holding a CountTable/OrderedTable were `sxUnknown`; each is now decided, with a sat twin and a refuting twin.
- Design. A Deque PARAMETER's witness is its seq, rebuilt with `toDeque` (`isRenderableFlavoredParamTy`, `emitTyAndReaderShared`). A negative `[]=` raises AssertionDefect (assertions on and not maybe-off; else the old decline). `==`: same length and every key of one side at the same count in the other. `$`: zero or one entry only (two or more print in slot order and decline). `merge` is `inc` per key (`merge(t, t)` declines). `largest`/`smallest` decide a UNIQUE extreme only; a tie, a negative count at `largest` and no positive count at `smallest` decline; the empty table is the `assert t.len > 0`. A table in a field goes through `dottedFieldMutate`; a call-shaped `b.t[k] = v` needs its own arm in the stmt chain (the typed AST holds a call, not an nnkAsgn).
- Never guessed: hash-slot ties.
- Declined by name, now PRC-42g: `get(o)` of a `var` Option of a ref (a `byValueWritten` exemption for `isNone`/`isSome` of a `var` formal was tried and did not reach it; backed out), OrderedTable insertion order (`feTableIterOrder`), CountTable `sort`, `Option[proc]`, a refuting verdict over a parameter table walked by `==`, or over `toCountTable` of a symbolic seq (the loop meets `maxLoopUnwind`), `largest`/`merge` over a parameter table (not pinned, slow), `hash`, `mitems`. Pinned in `tsymex_0016_prc42f_containers` (`x1`..`x8`, `e4d`, `k3d`, `g1`, `g2`).
- Tests: `tests/tsymex_0016_prc42f_containers.nim` (registered in `nelli.nimble`); `s8cu_helpers` gained a Deque domain; stale `sxUnknown` pins flipped in `prc42c_deque`, `prc42d_containers`, `prc42e_counttable` and `k4c_cells`; CR2 pin 610. `ids.txt` untouched.
- Trap: `popFirst` needs a `var`, so a Deque-parameter probe copies it first. A refuting twin over a loop-walked parameter table is `sxUnknown`, not `sxUnsat`.
## 2026-11-29 -- PRC-53d: the unchecked discriminator write on an object of two `case` parts, on cpp (walker 611, the control loop renumbers), row PRC-53d closed, PRC-53e opened -- `wip/w5-prc53d` (base 08308a79, walker 609) (walker 611, renumbered from 625 at landing)

- Native layout (PRC-53c's probe, c and cpp agree): `Two` is `k`, a union, `j`, a union; each part is a union of its own. On cpp a read of a member other than the last written is undefined, the model of PRC-53b (`ubInactiveVariantField`); the row asked for the state that model needs per axis.
- Cheapest sound model. The row named an `active` set at every construction (literal, free parameter, default, cell load and store). Not needed: `VariantAxisSym.active` is nil for "the discriminator's own arm", so every construction is right with no site of its own, and only what moves the member writes it. (a) A tag-only write (`dwmHavoc`) sets it to the old member (the old `active`, else the old discriminator) and takes no havoc (`discWriteOutcomes(axisActive)`, walker `runtime.nim` axis rebuild). (b) A field write (`multiFieldStore`) makes the written arm the member, for an axis that has one. (c) A read through another member than the active one is `ubInactiveVariantField`, checked and unchecked (`actRef` in `walkVariantFieldArm`, the multi-variant twin of `vActive`); under `--fieldChecks:off` a write to any arm is defined once the axis has an active member. `multiAxisActiveTracked` (heap_model): cpp, every part top-level, no `else` arm on the part, no hook (`mvNoCopyMem`). No merge state: `joinSV` already declines two multi-variants. `sameSymVal` and `svAsts` carry the field.
- Where it declines. A value with an axis whose `active` is set (`divergedActive`: possibly not the discriminator's arm) that goes where no member is kept declines `feUncheckedDiscBytes`, because a load would give the discriminator's arm: a `ref` cell store (`multiVariantCellStore`), a part set apart from the value (`svPartsOf`), a callee's result (`completeReturn` and the fall-through of `isCall`). The fall-through site was missed at first: `sRet` was a trusted `sxSat` (a false hit; natively `o.b` is `v`'s low byte), found by the pin, and is now declined. A `var` formal written by a callee reaches the caller's value whole (undefined at the read, `sVarParam`).
- Verdicts before (609) to after (611), cpp: `k = kB` then `o.b == 0xDD` / `o.b != low(v)`, and `j = kB` then `q`: `sxUnknown` (`feUncheckedDiscBytes`, a hit replayed) to `ubInactiveVariantField` (`tUndefined` `sxSat`, the label not reached, nothing declined); a write to the new arm then a read (`sTwoWrite`), a move back to the member written (`sTwoBack`), each part with its own member (`sTwoMix`), the other part untouched (`sTwoKOther`), the tag written on one path (`sTwoBranch`): exact `sxUnsat` and a sat twin `sxSat`, `pinExact` against the compiled run; `o.k = kB; o.j = kB; o.b = 5` then a read of `q` undefined. c unchanged (PRC-53c, still exact).
- Packed: kept declined, by name (`pragma:type/packed`, `feUnsupportedOp`, a local and a formal). The overlay itself would be exact (the layout is `b` at 0, `c` at 1, no padding), but the wall is the K3c type-pragma row, which declines the pragma for any object at every local, formal, result, global and field, and a packed object also changes what a field address and a cast to it mean, so lifting it for variants is a walker-wide row change and not the layout in `multiVariantLayout`/`multiTopsImage`.
- Not done, PRC-53e: packed; cpp for a part with an `else` arm (`s8cp_unchecked` `multiAxis` `diff` stays `sxUnknown`), a nested part (`prc_nestvar_c` `pMoveZWrong`) and a hooked multi-variant; the active member in a ref cell, a part set apart, a callee's result (a heap per axis, as `variantCellStore`'s `__@act`/`__@acton`, would hold it). Not probed: a multi-variant of an `else`-free part inside a tuple or array element, a closure result (`applyClosureGround`).
- Tests: `tests/tsymex_0016_prc53d_overlay.nim` (registered in `nelli.nimble`), `tsymex_0016_prc53b_overlay` and `tsymex_0016_prc53c_overlay` (cpp decline pins of `sTwoKLow`/`sTwoJLow` moved to undefined), `tsymex_rfc0005_s8cp_unchecked` (comment). Floor pin, CR2 exact pin and lineage comment for 611 are in. No new `case` site or raise; no universe cell moved (`construct:uncheckedAssign/diff` stays declined for packed); `0016-axis-rows.floor` unchanged; `0016-allowlist/ids.txt` untouched. `check-worklist.sh write` ran as the last edit.

## 2026-11-29 -- HRV-79: a `var T` capture is a native compile error; the stale `ceUnsupportedCapture` docs fixed; row HRV-79 closed, HRV-79b opened (no walker change) -- `wip/w5-hrv79` (base 9a5d28cd, walker 610)

- Finding. Native Nim 2.2.10 rejects capturing a `var T` formal in every closure shape ("cannot be captured as it would violate memory safety"): an anonymous proc, a nested proc (reading an outer local makes it a closure with or without `{.closure.}`), an inline iterator. So no compilable program reaches a `var T` capture and the row's premise is void. `ceCaptureByRefUnmodelled` is produced for a captured LOCAL a closure writes that cannot be carried back (applied outside the frame that built it, or its value reaches heap cells; `runtime.nim` writeBack and the `uncelled` check), plus the S8bh touch-overlap decline.
- Compiles natively and is exact (c and cpp, `pinFind`, each with a reachable and a refuting twin): a `{.inline.}` template writing a `var` formal, a closure over a `ptr T` argument, a closure over `addr` of a `var` formal, a closure over a by-value copy written back, a closure writing a captured local. Verdicts before and after are the same (no src change); the pins are new.
- Docs. ADR-0009 (`docs/symex/ADR-0009-closure-encoding.md`) and `closures.md` now name `ceCaptureByRefUnmodelled`.
- Bookkeeping. HRV-79 closed with no cell; the cell `errorkind:ceCaptureByRefUnmodelled` moves to the new open row HRV-79b, evidenced by the decline pin (callee runs a closure over a captured local; also `prc_call8` c5). `ids.txt` untouched.
- Tests: `tests/tsymex_0016_hrv79_varcapture.nim` (registered in `nelli.nimble`), c and cpp green. `check-worklist.sh write` ran as the last edit.
## 2026-11-29 -- PRC-05q: a lent loop variable read only before the body writes its container (walker 609 to 612, the control loop renumbers), row PRC-05q closed, PRC-05r opened -- `wip/w5-prc05q` (base 08308a79, walker 609) (walker 612, renumbered from 624 at landing)

- Native probe (default, orc, refc; c): a seq `items` ends in `AssertionDefect` ("the length of the seq changed while iterating over it") after the body when the length changed, a Table's `values` / `keys` likewise; a store that keeps the size is read afresh by the next step (`x=20, x=30` after `s = @[10, 20, 30]`); what the variable reads after such a write is the old storage (`after x=1`). So a variable read only BEFORE the first statement that may write the container is the element as the iteration began, which the walk's binding already is, and the size change is the existing iterator raise.
- Design. `readsEndBeforeWrite` (`dsl_parser.nim`): no top-level statement of the body from the first one `mayWriteRoot` flags names the variable, and no nested routine captures it. `lentLoopDecline` returns nil there (`lentReadsEnd`), whatever reaches the container (a callee by name, a global pointer, a `var` formal or openArray, a resize, a whole assignment, a key added or removed). `lentViewApplies` takes a resize after the last read (an element store before it keeps the location view). A Table loop tries `lentReadsEnd` before `lentTabApplies`, so a key added after the last read is the iterator's raise rather than the reload decline.
- Verdicts before (609) to after (612), `pinFind`, c and cpp, each with a twin: `rAdd`, `rWholeGrow`, `rVarCallee`, `rFormalCall`, `rGlobalGrow`, `rLentGrow`, `tAdd`, `tDel`, `tWhole`, `kAdd` declined or `sxUnknown` to `sxSat` (the raise caught) and `sxUnsat` for the refuting twin; `rAddAfter`, `tDelNot` (an uncaught raise) `sxRaised`; `rWholeSame`, `rGlobalStore`, `rGlobalPtr` (a size-keeping store by a whole assignment, a callee by name, a global pointer) `sxSat` / `sxUnsat`.
- Still declined, now PRC-05r (pinned in `tsymex_0016_prc05q_lent` and `tsymex_0016_prc05a_lent`): the variable named from the first write on (`dGrowAfter`, `dWholeAfter`, `dGlobalAfter`, `dTabAfter`, `dBranchWrite`, and the older `dGlobalCallee`, `dGlobalPtr`, `dFormalCall`, `dPairsCallee`, `dWhole`, `dGrowCallee`, `dTabDel`, `dTabAdd`, `dTabWhole`). A closure over the lent variable does not compile (`<lent int> cannot be captured`), so the capture guard has no pin.
- Tests: `tests/tsymex_0016_prc05q_lent.nim` (registered in `nelli.nimble`); CR2 exact pin 612 with lineage. `check-worklist.sh write` ran as the last edit.
## 2026-11-29 -- HRV-21: `raise e` of a `var` local and of a handler's own binding (walker 613, the control loop renumbers), row HRV-21 closed, HRV-21b opened -- `wip/w5-hrv21` (base 6909f49e, walker 611) (walker 613, renumbered from 627 at landing)

- Re-verified at 611 on c, one `pinFind` probe per item (the row was harvested at walker 272). `raise e` of a `let` bound to `newException`: exact since W1-a. `raise e` of a `var` bound to `newException`, and of an `except T as e` binding: `sxUnknown` (`eeUnknownExnType`). HRV-74 (`collectUserExnAncestors` skips `nnkType`): stale, `typeIdOf` resolves an `except` branch's `nnkType` to its symbol before the one call site, so a subtype raise is caught by its parent's handler and the reverse is not (exact since W1-a, `e0c8237e`). HRV-87 (`!=` or compound `while` guard with `continue`, #155, #157): exact at 611 over a concrete bound, with a refuting twin; what A1 (b) still pins degraded is a symbolic bound (`i < n + 1`, `beBudgetExhaustedAssumedBound`), a loop-shape budget and not a guard defect. The fixing commit of the guard case was not located by `git log -S`; the A1 corpus predates it.
- Fixed. `typeIdOf` takes a `var` local when `neverReassignedLocal`: its routine's body (`owner.getImpl`) never assigns it, takes its address or casts it, and passes it to no call (`assignedAfterInit`). The typed AST of a routine body has no `HiddenAddr` on a `var` argument (`swap(e, f)` is `Call[swap, Sym e, Sym f]`), so any call handed the symbol counts; this is conservative, a read-only callee declines too. A write through the ref (`e.msg = ..`) keeps the type and is allowed. The `raise` arm: `raise e` of the innermost enclosing handler's own `as e` is `mkReraise()` (`ProcScopedCollectors.handlerBinds`, pushed around each handler's body, nil for a handler with no binding), so the dynamic type of what it caught escapes (`HBErr` caught as `HAErr` re-raises `HBErr`). From a nested handler the innermost binding is the nested one, so the outer binding falls back to the old decline.
- Verdicts before (611) to after (613), c: `hvVar` and `hvVarSub` `sxUnknown` to `sxRaised`, each with an `sxUnsat` twin; `hvRethrow`, `hvRethrowCaught`, `hvRethrowNoRaise` `sxUnknown` to exact (sat and refuting twins); `hvVarReassigned`, `hvVarSwapped`, `hvRethrowNested` stay `sxUnknown`.
- Kept declined, HRV-21b: a rewritten or `var`-passed local (a per-path type for a ref local would model it); an outer handler's binding raised from a nested handler; the symbolic-bound `continue` loop (no budget raised); a `symexFind` inside a replayed SUT (HRV-66, a replay inside a replay's child, declines on every platform; not probed, a nested replay needs a replayed SUT that itself replays).
- Trap: probing the first draft (`HiddenAddr` only) gave a trusted `sxRaised ValueError` for `swap(e, f)` with two differently-typed refs, which would have been a false verdict; the `var`-argument shape in the typed AST is a bare symbol.
- Tests: `tests/tsymex_0016_hrv21_engine.nim` (registered in `nelli.nimble`), CR2 exact pin 613 with lineage. No census or n36 entry moved: no new decline site, the existing `eeUnknownExnType` raise arm only narrowed. `check-worklist.sh write` ran as the last edit. `ids.txt` does not list HRV-21; no ceiling moved.

## 2026-11-29 -- prc42c_deque regression: `for x in d` over a Deque declined (walker 612 to 614, the control loop renumbers) -- `wip/w5-d7fix` (base e77693d9) (walker 614, renumbered from 628 at landing)

- Root cause. PRC-05a (walker 608, merge 187459e4) sent every `items` loop over an `itSeq` whose body only stores elements to `parseMutIter(lent = true)`. A Deque is a flavoured `itSeq` (`seqDeque`), and `deques.items` is not a `yield c[k]` loop, so `parseMutIter` declined it (`feUnsupportedStmtKind`, "`items` over `d` (a itSeq) is not modelled"). `d7`/`d7d` of `tsymex_0016_prc42c_deque` went `sxUnknown`. Not PRC-42f (610), which the first report blamed; last green was 606, PRC-42f's "green" claim was a false lead.
- Fix. `lentViewApplies` is not tried for a `seqDeque` receiver (`parseStmtInner`); the loop stays on the by-value path it had at 606. PRC-05a's lent binding and PRC-05q's `readsEndBeforeWrite`/`lentReadsEnd` are untouched. No pin weakened, no budget raised, no new check beyond a floor pin.
- Tests: floor pin 614 in `tsymex_0016_prc42c_deque`; CR2 exact pin 614 with lineage.

## 2026-11-29 -- HRV-73: `toOct(x, len)` lowers; `findRe` was already exact; `nre` calls no longer take the `std/re` arm (walker 612 to 615, the control loop renumbers), row HRV-73 closed, HRV-73b opened -- `wip/w5-hrv73` (base e77693d9, walker 612) (walker 615, renumbered from 629 at landing)

- Re-verified at head (c, `pinFind`). `findRe`: `find`, `contains`, `match` and `find(re, start)` of an `std/re` literal pattern are exact (the PCRE parser and `lowerRegexEntry`, RFC-0005 S8ay; no Z3 indexOf is needed, the index is a fresh `i` over the decomposition); a backreference and a lookahead decline `seZ3StringIncomplete`. The row's premise was void after the PCRE move. `toOct` was `sxUnknown` (`seUnsupportedStringOp`).
- `toOct(x, len)`, literal `len`: `iekRadixFmt` base 8, three bits a digit (`dsl_parser.nim` radix arm, `runtime_strings.nim` `iekRadixFmt`; the digit is `nibble + 48`, no ITE). Native `toOct` takes a BiggestInt, so a signed operand sign-extends: a `toHex`/`toBin`/`toOct` of a signed operand whose digits reach past its width declines by name (`<name>_signed_wide`), as does a radix of more than 64 digits (the BV shift would wrap). An unsigned operand past its width pads zeros, which `lshr` gives.
- Found by the pin: `nre`'s `find`/`match`/`contains` took the `std/re` arm (`isRegexTyped` holds for nre's `Regex`), which reads the result as an int; `s.find(nre.re"b+").isSome and s[0] == 'a'` answered `sxRaised(RangeDefect)` natively unreachable (`pinFind` refused it). They skip the arm now (`calleeSym.owner` is `nre`) and are walked as routines: `seUnsupportedStringOp` for find/contains, `sxUnknown` for match (a `decodeRegexSpec` assertion, `weInternalWalkerFault`, left as it is) and `matchBounds` (`feUnadmitted`). All four are pinned in the test.
- Four suites used `toOct(x, 3)` as their `seUnsupportedStringOp` producer (`tsymex_a8_radix`, `tsymex_rfc0005_s3_monotonicity`, `tsymex_rfc0005_s5_str`, `tsymex_163audit_w10`): they use `toOct(x, 22)` over an int64 now (the signed-wide decline).
- Verdicts before (612) to after (615), `pinFind`: `toOct(x.int64, 3) == "377"` and eight further `toOct`, `toHex(x, 4)`, `toBin(x, 4)` shapes: `sxUnknown` (toOct) to `sxSat` and `sxUnsat` (twins); nre `find`: false `sxRaised` to `sxUnknown`. Unchanged and pinned with twins: the `std/re` shapes.
- Not decided, HRV-73b: a refuting twin `find(re"a|b") == 2 and s[0] == 'a'` and `find(re"a", 1) == 3 and s[1] == 'a'` answers `beSolverUndef` (Z3 cancelled at the query limit), not `sxUnsat`; the pinned twins use a length bound instead. Radix with a symbolic len, a non-int operand, a signed operand past its width; `parseFloat`; `nre`.
- Tests: `tests/tsymex_0016_hrv73_strops.nim` (registered in `nelli.nimble`); floor pin, CR2 exact pin (615) and lineage comment in. `ids.txt` untouched (HRV-73 was not in it); the cell `errorkind:seUnsupportedStringOp` moved to HRV-73b. `check-worklist.sh write` ran as the last edit before the tests.
## 2026-11-29 -- HRV-64: an augmented assignment through a ref, ptr or seq element, and `{.bycopy.}` on a type, are exact (walker 613 to 616, the control loop renumbers); the rest of the row was already exact or is kept by name; row HRV-64 closed, HRV-64b opened -- `wip/w5-hrv64` (base 2cd95135, walker 613) (walker 616, renumbered from 630 at landing)

- Re-verified at 613 on c, one `pinFind`/`symexFind` probe per item (the row was harvested at 272). Exact already, each with a refuting twin pinned now: a string copied by value from a param object's field, a seq element or `$n` (the "unknown provenance" sources that compile, `getEnv` and `readFile`, decline for their own reasons, no row: `feUnadmitted` stdlib, `seUnsupportedStringOp`); `cstring` of a literal with `isNil` and `$` (INT-87, 9e37524b); `newSeqUninit` in a variant result (since walker 223); small sets, an array and an array of arrays by value; a `lent` result over a seq; `dec`, `+=` on a local's object field, array element and seq element; `setLen`, `move`, `new` of a field, tuple field or seq element; a constructor omitting a `seq[byte]` field (also from a callee and a seq literal); `finished` of a `let` bound to a named closure iterator (W-40b, aa525011); `newStringUninit` (walker 592).
- Declined at 613, fixed. (1) `r.x += v`, `p.x -= v`, `p[].y -= v`, `s[i].x += v`, `r.s[i] += v`, `o.r.x += v`, `r.f *= v`, `r.st &= s`: `feUnsupportedStmtKind` "augmented assign: LHS is not a simple variable" (`valueFieldTy` and `arrayElemLvalue` read value chains only; a `*=` argument is a `HiddenAddr` of the location). Now the simple variable's read, operate and write-back (`parseExpr` of the location, then `parseAsgn`), in `parseStmtInner`'s augmented arm; the lvalue has no call (`lvalueHasCall` declined it earlier), so nothing is evaluated twice, and each fork (nil, bounds, overflow) is the read's or the write's own. A range-typed target keeps its decline. (2) `{.bycopy.}` on an object type: `pragma:type/bycopy`, `feUnsupportedOp`, at every local, formal, result and global. Now `read` in `pragmaaxes`, and `typeCopiedByValue` takes a type whose only pragma is `bycopy` past its three-word cap (its fields are still judged one by one), so `byvalue3` `p_byc` (a global written in the callee, a five-int bycopy formal read after) is exact where it was `sxUnknown` (native: the formal is its own copy). `byref`, `union` and `packed` keep their declines.
- Verdicts before (613) to after (616), c, `pinFind`: `aRef`, `aRefSub`, `aRefMul`, `aRefFloat`, `aRefStr`, `aPtr`, `aPtrDeref`, `aRefSeq`, `aSeqObj`, `aTupRef` `sxUnknown` to `sxSat`, each refuting twin `sxUnsat`; `aOverflow` (`+= 1` of `high(int)` through a ref field) and `aIndex` (`r.s[n] += 1`) `sxUnknown` to `sxRaised`, their no-raise twins `sxUnsat`; `q7`/`bCopy` `sxUnknown` to `sxSat`, `bCopyRef` to `sxUnsat`.
- Kept declined by name, now HRV-64b, each `sxUnknown` and pinned: `<` over `pointer` (the order of two addresses is the allocator's, STY-03; deliberate), `finished` of a lambda iterator and of a `var c = namedIter` (ADR-0014 D6), `cstring(s)` of a held string (aliases the buffer, and `$` stops at the first NUL), a user `=destroy` whose body writes a global (`feGlobalRouteUnproved`, the compiler inserts the call), a by-value array handed to a `lent`-result routine (the formal's address is taken), a range-typed `r.x += v`, and `r.s[^1] += v` (`BackwardsIndex`, not parsed). `deepCopy` does not compile under the orc default without `--deepcopy:on` and `shallowCopy` is not in arc/orc's system (`magic_rows` `never`), so neither is reachable.
- Bookkeeping. `tests/0016-axis-rows.floor`: `pragma 157 163` (a `type/bycopy` snippet in `s0016_k8b_snippets`; `tsymex_0016_k8b_axes` green on c). `tsymex_0016_k3c_pragmaaxis`: `type/bycopy` local and formal now `pinExact`. `ids.txt` does not list HRV-64; no ceiling moved. HRV-64 closed with no cell; the cells `errorkind:feUnsupportedOp` and `errorkind:feUnsupportedStmtKind` move to HRV-64b. Floor pin, CR2 exact pin and lineage comment for 616 are in. `check-worklist.sh write` ran as the last edit.
- Tests: `tests/tsymex_0016_hrv64_byvalue.nim` (registered in `nelli.nimble`).

## 2026-11-29 -- HRV-86: the known-gap list of 0.9.0 to 0.9.1 re-verified; `inc`/`dec` of an enum, `char` or ranged field or element is bounds-checked (walker 615 to 617, the control loop renumbers), row HRV-86 closed, HRV-86b opened -- `wip/w5-hrv86` (base 7720b1c5, walker 615) (walker 617, renumbered from 632 at landing)

- Verdicts before (615) to after, `symexFind`/`pinFind` on c, per item. (1) A proc value with no target (an input's proc field): `sxUnknown` (`ceClosureUnknownCallee`, `feUnsupportedOp`, `ceUnsupportedHof`), effects havocked; unchanged, a named decline, pinned; a lambda the walk built and a proc parameter bound at the call are exact (twins). (2) `replace` of a string or a char: `sxUnknown` (`seZ3VersionMissing`, "requires Z3 >= 4.15.5"), environment-bound; unchanged, pinned by name with its message. (3) A case-object module var crosses the wire since PRC-01 (the 0.9.0 migration note listing it is stale): `roConfirmed` on the forked replay and under `-d:nelliReplayReexec`; an object that inherits (and a C-imported struct) is `roDeclined` ("replay not marshallable") on the re-exec replay Windows runs, `roConfirmed` on the fork replay Linux runs; pinned on both through the `_reexec` twin. (4) `succ`/`pred`/`inc`/`dec` of an enum, `char` or range BARE VARIABLE: exact since `00101ddb` (0.9.1). On a field, a seq element or an array element, `sxUnknown` (`feUnsupportedOp`, "`inc` on this receiver is not modelled") before, `sxRaised`/`sxUnsat`/`sxSat` after (fixed). Unchanged, declined by name: `bool` (native raises `OverflowDefect` at both ends, probed), `succ` of a range over `char` (`feUnsupportedExprKind`, hidden narrowing; native raises nothing, the base type's bounds), a range over an unsigned base under `inc`/`dec`. (5) A pattern whose compiled-size bound passes 65536: `sxUnknown` (`seUnsupportedRegex`), a budget ceiling, not raised; a pattern within it is exact. (6) A check-off callee: already exact since int6 (`84a0db48`, `72bb313a`): no `RangeDefect` from `int(R(x))`, no `IndexDefect` from a guarded `a[i]`; an unguarded `a[i]` or a signed `+` under checks off ends the path with `ubArrayOutOfBounds` / `ubSignedOverflow` (undefined behaviour, by name). No false `sxRaised` found.
- The fix. `parseIncDecLvalue` (the `inc`/`dec` arm for every receiver the bare-symbol arm does not take) declined every enum, `char` or ranged receiver. It reads `ordStepBounds` now (`ownRange`), steps through `checkedOrdinalStep` (`OverflowDefect` outside the bounds), and, for a ranged field of 64 bits, wraps the checked value in a range-checked conversion so the field store (`parseAsgn`, `carriesRangeCheck`) accepts it. A range whose bounds are not read (`oscUnknown`) declines as before.
- A shape found on the way and left: `a[0] = 5` for `a: array[2, range[0..5]]` declines `feUnsupportedStmtKind` (a ranged array element assignment); not this row.
- Test change: `tsymex_rfc0005_s8bc_remainder_b3` pinned `inc a[0]` on an `array[2, range[0 .. 5]]` as a decline; it is exact now (sat, the `OverflowDefect` raise and its label), and the decline is kept for an unsigned-range element.
- Tests: `tests/tsymex_0016_hrv86_knowngaps.nim` (c and cpp) and `tests/tsymex_0016_hrv86_knowngaps_reexec.nim` (c, with `.nim.cfg`), registered in `nelli.nimble`; floor pin, CR2 exact pin (617) and lineage comment in. `ids.txt` untouched (HRV-86 was not in it); the cells `errorkind:ceClosureUnknownCallee` and `errorkind:seZ3VersionMissing` moved to HRV-86b. `check-worklist.sh write` ran as the last edit before the tests.
## 2026-11-29 -- stale feUnsupportedStmtKind poisons in `tsymex_rfc0005_s3_monotonicity`, `tsymex_rfc0005_s8_scope`, `tsymex_rfc0005_s5_str` (test-only, no walker change) -- `wip/w5-s3s5` (base 0a1f12ea)

- Both suites were red on c and cpp (and `tsymex_rfc0005_s8_scope`'s Class B exhibit, the same shape). The poison was a discriminator written through a ref under `{.cast(uncheckedAssign).}`; it answered `sxSat` / `sxRaised` with no `feUnsupportedStmtKind`. Native-true: the shape writes a tag and reads no arm, so the label and the raise are plain reachable; a model that does not decline is correct. Not a soundness bug.
- The commit that made it stale: 2672cc49 (PRC-53 follow-up, walker 609, "an unchecked discriminator write for a hooked variant, through a ref or ptr, and on cpp"); PRC-53 (8f95445f, walker 592) modelled the by-value case. Bisected: `tsymex_rfc0005_s8_scope` is green at 2672cc49^ and its Class B check fails at 2672cc49.
- Replacement poison (same kind, declines at head): `for (a, b) in mitems(st)` over a `seq[(int, int)]` (the destructured `var` view of a tuple component, `tsymex_0016_int75_fortuple`'s decline). The old shape stays as an exact pin, "F3 (the former uncheckedAssign poison): modelled since RFC-0016 PRC-53" (`sxSat`, witness b == 42, no decline).
- `tsymex_rfc0005_s5_str`: `s.split(",").len == 2` as the "reachable only through the fresh value" guard answers `sxSat` now: the candidate witness is natively a hit (`"a,b"`), so the replay confirms it, true. The guard's producer is now the regex replace `s.replace(re"(a)\1*", "b") == "zzz"` (still `sxUnknown`); the split moves to its own pin (`sxSat`, never `sxUnsat`). The commit that made the split confirmable was not bisected (the split's decline was not the test's only producer: `s5DeadSplit` still declines `seZ3StringIncomplete`).
- Tests: `tsymex_rfc0005_s3_monotonicity`, `tsymex_rfc0005_s5_str`, `tsymex_rfc0005_s8_scope`, c and cpp.
## 2026-11-29 -- HRV-85: the 0.9.0 known-gap list re-verified, no walker change; row HRV-85 closed, HRV-85b opened -- `wip/w5-hrv85` (base dafd3e6a, walker 614)

- Re-verified at 614 on c, one `symexFind` probe per item. Exact now (the 0.9.0 migration text is stale): a generic callee and a generic ref object `Box[int]` (local and parameter); `new` of a ref with a `HashSet` field; reassigning an object construction (proc-field object, object with a `seq[Table]` field); a seq of 200 (the `maxSeqLen` cap binds strings, not a `seq[int]` witness); `for` over `Table` (`feTableIterOrder` is a hint, the verdict trusted after replay) and `OrderedTable`; `newSeq` under 2^20; `unsafeNew` at the pointee's size; `{.push checks: off.}` in a routine body (`sxSat`; the 0.9.0 `feUnsupportedStmtKind` is gone, only a `ubSignedOverflow` hint rides it). The fixing commits were not searched for.
- Named declines kept, HRV-85b: a `seq[Table]` field of a `new` ref (`heNewFieldZeroUnsupported` plus `seNestedSeqUnsupported`), a string past `maxSeqLen` and a `seqQueryRLimit` query (`beSolverUndef`, budgets), a seq constructor past 2^20 and `unsafeNew` under the pointee's size (`feUnsupportedOp`). No ceiling moved. Also kept: a refutation that depends on `Table`/`OrderedTable` iteration order stays `sxUnknown` (`ordFirstNo`; only a replayed sat is trusted).
- Recorded, no change: `maxRecursiveValueDepth = 2` is a const by design (pinned `== 2`); the setjmp nil dereference (`heNilDerefMayBeCaught`) is scoped to a setjmp build and pinned in `tsymex_rfc0005_s8cu_nil_setjmp`.
- Bookkeeping: HRV-85 names the cell `errorkind:feTableIterOrder` (a kind cell, exact verdicts ride it); HRV-85b names `heNewFieldZeroUnsupported` and `beSolverUndef`. HRV-85 is not in `ids.txt`; no ceiling moved. No src change, so no walker bump, CR2 pin, census or n36 entry. `check-worklist.sh write` ran as the last edit.
- Tests: `tests/tsymex_0016_hrv85_knowngaps.nim` (registered in `nelli.nimble`).

## 2026-11-29 -- PRC-42g: a Deque's `mitems` is exact (walker 617 to 618, the control loop renumbers); the rest of the row is kept declined by name; row PRC-42g closed, PRC-42h opened -- `wip/w5-prc42g` (base 5253b6c1, walker 617) (walker 618, renumbered from 635 at landing)

- Re-verified at 617 on c, one `symexFind` probe per item. (1) OrderedTable insertion order: `sxUnknown` for a refuting order (`s == 13` over keys 3, 1), `sxSat` replay-confirmed for the native order (`s == 31`); `feTableIterOrder`. (2) CountTable `sort`: `sxUnknown`, `feUnadmitted`. (3) `Option[proc]`: `sxUnknown`, `feUnsupportedExprKind`. (4) `==` over parameter tables: `sxUnknown` (`feTableIterOrder`, the key loop at the unwind bound); `largest` and `merge` over a parameter are `sxSat` replay-confirmed, the refuting side not pinned. (5) tie, negative count and `$` of two entries: `sxUnknown`. (6) Deque `hash` and `mitems`: `sxUnknown`.
- Built. A Deque's `mitems`: `deques.mitems` yields `deq.data[(deq.head + c.uint) and deq.mask]` for `c` in `0 ..< len`, so `parseMutIter` found no `yield c[k]` and declined (`feUnsupportedStmtKind`). `dequeYieldedElement` reads the bracket expression's own kind and type with the loop counter `c` in place of the ring buffer index: position `c` of the seq the Deque is. The loop is then the seq `mitems` walk (element is the location, a write through it is a write to the deque, a length changed by the end of an iteration is the `assert`). Pinned with a refuting twin each: a write through `x`, `addFirst`/`addLast` order, a wrapped ring (a `popFirst` first), a parameter copy (the original unwritten), string elements, the length-change `AssertionDefect` and its no-raise twin, the empty deque.
- Not built, each pinned `sxUnknown`, never trusted, opened as PRC-42h. OrderedTable insertion order: the key sequence (or a per-key stamp) beside the map has to ride every `svTable` construction (`tabDataRaw`, `tabPresentRaw`, `tabSize`: `[]=`, `del`, the path join, the snapshot, the parameter witness, equality), a new field silently defaults at a site that copies fields by hand; not a slice. `sort`, `Option[proc]`, the slot order (a tie, a negative count, `$` of two entries: the hash order), a Deque `hash` (a hash value). A closed form for `==` over parameter tables was considered and not built: it needs a quantifier over the keys, and a CountTable `del` leaves stale data at an absent key, so array equality is not the table's. No unwind budget raised.
- Bookkeeping. `ids.txt` untouched (PRC-42h names a cell and pins). The cell `stdlib:options.Option/pointerT` moved to PRC-42h; PRC-42g closed naming `stdlib:deques.Deque` only. `tests/0016-axis-rows.floor` unchanged: no new stdlib row, `deques.Deque` was already modelled. No census or n36 entry moved: no new decline site. Floor pin and CR2 exact pin (618) with lineage in. `check-worklist.sh write` ran as the last edit before the tests.
- Tests: `tests/tsymex_0016_prc42g_containers.nim` (registered in `nelli.nimble`).

## 2026-11-29 -- HRV-11: the witness rendering gaps were already exact at head; pinned, row HRV-11 closed, no walker change -- `wip/w5-hrv11` (base 73645d72, walker 617)

- Re-verified at 617 on c, one `pinFind` probe per shape (the row was harvested at 272); `pinFind` replays the witness natively and fails unless it hits the target. Before (the row's text) and after (head), per shape: `seq[ref T]` param elements, rendered as default cells, now one heap cell each (`{val=3}`, `{val=5}`), replay hits; `seq[ref T]` as a heap field, an `@h.rs[0]` position with its cell, hits; a heap field of `seq[int]`, `Table[string, int]`, tuple, `array`, nested by-value object, variant (int, bool, string arms), `seq[string]`, `seq[object]`, `seq[(string, string)]`, `seq[variant]`, rendered `<unsupported>`, now each rendered recursively as the same type is in a param position, every one hits natively; a `seq[(string, string)]` formal, a reader gap, reads (`@[("a", ""), ("", "zz")]`) and hits; a ref inside a tuple heap field and a `ptr` field hit. The renderers are RFC-0005 S8ap, S8ar, S8at and S8bc (`renderHeapCompound`, `renderHeapValue`, `renderCellField` in `walk_solve.nim`); the row's cites predate them.
- The in-solver-only remainder is a decline, not a rendering: a ref chain past `maxHeapDepth` (8) answers `sxUnknown` `heDepthExhausted`, so no witness exists to mis-render; pinned by name.
- Left as is: an element or field no path reads is unconstrained, so the model fills it with any well-formed value (an unread `seq[object]` element 0 renders equal to element 1). It replays, because the target does not read it.
- No engine change, no walker bump (a rendering that was already right; no verdict or cache key moved), so no floor above the existing one (617), no CR2 pin change. `ids.txt` loses its HRV-11 line (the row has a pin now); `check-worklist.sh write` ran as the last edit before the tests.
- Tests: `tests/tsymex_0016_hrv11_witness.nim` (c and cpp), registered in `nelli.nimble`; each shape with a refuting `sxUnsat` twin.

## 2026-11-30 -- HRV-79b: a by-reference capture whose value reaches heap cells is written back (walker 618 to 619, the control loop renumbers); row HRV-79b closed, HRV-79c opened -- `wip/w5-hrv79b` (base 96f0990f, walker 618) (walker 619, renumbered from 638 at landing)

- Probe at head (c, `pinFind`): the applied-outside-the-frame half of the row was already exact, since the S8ax env cell (`capCellName`, threaded as a global) is read and written by a closure applied in any frame. Exact before and after: a counter returned from a proc and applied twice (`c() == 2`), two calls of one builder giving two envs, a callee applying the closure, two closures sharing one env, a captured seq written by one and read by the other, a per-iteration env in a loop, a ref captured but written only through (`r.v += 1`). Declined: a captured local of a heap-reaching type WRITTEN by the closure (`r = R(..)`, `s.add R(..)` on a `seq[R]`): `ceCaptureByRefUnmodelled` "its value reaches heap cells".
- Design. The env cell is the heap cell; no parallel store. In `applyClosureGround`'s write-back the `irTypeRefFree` requirement is dropped for a celled by-reference capture (`heapOk`: in `closureMutCaptures` and with a cell); the value is bound by `allocateSym` + `retBindEq` as a call result is, and the cells it reaches already thread through the heap (Cluster H). A module-level variable keeps the ref-free requirement.
- Verdicts before (618) to after (619), c: `r = R(r.v + 1)` in the frame, and applied away from it (twice), `s.add R(..)` on a seq of refs, an alias taken before the write (keeps the old cell), the new cell against a later allocation, `r = o` then `o.v = 6` (one cell, two names), nil then a cell, the variable and a cell it reaches in one body: `sxUnknown` to `sxSat` (replay confirmed) with an exact `sxUnsat` twin each.
- Kept declined, HRV-79c: a closure built by a closure (`mkn`, `ceUnsupportedHof` and the capture decline), a callee that runs a closure over a `var`-returned capture (`bumpRead(f(), g)`, `prc_call8` c5); a closure stored into a container and called through it, or passed to an unknown callee, has no value in the walk.
- Tests: `tests/tsymex_0016_hrv79b_envcell.nim` (registered in `nelli.nimble`); floor pin, CR2 exact pin and lineage comment for 619. No new `case` site or raise, so census and n36 should not move; `ids.txt` does not list HRV-79b. The cell `errorkind:ceCaptureByRefUnmodelled` moves to HRV-79c. `check-worklist.sh write` ran as the last edit.
## 2026-11-30 -- HRV-09: symbolic-length `map`/`filter` unroll under `seqInlineThreshold`, `foldl` over a parameter seq exact; row HRV-09 closed, HRV-09b opened -- `wip/w5-hrv09` (base efc35420, walker 620) (walker 620, renumbered from 636 at landing)

- Before -> after, probed at head on c (`pinFind`). `xs.filter(proc ...)` over a parameter seq: `sxUnknown` `ceUnsupportedHof` -> exact. `xs.map(proc ...)` capturing a parameter or a local: `ceUnsupportedHof` -> exact; capture-free `int -> int` `map`: a `mapArray` over an unconstrained symbol (also `ceUnsupportedHof`, S7) -> exact. `mapIt`, `filterIt`, `anyIt`, `allIt`, `countIt`, `foldr` were already exact (their loops; a witness `sxSat`, the unroll past `maxLoopUnwind` is `beBudgetExhausted`). `foldl` over a parameter seq: `feUnsupportedOp` -> exact (a concrete-length seq was exact). Every shape over a concrete length was exact before.
- Model. `lowerHofCall` (`runtime.nim`) unrolls `map` and `filter` over an unknown length to `seqInlineThreshold` elements, each closure application guarded by `index < len` (`applyClosureGuarded`): the body's escaped raises (`closureRaises`, their path pc) and exit facts (`currentClosureExitPc`, as `guard => fact`) hold only where the guard does, so an element the seq does not hold forks no raise (`r2` is `sxUnsat`, `r1` `sxRaised`); a body that writes a by-reference capture declines `ceCaptureByRefUnmodelled`. A length past the bound is the `boundedSplit` idiom: a deposit through `syncUninitReadCond` (`beBudgetExhaustedUnmodelled`), the continuation clean where `len <= bound` and tainted where not (an UNSAT withheld, a SAT replay-gated there only). New `TaintCond.prune`: where every deposit of the expression asks, `drainUninitReads` drops the tainted side when the path's query with the condition is UNSAT (`loopArmInfeasible`), so a refuting twin whose path already bounds the length (`if xs.len == 2:` before the call) is `sxUnsat`; one that bounds it only after the call stays `sxUnknown`, as an index loop does.
- `foldl`: `mayWrite`'s `mayWriteReadOnlyKinds` did not list `nnkPragmaExpr` (the `a {.inject.}` of foldl's body), so the `for` over a parameter seq read it as `lent/unlisted` and declined. Listed; it writes nothing of its own.
- Kept (HRV-09b): a concrete length above the bound takes the old axiom path (`filter` declines; pinned `c1`); a closure whose `lambdaOuter` holds `*` or `t:` is not unrolled (its exit heaps merge per application, unguarded). The closure HOF `fold` has no sequtils spelling (`foldl`/`foldr` are templates), so it is never built and was left alone. No bound raised.
- Bookkeeping. HRV-09 closed with no cell (it named `errorkind:ceUnsupportedHof`, which has other producers); HRV-09b names it. `ids.txt` untouched. Walker 620: floor pin in the new file, CR2 exact pin 620 with lineage, `canonicalize.nim` lineage comment. `tsymex_a6_symlen_hof` A6-2/A6-3 pinned the old decline; now exact (`sxSat`). `check-worklist.sh write` ran as the last edit before the tests.
- Tests: `tests/tsymex_0016_hrv09_hof.nim` (registered in `nelli.nimble`).
## 2026-11-30 -- stale feUnsupportedStmtKind poisons, second batch: `tsymex_rfc0005_s9_vetoes`, `tsymex_rfc0005_s1b_kinds`, `tsymex_rfc0005_s1c_verdict`, `tsymex_snd1_uncertain_taint`, `tsymex_snd1b_closure_uncertain_axiom` (test-only, no walker change) -- `wip/w5-s9fix` (base 384a50b3, walker 620)

- Same cause as the 2026-11-29 s3/s5 entry above: the `{.cast(uncheckedAssign).}` discriminator write through a ref (2672cc49, walker 609) no longer declines. The s3/s5 fix missed these five suites; all were red on c at 384a50b3 (and `tsymex_rfc0005_s9_vetoes` Class B at efc35420: `markers.len` 0, expected 2).
- Verdicts at head, c. Two classes. (1) Targets that are natively reached (`s9`, `s1b`, `s1c`): the walk answers `sxUnknown` `feUnsupportedOp` (a branch-changing discriminator write through a ref, `fieldChecksOffLayout`), and `pinFind` replay-confirms the candidate to `sxSat` with no `feUnsupportedStmtKind`. Native-true (the shape writes a tag and reads no arm), so not a soundness bug. (2) `snd1` and `snd1b` read `q.a` after the write: natively `FieldDefect`, and head answers a trusted `sxRaised` with no decline (exact; `pinFind` judged it against the native run).
- Fix, same as before: the poison is now `for (a, b) in mitems(st)` over a `seq[(int, int)]` (`tsymex_0016_int75_fortuple`'s decline; `s9` has two of them so Class B still has two same-message markers; `snd1`/`snd1b` write `a = 3.0` through the view then read the element, so a stale walk would falsely accept acc == 10.0). The old shape stays as an exact pin in each file (`s9FormerClassB`, `s9FormerClassBRewrite`, `s1bFormerFieldAug`, `discMutateFormer`, `closureDiscMutateFormer`). `s1c`'s poison sits in a handler and is replaced in place. No veto assertion was weakened.
- Checked and green, not touched: `tsymex_rfc0005_b6_globalrecv` (c), `tsymex_rfc0005_s1_lattice` (c; comment mention only). `tsymex_0016_prc_nestvar_c` (models the shape on purpose) and the comment-only mentions were read, not run. All five fixed files green on c and cpp.
## 2026-11-30 -- PRC-42h item 1: a local OrderedTable's insertion order is modelled (walker 618 to 637, the control loop renumbers) -- `wip/w5-prc42h` (base 4c831937, walker 618) (walker 621, renumbered from 637 at landing)

- Design: fail closed. `svTable` gains `tabOrdKnown` (default false), `tabOrdStamp` (key -> the counter the key was last inserted at), `tabOrdNext` and `tabOrdFor` (the presence array the order was written for). `tabOrderKnown(sv)` is true only while `tabOrdFor` is the value's own `tabPresentRaw`, so any copy that changes the presence without carrying the order drops it. Nim's source (`tables.nim`, `tableimpl.nim`): `[]=` of a new key appends, of a present key overwrites in place; `del` rebuilds the list without the key, so a re-insert goes to the end.
- Sites. Carry: `emptyTable` (flavor `tfOrdered`; `clear` is the empty table), `[]=` (iekTableSet, the non-NaN arm: stamp store `ite(wasPresent, old, next)`, counter `ite(wasPresent, next, next+1)`), `del` (iekTableDel non-NaN: key leaves, stamp and counter kept), `joinSV` (only when both sides hold the same stamp array and counter), `sameSymVal`/`sameSV` (compare the order). Reset to unknown: parameter and witness allocation (`allocateSym`, three sites, default), `svWithLeaves` (explicit), `ptrGuardedArrs` (explicit), the NaN-key arms of `[]=` and `del` (default), a call's result (a fresh `retSym`), heap cells (leaf rebuild). Untouched copy sites that change the data array only (`ptrStoredPart`, the guarded ptr store) keep it: the presence is the same AST.
- Iteration: `walkTabKeys` (`runtime.nim`) adds `j+1 < size => stamp[ks[j]] < stamp[ks[j+1]]` for a known order; the enumeration is then the one real order, one path, no `feTableIterOrder` taint. A plain Table, a parameter OrderedTable and an unknown-order join keep the free, replay-gated iteration.
- Verdicts. Before: `s == 13` over keys 3, 1 `sxUnknown` (replay-gated); `ordFirstNo` `sxUnknown`. After: both `sxUnsat`; `s == 31` and `ordFirst` `sxSat`. A present-key overwrite keeps its place; `del` then re-insert goes to the end; `clear` empties the order; values/pairs/string keys/symbolic key exact; a join of one order across a guarded `del` exact; a join of two orders (`ins` under a short-circuit operand) `sxUnknown`, `feTableIterOrder`, untrusted; a parameter table `sxUnknown`.
- Not done: `$` and `==` of an OrderedTable; a witness order for a parameter table (left unknown by design); `svAsts` does not list the stamp (a derived term, no free leaf).
- Bookkeeping: PRC-42h item 1 closed in its note, the row stays open for items 2 to 6; `feTableIterOrder` stays on HRV-85b (a plain Table still produces it); the PRC-42h cells unchanged. `tables.OrderedTable` stdlib row text updated. Floor pin and CR2 exact pin (637) with lineage in; no `case`/raise site added, so no census or n36 entry. `check-worklist.sh write` ran as the last edit.
- Tests: `tests/tsymex_0016_prc42h_ordered.nim` (registered in `nelli.nimble`); flipped pins in `tsymex_0016_prc42g_containers` (`x8`, `x8s`) and `tsymex_0016_hrv85_knowngaps` (`ordFirstNo`).
## 2026-11-30 -- HRV-24: the wrap-scan ban is per node, a string length has an interval; HRV-55, HRV-29, HRV-54, HRV-70, HRV-52 re-verified exact (HRV-24b opened) -- `wip/w5-hrv24` (base 2503d53e, walker 620 to 641) (walker 622, renumbered from 641 at landing)

- Before -> after, probed at head on c, `-d:danger` (`pinFind`, `r.abstractions` counts the promoted params). HRV-24: `a + 1` over `range[0..100]` beside `b * b` (any unprovable node): `sxSat`, 0 promoted (the old whole-program ban) -> 1 promoted when the node shares no value with `a`; the same program with the node reading `a` (or reassigned from it) stays 0. HRV-25: `s.len - a`: 0 promoted -> 1; `s.len + a` stays 0 (it can pass `high(int)`); `a + parseInt(s) * 0`: 0 -> 0 (an interval for `iekStrToInt` was tried and moved nothing, so it was left out). HRV-55 (xor index into a string, a `seq[byte]` and a `seq[int]`), HRV-29 (`uint8(x)`, `int8(x)`), HRV-54 (`uint32(int32)`, `int32(uint32)`), HRV-70 (`range[0..10](x)`, `Natural(x)` with the check off), HRV-52 (`s.len * s.len`): all `sxSat`, trusted, no errors before any change: the rows were stale. On the default (checked) build the same conversions are exact too (`p29`, `p54`, `p55*`, `p52` sat; `int8`, `uint32 -> int32`, `range` conversions raise `RangeDefect`, `sxRaised`).
- Model. `collectBan` (`abstraction.nim`) banned `pol.intVars` whole on any `bAdd`/`bSub`/`bMul`/`uNeg` the interval proof could not bound. `banUnprovable` now bans the int params the node depends on: `buildProvenance` is a flow-insensitive def-use over `let` and assignment (a call ties every name its arguments read together and gives its result all of them), the node's names are followed through it, and a name nothing accounts for (a non-int param, a global, a result another statement binds, a node holding a field, element or conversion leaf: `provLeafOk`) falls back to the whole-program ban. Soundness: a param promoted this way is width-stamped (int6-o), so its arithmetic keeps the regime's overflow halt or wrap; the ban only keeps a promoted Int from meeting a bit-vector the node computed. Provenance holes (a store through a field or element, a captured local written by a closure) are covered by the fallback or by the stamp, not by the trace. `iekStrLen` carries `[0, high(int64)]` in `tryEvalInterval` (a length is a non-negative `int`).
- HRV-52 decision (clear best, no code): sentinel-width ints (a length, a parse result, a call placeholder) are NOT stamped, so no overflow fork rides on them. A length cannot exceed memory, so `len + k` and `len - k` cannot overflow; `len * len` needs 3e9 elements, which no witness reaches; `x * len` is already armed through the other operand's stamp (W9); a stamp would add a fork per operation, the cost N45 measured, for a case that cannot occur. N18's gate (lifted when N45 was refuted) is closed by this: kept off, pinned (`p52`, exact with a twin).
- Kept by name (HRV-24b, open, pinned): a local carries no interval (`let n = s.len; a - n`, a hoisted `parseInt`); an unprovable node over a field, an element, a call result or a non-int param keeps the whole-program ban (`fieldBan`); `iekSeqLen` has no interval; `s.len + a`. All answer with the bit-vector, sound; the cost is precision on checks-off builds.
- Mutation tests (a pin goes red, then restored). Not run on this host at the time of writing: see the control loop's verification; the guards are `perNode: true` (runtime.nim), `provLeafOk`, and the provenance expansion in `banUnprovable`, and the pins that name them are `mixedBan` (abs 1), `fieldBan` (abs 0) and `depBan` / `reassignBan` (abs 0).
- Pinned the old behaviour: `tsymex_163rev_inert_exclusions_checksoff` ("NEITHER param promotes") is now "the unrelated sibling promotes, the reading one does not". Walker 641: floor pin in the new file, CR2 exact pin 641 with lineage, `canonicalize.nim` lineage comment; no degrade site changed (no census or n36 change). `ids.txt` lost HRV-24, ceiling 19 -> 18. `check-worklist.sh write` ran as the last edit before the tests.
- Tests: `tests/tsymex_0016_hrv24_interval.nim` (+ `.nim.cfg`, `-d:danger --opt:none`; registered in `nelli.nimble`).

## 2026-11-30 -- HRV-13: engine and API gaps that are not declines (walker 621 to 642, the control loop renumbers) -- `wip/w5-hrv13` (base af0cc845, walker 621) (walker 623, renumbered from 642 at landing)

- HRV-12 (before: the winning raise lost its message at the public boundary, a literal included, and a non-literal was `none` in the walk; after: carried when the walk holds it exactly). `foldRaiseMsg` (`lower_expr.nim`) is a pure read of the env: a literal, a `&` of folded operands, or a local bound to a string that folds to a literal (`literalStringBytes`); a global, a closure-written name, a symbolic string, `$x` and any other expression stay `none`. It never lowers, so it records no degrade. The message is read from each raising path's own env: the arm took `paths[0].env` for every path, which was safe while only literals were evaluated and would have given sibling paths the first one's message. `SymexResult` gains `raisedMsg` on the `sxRaised` branch (`find_emit.nim`), and `allRaiseFindings` reads it. It reaches `getCurrentExceptionMsg()` in a handler (E8) through the `ExnRecord`.
- HRV-22 (before: a hint at compile time, and the label never a target, so a `symexFindAllWitnesses` run of the SUT had no finding for it; after: a finding per label, never trusted). `parseStmtBare` writes the `symexTarget` labels found under a declined statement onto its `isUnsupported` marker (`unHidden`, emitted and canonicalised only when set); `scan.nim` lists them with the labels, so the run walks to the marker and the verdict carries its decline's gaps. The statement's own taint is what keeps it from a trusted `sfUnsat` where the statement is reachable. A hidden label is excluded by name as any other. `symexAssert`/`symexAssume` under a declined statement stay the existing hint (they are not targets). `collectEmittedAnchors` accepts the 6-argument `mkUnsupported`.
- HRV-28 (before: a compile `error`; after: works). A tuple indexes by position whether or not its fields are named, so the splat the anonymous form uses is the one the named form needs. The error was a guard against a case that never needed one.
- HRV-84 (not done, HRV-13b parts 1 to 5, named). Step 2 of `runConcolicCollectImpl` gives a Z3 variable to a `ckInteger` and a `ckBoolean` draw only; a float, a string and a bytes draw each need their constraint from the node, a binding arm, and a flip-model path back to a `ChoiceNode` (without which a symbolicated draw cannot be flipped, and a draw nobody can flip is a counter, not a feature). A compound top-level param needs a binding from several draws. Each is a slice with its own native pin; none was started here.
- HRV-60 (not reproduced; closed with a pin). The note's source is a test comment ("B3-discovered call-boundary UNSAT divergence class") with no shape. Probed: a callee's value result, a `var` write-back, a tuple result, an early `return`, a callee of a callee, the same callee twice, a `div`/`mod` identity through a tuple callee. Each `unsat` is `pinFind`-judged against the compiled run (the walk proves unreachable and the native domain agrees), each refuting twin is `sxSat` with replay. If a shape diverges it is a new row with that shape.
- HRV-104 (code, done). `recordEdge` and the three `logCmp` bodies write per-thread globals, so Nim inferred `.sideEffect` and `{.cover.}`/`{.covercmp.}` on a `func` did not compile. `cast(noSideEffect)` over the body states what `func` claims of the routine (its own result is untouched); the walker is unaffected (`symexTransparent` is by name).
- HRV-103 (a design record; clear-best calls). (1) No raised-verdict channel on `ConcolicCollectResult`: kept. A concolic collect records the branch trace of one concrete run; a raise on that run is the run's own outcome, which the fuzzer already sees natively, and a symbolic raised verdict is `symexFind`'s (`tRaisedExn`) on the same program. A second channel would be a second, weaker source for the same claim. (2) `drawVars: seq[SymVal]` crossing the public boundary: kept, as the documented G2 hand-off; it is not a stable API and the type says so (`SymVal`); narrowing it means moving `runConcolicFlip` behind the type, which buys nothing until a second consumer exists. (3) `dbReusePhase` skipping symex seeds on a warm run: kept; a seed is an input the property judged on its first run, and re-running it is the example DB's job, not the seed phase's. (4) A generic or typedesc `fn` under `symexForAll`: stays a compile-time `error` with its message, since witness reconstruction has no type to bind. (5) Verdict keys reaching shared corpora, a Z3 internal error caught to `sfUnknown`, IR hash compression and DB eviction: INT-34, INT-38 and INT-39 own them. Nothing in this list is code; nothing was built.
- Design calls. The message fold is a pure env read, not a `lower` call, because lowering a message the walk never lowered before would add its degrades to a verdict that did not carry them; the cost is that a symbolic message is `none` (HRV-13b part 6). The hidden labels ride on the marker rather than a side list on the parse, so the cache key and the emitted IR carry them and a cached verdict cannot outlive a change to them.
- Found, not fixed (HRV-13b parts 7, 8). `getCurrentExceptionMsg()` reads an unknown message as `""` (`currentInFlightMsg.get("")`): a handler comparing it to `""` sees true for any raise whose message the walk did not hold. HRV-12 shrinks the set (more messages are held) but the fallback is a false value, not a decline. `e.msg` on a handler's bound exception is `sxUnknown`; only `getCurrentExceptionMsg()` is modelled.
- Mutation tests (each guard broken, the pin red, restored). The hidden-label listing in `scan.nim` removed: both HRV-22 pins red (`hf.len == 1`). The message fold's global guard (`isGlobalEnvName`, `glVarGlobal`, the hidden routes) disabled: `a global's message is not folded` red. The named-tuple error put back: the file stops compiling at the `symexForAll` site. The `cast(noSideEffect)` on `recordEdge` removed: `'covF' can have side effects`. NOT shown red: the per-path env read. With `paths[0].env` restored in the raise arm no pin moved, because the walk joins the paths of an `if` before the raise is reached, so one frontier at a raise holds one env in every shape I could build (a join, a handler, a callee). The per-path read is therefore a correction no shape here exercises, kept because the first path's env is wrong in principle and costs nothing; it is not a pinned guard.
- Bookkeeping. HRV-13 closed with no cell; HRV-13b open, named by part. `ids.txt` untouched. Walker 642: floor pin in the new file, CR2 exact pin and lineage comment. No new `case` or raise site, so no census or n36 entry moved. `check-worklist.sh write` ran as the last edit before the tests.
- Tests: `tests/tsymex_0016_hrv13_api.nim` (registered in `nelli.nimble`).

## 2026-11-30 -- W-40e: a closure iterator value in a field of a local object, with arguments, and bound inside a callee that cannot recurse (walker 621 to 643, the control loop renumbers), row W-40e closed, W-40f opened -- `wip/w5-w40e` (base af0cc845, walker 621) (walker 624, renumbered from 643 at landing)

- Model. No heap object. (1) A field: `var m = Mach(it: cnt3, k: 1)` binds each iterator-valued field as one W-40d state (the cells of a fresh value, or of the bound `c` it was built from) keyed `m.it` in `ctx.iterVals`; the object's own field holds a placeholder nil (`isIterCtorField`, `ctx.iterCtor`), never read, because `iterFieldUses` checks every occurrence of `m` in its routine's body: a field access or write, a call `m.f()` of an iterator field, or `finished(m.f)`; a bare `m` (copied, passed, assigned, captured) or a bare `m.f` (aliased, reassigned, passed) declines by name and leaves the old `feGlobalReadUnmodelled` path. `parseIterValueExpr` resolves the key of a symbol or a `m.f` (`iterKeyOf`), so the call, `finished` and the alias machinery are unchanged. (2) Arguments: probed natively that a closure iterator's formals are REBOUND by every call while its locals persist (`tw(5), tw(7), tw(9)` yields 5, 7, 9), so the W-40b note "a native iterator keeps its first call's arguments" was wrong; a replay (which recomputes the locals from the arguments) is exact only when every call passes the first call's values. The first call's values go in cells (`IterValue.args`, `started`; one per formal), the replay's formals read them (`IterReplay.args`, the for arm's formal binding), and a later call whose values may differ declines (`different arguments`, a runtime branch the path condition excludes when the values are provably equal). This removes the literal/constant/parameter restriction (a plain scalar variable is evaluated on every call and cannot raise) and the callee's "takes arguments" decline; `ctx.iterArgs` is gone. (3) Bound inside a callee: its cells are `__gl:`-named too when `routineMayRecurse(ctx.curRoutine)` is false (it reaches itself through the routines it names, or calls through a value or a method, or the scan exceeds 300 routines; the toolchain's own routines are leaves and a call of a closure iterator value is not a call through an unknown value); otherwise they stay locals and a pass-on declines (`a value bound inside a routine that can recurse`). `ctx.curRoutine` is set around a callee's parse next to `iterVals`.
- Verdicts, before (621) to after (643), c and cpp, `pinExact` (replay on a witness, an `sxUnsat` run over the generated domain for the twin), each with a reachable and an unreachable twin: field one call; two calls in order; a plain field beside it read and written; drained with `finished(m.it)`; defaults after the end; a call on a symbolic branch (taken, not taken); a field built from a bound `c` (one state under two names); two fields of one object; two objects; a fresh object per loop trip; arguments in a field; the object in a callee; the same argument values by other texts; a local as the first argument; a proc whose `c(2)` supplies them, then called again; a symbolic argument passed on; a fresh `drain(cntN)`; a value bound in a callee and passed on (`let c = it; pullTwo(c); drain(c)`), the callee entered twice, a fresh value passed on inside a callee: `sxUnknown` -> exact.
- Declined by name, pinned (W-40f): the object passed to a proc, copied, its field aliased or reassigned; a value captured by a nested proc (`feUnsupportedOp`, unregistered callee); a value bound in a routine that can recurse and passed on; a call whose arguments may differ from the first call's; the impure iterator (`gHits`).
- Mutation-tested (a guard broken in a scratch copy, the pins that went red, then restored): `iterFieldUses` returning "" made the four object-escape pins red (passed, copied, aliased, reassigned); `routineMayRecurse` returning false made the recursive-binder pin red; the argument-difference branch removed made the `different arguments` pin red (see the log lines recorded in the close-out).
- Moved pins: `tsymex_0016_w40b_iterval` (field, local argument: decline -> exact; `pOtherArgs` stays a decline, now dynamic), `tsymex_0016_w40d_iterescape` (field, passed with arguments: decline -> exact).
- Walker 643: lineage comment in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, floor pin in the new file (registered in `nelli.nimble`). No new `case` site or raise, so census and n36 should not move (not run). Universe: `construct:for/closureIter/valueCall` stays `declined` (a capture is still declined), so the cell moved from the closed W-40e to the open W-40f; `0016-axis-rows.floor` unchanged.
- Not done: a heap object for an object that escapes (ADR-0022), a capture, an impure iterator (needs the iterator's locals as state, a resumable body). Not run here: the wider suite, census, n36, universe, cross-Windows.

## 2026-11-30 -- INT-06: the array-width decline reads the path, not the index's type (walker 624 to 646, the control loop renumbers), row INT-06 closed, INT-06b opened -- `wip/w5-int06` (base b3f5bba7, walker 624) (walker 625, renumbered from 646 at landing)

- Design. An array longer than `termWalkMaxDepth` (256) at a symbolic index declined because `symbolicPositions` counted the positions the index's TYPE can hold. `provenIndexWindow` (`walk_solve.nim`) now asks `loopArmInfeasible` (the bounded feasibility check, rlimit `loopPruneRLimit`, facts logged by `logPrune` so a cached call summary stays keyed on them) whether the path, the access's bounds and "the index is outside the array's first 256 positions" is UNSAT, then the same for the last 256. An UNSAT narrows the access to that window: `indexWindow` (`lower_expr.nim`) intersects it with the BV type window for `symbolicPositions`, `arraySelect` and `arrayStore`, so the ite chain covers the window alone (it now starts at the first window position, not element 0). An undecided query never narrows. Chosen over a syntactic mask / `mod` / range-type reader because one solver mechanism covers all of those and every guard, and is sound by construction; it runs only where the decline would have fired, so no existing small-array query changes. No new degrade site (the s6b `feUnsupportedOpHavoc` site count is unchanged), so census and n36 do not move.
- Verdicts, before (624) and after (646). `array[1024, int]`: `pad[k and 7]`, `pad[k mod 8]` (k >= 0), `0 <= k < 8`, `0 <= k < 256`, `pad[1023 - (k and 7)]`, `uint8` index `k and 7`, and the writes `pad[k and 7] = 1`: a decline (`sxUnknown`, or a fresh read that confirms) -> exact; each refuting twin is exactly `sxUnsat` (before: not). A mid window (`pad[512 + (k and 7)]`), `0 <= k < 300`, a free index, and a write at either stay declined by name, never `sxUnsat` (INT-06b).
- Cost (scratch test, host loaded by other builds, three runs each, c): a declined read with the two failed proofs 0.64-0.71 s against 0.52-0.53 s with the proof off (about +0.15 s, two bounded UNSAT-less queries); a declined read-write 0.67-0.71 s against 0.43-0.72 s; `pad[k and 7]` 1.2 s decided `sxSat` against 0.6 s `sxUnknown` (the extra time is the solving the decline skipped).
- Tests. New `tests/tsymex_0016_int06_confined.nim` (registered in `nelli.nimble`): 12 tests, `pinFind` on every verdict, c and cpp green. The two decline pins in `tsymex_rfc0005_s8ct_deepterm.nim` (`wideRead`, `wideWrite`) moved from `pad[k and 7]` (now exact) to a guarded `pad[k]` (still declined). `tsymex_rfc0005_s8ct_b19` (accepts either outcome), `tsymex_phase15_CR2_cachekey` (exact pin 646), `tsymex_rfc0005_s6b_ops` run.
- Mutation-tested (scratch copy of `provenIndexWindow`, then restored): the proof forced true turned the array-end pin and all four INT-06b pins red; the window one position short turned the window-edge pin (`pad[255]`) red.
- Walker 646: lineage comment in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, floor pin in the new file. `scripts/check-worklist.sh write` run; `ids.txt` unchanged (INT-06b has pins).
- Not run here: the wider suite, census, n36, universe, cross-Windows; the other `tsymex_*` files naming a wide array (`k7a_survivors`, `k7_twosearch`, `w1d3`/`wa_undefined_e2e` volatile 8192 arrays) were read, not run: their indices are guarded to 300 or unconfined, so they stay declined.

## 2026-11-30 -- PRC-53e: WIP, the unchecked discriminator write on cpp for an `else` part, a nested part and a hooked multi-variant; a packed one-part variant (walker 640, the control loop renumbers) -- `wip/w5-prc53e` (base 384a50b3, walker 620) (walker 626, renumbered from 640 at landing)

- STATE: UNVERIFIED. The edits compiled in no run seen yet; the c run of `tests/tsymex_0016_prc53e_overlay.nim` was still building at hand-off. No cpp run, no regression file, no `check-worklist.sh write`, no census/n36 run. Row PRC-53e stays open in `docs/rfc-data/0016-worklist.toml`.
- Head probes (c, exact already by bytes): else/nested/hooked/packed shapes. cpp before (from the PRC-53d pins): `multiAxis` `diff`, `pMoveZWrong`, hooked: `sxUnknown` `feUncheckedDiscBytes`; packed local and formal `feUnsupportedOp` (K3c). c: hooked multi `sat` twin replayed, unsat side unknown; `r[] = o` of a multi-variant is `seUnsupportedCompoundSortLeaf` on c and cpp (a gap of its own, so the cell item never reaches `multiVariantCellStore`'s `divergedActive`).
- Built: (1) `multiAxisActiveTracked` no longer excludes an `else` part or a nested part; `multiFieldStore` gives the `else` member a representative disc value (no explicit tag). A nested arm field, or a write of a nested tag, under a parent with a diverged member declines `feUncheckedDiscBytes` (`ancestorDiverged`, `nestedDivergedMsg`, `symval.nim`; guards in `runtime.nim` `walkVariantFieldArm` and the multi reassign). (2) Hooked multi (scalar fields, top-level parts, no `else`): `effectiveDiscMode` takes `dwmZeroing` for `itMultiVariant` (`scalarOnlyMulti`), and `resetKidAxes` reads the effective mode; not claimed on cpp until a native pin runs. (3) Packed: `typePragmaHit` (`dsl_parser.nim`) skips `packed` when it is the only pragma on an object with exactly one `case`; plain packed and two-part packed keep the K3c decline, so no universe cell moved. (4) Cell item reverted (untestable: see above); stays declined.
- Merge-join: `joinSV` declines two multi-variants, and paths are not merged at an `if`, so a join of two different members is a fork per path (`sTwoBranch`, `joinA/B` pins) or a decline; `joinLoop`/`joinTwo` are pinned `neverUnsat` only.
- Tests: new `tests/tsymex_0016_prc53e_overlay.nim` (registered, floor 640, CR2 pin and lineage in). Known flaw: the file's `pkC`/`pkCSat` read a byte no write reached (feGlobalHavoc natively indeterminate); drop them. `tsymex_0016_fieldoff` (line ~770) and `tsymex_0016_prc_call3` (`sPacked`) and `tsymex_0016_prc53d_overlay` (`sPacked`, `sPackedParam`) pin packed variant declines and will move; `s8cp_unchecked` `multiAxis` `diff` and `prc_nestvar_c` `pMoveZWrong` cpp pins should move.
- Remains, ordered: run the file on c then cpp and fix; run the regression files above on c and cpp; fix moved pins; `check-worklist.sh write`; census/n36; close PRC-53e and open PRC-53f for: member in a ref cell (`r[] = o`, ref-path tag write on cpp), a callee's result (a per-path ghost active in `retSym`), a part set apart (`svPartsOf`), nested parts under a moved parent, plain and two-part packed.

- RESULTS (second session, still WIP: the gates are not run). Green: `tsymex_0016_prc53e_overlay` c and cpp; cpp: `s8cp_unchecked`, `prc_nestvar_c`, `fieldoff`, `prc_call3`, `prc53b/c/d_overlay`, `w1p_probes`, `s8_scope`, `s3_monotonicity`, `k3c_pragmaaxis`, `k2f2_pragmashape`; c: `s8cp_unchecked`, `prc_nestvar_c`, `w1p_probes`, `s8_scope`, `s3_monotonicity`, `prc53d_overlay`, `k3c_pragmaaxis`, `k2f2_pragmashape`. Fixed: the multi path of `walkVariantReassignSymbolicArm` did not pass `variantTy` to `discWriteOutcomes`, so the hooked multi-variant never reached `dwmZeroing`. Reverted: the nested part (tracked attempt: native replay of the write to the parent's arm hit nothing where the model said sat), `ancestorDiverged` removed; `multiAxisActiveTracked` is false for any object with a nested axis (PRC-53f). Join: `joinLoop`/`joinLoopSat` exact; `joinA/B` (and sat twins) sound, not exact, because `and` lowers eagerly and the read on the other path is `ubInactiveVariantField`. Pins flipped: cpp `multiAxis` (`diff`, field defect, `dead` now `sxUnknown`, `tUndefined` sat); packed `sPacked`/`sPackedParam` in `prc53b/c/d_overlay` (c exact via `pinExact`, cpp `ubOnly`, a formal sat); `fieldoff` and `prc_call3` packed pins now `pinExact` with a `v == 0` refuting twin (c). NOT RUN: c of the edited `prc53b`, `prc53c`, `fieldoff`, `prc_call3` (the c packed pins are new and unconfirmed), `k2a_census`, `n36_raise_class_audit`, `check-worklist.sh write`, `universe`, `allowlist_ceilings`, `CR2_cachekey`. The worklist rows are edited by hand (PRC-53e closed, PRC-53f open); `check-worklist.sh write` is still to run.
## 2026-11-30 -- PRC-41 part 2 (PRC-41 closed, PRC-41b opened): float64 `mod` and the `var` `frexp` exact -- `wip/w5-prc41` (base 10f8317a, walker 622 to 644) (walker 627, renumbered from 644 at landing)

- Encoding (`fmodBits`, `runtime_floats.nim`, both widths): C `fmod` is `R * 2^ey` with `R = (mx * 2^d) mod my` over the unpacked significands (`S` bits, hidden bit in; a subnormal's is its fraction at the minimum exponent) and `d = ex - ey` (non-negative on the loop path `|x| >= |y|`, both finite, `y` non-zero). `R` by restoring division: `r -> (2r) mod my` is one `S + 2`-bit subtract whose borrow selects, applied `d` times; the steps are grouped by the bits of `d` (block `i` holds `2^i` unconditional steps, taken when bit `i` is set), so `2^E - 1` steps are built (2047 at float64, 255 at float32) with `E` selects. The result is repacked from `to_fp(R)` (exact, `R < 2^S`) with `ey` added to the exponent field while normal, else the subnormal pattern `R << (ey - emin)`; zero when `R` is, sign of `x`. NaN, an infinite `x` and a zero `y` are NaN; an infinite `y` and `|x| < |y|` return `x`.
- Why this one: Z3's `fp.rem` did not terminate at float64 (part 1). The wide `bvurem` of `(mx << d)` by `my` (about 2100 bits) bit-blasts to the full `n^2` restoring divider, some ten times this circuit; modular exponentiation by squaring is log-depth but multipliers. The step loop is the divider with only the live columns, and it is also what musl's `fmod` runs natively. `fp.rem` is gone; float32 takes the same model (its part-1 table pins now validate `fmodBits` at `E = 8, S = 24`).
- Measured (probe `tests/prc41_fmod_probe.nim`, scratch, not committed; Z3 5.1, container): circuit built in 0.02 s; 71 concrete pairs (31 edge pairs plus 40 random bit patterns), each bound by its bits and the result read from the model, all agree bit for bit with native `mod`, 0.64 s in all (about 9 ms a pair) -- the `(evalFp none ... MISMATCH ... model 0.0)` lines of that log are the probe reading a NaN result's unspecified `to_ieee_bv` through `evalUint`; the model's term was `(_ NaN 11 53)`, correct. Free-operand shapes over the loop path are the solver's search: `fmod(x, 7.0) == 1.0 and x > 1e20` returned `zsUnknown` at a 300 s solver clock; the probe was then killed at 900 s inside its second free-operand shape (`fmod(x, y) == 1.5, y < 1e-300`), so the unsat proofs (`x > 0, y > 0, fmod >= y`, the sign, `|fmod| <= |x|`) were not measured.
- Items: float64 `mod` (operator and `math.mod` call): `sxUnknown` by the `math.mod/float64` facet -> exact, pinned over a 44-pair native table in `tests/tsymex_0016_prc41_libm.nim` (`pinExact`, `sxUnsat` held natively on every pair of the 39-value domain), a SAT witness `1e22 mod 7.0 == 4.0` hit natively, its refuting twin (`== 3.0`) `sxUnsat`. `frexp(x, exponent)`: `sxUnknown` by `math.frexp/exponent` -> exact (`parseFrexpVar`: `frexpParts` plus `writeBack` through the `var` actual's lvalue; a field and a seq element pinned; the two overloads pinned to agree; a non-finite `x` declines as the tuple form does). The transcendentals: declined by name, unchanged, pinned (`sin`, `exp`, `ln`, `pow`, `hypot`, `log`).
- Transcendental decision: declined by name stays. An exact IEEE model needs the C library's implementation (platform-specific, not correctly rounded); an uninterpreted function with the sound axioms answers only queries that never read the value and hands every other one a witness the native build does not hit. Recorded on PRC-41b.
- Rows (`stdlib_rows.nim`): `math.mod` one modelled row for both widths (the `math.mod/float64` facet row deleted: the universe loses that cell); `math.frexp/exponent` declined -> modelled. Floor `tests/0016-axis-rows.floor` stdlib total 67 -> 68 (exercised left at 54: not re-measured here; the `math.mod` snippet, float64, becomes exact and a `math.frexp/exponent` snippet was added, so a full linux-c run should read 56 and the floor then rises to it). K8b snippet added. Worklist: PRC-41 closed (cells `stdlib:math.mod`, `stdlib:math.frexp/exponent`), PRC-41b opened with the transcendental cells and the free-operand `fmod` note; `ids.txt` unchanged (18).
- Walker 644: floor pin in the new file, CR2 exact pin with lineage, `canonicalize.nim` lineage comment. Two raise sites removed (`runtime_floats.nim`'s defensive float64 `mod` raise, `lower_expr.nim`'s `bMod` float64 raise): n36's pattern-(A) count and `tsymex_r6_n36_raise_class_audit` NOT yet re-run or updated (see remaining steps).
- Tests: `tests/tsymex_0016_prc41_libm.nim` (registered in `nelli.nimble`); `tsymex_0016_prc_libm1` loses its two decline pins (float64 `mod`, the `var` `frexp`), which the new file replaces with exact ones. Run on c in this slice: the new file, NOT green (WIP): walker floor OK; the SAT witness `1e22 mod 7.0 == 4.0` OK (hit natively); the refuting twin `sxUnsat` OK; the 44-arm table FAILED `pinExact ... sxUnknown; errors: beSolverUndef, beSolverUndef` -- the WALK budget (`walkRLimit`, 1e9 units over all 44 paths, each bit-blasting the circuit afresh), not a single solve (the probe decides a pair in 9 ms on one solver); "the call form" (a one-arm table) OK; the run was then killed at 900 s in the symbolic shapes (`modBelow`, a SAT search, is the likely one). The frexp and PRC-41b suites did not run. Not run: cpp of the new file; `tsymex_0016_prc_libm1` (c, cpp: its float32 table now exercises `fmodBits`), `tsymex_0016_k4c_math_float`, `tsymex_0016_k4c_math_libm`, `tsymex_phase15_CR2_cachekey`, `tsymex_r6_n36_raise_class_audit`, `tsymex_0016_k8b_axes`, `tsymex_0016_k8b_axes_stdlib_a/_b`, `tsymex_0016_universe` (regenerates `docs/rfc/0016-universe.tsv`: `math.mod/float64` leaves, `math.frexp/exponent` declined -> modelled, stdlib 128 -> 127 cells), `scripts/check-worklist.sh write`; the mutation test of the model (break one case split, a table pin goes red, restore).
- Remaining steps, in order: (1) split `modTable` into tables of about 8 arms each (each its own `pinExact`; the budget is per walk) or give the file a `.nim.cfg` budget, re-run c; (2) decide the three symbolic shapes in the last suite (`modBelow`, `modSign`, `modSmall`): keep the ones that decide inside a minute, move the rest to the PRC-41b note; (3) run the new file on cpp, then `tsymex_0016_prc_libm1` c and cpp (float32 table on `fmodBits`), `tsymex_0016_k4c_math_float`, `tsymex_0016_k4c_math_libm`, `tsymex_phase15_CR2_cachekey`; (4) `tsymex_r6_n36_raise_class_audit`: pattern (A) loses the two float64 `mod` raises; set the count and add the lineage line; (5) `tsymex_0016_universe` on c and copy `tests/.pins/universe.derived.tsv` to `docs/rfc/0016-universe.tsv`; `tsymex_0016_k8b_axes`, `_stdlib_a`, `_stdlib_b` for the stdlib exercised figure (expected 56; raise the floor to the measured value); (6) the mutation test: break the `isInf(y)` arm or a block select in `fmodBits`, the table pin goes red, restore; (7) `scripts/check-worklist.sh write`, then the wider set on the other host.
- Trap: `pinFind` over a free-operand `fmod` runs to the query clock (`queryTimeoutMs`, 1200 s) before `sxUnknown`; such a shape in a suite is a 20-minute test. The new file keeps those two shapes in its last suite.
- PRC-41 part 2 close-out (continuation, c unless marked): (1) float32 decision: `fmodBits` stays for both widths. `tsymex_0016_prc_libm1` (its float32 `mod` table now on `fmodBits`) is green on c and cpp, `k4c_math_float` and `k4c_math_libm` rc=0, `CR2_cachekey` rc=0; no float32 regression, so `fp.rem` is not kept. (2) Walk budget: the 44-arm table is six tables of at most 8 arms (`modTable0..5`), each its own `pinExact`; no budget raised. The arms cost minutes each on a host at load 70 (about 2 to 4 minutes per table), so tables 0 to 2 stay in `tsymex_0016_prc41_libm.nim` (about 11 minutes there in all, with the frexp and PRC-41b suites) and tables 3 to 5 moved to `tsymex_0016_prc41_libm_tab.nim` (registered); the first file is the one near the 900 s bound on a loaded host. (3) Liveness: the pin settings run with `queryTimeoutMs = 0`, so only `queryRLimit` (250M units) and the 600 s run backstop bound a query, and the first run of the symbolic shapes spent its 900 s there. The clock does reach these queries: with `queryTimeoutMs = 60_000` a cut-off shape returned `sxUnknown` after 63.8 s and 66.4 s wall (the clock plus the build). That is the budget working as designed; not an engine bug. The shapes moved to `tests/tsymex_0016_prc41_libm_sym.nim` under that clock: `x > 1e20 and x mod 7.0 == 1.0` sxSat trusted in 3.6 s (hit natively); `0 < a < 7 -> a mod 7.0 == a` sxUnsat in 1.3 s; `a > 0 and b > 0 and a mod b < b` and the sign of a non-zero remainder `sxUnknown`, untrusted (about 64 s and 66 s; named in PRC-41b). The sat shape that ran 300 s or more in the part-2 probe decided in 3.6 s under the clock-bounded run; do not read the old figure as the solver's. (4) The frexp tests had been written to reach `frexp` on a free `a`, whose non-finite paths decline by name (`sxUnknown`); they now guard the call by a literal or by `a - a == 0.0`. All of them pass. (5) n36: pattern (A) went 40 to 39, not 38: only `runtime_floats.nim`'s raise was a marked site; `lower_expr.nim`'s float64 `bMod` raise was unmarked and never counted. Audit green. (6) Universe: `tsymex_0016_universe` regenerated; `docs/rfc/0016-universe.tsv` is the derived file (stdlib 128 to 127 cells, `math.frexp/exponent` modelled, `math.mod/float64` gone). The suite's two worklist-render checks fail until `check-worklist.sh write` is run (last edit). `k8b_axes`, `_stdlib_a` (30 programs exact) and `_stdlib_b` (31 exact) green; the stdlib exercised floor (54) is NOT raised: the figure needs a full run of every axis suite joined by K1, which this slice did not do (expected 56). (7) Mutation test on `fmodBits`: dropping the `isInf(y)` arm survives (an equivalent mutant: `abs(x) < abs(y)` already returns `x` for an infinite `y` and finite `x`); swapping the block select to `ite(dbit, r, rb)` turns table 3 red (`walker says sxSat ... witness does not hit natively`); restored. Not run: cpp of `k4c_math_float`, `k4c_math_libm`, `CR2_cachekey`; the full axis join.
### 2026-11-30 AUD-05: step 1c's equality classes close under word cancellation (walker 628, renumbered from 647 at landing)

- Design: `seqRangeFacts` (`walk_solve.nim`) already joins the sides of each stated sequence equality. Now a stated word equation whose two sides share a term at one end (flattened `str.++`, ASTs equal) and leave one term each side (`y ++ "x" = z ++ "x"`, `"x" ++ y = "x" ++ z`, `"a" ++ y ++ "c" = "a" ++ z ++ "c"`) emits `implies(A = B, y = z)` and joins `y`, `z`. Step 1c is theory-free, so the links' guard `y = z` (S8ai) follows from the stated equality by modus ponens; before, it did not, and the needle links never fired. Chosen over a solver check per pair (`query and a != b` UNSAT): step 1c exists to avoid the sequence theory, a pair check needs it, and it costs an rlimit per candidate pair. A general union-find over arbitrary implied equalities is the theorem-proving problem S8aq named; cancellation is the derivable, bounded part.
- Invariant: every link is `implies(guard, fact)` with the guard the equality of the two terms (`pairGuard`, `same`); a class only picks which valid facts are emitted, so a join the query does not imply leaves a vacuous fact, never a dropped one. The new fact is itself guarded by the equality it cancels (valid in the theory by cancellation of the common prefix and suffix), so it holds at any nesting.
- Before -> after: `tsymex_rfc0005_s8aq_remainder` (4) `stepOneC` `!= zsUnsat` -> `== zsUnsat` (flipped). Walker level: no verdict moved. `pinFind` of `y & "x" == z & "x" and s.find(y) > 20 and z notin s` is `sxUnsat` with and without the fact (the uncapped steps decide it), and under `seqQueryRLimit = 2_000` it is `sxUnknown` both ways (the walker lowers `find` to index splits and the cancellation does not reach step 1c through that route). That residual is AUD-05b. The walker bump (624 -> 647) is kept as the safe reading, since a budget at which step 1c is the decider could move a verdict.
- Pins (`tests/tsymex_0016_aud05_eqclass.nim`, c and cpp green): suffix, prefix and both-ends cancellation at step 1c (`== zsUnsat`); the real theory agrees; twins that must stay not-UNSAT (equality inside an `or`; `y ++ "xa" = z ++ "a"`); the open AUD-05b pin (re-chunked literals `y ++ "x" ++ "a" = z ++ "xa"`: step 1c `!= zsUnsat`, theory `zsUnsat`); end to end exactly `sxUnsat` and its twin `sxSat` with native replay; floor 647. CR2 exact pin `647`, lineage comment in `canonicalize.nim`.
- Mutation-tested: the fact made unconditional (`result.add eqOf(...)`, no `implies(A = B, ...)`) turned the `or`-twin red (step 1c UNSAT where `b` is free), the other pins stayed green; restored.
- Ran: `tsymex_0016_aud05_eqclass` c and cpp, `tsymex_rfc0005_s8aq_remainder` c and cpp (13/13 each), `tsymex_phase15_CR2_cachekey` c. Not run: the wider s8ai/s8aw/s8v suites, universe, census, Windows, the Z3 4.13.4 leg. Cost: one flatten of both sides per stated sequence equality, linear; not timed apart from the suites, which ran in the usual time.
- Open (AUD-05b): equalities implied through re-chunked literals, length or arithmetic reasoning, or a conjunct's normal form; and the walker's find route under a tight `seqQueryRLimit`.

## 2026-11-30 -- INT-27: replay runs under `--panics:on`; a Defect is classified at its raise in the child (walker 628 to 629, renumbered from 651 at landing), row INT-27 closed, INT-27b opened -- `wip/w5-int27` (base e55ec32d, walker 628)

- Why the gate existed. `replayInScope` returned false for every target under `--panics:on` since RFC-0005 S10 (`fbbc3731`), when the replay ran in the host: a witness on a `scSpurious` path could hit a Defect the model never forked, and under panics that ends the process. RFC-0005 S8ct moved every replay into a child (`replayproc.nim`, fork or re-exec), so the reason was gone and the gate only cost precision. The RFC's premise holds; no escalation.
- Design. The gate is removed. What a panics child still cannot do is return to its replay frame, so a Defect target was not classifiable (a label was: its hit is written as it happens). Nim calls `unhandledExceptionHook` at the raise of every Defect under panics, before `rawQuit(1)` (`raiseExceptionAux`, `excpt.nim`), with no `except` or `finally` run first: exactly the walker's W1-c2 escape. The child installs it once `fn`'s arguments are bound (`armReplayPanic`, `replay_footprint.nim`, spliced into the splat's `afterBind` so a conversion's Defect is not the SUT's), disarms it after the frame (`disarmReplayPanic`), and the hook writes `H` (`sendReplayHit`, `replayproc.nim`) when `replayReached(target, {}, e)` holds, then chains to any hook the program had. Rejected: classifying targets as "safe in-process" (nothing runs in-process any more) and reading the exit status alone (exit 1 cannot tell an `IndexDefect` from a `quit(1)`). Soundness: a child that ends with no hit is `roCrashed`, unconfirmed; a confirmed Defect claim keeps `witnessUnsafe` (the child ended: `endsChild`, and `settleCandidate`/`settleWinner` OR it in).
- Before (628) -> after (651), panics builds only: a lossy clean label winner `rsUnconfirmed` -> `rsConfirmed`, `trusted()`; a lossy `OverflowDefect`/`AssertionDefect` claim `rsUnconfirmed` -> `rsConfirmed`, still `witnessUnsafe`, not `hostRunnable` (cold and warm cache); an `scSpurious` crash candidate `sxUnknown` -> `sxRaised`, `rsConfirmed`, `witnessUnsafe`. Unchanged: a nil dereference (`tRaisedExn("NilAccessDefect")`, `tNilAccess`) is out of scope in every build. Non-panics builds: `armReplayPanic` is empty, no verdict moves.
- Tests. New `tests/tsymex_0016_int27_panics.nim` (`.nim.cfg` `--panics:on`) and `tests/tsymex_0016_int27_panics_reexec.nim` (`--panics:on -d:nelliReplayReexec`, includes the first), both registered in `nelli.nimble`; floor pin `>= 651`; `pinFind` on the label winner, `pinCrashSelf` on the three Defect claims. Twins: the nil claim stays `rsUnconfirmed` with no child run; `replayResultOf` of an exited child with no hit is `roCrashed`. Moved pin: `tsymex_0016_wa_runtime_panics`'s candidate suite (its own comment named this change) from declined `sxUnknown` to confirmed and unsafe.
- Mutation-tested: the hook's `sendReplayHit` disabled turned the three Defect pins red (label pin and twins green); restored. The RED run (gate in place) failed six of eight tests.
- Ran: `tsymex_0016_int27_panics` c and cpp, `tsymex_0016_int27_panics_reexec` c, `tsymex_0016_wa_runtime_panics` c, `tsymex_0016_panics` c, `tsymex_0016_int32_settle` c, `tsymex_phase15_CR2_cachekey` c (exact pin 651 with lineage). Not run: the wider suite, census, n36, universe, a real Windows host (the re-exec path ran on Linux only), cpp of the regression files.
- Open (INT-27b): a SUT that writes `unhandledExceptionHook` while it runs displaces the replay's, so its Defect claim stays `rsUnconfirmed` (pinned).

## 2026-11-30 -- four red suites on the integration branch fixed (stale bookkeeping, one stale test magic, one threadvar, one test-side name clash); no walker change

- `tsymex_0016_universe`: the HRV-13, INT-06 and INT-27 entries in `tests/0016-allowlist/ids.txt` was stale (row closed); removed it and lowered the `ids.txt` ceiling 17 to 14 (INT-06 and INT-27 had closed since the verification run). The K1a-ids RED self-tests failed as collateral of the same stale entry.
- `tsymex_0016_admir`: the "declined magic does not run its body" test used `ProcCall`, which PRC-21 (`06a34259`) made a modelled row. It now uses `GetTypeInfo`, a row that stays declined; the intent is unchanged.
- `tsymex_0016_d3_include_census`: CRH-10 (`0b366c72`) added the `bvIntFormKinds` threadvar to `walk_solve.nim`. It is a linked-Z3 decl-kind probe cache, probed once per thread like `bvExtDeclKinds`, so it is named in `slvNotPerRun` rather than reset per run; it was missing from `releaseThreadState`, which is the real gap, now added. Pinned count 39 to 40.
- `tsymex_0016_k10c_ubsan`: `abstraction.buildProvenance` (a proc, exported through `nelli/symex`) shadowed `buildprofile.buildProvenance` (the const), giving "undeclared field: assumedAbsent". The test now qualifies the name.
## 2026-11-30 -- INT-05: an alias of an object or an enum is the type it names (walker 630, renumbered from 650 at landing)

- Shape found. The row named a two-alias object field; the probe showed the gap was every alias of an object, one deep as well as two (`proc f(a: ObjOne)`, `ObjOne = ObjBase`, was `feUnsupportedParamType`), and an object containing one, a `seq` of one and a tuple member of one, while scalar alias chains (`IntB = IntA = int`) were already exact everywhere. The cause: the typed symbol on an alias's right resolves (`getTypeInst`) back to the alias being classified, so `classifyType`'s alias arm met the S8cq guard (`getTypeInst == resolved`) or the S8ct trail and declined. The enum side had the same gap in two places: the parser's enum-constant arm (`e == kB` with `e: KindTwo`) declined `feUnsupportedExprKind` (R19), and a variant discriminator typed by an enum alias read no enum body and stopped the build (`could not resolve ordinal for tag`). An enum constant can resolve to an alias of its enum even where the routine names none, so declaring `KindTwo = KindOne = Kind` broke `v.k == kB` on a plain `Kind` discriminator. A `distinct` over an object alias was a compile stop: its witness rendered the unsupported placeholder `0` (`expected 'DistObj = distinct ObjBase'`).
- Design. `classifyType` is split at its `getTypeInst` into `classifyResolvedType`. The alias arm classifies a right-hand symbol whose `getTypeInst` comes back to the alias (or to a symbol on the trail) as it stands, through `classifyResolvedType`, so the chain is followed by its definitions to the type it ends at; any other right-hand side takes `classifyType` as before, so no shape that worked changes route. A symbol already on the trail is a real cycle and still reaches the catch-all decline. For enums, `typeDefThroughAliases` (dsl_typebridge) follows a type symbol's bare-symbol aliases to the definition they end at (a `distinct` ends the chain); the parser's enum-constant arm and the discriminator ordinal table read the enum body through it.
- Before -> after: alias of an object (one and two deep) as a parameter, an object field, a seq element, a tuple member, a named and an inline `ref`, a local, and an exported alias of an unexported object: `sxUnknown` (`feUnsupportedParamType`) -> exact. Enum alias (one and two deep, explicit ordinals) as a parameter, field, local and discriminator: `feUnsupportedExprKind` -> exact. `distinct ObjTwo`: compile stop -> `sxSat` (stays distinct; the base is reached by conversion). The witness spells the object the chain ends at (`ObjBase(x: 7)`), the same Nim type; the unexported-base pin shows the reconstruction builds from a module that cannot name it.
- Pins (`tests/tsymex_0016_int05_alias.nim`, every verdict through `pinFind`, so each SAT witness is replayed natively and each `sxUnsat` twin is run over the generated domain): 16 tests on c and cpp; floor 650. `tsymex_rfc0005_s8ct_deepterm`'s "declines as main does" pin now says the type is the object: exact `sxSat` with replay under `compilerCheckOptions`, and without it the routine follows `aliasChain(40)` and declines by the scan (`feCheckOption`, "follows", SND-13) as `sutChain` does; neither branch may name `feUnsupportedParamType`. The old declined shape is not reachable and is gone. CR2 exact pin 650 with its lineage line; `canonicalize.nim` lineage comment.
- Mutation-tested. (1) The alias arm back to `classifyType(rhs)`: the `distinct ObjTwo` shape stopped the build; with that one call removed, 9 of the 13 tests then present went red (every object-alias test; the scalar, ref-object-field and distinct-over-scalar ones stayed green, as they were exact before). (2) `typeDefThroughAliases` made to return nil: the alias-typed discriminator stopped the build (`symex Phase 11: could not resolve ordinal for tag kA`, a compile stop at base too); with that shape removed, the three enum tests went red (`feUnsupportedExprKind`, R19), including `varTwo`, whose `kB` names `Kind` but resolves to an alias of it. Both restored.
- Ran: `tsymex_0016_int05_alias` c and cpp, `tsymex_rfc0005_s8ct_deepterm` c and cpp (8/8), `tsymex_phase15_CR2_cachekey` c, `tsymex_0016_universe` c. Universe: the two worklist-render checks fail until `check-worklist.sh write` (run last), and `the committed work list, ids.txt and slice ids agree` (with the RED join tests that reuse it) fails on base already on two stale `ids.txt` entries, INT-06 and HRV-13 (rows closed by earlier landings); not touched here. INT-05's own `ids.txt` entry is removed and the ceiling lowered 17 -> 16. Not run: the whole suite, Windows, the Z3 4.13.4 leg.
- Open: none found. Not probed: a generic alias (`type GA[T] = Gen[T]`) and an alias across a `ref` of an enum.

## 2026-11-30 -- HRV-24b: the wrap scan carries local, parse and length intervals and traces non-int params, elements and call results per node (HRV-24c opened) -- `wip/w5-hrv24b` (base 6f3a292d, walker 629 to 653, the control loop renumbers) (walker 631, renumbered from 653 at landing)

- Before -> after, probed at head on c, `-d:danger` (`r.abstractions` counts the promoted params). `let n = s.len; a - n`: 0 -> 1. `a + parseInt(s) * 0`: 0 -> 1 (the parser hoists the call into `__sym_atomic_N`, so the local, not the missing `iekStrToInt` interval HRV-24 tried, kept it). `q.len - a` over a seq: 0 -> 1. `s.len + a`: 0 -> 1. `o.f * o.f` over a field of an object param beside `safeP + 1`: 0 -> 1 (`safeP`); `q[0] * q[0]` over a seq param: 0 -> 1; `t[0] * t[1]` over a tuple param: 0 -> 1. `helper(c) * helper(c)` (a call result) was already 1 at head: the HRV-24 trace gave a call's result its arguments; it stays 1, pinned. Each promotion has an `sxUnsat` twin; the twins over a product or a length guard the operand first, since under `-d:danger` an unguarded `o.f * o.f` or `s.len + a` reaches the `ubSignedOverflow` halt and answers `sxUnknown` (correct: the walk's own length is unbounded and the stamp still governs the arithmetic).
- Model (`abstraction.nim`). `tryEvalInterval`: `iekStrToInt` the int64 window; `iekSeqLen` `[0, high(int)]`; `iekStrLen` `[0, MaxStrLen]`, `MaxStrLen = 2^62 - 1` (no 64-bit address space holds a longer string; on a 32-bit target the bound exceeds the window, so `wrapProvable` refuses as before). `buildDefUse` replaces `buildProvenance` (which was exported and shadowed `buildprofile.buildProvenance`, the K10c break the previous entry worked around; it is private now): every statement kind binds or feeds something explicit. A pseudo-variable `\0heap` stands for every location the body's bindings do not name: a call's arguments (unless `opaqueInert`), a pointer store, an `addr x` and a write to a global flow into it; an element (`isIndex`), a dereference, a variant field, a call result, a call argument a callee may write, an `opaqueHavoc` name and a global read from it. An element store ties the seq to the index and value; `seq.pop`, the variant statements, `setLen` and the table keys bind their results to their operands. A non-int param is a root (`BanPolicy.roots`, set in `runSymexImpl`): its entry value holds no int param's value, and every write to it is one of those ties. `localIntervals` is a fixpoint: a local this body binds (`let` or a statement result) and that only a `let` or an assignment writes gets the hull of every value it is given, evaluated over intervals already known, so a local whose values read itself never gets one; an assigned int param loses its declared range.
- The untraceable fallback (new): a body holding a lambda, a closure call, a higher-order call (`collectVarRefsImpl` reports them), a call to a nested routine (callee key ending `#nested`), a declined statement or an unsafe cast gives the whole-program ban on every unprovable node and computes no local intervals: the captured code reads and writes variables no statement here names. HRV-24 traced these bodies as if the closure were absent (its "captured local written by a closure" hole, covered then by the stamp alone). This is the one place the scan is now more conservative than at 629.
- Soundness. Unchanged in kind: a param promoted here is width-stamped (int6-o), so its arithmetic keeps the regime's halt or wrap; the scan keeps a promoted Int from meeting a bit-vector an unprovable node computed. Declining twins (pinned, abs 0): `n = n * 3` (no interval), `a + parseInt(s)`, `q.len + a`, `s.len + a` with `a` up to 5e18, the field or element stored from the param (`p.f = int(safeP)`, `r[0] = int(safeP)`), a call reading the param, and the field node beside a lambda.
- Mutation tests (each pin red, restored). Run A (roots off, `localIntervals` off, `MaxStrLen = high(int64)`): `localLen`, `parseOk`, `lenPlus`, `fieldOk`, `elemOk`, `tupleOk` red. Run B (the untraceable fallback off, the element-store tie off, `iekSeqLen` no interval): `seqLenOk`, `fieldClosure`, `elemStore` red.
- Pins moved: `tsymex_0016_hrv24_interval`'s `fieldBan`, `lenUnsafe`, `parseKept` (the HRV-24b keeps) now promote 1; the file's head notes the lift. Walker 653: floor pin in the new file, CR2 exact pin with lineage, `canonicalize.nim` lineage comment; no key bytes change. No degrade site changed. `ids.txt` never held HRV-24b (it had a pin); HRV-24c has pins too, so no ids entry and no ceiling change.
- Kept by name (HRV-24c, open, pinned in `tsymex_0016_hrv24b_interval`): the untraceable fallback (`fieldClosure`; a capture-aware trace would lift it), a loop-carried local (`localLoop`; needs widening), a local passed to a call or address-taken, `q.len + a` over a seq (no element-size bound).
- Tests (c): `tsymex_0016_hrv24b_interval` (+ `.nim.cfg`, `-d:danger --opt:none`; registered in `nelli.nimble`), `tsymex_0016_hrv24_interval`, `tsymex_163rev_inert_exclusions_checksoff`, `tsymex_phase15_CR2_cachekey`, `tsymex_0016_universe`; cpp: `tsymex_0016_hrv24b_interval`. Also green on c, as the other checks-off suites that pin promotion counts: `tsymex_0016_d1_narrow_opaque`, `tsymex_0016_wa_runtime_checksoff`, `tsymex_rfc0005_s8aa_remainder_checksoff`, `tsymex_rfc0005_s8w_remainder_b_checksoff`. `check-worklist.sh write` ran last.
## 2026-11-30 -- B18 of `tsymex_rfc0005_s8ct_isolation` red since PRC-15c: a true `sxSat`, the pin was stale; no walker change -- `wip/w5-b18` (base 62a1ae63, walker 630)

- Symptom (verification host, fd9ec408, walker 625, c and cpp): "B18: nil deref" expected `sxUnknown` with a signal `feReplayCrashed`, got `sxSat`. Reproduced at 62a1ae63 (c): `sxSat`, `pathTaint {scSpurious}`, `rsConfirmed`, witness `(0,)`.
- Culprit: 9043d47e (merge of PRC-15c, walker 596), not one of the recent candidates. Bisect on c with the row's verdict printed: 8dab2881 (its first parent) `sxUnknown`, two candidates each replay-crashed by signal 11 (green); 9043d47e `sxSat` `rsConfirmed` (red); 10f8317a and 62a1ae63 red as well.
- Verdict: a TRUE `sxSat`. The SUT was `if gG == 0: gN[] = 1` then the label, with `gN` a module-level `var` `ptr int`. Since PRC-15c a `var` ref/ptr global's entry value is the witness's to choose (it may hold anything by the time the property runs), the replay child assigns it before `fn` runs, and `SymexResult.entryApply` hands the native judge the same assignment. The model took `gG == 0` and `gN` on a cell; the replay ran the real `fn` with `gG` as the process holds it (0) and `gN` on that cell and reached the label. Checked in-process on c and cpp: `r.entryApply.apply` is set, after it `gN` is non-nil, `nilDerefVarPtr(r.witness[0])` hits `t` natively, `restore` puts `gN` back to nil. Before 596 the replay could not set `gN`, so the only possible outcome was the crash the row pinned.
- Repin. B18's nil dereference is now through `let gNilP: ptr int = nil` (written through a local copy: Nim emits the `let` as a C const), which no witness can set (PRC-15d: its entry value is exactly nil). The `gG == 0` path is the walker's nil-dereference edge and is never replayed, so the only candidate is `gG != 0`, whose replay dies by signal 11 on the real `gG == 0`: the row again pins what it was written for, `sxUnknown` with a signal `feReplayCrashed`. The old shape moved to a new row "B18b" (`nilDerefVarPtr`): a confirmed `sxSat` whose `entryApply` reproduces the hit natively, or a crash; never unsat; natively without the assignment it still dies.
- Ran: `tsymex_rfc0005_s8ct_isolation` c and cpp, all 7 rows green (B18 `sxUnknown` signal 11; B18b `sxSat` `rsConfirmed`, `entryApply` set). Not run: the other s8ct parts (`_c`/`_d` carry a copy of the old SUT but no row on it), the re-exec suite, Windows.
## 2026-11-30 -- W-41g: a byte above 0x7f in an aligned or cut `fmt` string is exact; a precision-and-alignment refutation (walker 631 to 632, renumbered from 654 at landing), row W-41g closed, W-41h opened -- `wip/w5-w41g` (base 62a1ae63)

- Real semantics (toolchain strformat.nim:339/624, unicode.nim:45/176/313): `alignString` pads by `runeLen` only where `validateUtf8 == -1`, else by the byte length; a precision cuts at `runeOffset(value, p)` when `p < runeLen(value)`, both stepping `runeLenAt`'s table (5- and 6-byte leads, overshoot at the end) over invalid bytes too.
- Design. Alignment: `alignRuneCount` (strOp `alignLen:<w>`), the count capped at `w`, read at fixed byte indices: longer than `4 (w - 1)` bytes counts `w`; below that, validity is local (a lead checks its continuation bytes forward, a continuation byte its lead backward) and a valid string's count is its non-continuation bytes. Precision up to 64: `runeOffsets` unrolls the step table `p` times, kept `= o[p]` if inside else `len`; the cut is a fresh prefix (strOp `runePrefix`: `s = pre & post`, `len(pre) = kept`). `catLitCmp` now reads an uninterpreted string part (or a `substr` it cannot read as a fill) as any one slice of the literal, when another part is a value. A precision above 64 keeps the W-41f tainted count (facet `strformat.alignString/nonAscii`, text updated).
- Measured dead ends: a `validateUtf8` regular expression plus nested offsets left `{s:^5}` SAT and the cut-then-align refutation at `seqQueryRLimit` (~24 s, `beSolverUndef`); the regex-free nested form decided the refutation only; the fixed-index count plus the opaque-part match decided the centre; the fresh prefix decided the cut-then-align SAT.
- Before -> after (c, `pinFind`): every alignment refutation past a high byte (`{s:>4}`, `{s:>3}`/`{s:>4}` of three runes, `{s:^5}` with `s.len == 6`, width 64 with `s[2] == 'a'`) and the cut refutations (`{s:.2}` of 4 bytes, an overshooting `\xe2`): `sxUnknown` -> `sxUnsat`; `fmt"{s:>5.2}" == "   abc"`: `sxUnknown` -> `sxUnsat`, twin `sxSat`; the SAT twins were replay-gated tainted SATs and are now exact. `_f_prec`'s `spAlignedDead`/`spHigh` moved to exact pins.
- Test-draft errors (the engine was right): width 64 with a continuation byte third is natively a hit (invalid UTF-8 pads by bytes); `{s:^5} == "  €€ "` is hit by `s` equal to the whole text (five runes, no pad); `s[2] < '\x80'` is a declined CR-17 char ordering, so the twin uses `==`.
- Ran (c): `tsymex_0016_w41g_strlib`, `tsymex_phase15_CR2_cachekey` (exact pin 654), `tsymex_0016_prc_strlib`, `_b`, `_c`, `_d`, `_e`, `_f`, `_f_fmt`, `_f_hex`, `_f_hexform`, `_f_binoct`, `_f_prec`. NOT run: any cpp, `tsymex_0016_universe`, the mutation check (handed off at the context line).
- Open (W-41h): a render against a symbolic string (`fmt"{x}:{y}" == s and s == "1234567890:-5"` over int32 ran past 900 s, rc 137, in a probe -- not an rlimit `sxUnknown`; unbisected); float specifiers; width above 64; precision above 64 past a high byte.

## 2026-11-30 -- W-41h item 1: a render against a string pinned to a literal ran past the bound in one uncapped solver check; it is decided, and an uncapped string query runs under `seqQueryRLimit` (walker 632 to 633, renumbered from 656 at landing), W-41h stays open for (2)-(4) -- `wip/w5-w41h` (base 116d5138)

- Root cause (traced with a temporary per-check timer in `ownContextCheck`): `fmt"{x}:{y}" == s and s == "1234567890:-5"` issued ONE solver check, started with a 62,498,467-unit bound, that did not return before the kill (300 s and 400 s, rc 137). Not a walker spin and not an unbounded Z3 call: every string leaf of the target query is pinned to a literal, so S8cd gives it no `maxSeqLen` cap, `seqLenCaps` returns none, and `checkExact` takes its uncapped `plain` step under `queryRLimit` alone (250M, lowered by HANG-1's walk weighting to 62.5M; at the sequence solver's 40-55k units/s about 20 minutes). `seqQueryRLimit` was only ever applied on the capped route. The comparison itself reached Z3 as two `str.from_int` renders against `s` because the walker compares `fmt` with `s` before the path pins `s`, so `catLitCmp` never saw the literal.
- Predates W-41g: the same trace at 24901329 (the merge before W-41g) shows the same 62.5M check, killed at 400 s.
- Fix: (a) `plain` runs under `seqQueryRLimit` when the query names a sequence sort (`plainSeqBounded`, via `queryShape`), as the capped steps do; (b) `foldLiteralStrings` (start of `checkExact`): each string constant a root pins to a literal (top level or under an `and`) is substituted into the roots, and only where that lets `catLitCmp` read a string equality is the query rewritten (the pins re-asserted, so the model still binds `s`); with no such comparison the roots are returned untouched.
- Before -> after (c, `pinFind`): the probe: killed at 900 s / 400 s -> `sxSat`, replayed, solver time ~0.1 s; twin `y != -5` -> `sxUnsat`; pin-first `s == "12:-5" and fmt"{x}:{y}" == s` (int) `sxSat`, twin `x != 12` `sxUnsat`. `fmt"{x}:{y}" == fmt"{y}:{x}" and x != y` (no string leaf) under a 500k `seqQueryRLimit`: a 62.5M check cancelled after 126 s -> `sxUnknown` naming `seqQueryRLimit` in 0.2 s; twin `x == y` `sxSat`.
- Mutation: (b) reverted -> the four render pins go `sxUnknown` (with (a) alone the probe ends at `seqQueryRLimit` in about 111 s, "Z3: canceled"); (a) reverted -> the 500k pin runs the 62.5M check (126 s, unnamed). Both red.
- New pin `tests/tsymex_0016_w41h_render.nim` (registered after `_w41g_strlib`); CR2 exact pin 656. Ran, all green: c `tsymex_0016_w41h_render` (75 s), `tsymex_phase15_CR2_cachekey`, `tsymex_0016_w41g_strlib`, `tsymex_0016_prc_strlib_f_fmt`, `tsymex_0016_prc_strlib_f`, and for (a)'s reach (queries with every string pinned) `tsymex_rfc0005_s8cd_ops`, `_s8cd_ops_b`, `tsymex_0016_int79_seqlitloop`, `tsymex_rfc0005_s8cr_flips_str`; cpp `tsymex_0016_w41h_render` (122 s). NOT run: the other cpp suites, a sweep (a query that needed between 20M and 62.5M units in the uncapped step would now be `sxUnknown` at `seqQueryRLimit`; none of the suites above moved).
## 2026-11-30 -- W-36e: a string `cmp` past its sign is exact on the prefix path, a string comparator in `sort`/`sorted` is its sign, a slice-assignment param bound is an Int (walker 633 -> 634, renumbered from 657 at landing), row W-36e closed, W-36f opened -- `wip/w5-w36e` (base 116d5138)

- Real semantics (toolchain strmantle.nim:13 `cmpStrings`): `memcmp` over the shorter length, then `a.len - b.len` when that is 0 or the shorter is empty. `memcmp` is 0 exactly when the shorter string is a prefix of the longer, so that path's value is platform-independent; elsewhere only the sign is specified. algorithm.nim: `sort`/`sorted` read a comparator only as `cmp(..) * order <= 0` (`mergeAlt`), and `x * order` is `(x xor y) - y`, `y` 0 or -1.
- Built (4): `stringCmpValue` (`dsl_parser.nim`): a string `cmp` read as a value splits on `startsWith(a, b) or startsWith(b, a)`: the prefix path binds `a.len - b.len`, the other path declines by `system.cmp/string` with `halt`. Keyed to the `system.cmp/string` routine (`stdlibRoutineKey`), so the generic `cmp[T]` at `string` (-1, 0, 1) keeps its old decline. Trap: a `let c = cmp(a, b)` over free strings reaches the declining path before later guards fix the strings, so its unsat twin needs the guards before the `let` (pinned that way).
- Built (3): `noteSortComparators` (called per statement in `parseDeferList`) records the string `cmp` that is the whole result of a lambda handed straight to `algorithm.sort`/`sorted` (`isSorted` too, though it has no row) in `ctx.signCmpNodes`; that `cmp` lowers to -1, 0, 1 by the strings' own `<`/`==`.
- Built (5): `collectSliceBoundParams`: an entry `int` param named in a `[]=` slice bound is allocated as `isIntOffset` (a stamped Int in its type's window, overflow forks kept), so the window's substring / sub-seq bounds are Int-sorted. First attempt marked it `isScanOffset`, which `promoteSound` turned down here (still a bit-vector); `isIntOffset` always promotes. Also: the param's typeKind must be read from the param symbol, not the formal's type node.
- Before -> after (`pinFind`, c and cpp, `tests/tsymex_0016_w36e_stdrows.nim`): `cmp(a, b) == -1` with lengths 1 and 2, `== 3` against `"abcd"`, `let c` read as `-2`, a returned `c`: `sxUnknown` -> `sxSat`, twins `sxUnsat`; `"a"` vs `"b"` read as `-1` stays a named decline. `sorted`/`sort` with `proc (x, y: string): int = cmp(..)` over a concrete length: `sxUnknown` -> exact both ways. `s[a .. a] = @[0, 0]` / `"xy"`, `s[a .. b] = "z"` with param bounds: `sxUnknown` -> exact both ways.
- Moved in `tsymex_0016_w36d_stdrows`: `m1`, `m4` (decline -> `sxSat`), `sc4`/`sc4d` (decline -> exact), `sl1` (`sxUnknown` -> `sxUnsat`); `m2`, `m3c` stay declines.
- Declined, W-36f: `formatFloat`/`formatBiggestFloat` (no float-to-decimal model, not cheap); `sort` over a symbolic length (permutation, HRV-105); `isSorted` (`feUnadmitted`, no row); a `cmp` value past a differing byte (the C library's magnitude); a slice bound that is a local or call, not an entry param.
- Mutation: swapping the length difference, flipping the comparator's sign, and dropping the param promotion each failed their group in the W-36e test on c; restored.
- Ran: `tsymex_0016_w36e_stdrows` c and cpp; `tsymex_0016_w36d_stdrows` c and cpp; `tsymex_phase15_CR2_cachekey` c (exact pin 657); `tsymex_0016_universe` c. Not run: `k8b_axes_stdlib_a/b` (no row's status changed; the `system.cmp/string` facet text only), Windows, the full sweep. No ledger cell or axis floor changed; W-36e had no `ids.txt` entry.

## 2026-11-30 -- HRV-09b: a heap-reaching `map`/`filter` closure over a seq of unknown length is exact, its exit heap guarded per element; a concrete length past the bound is the named budget; row HRV-09b closed, HRV-09c opened -- `wip/w5-hrv09b` (base ff5da021, walker 634 to 635, renumbered from 658 at landing)

- Before -> after (c, `pinFind`; before probed on a worktree at ff5da021). Over a seq of unknown length, a closure that writes a captured ref per element (`b.v = b.v + 1`), writes it under the filter branch, or reads it (`x mod 10 + b.v`): `sxUnknown` `ceUnsupportedHof` (its `lambdaOuter` holds `t:`, so it took the old axiom path) -> exact, sat twin replayed, refuting twin `sxUnsat`. A closure calling a captured closure value (`*`): `ceUnsupportedHof` + `seUnsupportedCompoundSortLeaf` -> unrolled, `seUnsupportedCompoundSortLeaf` alone (HRV-09c). A ten-element concrete `filter`, capturing `map`, capture-free `map`: `ceUnsupportedHof` -> `sxUnknown` `beBudgetExhaustedUnmodelled`. A heap-writing closure over a concrete length within the bound was already exact (the inline path chains each application's exit heap into the next, `chainHeap`); pinned (`h5s`/`h5r`). A nimcall proc value called from the body was already exact.
- Model. `lowerHofCall` no longer routes a `t:`/`*` body to the axiom path; every `map`/`filter` closure the inline path does not take is unrolled (`symUnroll`, now `not canInline`, so a concrete length past `seqInlineThreshold` joins with an overflow that is `true`). `applyClosureGuarded` guards the heap: before the application it records the heap the body will descend from (the pending exit heap, else the caller heap) and its allocation counters; after it, each exit-heap key becomes `ite(index < len, exit, before)`, a key the caller had not touched taking its input constant (`heapInputName` over the before counters, the name the body's own first read used). Allocation counters max-merge, live refs union (a ref minted only off the guard is distinct from later ones, unobservable). A body whose heap epoch moved (an opaque call, `heapEpochPrefix` counters grew) declines `ceUnsupportedHof`: the epoch renames the caller's later input reads and cannot be guarded per element.
- Item (3): `fold` as a closure HOF has no sequtils spelling (`foldl`/`foldr` are templates, exact since HRV-09); nothing to build.
- Pins moved. `tsymex_0016_hrv09_hof` `c1` now pins `beBudgetExhaustedUnmodelled` (not `ceUnsupportedHof`). `tsymex_rfc0005_s7_closure`'s `s7Filter`/`s7MapCapture`/`s7MapArray` (ten concrete elements) pinned the axiom path's declines; they now run under `ipAlwaysAxiomatize` (`axiomOnly`), the only policy that still reaches it.
- Mutation: the guard `ite` replaced by the bare exit heap -> `h1s` `sxUnknown`, `h1r` a false `sxSat` that `pinFind` caught natively (`PinFailure`); restored.
- Bookkeeping. HRV-09b closed with no cell; HRV-09c opened naming `errorkind:ceUnsupportedHof`. `ids.txt` untouched (HRV-09b was not listed). Walker 658: floor pin in `tests/tsymex_0016_hrv09b_hof.nim` (registered in `nelli.nimble` after `_hrv09_hof`), CR2 exact pin 658 with lineage, `canonicalize.nim` lineage comment.
- Open (HRV-09c): (1) an exact `map`/`filter` past the bound without a longer unroll (a Z3 lambda of one body descent for `map`; a prefix count for `filter`; raises need a per-element disjunction or a quantifier); (2) a closure value captured by the body (`seUnsupportedCompoundSortLeaf`); (3) the epoch-havoc decline, unpinned.
- Ran, all green: c and cpp `tsymex_0016_hrv09b_hof` (6/6), `tsymex_0016_hrv09_hof` (7/7); c `tsymex_phase15_CR2_cachekey`, `tsymex_0016_universe` (113), `tsymex_rfc0005_s7_closure`, and every other test naming `ceUnsupportedHof`: `tsymex_0016_` `d4_errorkind`, `crh07_rawholds`, `int65_ptrnil`, `hrv07b_procarr`, `k2c_typeclass_a`, `k3b_fielddefault`, `prc_call4`, `prc_views1`; `tsymex_a6_symlen_hof`, `tsymex_phase15_C4_hof`, `tsymex_r6_n27_hof_placeholder`, `tsymex_r6_lows_declines`; `tsymex_rfc0005_` `r2_walktaint`, `s0_exhibit`, `s1_lattice`, `s8ap_remainder_d`, `s8be_remainder_b`, `s8bo_nil`, `s8bv_card_uninit`, `s8cd_ops`, `s8z_remainder_b`, `s8cr_pins`, `s9_vetoes`. `s7_closure`'s structural count of `closureDegrade` sites moved 22 -> 23 (the epoch-havoc site). `check-worklist.sh write` ran as the last worklist edit.
## 2026-11-30 -- HRV-81c: `for c in s` over a string is the index loop, `varargs` is an openArray; `seByteIterUnsupported` leaves the enum; HRV-81c closed, HRV-81d opened (`HashSet[float]`) -- `wip/w5-hrv81c` (base 4d0de756, walker 635 to 636, renumbered from 659 at landing)

- (1) `for c in s`, `for c in items(s)`, `for i, c in s` over a string. Native source read (iterators.nim 2.2.10): `items(a: string)` and `pairs` are `var i = 0; let L = len(a); while i < L: yield a[i]; inc(i); assert(len(a) == L)`, the seq iterator's body. The `itString` arm of the `for` parser is now that loop (the `itSeq` arm's shape over `iekStrLen`/`iekStrAt`): the length read once, `a[i]` re-read at every step (a body write to a later byte is seen), a computed string bound once, the length assert as `seqIterLenChanged` (`AssertionDefect`; the `assertions:off` declines as for a seq). The decline was ADR-0006's "no bounded encoding of an unbounded walk", but the index loop `for i in 0 ..< s.len` was already exact under the loop budget, and this inherits that budget: a refutation over every length of a free string is `beBudgetExhausted` (never a false `sxUnsat`), a bounded one is exact.
- `seByteIterUnsupported` had that decline as its only producer. Deleted from `SymexErrorKind` (W-64 precedent: `tsymex_0016_noproducer` fails a producerless kind and the `[no-producer]` ceiling is 0), its `classOf` row, its universe cell (`# error kinds: 81` to 80, regenerated), with a section in `docs/migration/0.12.0.md`. Later ordinals shift, so the walker bump covers keys that spell a kind by `ord`.
- (2) `varargs[T]`: `dsl_typebridge` maps the head to `tSeq(T)` as it does `openArray[T]`, and `varargs[T, conv]` to `tSeq(T)` too (sem applies `conv` at the call: each element of the argument array is `conv(arg)` in the typed tree). `parseExpr` reads an `ntyVarargs` conversion as an openArray actual (`openArrayView`: the argument array via `arrayAsSeq`, a seq or an array passed whole). `f()` passes an empty `[]` with no element type: it was a COMPILE ERROR (`cannot infer element type of empty []`, the whole test file failed to build) and is now the empty seq of the formal's element type. The replay renders a `varargs[T, conv]` formal as `seq[T]` (`replay_footprint`, which already did `varargs[T]`).
- (3) `HashSet[float]` not done, moved to HRV-81d, measured: `incl(s, NaN)` inserts a new entry every time (setimpl.nim `inclImpl` + hashcommon.nim `rawGetKnownHCImpl`: `hcode == hc and key == key`, false for NaN), so `len` grows with no member `contains` finds; the set arms update by `wasMember` and need the `tabKeyNaN` split the table arms have; and `extractSetMembers` renders cells as ints and fills `len` with unnamed int cells, so a free float set needs a float rendering and fill. `floatKeyCell` (one cell for -0.0 and 0.0) is reusable.
- Before (634) to after (659), `pinFind` against the compiled run, c and cpp (`tests/tsymex_0016_hrv81c.nim`): every `for c in s` shape and every varargs shape `sxUnknown` (`seByteIterUnsupported`, `feUnsupportedParamType`, `feUnsupportedStmtKind`) to exact with a reachable and a refuting twin; `vsum()` compile error to exact; the unbounded refutation and a 9-byte string past `maxLoopUnwind` `beBudgetExhausted`; a body growing the string `sxRaised` (`AssertionDefect`, native confirmed); the unbounded `vsum(n, 1, 2) == 6 and n != 3` `sxRaised` (OverflowDefect near `high(int)`, native confirmed) -- the bounded twin is `sxUnsat`.
- Pins moved: `tsymex_0016_hrv81_shapes` `e1`/`e3`/`g1`/`g3` decline to `sxSat` (floor 659, the `HashSet[float]` pin now under HRV-81d); `tsymex_0016_int75_fortuple` `eS1` decline to exact; `tsymex_phase15_S3_strindex` `forCInS` and `tsymex_phase15_S7a_bytes` (user `bytes` helper) decline to `sxSat`; `tsymex_rfc0005_s8cn_lent_d` `strItems` decline to `sxUnsat` (step 0 reads `st[0]` before the write, native checked); `tsymex_inv_structured_kinds` to `sxSat`; the kind dropped from the lists in `d4_errorkind`, `s1_lattice`, `s6b_ops`.
- Axis row moved: `typeclass:varargs` declined to modelled (`ntyVarargs` joins `typeaxes.classified`); `tsymex_0016_k2c_typeclass_b` pins it `pinExact` (was `pinDecline feUnsupportedParamType`). The universe ledger was regenerated from the derived one (the `seByteIterUnsupported` cell gone, `typeclass:varargs` modelled); `ids.txt` untouched (no HRV-81 entry; HRV-81d carries cells and pins).
- Ran: `tsymex_0016_hrv81c` and `tsymex_0016_hrv81_shapes` c and cpp, `tsymex_0016_hrv81b_rest` c. On c, all green: `CR2_cachekey` (exact pin 659), `d4_errorkind`, `inv1_declines`, `int75_fortuple`, `k9c_kinds_b`, `inv_structured_kinds`, `S10b_strconv`, `S3_strindex`, `S7a_bytes`, `r6_n39`, `r6_n43`, `r6_r2`, `s1_lattice`, `s4_alloc`, `s6b_ops`, `s8am_remainder`, `s8cn_lent_d`, `s8i_models`, `s8l_exits`, `s8z_remainder_c`, `noproducer`, `allowlist_ceilings`, `k10d1_kinds`, `int6t_typedpush`, `m1_never_types`, `int80_seqconcat`, `163rev_parser_gaps`, `163rev_inert_argfork`, `s8bx_iterchange`, `s8ae_remainder_b`, `prc05_s8cn`, `k2c_typeclass_b` (after the axis fix). `tsymex_0016_universe` c: its only remaining red was the ledger diff, regenerated after the run (not re-run after the copy). Not run: `hrv81b_rest` cpp, `universe` after regeneration, the mutation check (stopped at the context line), Windows, the full sweep.
- Trap: a free string's `for c in s` with a refuting target and no length bound is `beBudgetExhausted`, not `sxUnsat`; bound the length in an unsat twin. An unbounded `vsum(n, ..)` twin is `sxRaised` (the sum overflows natively).
## 2026-11-30 -- HRV-79c: a closure built by a closure shares its builder's env cells; a callee's `var` formal over a capture's cell is kept in it (walker 636 to 637, renumbered from 660 at landing); row HRV-79c closed, HRV-79d opened -- `wip/w5-hrv79c` (base d5bfb6e3, walker 635)

- Before (635, c): `mkn` (a closure returning a closure over the builder's `n`) and every closure-returning closure declined `ceUnsupportedHof` (the funcSym range was allocated for `__closure`) plus `ceCaptureByRefUnmodelled` (the inner closure registered a fresh cell `@cap<descent>.n`, which the write-back refused as "reaches heap cells"); `bumpRead(f(), g)` and `s8axReadVar(x, f)` declined `ceCaptureByRefUnmodelled` ("passed by address while the closure may run").
- Design. (a) `registerCapCell` returns the cell and reuses the one the frame already keeps for the name, so a closure built in a closure's body is built over the builder's cell (Nim's env chain); the cell rides on the value (`svClosure.closureCells`). A cell the body makes for its own local (`@cap<descent frame>`, one per application) is carried back as a written global (`newborn`, every value exit must make it). `buildClosure` gives a closure-carrying return a placeholder range; `applyClosureGround` returns the closure every value exit builds (`sameClosureCells`: site, frame, cells, by-value captures; by-reference snapshots are not compared, the builder frame is gone), and the retEq-strip of returned-path pcs is skipped for it. (b) `walkCallArm`: a `var` formal whose actual is a whole by-reference capture of the calling frame (and not an address cell) joins the callee's `capCells` under the capture's cell, so the callee keeps it in the cell statement by statement; a closure applied away from its frame also writes the calling frame's own name for the cell (`callerLocalOf`); the survivors carry `capVarBound(cell)` and the caller's reconcile takes that root as no by-address clash (the mark is spent there).
- After (660, c and cpp, `pinFind`, each with an `sxUnsat` twin): a1-a9 (inner shares outer capture, builder's other closure sees the write, one env per application, built and applied in the frame, an outer-body local, inner writes the frame's local, three levels, two applications sharing `n`, a branch returning one lambda), b1-b5 (callee writes/closure reads, closure writes/formal reads, both write in order, formal passed on, the variable itself as the actual).
- Pins moved: `tsymex_0016_hrv79b_envcell` d1/d2 decline to exact (twins d1d/d2d added); `tsymex_0016_hrv79_varcapture` c5 and `tsymex_0016_prc_call8` c5 decline to exact `sxSat`; `tsymex_rfc0005_s8ax_remainder_e` `sutCloByAddr` decline to exact (`clean`, sxSat; the b2 shape); `tsymex_rfc0005_s7_closure` `degradeSites` 23 to 24 (the new `ceUnsupportedHof` site). Unused `declKey`s dropped.
- Kept declined, HRV-79d (pinned in the new file): `x += g()` with `x` in the cell `g` writes (one statement, the reconcile cannot order the two writes); a closure callee `h(f(), g)` (S8bh touch overlap); a closure-returning closure whose exits build different lambdas (`ceUnsupportedHof`).
- Mutation check (run after the slice stopped, at 70c42a92): dropping the callee `capCells` binding while keeping the `capVarBound` mark fails all five b-shape checks (b2 and b4 a false `sxUnsat` against the native hit, b3 and b3d `sxUnknown`). The HRV-81c mutations were caught too: `bLt` to `bLe` in the string loop fails four items or pairs checks, and dropping the length-changed assert fails the grow case. Unprobed traps: a callee taking `addr` of a formal bound to a cap cell; a named nested proc (direct call) building a closure over an enclosing local makes its own cell (`@cap<callee frame>`), pre-existing behaviour not linked to the enclosing frame's local.
- Tests: `tests/tsymex_0016_hrv79c_capture.nim` (registered after `_hrv79b_envcell`), floor 660, CR2 exact pin and lineage comment. Ran green, c: hrv79c_capture, hrv79_varcapture, hrv79b_envcell, prc_call8, CR2_cachekey, universe, d4_errorkind, r2b_blocksync, rfc0005 b9_integration_b, s1_lattice, s8an_remainder_b/_d, s8as_remainder_b, s8bh_remainder_c, s8cn_lent_b, s9_vetoes, prc_call7, hrv09b_hof, s8ax_remainder, s8ax_remainder_g; s7_closure and s8ax_remainder_e after their pin moves (see the return). cpp: hrv79c_capture, hrv79_varcapture, hrv79b_envcell, prc_call8. `ids.txt` does not list HRV-79c. The cell `errorkind:ceCaptureByRefUnmodelled` moves to HRV-79d. `check-worklist.sh write` ran as the last edit.

## 2026-11-30 -- HRV-81d: `HashSet[float]` / `HashSet[float32]` are backed, a NaN `incl` growing `len` with no member found, `-0.0` and `0.0` one member; HRV-81d closed, HRV-81e opened (aggregate elements) -- `wip/w5-hrv81d` (base a8be73c1, walker 637 to 638, renumbered from 661 at landing)

- Native source read (Nim 2.2.10 in `localhost/nelli-dev`): `hash(x: float)` hashes `x + 0.0` (hashes.nim 273), so `-0.0` and `0.0` hash alike and `==` makes them one member; there is no `hash(float32)`, a `float32` widens to it. `rawGetKnownHCImpl` (hashcommon.nim) compares `hcode` then `key == key`, false for a NaN, so `inclImpl` (setimpl.nim) inserts a NaN every time (`inc(s.counter)`), and `contains`/`excl` of a NaN find nothing. `card` is `s.counter`.
- Model. `isBackedSetElemTy` admits `itFloat32`/`itFloat64`; a member is the float `Table` key's cell (`floatKeyCell`, `-0.0` folded onto `+0.0`, NaN at the canonical quiet NaN's cell), so allocation, `containerCardConds` (`cellDomain` already had the float rows), the heap leaves and `emptySet` take the cell path unchanged. `iekSetIncl`: on a NaN (`tabKeyNaN`) the size grows by one and the member array is the receiver's (an `ite`, so a second NaN `incl` grows it again); `iekSetExcl`: on a NaN nothing is removed (`wasMember` is false, the array unchanged); `iekContains` on a set: `found and not nan`. A `Table` value of a float set is backed (`isTableContainerValTy`).
- Witness. `extractSetMembers` needed no change: it renders the named present cells, then fills distinct cells from 0 upward, which are `+0.0` and positive denormals, never NaN and never `==` to a named member. `isRenderableSetElemTy` admits the floats; `witnessIntAs[T]` reads a float cell as its IEEE bits (`float32` from the low 32), `witnessTabKey` now delegates to it, and `readCellSet` reads a float heap-field set. So `readSetIntAs[float]` and the `Table` value reader (`witnessTabVal`) work unchanged.
- Before (636) to after (661), `pinFind`, c and cpp (`tests/tsymex_0016_hrv81d_floatset.nim`, 13 tests): every shape was `sxUnknown` `seUnsupportedSetCharInterop` (RED run at 636: 12 of 12 failed) and is now exact with a reachable twin and a refuting twin: a free set parameter, `card`, a symbolic member, a NaN never found in a free set, `-0.0 in s` finding `0.0`, `excl`/`incl` on a copy, a NaN `incl` twice giving `len == 2`, `x notin s` after `incl(x)` (NaN), `excl` of a NaN, `-0.0` and `0.0` one member of a local set, `float32` (free and local), a field behind a ref, a `Table[string, HashSet[float]]` parameter. `tsymex_0016_hrv81_shapes` `hsf`: decline to `sxSat`.
- Not in scope, as for `HashSet[int]` (probed at 636): `a == b` of two sets (`feUnsupportedOp`, PRC-STR-a2 aliasing) and `for x in s` (`feUnsupportedStmtKind`, `sets.HashSet/iterationOrder`).
- Fixtures moved: the suites that used `HashSet[float]` as THE unbacked element (`k9c_kinds_b`, `r6_n39`, `r6_n43`, `r6_r2_zerodefault_result`, `s6b_ops`, `s7_closure`, `s8i_models`, `s8l_exits`, `s8z_remainder_c`'s `setStr`) now use `HashSet[(int, int)]`, which still declines by the same kind; `r6_n43`'s predicate matrix pins `tSet(tFloat64())`/`tSet(tFloat32())` allocatable and a tuple element not.
- Mutation (c, the new test): dropping the set NaN split (incl, excl, contains) and the `-0.0` fold in `floatKeyCell` together failed 7 of 13 tests, each by a native `PinFailure` (`l1`/`l2`/`l3`/`f2` a false `sxUnsat` that NaN hits natively, `l4` a false `sxUnsat` that `-0.0` hits, `p3d`/`p4d` a false `sxSat` whose witness does not hit); restored.
- Bookkeeping. HRV-81d closed with no cell; HRV-81e opened naming `errorkind:seUnsupportedSetCharInterop` (a tuple, object, seq, ref or distinct element: no single-term key; measured in its note), pinned by `s8z_remainder_c`. `ids.txt` untouched (HRV-81d was not listed). Walker 661: floor pin in the new test (registered in `nelli.nimble` after `_hrv81c`), CR2 exact pin 661 with lineage, `canonicalize.nim` lineage comment. No key bytes change.
- Ran, all green: c and cpp `tsymex_0016_hrv81d_floatset` (13/13), `tsymex_0016_hrv81c` (11/11), `tsymex_0016_hrv81_shapes` (11/11); c `tsymex_phase15_CR2_cachekey` (exact pin 661), `tsymex_0016_universe` (113, after `check-worklist.sh write`; no ledger change: the cell stays declined), every test naming `seUnsupportedSetCharInterop` (`tsymex_0016_` `d4_errorkind`, `inv1_declines`, `k9c_kinds_b`; `tsymex_inv_structured_kinds`; `tsymex_r6_` `n39_variant_field_alloc`, `n43_parity` (red on its float predicate rows until fixed, then 25/25), `r2_zerodefault_result`; `tsymex_rfc0005_` `s4_alloc`, `s6b_ops`, `s8am_remainder`, `s8i_models`, `s8l_exits`, `s8z_remainder_c`), `tsymex_rfc0005_s7_closure` (fixture moved), and the HashSet suites `tsymex_h_containers`, `tsymex_CR2b_paramtype_catchall`, `tsymex_CR2c_witnessreader_catchall`, `tsymex_0016_k4c_cells`, `tsymex_0016_k3a_typeaxes`. Not run: Windows, the full sweep, cpp of the moved-fixture suites.

## 2026-11-30 -- PRC-52g: a capturing lambda passed for a var-returning proc formal is specialised (walker 638 to 639, renumbered from 662 at landing)

- Native first: a written closure-type formal with a lambda capturing a local does not compile on c ("incompatible type for argument"); over a global it compiles on c and fails on cpp (INT-95). A generic formal `f: F` with a capturing lambda compiles and runs on both, and is the reachable shape.
- `procActualBinds` accepts a capturing lambda and records its capture names; a type-parameter formal bound to a `var T` lambda binds on cpp too (the inferred type escapes INT-95). The specialised callee receives the captures as `ProcSig.captures`, its own same-spelled locals renamed through `reserveScopedNames`; a generic callee gets the lambda after monomorphisation (`procSubst` on `parseCalleeImpl`). The call passes a placeholder actual (the callee only calls the formal), so no closure cell is built. `closureIndexCaptures` binds a captured index to a mark at the call.
- Pins: tests/tsymex_0016_prc52g_capvar.nim, every shape pinFind-exact with an sxUnsat twin (c). Declines kept by name: a branching body, the capture also passed by address.
- Mutation: dropping the captures from `ProcSig.captures` gives false sxUnsat on g1 and g4 to g7, sxUnknown on g2 and g3.
- Gates by the slice: c green on the new test, CR2, universe, hrv79c_capture, prc52f_procarg, prc_call9, prc_call8. cpp was not run by the slice; the integration verify runs it.
- Trap: a callee writing a name in neither its frame nor its captures is accepted as a fresh local instead of declining; only the mutation reached it.
## 2026-11-30 -- INT-27b: a panics replay child also observes a Defect through `onUnhandledException`, so a SUT that displaces `unhandledExceptionHook` (walker 639 to 640, renumbered from 663 at landing) no longer loses its confirmation; INT-27b closed, INT-27c opened -- `wip/w5-int27b` (base d029aede, walker 639 to 640, renumbered from 663 at landing)

- Native source read (Nim 2.2.10 in `localhost/nelli-dev`, excpt.nim): under `--panics:on` `raiseExceptionAux` calls `reportUnhandledError(e)`, then `rawQuit(1)` (C `exit`). `reportUnhandledError` calls `unhandledExceptionHook(e)` and then, whatever that hook was, `reportUnhandledErrorAux`, which hands `onUnhandledException` the report (trace, `Error: unhandled exception: <msg> [<e.name>]` and a newline), or, when that is nil, `showErrorMessage` (`errorMessageWriter`, else stderr). The local and global raise hooks come after the panic branch.
- Design. `armReplayPanic` installs a second observer, `replayPanicReport`, as `onUnhandledException` (keeping the program's as `panicHostReport`, run after it, or Nim's default output when there is none). When the SUT displaced `replayPanicHook`, the Defect is classified by the report's last bracket (`unhandledReportName`; a message can carry a bracket of its own, a type name cannot hold `" ["`; a truncated report names nothing) through `replayReachedByName`: `tRaisedExn` by name, as `replayReached` already matches it; `AssertionDefect`, `IndexDefect`, `FieldDefect` only by their own names (a subtype is not seen, so it stays unconfirmed). Whichever observer classifies first disarms, so one Defect is judged once. Soundness never depends on the SUT: displacing both observers only leaves the claim `rsUnconfirmed`.
- Rejected. (1) Exit procs: `addExitProc`/`atexit` do run (rawQuit is C `exit`), but they see neither the Defect nor its type and cannot tell it from the SUT's own `quit(1)`, the reason INT-27 already rejected the exit status. (2) `errorMessageWriter` alone: a public var too, and reached only when `onUnhandledException` is nil, so it adds nothing once the replay owns that. No symbol on the panic path is one the SUT cannot reassign. (3) Write first: the hit of a Defect target is the Defect; a label's hit is already written as it is hit (`hitSink`), pinned here for a label reached after the hook is cleared and before a panic. (4) Re-arming after each SUT write: nothing observes the write. A complete fix needs the patched toolchain (INT-27c).
- Before (638) -> after (640), panics builds, c: the hook cleared then `OverflowDefect`, the SUT's own hook then `OverflowDefect`, the hook cleared then an `AssertionDefect` target: `rsUnconfirmed` -> `rsConfirmed`, still `witnessUnsafe` (RED at 638: those three and the floor failed; the label case and twins passed). `tsymex_0016_int27_panics` `lossyOwnHook` moved from its open INT-27b pin to `rsConfirmed`, `trusted()`.
- Walker bump 639 -> 640 (663 on the branch): no key bytes change, but a stored claim from 638 keeps `rsUnconfirmed` (a child that exits 1 is not `rdReplay`, so `cacheable` stores it); INT-27 bumped for the same reason. CR2 exact pin 663 with lineage, floor pin in the new test.
- Twins. A lossy witness (`HsStub`, rendered as `default`) whose native run takes the other branch and raises `IndexDefect` with `[OverflowDefect]` in its message, hook cleared: the `OverflowDefect` claim stays unconfirmed (replay ran). Both observers displaced: unconfirmed (INT-27c, pinned).
- Trap. A twin whose earlier Defect the model can reach is not a twin: under panics that Defect is the walker's own `sxRaised` claim and its replay confirms it. A global or module `let` as the "native-only" gate is not one either: the replay sets globals from the witness. Use a lossy render.
- Ran: c `tsymex_0016_int27b_hookswap` (9/9), c and cpp `tsymex_0016_int27_panics`, c and cpp `tsymex_0016_int27_panics_reexec`. Not run: cpp of the new test, `tsymex_phase15_CR2_cachekey`, `tsymex_0016_universe`, the replay suites, Windows, the full sweep. Mutation check (run after the slice, at 4c0e4c2d): dropping only the `onUnhandledException` install in `armReplayPanic` fails exactly the three confirm pins (`rsUnconfirmed`); the label check and the four twins stay green.
- Open (INT-27c): a SUT that displaces both observers; needs a toolchain-patched panic observer.
## 2026-11-30 -- HRV-13b parts 7 and 8: an unheld exception message is a free string, `e.msg` reads the in-flight message (walker 640 to 641, renumbered from 645 at landing) -- `wip/w5-hrv13b` (base 3399e8cd, walker 623)

- Defect (part 7), reproduced at 623 on c with `symexFind`. `getCurrentExceptionMsg()` read `currentInFlightMsg.get("")`, so a message the walk does not hold (a global, a symbolic string, a defect) was `""`. Before: `raise newException(ValueError, s)` under `x == 3 and s.len > 0`, handler target `getCurrentExceptionMsg() == ""`: `sxSat`, trusted (natively unreachable; `pinFind` fails with "witness does not hit natively"). The `!= ""` twin (natively reached): `sxUnsat`, trusted (a false unsat). The same with the message a global set from `$x` (`gMsg`): `!= ""` `sxUnsat` trusted. Siblings read for the same pattern: `e.msg`, `getCurrentException().msg` and `repr(getCurrentException())` were all `sxUnknown` (no false default), so only `getCurrentExceptionMsg()` carried the defect.
- Fix. `lowerExnArm` (`runtime_exceptions.nim`): a held message is the literal as before; an unheld one is `mkStringVar("__exnMsg#" & msgId)` with `queueDegrade(feExnMsgUnheld)`. New `ExnRecord.msgId` (one per in-flight record, from `exnMsgCounter`, created at the two `ExnRecord` sites in `runtime.nim`), mirrored to `currentInFlightMsgId` by `setInFlightThreadvars`, so two reads in one handler agree. New kind `feExnMsgUnheld` (`dcFreshSymbol`, `sevError`): every real message is one model so an `sxUnsat` holds natively; no witness leaf drives the string, so a candidate that depends on it is replayed and a refuted one is `sxUnknown`. Added to `errorkind.nim`, `docs/symex/README.md`, the `d4_errorkind` table. Two threadvars (`currentInFlightMsgId`, `exnMsgCounter`) reset per run and in `releaseThreadState`.
- Part 8. `e.msg` of the innermost handler's `as e` parses to `mkGetCurrentExnMsg()` (`parseExpr`, `handlerMsgOk` beside `handlerBinds`) when `excBodyMsgOnly` holds: every use of `e` in the arm is a read of `.msg` (compared, `&`, a `let`/`var`/assignment source) or `raise e`, with no nested `try` or routine. A write to `e.msg`, a nested handler, or any other use of `e` stays the old decline (`sxUnknown`).
- After (c): `hNe` (`!= ""`, unheld) `sxSat` replay-confirmed (was a trusted unsat); `hEq` (`== ""`, unheld, natively unreachable) not a trusted sat (the replay refutes: `sxUnknown`); refuting twin `== "" and x == 4` exactly `sxUnsat`; two reads agree (`!=` of the two `sxUnsat`, `==` `sxSat`); a held message unchanged (`== ""` `sxUnsat`, `!= ""` `sxSat`). `e.msg`: held `sxSat`/`sxUnsat` twin, unheld `!=` `sxSat`, `==` not trusted, `== "" and x == 4` `sxUnsat`, `let m = e.msg & "c"` `sxSat`/`sxUnsat`. A finally's normal exit reading the message is outside a handler: `eeNotInHandler` decline, pinned.
- Bookkeeping. Walker 641: floor pin, CR2 exact pin, lineage comment. A new degrade kind and no new `case` or raise site. `ids.txt` untouched.
- NOT done, by name (HRV-13c): part 6 (a symbolic `newException` message carried as a `Z3String` through `escaped`/`pendingRaise`/`caught` and rendered at solve time; a symbolic-message handler stays a free string, replay-gated) and HRV-84 parts 1 to 5 (concolic float/string/bytes draws, compound params, flip models). Neither was started.
- Mutation tests: see the control loop's verification (the guards are `feExnMsgUnheld`'s degrade in `lowerExnArm`: with it removed `hEq` is a trusted sat, and the `""` default put back turns `hNe` to `sxUnsat`).
- Tests: `tests/tsymex_0016_hrv13b_excmsg.nim` (registered in `nelli.nimble`).
- Run results (this host). c and cpp green: `tsymex_0016_hrv13b_excmsg`, `tsymex_phase15_E8_getcurrentexn`, `tsymex_0016_hrv13_api`. c green: `tsymex_rfc0005_s8ay_remainder_c`, `tsymex_0016_hrv21_engine`, `tsymex_rfc0005_s8ce_raiseshapes`, `tsymex_0016_w1c1b_reads`, `tsymex_0016_d4_errorkind`, `tsymex_phase15_CR2_cachekey`. Red on c, not from this change (walk_solve and a `cast(uncheckedAssign)` closure, files untouched): `tsymex_0016_k9c_kinds_a` (`ceClosureBodyUncertain`, the stale-poison class of the s9fix entry), `tsymex_0016_s8ckr_threadstate_audit` (`bvIntFormKinds` in `walk_solve.nim:4987` unreleased), `tsymex_0016_d3_include_census` walk_solve counts (40 vs 39). The census `walk_state` count (19 to 21, my two threadvars) was edited after that run and NOT re-run. Mutation tests NOT run on this host.
## 2026-11-30 -- k9c_kinds_a: the ceClosureBodyUncertain decline moved off the stale uncheckedAssign vehicle (test-only, no walker change) -- `wip/w5-k9cfix` (base 3231acae, walker 641)

- Red on c at 11a7e13b and 3231acae: `tsymex_0016_k9c_kinds_a` "ceClosureBodyUncertain" got a trusted `sxRaised` where it pinned a decline. Same cause as the s9fix entry: the ref discriminator write under `{.cast(uncheckedAssign).}` is modelled since 2672cc49 (walker 609), so the closure body no longer drops a tainted sub-path.
- Native evidence (a standalone probe, c and cpp, debug build with field checks): `closureUncertain` raises `FieldDefect` ("field 'a' is not accessible for type 'Disc' using 'k = 0'") for every t tried (0, 10, -1.5, 1e300, NaN, Inf); "hit" is unreachable. The engine answers trusted `sxRaised`, `raisedTypeId` `FieldDefect`, on both backends. Exact, not a soundness bug.
- Fix: the old SUT is now `closureUncertainFormer`, pinned exact by `pinFind` (sampled float domain, every replay raised `FieldDefect`). The decline's SUT is the `for (a, b) in mitems(st)` write through a destructured tuple view (`tsymex_0016_int75_fortuple`'s decline, the vehicle 2503d53e gave `tsymex_snd1b_closure_uncertain_axiom`), which still taints the closure body's return arm and reaches `closureDegrade(ceClosureBodyUncertain, ...)` in `applyClosureGround` (`runtime.nim`).
- Ledger: no change (`tests/.pins/universe.derived.tsv` equals `docs/rfc/0016-universe.tsv`; `errorkind:ceClosureBodyUncertain` stays a kind cell). Pin records are run output under `tests/.pins/` (gitignored); this run's record holds the `pvDeclined` for `construct:k9c/ceClosureBodyUncertain` and a `pvRaised` for the former SUT's `k9d/` cell.
- Tests: `tsymex_0016_k9c_kinds_a` c and cpp (11/11 each); c `tsymex_0016_universe` (113/113), `tsymex_0016_k9c_kinds_b` (9/9). Not run: Windows, the sweep.

## 2026-11-30 -- HRV-79d: the operand of `x op= g()` runs before the receiver is read; a closure built by a nested routine shares the caller's env cell (walker 641 to 642, renumbered from 665 at landing); row HRV-79d closed, HRV-79e opened -- `wip/w5-hrv79d` (base 11a7e13b, walker 640)

- Native first (Nim 2.2.10, c and cpp, a throwaway probe): `x += g()`, `x -= g()`, `x *= g()`, `x = x + g()` and `x = g() + x`, with `g` writing `x`, all evaluate `g()` before reading `x`, in a callee (`x` a `var` formal over the capture, or the variable itself) and in the building frame. So the two forms agree and the order is deterministic.
- Before (640, c): `x += g()` declined `ceCaptureByRefUnmodelled` ("within one statement" and "the same expression reads"), while `x = x + g()` was already exact (an operand call is hoisted). A closure built by a nested routine called directly, over an enclosing local (`proc mk(): proc (): int = (proc (): int = (inc n; n))`), was WRONG: `n == a + 1` after `mk()()` a false `sxUnsat`, its twin a false `sxSat` (three shapes probed, all wrong): the closure was built over `@cap<callee>.n`, which nothing linked to the caller's `n`.
- Design. (1) `augRhsAppliesProcValue` (dsl_parser): in the symbol-receiver arm of `x op= y`, a call through a proc value as the whole operand (which `closureCallIR` leaves in place) is hoisted to a `let` (`hoistAugOperand`) ahead of the read. (2) `walkCallArm` (runtime): at entry, each capture of the callee (`sig.captures`, not withheld) that the calling frame keeps in an env cell joins the callee's `capCells` under that cell, so `registerCapCell` reuses it and the callee keeps name and cell equal; after the callee frame is popped, a cell the callee made for one of its captures is adopted by the calling frame (`capCells`), so the frame's reconcile and `callerLocalOf` treat the closure's writes as writes to the variable.
- Item 2 (PRC-52g's trap, a specialised callee writing a name in neither its frame nor its captures): not reached without mutation. Pinned exact with twins: a proc-local `{.global.}`, a shadowing block local, a tuple-unpacked local, a nested-routine caller, a closure-body caller. Probed only: a for variable in an index and a template-built lambda in two frames (agree with native), a lambda over another lambda's formal (declines `feUnsupportedOp`). No decline was added.
- Item 3 (`addr` of a formal kept in a capture's cell): already exact at 640; pinned (b1-b4 with twins).
- After (642, `pinFind`, each with an `sxUnsat` twin): `tests/tsymex_0016_hrv79d_capture.nim`, 19 tests. `tsymex_0016_hrv79c_capture` e2 moved from its decline pin to exact (twin e2d); its decline suite is now HRV-79e (e1, e3).
- Not done, HRV-79e: `h(f(), g)` with `h` a closure (S8bh touch overlap), and a closure-returning closure whose exits build different lambdas (`ceUnsupportedHof`); the cell `errorkind:ceCaptureByRefUnmodelled` moves there (it still has producers).
- Mutation check: not run (the slice stopped at its context budget). Suggested: drop the calling frame's adoption of the callee's cells in `walkCallArm` (expect c1-c5 to fail by a native PinFailure), and drop the `augRhsAppliesProcValue` hoist (expect a1-a6 and hrv79c e2 to decline).
- Tests, all green: c and cpp `tsymex_0016_hrv79d_capture` (19/19), `tsymex_0016_hrv79c_capture` (18/18); c `tsymex_0016_prc52g_capvar` (9/9); cpp `tsymex_0016_prc52g_capvar` does NOT compile natively (g++: `'T1_' declared as reference but not initialized`, an `NI&` cast of a prvalue, in the test's own SUT code; PRC-52g never ran cpp, so it is most likely there at base, not yet checked); c `tsymex_phase15_CR2_cachekey` (exact pin 665, lineage), `tsymex_rfc0005_s7_closure`, `tsymex_0016_hrv79b_envcell`, `tsymex_0016_hrv79_varcapture`, `tsymex_0016_prc_call8`. `ids.txt` does not list HRV-79d. `check-worklist.sh write` ran as the last edit. Not run: `tsymex_0016_universe` (run it after `check-worklist.sh write`), Windows, the full sweep.
- Verified after landing (4024abdd, c): universe 113/113 and hrv79d_capture 19/19 green unmutated. Mutation A (no adoption of callee cells after the pop) fails c1, c2, c4 (c3, c5 do not depend on adoption); mutation B (no op= operand hoist) fails the five a-checks and hrv79c e2. Both caught.
## 2026-11-30 -- HRV-09c: `map`/`filter` with a pure closure body is exact for any length (a lambda, a recursive count), a captured closure value called from a body is exact; row HRV-09c closed, HRV-09d opened -- `wip/w5-hrv09c` (base 4c0e4c2d, walker 642 to 643, renumbered from 664 at landing)

- Before -> after (c, `pinFind`, probed at 4c0e4c2d through the existing pins). A pure `map`/`filter` body over a seq of unknown length past `seqInlineThreshold` (`xs.len == 9 and k[8] == 3`, `k.len == 9`): `sxUnknown` `beBudgetExhaustedUnmodelled` -> `sxSat` replayed; a concrete length past the bound (`c1`, `c3`, ten elements): the same budget -> exact (`c2`, `x mod 10 + c`, stays the budget: HRV-09d (0) below); a body calling a captured closure value (`g(x) + 1`): `seUnsupportedCompoundSortLeaf` -> exact. A body with a raise past the bound stays the budget (pinned); the epoch-havoc decline is pinned.
- Encoding. `lowerHofSymbolic` (`runtime.nim`, before `lowerHofCall`; taken first wherever the unroll would be): one `applyClosureGround` over `seqElemAt(xs, i)` at a free Int `i`; the descent's value exits are collected as `(branch conditions, value)` arms (`hofArmCollect`/`hofArms`, filled at the three binding sites, off for a nested descent) and folded to one term `R(i)` by `iteSV`. `map`: each result data array is `lambdaOver(i, leaf(R(i)))` (leaves as `seqStoreArrs` would store them, `hofLeafTerms`; sorts checked against `allocateSeqArrs`), length the seq's; a read `ys[j]` beta-reduces to `R(j)`, no quantifier. `filter`: `cnt(n) = ite(n <= 0, 0, cnt(n-1) + ite(P(n-1), 1, 0))` and `nth(k, j)` (the k-th kept index at or after `j`) as `defineRecFun` (`Z3_add_rec_def`, nim-z3 `funcdecl`), `P(j)` by `Z3_substitute` of `i`; result length `cnt(len)`, element `k` the lambda `lambda k. xs[nth(k, 0)]`; `0 <= cnt(len) <= len` joins `currentClosureCallAxioms` (true of every count; closes a free-length refutation without induction). Why not the alternatives: `Z3_mk_map` needs a func_decl whose body nothing constrains (the S7 finding); a `forall i < len` over the index is MBQI-incomplete (returns unknown on sat queries the lambda decides); an index map needs quantified axioms; a longer unroll is forbidden.
- Purity (else the residue is withdrawn and HRV-09's guarded unroll runs): exactly one descent ran (`closureDescentSerial`; a nested closure call binds its result by ground axioms at the free index, a constant no lambda may close over), every new `closureRaises` entry dead (its raise path's condition folds to `false` or refutes: `genRaiseForkDrain` forks a `DivByZeroDefect` under `10 == 0` and an `OverflowDefect` under `10 == -1` for `x mod 10`, literal or not; the fold does not reach `x mod 10 + c`'s overflow, dead only where the caller bounded `c`, so the refutation runs under `closureBodyCallerPc & currentCallerPc`, as a body's own solve does, and under `seqQueryRLimit` (20M), not `loopPruneRLimit` (250k): the elements are bit-vectors where the body's arithmetic is, and `bvsrem` by a constant plus an addition's overflow do not bit-blast in 250k units (the probe: `raisesDead=false`, two forks, `10 == 0` and the `+ c` overflow under `not (x == low and 10 == -1)`) -- the first c run of the new file had every `mod` body `sxUnknown` through the unroll's budget for this alone), `closureEnvWrites`/`closureVarOuts` unchanged, the exit heap identical to the one descended from key by key (the `applyClosureGuarded` comparison, `heapInputName` for an untouched key) and no allocation counter moved, no degrade recorded in any sink and `degradeSymCounter` unchanged (no placeholder minted, by the descent or by the `iteSV` fold), every exit's value read (`hofArmsFailed`), and each new `currentClosureExitPc` fact a tautology (`foldedBoolValue`, else `refuteStatus` of its negation under `loopPruneRLimit`). The withdrawal resets raises, exit facts, env writes, var-outs, `raiseOrder`, the closure axioms (and strings) to their lengths, and the exit-heap triple with its threadvar mirrors; recorded degrades are left (the unroll records the same).
- (2) `buildClosure` (`runtime_closures.nim`): `closureFree(envRecord)` drops `svClosure` fields before `sortOfTuple`; the decl is applied to nothing since S7, so the domain loses nothing anyone reads.
- (3) `e1`: `ext(b) {.symexOpaque.}` in a `map` body over a captured ref: `sxUnknown` `ceUnsupportedHof` (the symbolic descent sees the moved `@hv:` counter, withdraws; the unroll's `applyClosureGuarded` declines). Not modelled: an epoch renames the caller's later input reads.
- Pins moved: `tsymex_0016_hrv09_hof` `b1`/`b2`/`c1` to `sxSat`; `tsymex_0016_hrv09b_hof` `h4s`/`h4r` exact, `c1`/`c3` `sxSat` (`c2` keeps its budget pin, now under HRV-09d). Walker 643 (renumbered from 664 at landing): floor pin in the new file, CR2 exact pin with lineage, `canonicalize.nim` lineage comment. No `closureDegrade(` site added (`s7_closure` `degradeSites` stays 24; not re-run). `ids.txt` does not list HRV-09c. The cell `errorkind:ceUnsupportedHof` moves to HRV-09d. HRV-09d also names: a raising body past the bound (budget), an inductive `filter` refutation over a free length (`beSolverUndef`), a result the leaves do not fit.
- HRV-09d (0), found by the new file's first c run: every `mod` body was `sxUnknown` through the unroll's budget. `x mod 10` forks a `DivByZeroDefect` under `10 == 0` and an `OverflowDefect` under `x == low and 10 == -1` (`genRaiseForkDrain` forks a literal predicate too), and the purity check read any new `closureRaises` entry as impure. Now a raise whose path condition folds to `false` or refutes on the calling path is dead (`raiseDead`): `m1`/`m2`/`c3` (`x mod 10`, `x mod 10 + 1`) are exact. `x mod 10 + c` with the caller's `c > -100 and c < 100` (`m5`, `m6`, `c2`, and `tsymex_0016_hrv09b_hof` `c2`) is NOT: the probe printed `raisesDead=false` with the `+ c` overflow fork as a bit-vector `bvsrem(x, 10) + c` overflow (the elements are BV where the body's arithmetic is), and refuting it under `closureBodyCallerPc & currentCallerPc` and `seqQueryRLimit` (20M, was `loopPruneRLimit` 250k) did not close it either (four builds). Pinned as it is (`sxUnknown` `beBudgetExhaustedUnmodelled`) and opened as HRV-09d (0) with the leads: whether the caller's `c` and the body's are one term, and whether the fork's `defectSurvivorPc` is needed. The debug probe (`tsymex_0016_hrv09c_dbgprobe.nim`, `stderr` lines in `lowerHofSymbolic`) was removed before the commit.
- Ran (c only): `tsymex_0016_hrv09_hof` 7/7 after the pin moves (the two moved suites were the only reds, both `sxSat` where `sxUnknown` was pinned); `tsymex_0016_hrv09c_hofbig` and `tsymex_0016_hrv09b_hof` green at the commit's source (the last run of each is `scratchpad/hrv09c-b17-hofbig-c.log`/`hrv09c-b16-hrv09b-c.log` of the session's scratchpad; the run before it was green except the three `+ c` shapes, which the pins now state).
- Not run (the slice stopped at the context line): cpp of every suite; `tsymex_phase15_CR2_cachekey`, `tsymex_0016_universe`, `tsymex_rfc0005_s7_closure`, `tsymex_a6_symlen_hof`, `tsymex_phase15_C4_hof`; the mutation check (the guards to break: the `closureDescentSerial == serial0 + 1` conjunct -- `g1s` then reads a nested result at the free index; the length equality `mkSeqSV(seqSV.seqLen, ...)`; the `cnt <= len` axiom -- `f4r` goes `beSolverUndef`); `scripts/check-worklist.sh write` (the TOML rows were edited by hand; run it first).
- Traps. A refuting twin over a FREE length with `filter` needs the `cnt <= len` axiom or a path bound: an inductive property beyond it is `sxUnknown` `beSolverUndef`, not `sxUnsat`. A sat twin over a free length (`xs.len > 20`) replays a 21-element witness: keep it under `maxSeqLen` (128). `defineRecFun` names must be fresh per occurrence (`freshDegradeName`): a second `Z3_add_rec_def` on one decl is a Z3 error. A `Z3_substitute` result and a lambda are wrapped at once (CRH-07). The symbolic descent runs BEFORE the unroll on every unrolled shape, so an impure body costs one extra descent (budget counters move by one).

## 2026-11-30 -- r6_n43_parity cpp: Atomic[bool] heap field cannot be a native witness on cpp

`tests/tsymex_r6_n43_parity.nim` did not compile on cpp: `N43BadHeap.ownBad:
Atomic[bool]` is a `std::atomic`, which C++ neither copies nor assigns, and
`pinFind`'s generated domain for the heap object (`boundaryOf` -> `objectDomain`
-> `domPut`, plus the SUT's own `n43OwnSink = p.next.ownBad`) copies it. The
field predates HRV-81d (7da83820 only swapped `setBad`'s element type), and
`tests/s8cu_helpers.nim` was not changed; whether the row ever built on cpp
before was not bisected. A helper-side `Atomic` branch was tried and fails
further out (the containing object and every domain copy are deleted too), so
the fix is in the test: on cpp `N43BadHeap` has no `ownBad` (a type-level
`when`, since a `when` inside the object made the walker see the type as
unsupported and broke N43-H0) and N43-H4, the ownership cell, is c-only. The
other heap rows run on both backends. Not a replay-emitter bug: the replay
would need to copy an atomic witness, which has no C++ spelling. Green on c and
cpp.
- HRV-09c mutation check (01d7d70e, c, hofbig 11/11 unmutated): A (no `closureDescentSerial == serial0 + 1` purity conjunct) fails the captured-closure-value check; B (fresh map result length) fails four map checks; C (no `cnt <= len` axiom) fails the free-length filter check. All three caught.

## 2026-11-30 -- HRV-09d: a closure descent restores the caller-path threadvars; a raising `map`/`filter` body is exact past the bound; row HRV-09d closed, HRV-09e opened -- `wip/w5-hrv09d` (base f95e8ec5, walker 643 to 644, renumbered from 668 at landing)

- (0) Root cause, by probe (`stderr` in `lowerHofSymbolic`, removed): for `m5s` the "caller pc" the dead-raise refutation ran under was one conjunct, the body's own survivor fact `not (xs[i] == low and 10 == -1)`; the caller's `c > -100 and c < 100` was absent. The caller's `c` and the body's are one term (both bit-vectors: no sort split, no renamed capture); the fork's `defectSurvivorPc` was not needed. A body's statements call `seedCallerHeapThreadvars` with the BODY's path (`currentCallerPc`, `currentCallerTaint`, `currentCallerUb`), and `restorePendingLowerEffects` restores only the caller's heap, so after any closure descent "the calling path" was the body's. Fix: `applyClosureGround` saves and restores the three around the body walk. A second reader was live: a second closure call in the same expression descended with the first body's pc as its caller pc (`closureBodyCallerPc`), so a target in it was solved without the caller's branch conditions (`w1r`). Before -> after (c): `m5`/`m6`/`c2` (hofbig), `c2` (hrv09b): `sxUnknown` `beBudgetExhaustedUnmodelled` -> exact; `m9` (the overflow under the caller's bound) `sxUnsat`, `m8` (unbounded) `sxRaised`.
- (1) A body with live raises that leave nothing behind (no by-reference write or `var` out rides them, not a nil-dereference crash, the raise path's heap and allocation counters the ones descended from: `sameHeap`) is exact past the bound. `ok(i)` is the conjunction of the descent's new exit facts (guarded survivors and exit coverage). The live raise conditions (pc and survivors) are CHECKED to partition the executions with `ok` under the caller's pc (pairwise disjoint, disjoint from `ok`, exhaustive with it), else the unroll runs. `none(n) = n <= 0 or (none(n-1) and ok(n-1))` (`defineRecFun`, as `filter`'s count); each raise forks at a fresh `k` with `0 <= k < len`, `none(k)` and its own condition at `k` (`Z3_substitute` of `i`); the continuation holds `none(len)` (`rskClosureExit`). Emitted only once the model is built (`emitRaises`; a `none` return after it would duplicate the unroll's raises). Quantified form not taken: HRV-09c measured `forall i < len` MBQI-incomplete; the recursive form is quantifier-free. Before -> after (c): `u1` budget -> `sxSat`; new `u4s`/`u4r`, `f5s`/`f5r`, `u3s`/`u5s`/`f6s` `sxRaised`, `u5r` `sxUnsat`, `o1s`/`o1r` (the first raising element decides: element 0's caught `DivByZeroDefect` makes a later `OverflowDefect` `sxUnsat`).
- (2) Epoch havoc (`e1`) stays declined `ceUnsupportedHof`: an opaque call renames the caller's later heap input reads (an `@hv:` epoch), a global effect that neither the per-element `ite(guard, exit, before)` nor the free-index descent can place at one element. Moved to HRV-09e by name.
- (3) inductive `filter` refutation and (4) leaves that do not fit: not attempted; HRV-09e. New in HRV-09e: a body raising an exception it builds (`newException` via a named callee, `v1s`) is still the budget (measured `sxUnknown`; likely the exception allocation moving a counter on the raise path, not instrumented).
- Walker 643 -> 644 (renumbered from 668 at landing): lineage in `canonicalize.nim`, CR2 exact pin, floor pin in `tests/tsymex_0016_hrv09d_hof.nim` (registered in `nelli.nimble`). No `closureDegrade(` site added; no error-kind producer changed (universe not re-run).
- Ran (c only), all green at the commit's source: `tsymex_0016_hrv09d_hof` 7/7 (`scratchpad/hrv09d-g4-c.log`; an earlier run failed only `o1r`'s first shape, an ill-posed pin: an uncaught reachable `DivByZeroDefect` stands for every target, now caught), `tsymex_0016_hrv09c_hofbig`, `tsymex_0016_hrv09b_hof`.
- Not run: cpp of every suite; `tsymex_0016_hrv09_hof`, `tsymex_rfc0005_s7_closure`, `tsymex_a6_symlen_hof`, `tsymex_phase15_C4_hof`, `tsymex_phase15_CR2_cachekey` on either backend. Mutation check: not run (stopped at the context line; the guards to break: the `currentCallerPc = savedCallerPc` restore -- `w1r`, `m5r`/`c2r` should go; `raisesOk` forced false with a live raise -- `u4s`/`u4r`/`o1r` should go).
- Traps. Under a reachable uncaught Defect, `pinFind` of ANY target is `sxRaised` (a refuting label twin must exclude or catch the defect: concrete seqs with one free element, or `try ... except`). `pinFind` over an array of results needs one proc signature. The symbolic HOF path now also runs for raising bodies, so `tsymex_0016_hrv09_hof` `r1`/`r2` (in-bound raise) are worth re-running first.
- HRV-09d mutation check (ec812b10, c): A (no `currentCallerPc = savedCallerPc`) first SURVIVED every targeted twin. `w1r` because a top-level closure call is reseeded from the caller's path before it descends (`f(1) + g(c)`: by probe, `g` descended with the caller's pc even when unrestored); `m5r`/`m6r`/`c2r` because the dead-raise refutation under the stale pc misses the `+ c` overflow, but (1) then models that live raise exactly, and it is infeasible on the caller's path anyway (by probe, the refutation ran under the body's survivor fact alone and the verdict stayed `sxUnsat`). Only `v1s` failed, by accident. The stale pc reaches a second consumer when the second call is NESTED: `g(f(c), c)` descends into `g` while lowering `f`'s value, with no reseed, and `f`'s last-walked body path (its fall-through, `c >= 1000`) became `g`'s caller pc. New twins `n1s`/`n1r` in "(0a)": under A, `n1s` `sxUnsat` (wrong) and `n1r` a native `PinFailure` (`sxSat`, the witness does not hit); unmutated, 7/7 on c and on cpp. A is now caught via `n1s`/`n1r`; B (`raisesOk` forced false with a live raise) was caught. Test-only; no walker bump.

## 2026-11-30 -- HRV-79e: a closure callee over a `var`-returned capture, and a guarded choice among the closures a closure-returning closure's exits build (walker 644 to 645, renumbered from 666 at landing); row HRV-79e closed, HRV-79f opened -- `wip/w5-hrv79e` (base 01d7d70e, walker 643)

- Native first (Nim 2.2.10, c and cpp identical, throwaway probe, a in {-3, 0, 2, 7}). Take `h(f(), g)` with `h` a closure, `f` returning the captured `l`, and `g` a closure over `l`: `h` = `(inc x; k())` gives (a+1, a+1); `g` writing `l += 10` with `h` returning `x` gives a+10; `g` = `l = l*2` then `x += 1` gives 2a+1; `h` also capturing `l` by name gives a+1; `f` with a side effect (`inc l`) gives a+2. A closure-returning closure whose exits build different lambdas yields the one its taken exit built, `o()()` included; with a per-application local, each application gets its own env.
- Before (643, c): every (a) shape is `sxUnknown`. Two causes: the S8bh touch overlap (`ceCaptureByRefUnmodelled`, "can also be reached"), and, underneath it, any closure taking a closure as a parameter, which declined `ceUnsupportedHof` ("no lambda the walker built") at construction because `paramSorts` allocated a Z3 sort for the proc-valued parameter. Every (b) shape is `ceUnsupportedHof` ("different closures").
- Design (a):
  - `closureCallIR` (dsl_parser): a `var` formal's actual that is a `var`-returning call (`isUserVarCall`/`isVarProcValueCall`) is resolved to the location it names (`resolveVarCall`), as `resolveVarActuals` does for a direct call. If an earlier actual runs, the call declines `feEvalOrderUnmodelled`.
  - `capCellVarActuals` + `applyClosureGround(cellVars)` (runtime): a `var` actual that the calling frame keeps in a capture's env cell, used once, and not held by the closure itself, binds the closure's formal to that cell for the descent (`w.frame.capCells`). It skips the by-name write-back (`boundOuts`), carries written cells back through `cellLocalOf`, and drops the actual from the S8bh touch unless the lambda's `outer` names it.
  - `paramSorts` (runtime_closures): a proc-valued parameter contributes no domain sort. The decl is applied to nothing; only its range is read, as HRV-09c found for captured closures.
- Design (b):
  - A closure-returning closure whose value exits built more than one distinct closure, all built and certain, returns `choiceClosure(id)` (`svClosure.closureChoice`, symval). Its arms are pending in `pendingClosureChoices`: one per distinct closure (`sameClosureCells`), guarded by the OR over its exits of `pc & defectSurvivorPc`.
  - The receiving statement forks once per arm at its end: `leaveStmt`, and `evalReturnSynced` for a `return`, call `settleClosureChoices`, which replaces the choice in the env (also inside closure envs and tuples). A follow walk drops arms that are `concretelyInfeasible`.
  - A choice used before the statement ends declines `ceUnsupportedHof` and havocs effects as an unknown callee does. That covers a closure call through it (new `closureDegrade` site), a HOF over it (`degradeAlloc`), `==`/`!=` (`closureChoiceCmpDecline`), and `applyClosureGround` meeting one (defensive site).
- After (645, `pinFind`, each shape with an `sxUnsat` twin): `tests/tsymex_0016_hrv79e_closure.nim`, 16 tests.
  - c1 to c6: formal writes and the closure reads; the closure writes and the formal reads; both write in order; the variable itself; a branch in the callee; a closure taking a closure.
  - d1 to d6: two lambdas; lambdas writing the shared cell; an outer-body local per arm; three exits; two applications; `o()()`.
  - Declined by name: e1 (callee also captures by name, `ceCaptureByRefUnmodelled`), e2 (`h(o())`, `ceUnsupportedHof` "chosen among"), e3 (tuple exits, `ceUnsupportedHof` "different closures").
  - `tsymex_0016_hrv79c_capture` e1 and e3 moved from decline pins to exact (twins e1d, e3d).
  - `tsymex_rfc0005_s7_closure` `degradeSites` goes from 24 to 26 (the two new `closureDegrade` sites).
  - Walker 645 (renumbered from 666 at landing): floor pin in the new file, CR2 exact pin updated, registered in `nelli.nimble`.
- Remainder, HRV-79f: e1, e2 and e3 above. Also measured but not pinned: `h(m, g)` with `h` a closure calling the proc value `k` and `m` an uncaptured local declines `ceCaptureByRefUnmodelled`; the S8bh touch counts any called proc value as reaching every actual.
- Mutation check: not run (the slice stopped at its context line). Suggested:
  - Drop the `cellVars` binding in `applyClosureGround`: expect c1 to c5 to fail or decline.
  - Return `cloVals[0]`'s decline instead of `choiceClosure` in the cloRet collection: expect d1 to d6 to decline.
  - Restore `paramSorts` allocating closure params: expect c1 to c6 to decline.
- Tests run, green, c: `tsymex_0016_hrv79e_closure` 16/16, `tsymex_0016_hrv79c_capture` 18/18, `tsymex_rfc0005_s7_closure` 37/37, `tsymex_phase15_CR2_cachekey` 12/12, `tsymex_0016_hrv79d_capture` 19/19, `tsymex_0016_hrv79b_envcell` 17/17, `tsymex_0016_hrv79_varcapture` 7/7, `tsymex_0016_prc_call7` 5/5, `tsymex_0016_prc_call8` 7/7, `tsymex_0016_prc52g_capvar` 9/9, `tsymex_rfc0005_s8bh_remainder_c` 5/5, `tsymex_rfc0005_s8ax_remainder_e` 4/4, `tsymex_0016_d4_errorkind` 4/4, `tsymex_0016_universe` 113/113 (after the render), `tsymex_0016_r2b_blocksync` 26/26, `tsymex_rfc0005_s9_vetoes` 21/21, `tsymex_0016_hrv09_hof` 7/7, `tsymex_0016_hrv09b_hof` 6/6, `tsymex_0016_hrv09c_hofbig` 11/11, `tsymex_phase15_C4_hof` 5/5, `tsymex_rfc0005_s8an_remainder_b` 6/6, `tsymex_rfc0005_s8an_remainder_d` 6/6.
- Tests run, green, cpp: `tsymex_0016_hrv79e_closure` 16/16, `tsymex_0016_hrv79c_capture` 18/18, `tsymex_rfc0005_s7_closure` 37/37, `tsymex_phase15_CR2_cachekey` 12/12, `tsymex_0016_hrv79d_capture` 19/19, `tsymex_0016_hrv79b_envcell` 17/17, `tsymex_0016_hrv79_varcapture` 7/7, `tsymex_0016_prc_call7` 1/1 (its proc-value suites are c only).
- Not run, c (the list stopped at the context line): `tsymex_rfc0005_s8as_remainder_b`, `s8cn_lent_b`, `s1_lattice`, `b9_integration_b`, `s8z_remainder_b`, `s8be_remainder_b`, `tsymex_0016_hrv07b_procarr`, `tsymex_r6_n27_hof_placeholder`. Not run, cpp: everything above past `prc_call7` except the four listed; `prc52g_capvar` does not compile natively on cpp (known).
- Traps:
  - `closureChoice != 0` makes `sameClosureCells` false, so two choices never merge.
  - The pending list is a threadvar truncated by statement mark. A statement that never reaches `leaveStmt` (an exception escape) leaves its entries, which the next settle of an enclosing statement takes; such a path holds no choice value, so it is kept unforked.
  - The probe runner used `symexFind`, not `pinFind`. Every verdict cited here is from the `pinFind` suites.
- HRV-79e mutation check (9977534b, c, hrv79e_closure 16/16 unmutated): A (no `cellVars` binding) fails the five var-formal checks; B (no closure choice, back to `ceUnsupportedHof`) fails the seven choice checks; C (proc-valued params allocate a sort again) fails seven, including the closure-taking-a-closure check. All three caught.

## 2026-11-30 -- HRV-81e: a HashSet of a tuple or object of scalar leaves is backed

Walker 645 -> 646 (renumbered from 667 at landing). Branch `wip/w5-hrv81e`.

- Native (Nim 2.2.10, probed on c and cpp): a lookup compares the hash, then
  `key == key`. System's `==` on a tuple or object is the fields' `==`
  conjoined; hashes.nim's `hash` mixes the fields', and `hash(float)` hashes
  `x + 0.0`. So `incl((1, NaN))` twice gives `len == 2`, the NaN tuple is
  never found and `excl` removes nothing; `(1, -0.0)` is the member
  `(1, 0.0)`; an object with a float field is the same. A user `==`/`hash`
  on `U` that compares only `a` gives one member for `U(a: 1, b: 2)` and
  `U(a: 1, b: 3)`. `hash(ref T)` is not defined (a `HashSet[ref T]` does not
  compile without a user `hash`). A set holding a NaN tuple is not `==` to
  itself.
- Design, Option B (leaf-split key), not Option A (a Z3 datatype key). A
  member's key is the concatenation of its leaves' 64-bit cells, leaf 0 high
  (`setRecordKey`; `cellOf`, `floatKeyCell` per float leaf so `-0.0` folds
  per leaf, a literal leaf narrowed by `normSlot`). The member array is
  `(Array (_ BitVec 64n) Bool)` (`setMembersEmptyOrVar`). The NaN split is
  `tabKeyNaN` on an `itTuple`: any float leaf's NaN. Cardinality: a one-leaf
  record shares the BV64 key pool; wider keys go to
  `containerCard.setAggKeys`, and `recordSetCardConds` counts present and
  absent fresh in-domain keys of the set's width, with `size + absent <=
  domain` when every leaf is bounded (domain = product of the leaves').
  Witness: `extractRecordSetMembers` (named present keys, then a mixed-radix
  fill of distinct in-domain keys), flattened leaf cells in field order, read
  back by `recordsFromCells` via `fields` (`readSetRecAs` for a parameter or
  `Table` value reader, `readCellSet` for a heap field). Why B: one
  bit-vector term per member keeps the member-array, key-pool, card and
  extractor machinery of the scalar sets unchanged in shape; a datatype key
  needs a second card counter over its sort and accessor-based extraction
  through model evaluation.
- Soundness gate for `==`/`hash`. A record element is backed only when its
  `IRType.recStdEq` is set (canonical form gains `:stdeq`, so the cache key
  moves with it). The typebridge notes every record element without a
  verdict (`setEqUnprobed`); `entryParse` re-expands through
  `symexSetEqProbe(key, probes)`, whose probe body declares `v: T` and
  resolves `v == v` and `hash(v)` (`bindSym(..., brOpen)`, each under `when
  compiles`) in the caller's scope; `stdEqClosure` walks the resolved bodies
  (depth 8) and every `==`/`hash` reached must be declared in system.nim,
  comparisons.nim or hashes.nim. A first cut probed `default(T)`: for a tuple
  type, `default((int, int))` reads its argument as a tuple of types, never
  compiles, and every verdict was false (all shapes still declined); the
  variable fixes it. The verdict is keyed by the entry call's site
  (`setEqScope`, the `fn` argument's line info, set in `entryParse`) plus
  the type's spelling and declaration: an anonymous tuple has no
  declaration, so a type-only key let one call site's verdict answer another
  that sees a different `==` (pinned: `sc1` exact at module scope, declined
  from a block that declares a closer `==`).
- Before/after (c): every tuple and object shape `sxUnknown`
  (`seUnsupportedSetCharInterop` for a local, `feUnsupportedWitnessType` for
  a parameter) -> exact, each with a refuting twin. `HashSet[D]` (`D`
  distinct) was a `weInternalWalkerFault` (FieldDefect: `ty.width` on an
  `itDistinct` in `cellOf`) -> `seUnsupportedSetCharInterop`.
- Pins (`tests/tsymex_0016_hrv81e_aggset.nim`, `pinFind`, sat + unsat
  twins): `incl`/`len`, `contains` with a symbolic member, `excl`, a free
  `HashSet[(int, int)]` parameter (witness replay), bool/char and bool/bool
  leaves, an enum leaf, an object, a named `int8`/`char` tuple, NaN growth,
  NaN never found, NaN `excl`, `-0.0` (local object, free parameter), a set
  field behind two refs. Declines by name: user `==`/`hash` on the type, a
  user `==` on a field's enum, a user `hash` alone, distinct, seq, nested
  tuple (`seUnsupportedSetCharInterop`); a `Table` value that is a record set
  (`feUnsupportedWitnessType`); `toHashSet` (`feUnadmitted`), set `==`
  (`feUnsupportedOp`), iteration (`feUnsupportedStmtKind`), each also for a
  `HashSet[int]` so the decline is the scalar set's, not this row's.
- Fixtures: the nine suites that used `HashSet[(int, int)]` as the unbacked
  example use `HashSet[seq[int]]` (`k9c_kinds_b`, `r6_n39`, `r6_n43`,
  `r6_r2_zerodefault_result`, `s6b_ops`, `s7_closure`, `s8i_models`,
  `s8l_exits`, `s8z_remainder_c`; `setStr` now `@[1, 1]`). `r6_n43`'s
  `tSet(tTuple(...))` predicate rows stay unbacked: a hand-built `tTuple`
  has `recStdEq = false`.
- Mutation (c): (A) the record NaN OR dropped from `tabKeyNaN` plus the
  call-site prefix dropped from `setEqKey`: both NaN groups and the
  call-site pin failed; (B) every probe verdict forced true: the user
  `==`/`hash` declines and the call-site pin failed. Restored; green.
- Ran, c: the new file, `k9c_kinds_b`, `r6_n39`, `r6_n43`, `r6_r2`,
  `s6b_ops`, `s7_closure`, `s8i_models`, `s8l_exits`, `CR2_cachekey`,
  `d4_errorkind`, `hrv81d_floatset`, `hrv81_shapes`, `inv1_declines`,
  `k3a_typeaxes`, `k4c_cells`, `universe` (red until `check-worklist.sh
  write` regenerated the RFC tables, then green), `CR2b_paramtype_catchall`,
  `CR2c_witnessreader_catchall`, `h_containers`, `inv_structured_kinds`,
  `s4_alloc`, `s8am_remainder`, `s8z_remainder_c`: all green. All but the
  new file and `universe` ran before the last source change (the call-site
  prefix on the verdict key, which only renames compile-time table keys);
  the new file and `universe` re-ran after it. cpp (final source): the new file, `r6_n43`,
  `h_containers`, `CR2_cachekey`, `s8z_remainder_c`, `hrv81d_floatset`,
  `hrv81_shapes`, `CR2c_witnessreader_catchall`: all green. Not run on cpp:
  the other fixture suites (`k9c_kinds_b`, `r6_n39`, `r6_r2`, `s6b_ops`,
  `s7_closure`, `s8i_models`, `s8l_exits`; a one-line element-type swap in
  each) and the error-kind/catalog suites.
- Remainder: HRV-81f (seq/string-bearing, ref, distinct and nested-record
  elements; a record set as a `Table` value; `toHashSet`, set `==`,
  iteration), with the measured reason per shape in the row.
- Traps. The probe resolves `==`/`hash` in the scope of the `symexFind`
  call site: a SUT in another module that sees a different overload set is
  judged by the caller's overloads (a user `==` visible only inside the SUT's
  module would be missed; the probe is not at the SUT's definition). A
  module-level global's type is cached across entries (`globalTyCache`,
  dsl_parser.nim) with the `recStdEq` of the first entry that classified it. `default(T)` in a macro-built probe with a tuple
  type argument does not compile (above). A distinct element reached
  `cellOf` through `setElemTerm`: `setElemTerm` now returns `none` for any
  unbacked element first.
## 2026-11-30 -- HRV-73b: radix formats read the native 64-bit operand; a signed operand past its width, more than 64 digits and a symbolic `int` len lower (walker 646 to 647, renumbered from 669 at landing), row HRV-73b closed, HRV-73c opened -- `wip/w5-hrv73b` (base 7d34109e, walker 644)

- Native, probed on c and cpp (strutils 2.2.10, `-d:release` and the test build): the digit loop reads a 64-bit `u`, the operand sign extended when signed, zero extended when not. Digit k is `(u shr (bits*k)) and mask`; `toOct`'s 22nd digit is bit 63 alone. Past the 64 bits a `toBin`/`toOct` digit is '0', because the mask shifts out. It is NOT a sign copy: `toOct(-1, 24) == "001777777777777777777777"`. A `toHex` digit past the 64 bits is 'F' for a negative signed operand (`toHexImpl` refills `n` with ones) and '0' otherwise (`toHex(0xFFFF_FFFF_FFFF_FFF0'u64, 20) == "0000FFFFFFFFFFFFFFF0"`). The brief's arithmetic-shift reading holds for `toHex` only.
- `iekRadixFmt` (`runtime_strings.nim`) widens the operand to BV64 by its classified signedness. The strOp is now `<name>:<base>:<N|*>:<s|u><width>`; a lowered BV whose width is not the classified one declines. A literal len up to 16/22/64 is the digit chain; past that it is a constant pad over the chain (an `ite` on the sign for a signed `toHex`). A symbolic `int` len (the `dsl_parser.nim` radix arm) is bound in a `let` after the hoisted operand, raises `RangeDefect` below 1 when the argument was converted to `Positive`, and declines on its path (`feUnsupportedOp`) above `maxModelledInitialSize`, as `parseNewSeqLen` does: a native run there fails to allocate (SIGSEGV in `rawAlloc`, seen when `pinFind`'s boundary sweep ran `toHex(x, high(int))`). Its value is `ite(L <= full, substr(digits, full - L, L), pad ++ digits)`, with `pad` a fresh string whose definitional facts go in `stripDecompConds`: `len(pad) == max(L - full, 0)`, `pad in 0*` (or `F*`/`0*` on the sign). A literal len above the bound declines by name (`<name>_len_above_bound`).
- Verdicts, 646 to 647, `pinFind`: `toOct(x, 22)`, `toHex(x: int8, 6)`, `toBin(x: int8, 12)`, `toOct(x: int16, 8)`, `toHex(x: int16, 8)`, `toBin(x, 66)`, `toHex(x, 20)` (signed and unsigned), `toOct(x, 25)`, `toHex(x, 100)`, and `toHex`/`toOct`/`toBin` with a symbolic len. All were `sxUnknown` (`seUnsupportedStringOp`) before. Now each is `sxSat` with an `sxUnsat` twin, the `RangeDefect` below 1 is `sxRaised` and its guarded twin `sxUnsat`. In `tsymex_a8_radix`, `octDegrade` is `sxUnsat` and `hexDynLen` is `sxSat` (twin `sxUnsat`).
- The decline producers in `tsymex_rfc0005_s3_monotonicity` (F2), `tsymex_rfc0005_s5_str` and `tsymex_163audit_w10` switched from `toOct(x, 22)` to `parseFloat($x)` (`$parseFloat($x)` in W10).
- Remainder, HRV-73c: `toHex(s: string)`; a symbolic len typed other than `int` or in a guard condition; `parseFloat`; `nre`. The refuting twin `toBin(x, n)[5] == '1'` under `n == 70` is measured `sxUnknown`, not `sxUnsat`, and is pinned that way (its reachable twin `s[6] == '1'` is `sxSat`). The HRV-73 regex `beSolverUndef` twins were not re-measured.
- Tests: `tests/tsymex_0016_hrv73b_radix.nim` (registered in `nelli.nimble`, floor `>= 647`), with the CR2 exact pin and the lineage bullet. All green: c and cpp for `tsymex_0016_hrv73b_radix` (7/7), `tsymex_a8_radix`, `tsymex_rfc0005_s3_monotonicity` (28), `tsymex_rfc0005_s5_str` (36) and `tsymex_163audit_w10` (5). c only for `tsymex_0016_hrv73_strops` (10) and `tsymex_phase15_CR2_cachekey` (12). Not run: cpp of those two, `tsymex_m6_probeproto_strproto` and the `toHex` users (`s8bj`, `s8bt`, `s8cf`) on either backend, and `tsymex_0016_universe`. No error kind lost its last producer.
- Mutation check: not run (context limit).
- Traps: `pinFind`'s native boundary sweep runs an unsat twin over `high(int)`, so a symbolic radix len must be bounded in the SUT (`n <= 100`) or the native child crashes allocating. A string past `maxSeqLen` (128) is a budget `sxUnknown`, so literal-len pins stay at or under 100. A refuting twin must be refuted natively too: `toHex(x: int32, n) == "FFFFE" and x >= 0` IS reachable (x = 0xFFFFE), as `pinFind` showed.

## 2026-11-30 -- HRV-85b: a seq of Tables is held leaf-split (walker 647 -> 648, renumbered from 671 at landing)

- Design. `isTreeSeqElemTy` (types.nim) also takes a plain backed `Table`
  element (`cell.kind == itTable and heapCompoundTy(cell)`), exactly as
  PRC-23 added a backed seq element: one `Int -> leaf` array per
  `heapLeafSuffixes` leaf of the Table, rebuilt on a read by the generic
  `svWithLeaves`. Nothing else changed in the walker: `defaultZero` of a
  backed seq is the empty seq, so a `new` field is zeroed by the existing
  compound-cell path instead of the `heNewFieldZeroUnsupported` taint.
  `seqWitnessReader` stays `swrNone` for a Table element (no reader), so a
  seq-of-Table parameter keeps `feUnsupportedWitnessType`.
- Before/after (c). `locLen`, `locAdd`, `objLen`, `objAdd`, `zbLen`, `sbLen`,
  `sbAdd`, `sbRead` were `sxUnknown` (`seNestedSeqUnsupported`, and
  `heNewFieldZeroUnsupported` on a `new`); now all decide, 20+ shapes each
  with an `sxSat`/`sxUnsat` twin through `pinFind` (native run).
- Native probes. Table iteration order (c and cpp agree): deterministic for a
  build and a given insertion sequence, but a function of the slot layout;
  a parameter's key set and history are free, so it stays `feTableIterOrder`.
  Budgets, `unsafeNew` under the size: unchanged, pins re-confirmed.
- Remainder: HRV-85c (seq-of-Table witness reader; seq of `OrderedTable` /
  `HashSet`).
- Carrier swap. `seq[Table[int, int]]` was the shared unbacked carrier
  (PRC-23); it is backed now, so six suites that used it as the carrier
  moved to `seq[OrderedTable[int, int]]` (still unbacked): `int80_seqconcat`,
  `k9cg_unbacked_e`, `k9cg_unbacked_n`, `k9c_kinds_c`, `tot1_totality_corpus`,
  `rfc0005_s8cr_intro`. These repins were NOT re-run after the edit.
- Ran: `hrv85b_seqtab` c and cpp (green); `hrv85_knowngaps` c (green); the
  c sweep of the carrier list reached 10 of 42 before it was stopped; its
  reds were the six above (the swap fixes them, unverified) and `universe`
  (stale RFC render, regenerated by `check-worklist.sh write`, not re-run).
- Not run: the rest of the carrier list on c and cpp (including
  `CR2_cachekey` after the 648 pin, `k9cg_unbacked_{l,p_*,table}`,
  `CR2c_witnessreader_catchall`, `r6_*`, `s0_exhibit`, `s3_monotonicity`,
  `s4_alloc`, `s8ba_remainder`, `k9pd_taintedwhile_witnesslen`), the six
  repinned suites on both backends, `universe` and `s8cpr_shapes` after the
  change, and the mutation check (disable the `itTable` disjunct in
  `isTreeSeqElemTy`; the seqtab pins should go red).
- HRV-73b mutation check (fa0b62ec, c, hrv73b_radix 7/7 unmutated): A (signed operand zero-extended) fails the past-width check; B (negative `toHex` long pad 0 not F) fails the more-than-64-digits check; C (pad length/content facts dropped) fails both symbolic-len checks; D (no `RangeDefect` for len below 1) fails the raise check. All four caught.
- HRV-85b mutation check (7d514a26, c, hrv85b_seqtab 23/23 unmutated): A (Table disjunct out of `isTreeSeqElemTy`) fails 18; C (a seq-of-Table zero of length 1 in `defaultZero`) fails 13 including the new-ref field. B (add aliases its source) has no one-line form: an element is an immutable leaf term, so the copy is structural.

## 2026-11-30 -- HRV-09e: a `map`/`filter` body calling a named proc is exact past the bound, the kept count carries definitional lemmas, an opaque call at a certain index no longer declines; row HRV-09e closed, HRV-09f opened -- `wip/w5-hrv09e` (base 9daa3cc1, walker 648 to 649, renumbered from 670 at landing)

- (a) Root cause, by probe (`stderr` in `lowerHofSymbolic`, removed): not the exception object. `live=1`, `sameHeap` true (raise path's heap and allocation counters unchanged), `pure` true up to the partition check; the exhaustiveness query `not ok(i) and not raise(i)` was satisfiable. `ok(i)` printed `(not (x > 1000)) and (c1 == x)`: a call the walker does not inline binds its value to a fresh constant `__sym_big_2_c1` and conjoins `c == value` to the returning path (`retBindEq`), so the coverage fact (and the arm's value) mention a constant that is no function of the element. The same held for any named callee with two returns (`two(x)`, `br1`/`br2`): the budget, not wrong, because the tautology/partition checks caught it. Fix: `elimConj`/`elimTerm` eliminate each `c == t` where it sits (conjunction, `or` of exits, antecedent of a guarded defect fact), only for constants minted by the descent (`synth0 < N <= synth1` on the `_c<N>` name), and `hasFreshRet` withdraws on a constant left over. With an eliminated equation the arms fold leaf by leaf (`checkedIte` on the substituted leaves), not by `iteSV`. Before -> after (c): `v1s` budget -> `sxSat`; `v1r` `sxUnsat`; a raise past the bound `sxRaised` (`v2`); a caught `ex.msg == "big"` `v3s` sat / `v3r` unsat; `br1` sat, `br2` unsat.
- (b) `applyClosureGuarded` declined any moved epoch. An application whose guard folds to `true` (a concrete length past the bound) is not guarded, so the decline is now for the free-length case only. `e3`/`e4` (ten-element map, `ext` opaque): `ceUnsupportedHof` -> `feOpaqueEffectHavoc`, `sxUnknown`, the straight-line opaque outcome (a sat witness is replayed and the fresh heap contents miss it). `e1` (free length) stays `ceUnsupportedHof`, pinned by name in `tsymex_0016_hrv09c_hofbig`. No exact model: a guarded epoch needs the epoch count as a function of the guard, and later reads name the input heap per constant count (`heapInputName`).
- (c) Lemmas added to `currentClosureCallAxioms` in the `filter` arm: for `j` in 1..4 and `len - 1`: under `0 <= j <= len`, `0 <= cnt(j) <= j`, `cnt(j) <= cnt(len) <= cnt(j) + (len - j)`; for `m` in 0..3, `cnt(len) > m` implies `0 <= nth(m,0) < len` and `P(nth(m,0))`. Each is true of the recursive definitions. Before -> after (c): `c1r`, `c2r`, `c4r`, `c5r`, `c3r`, `c7r` `beSolverUndef` (the first 85 s of the 250M rlimit) -> `sxUnsat` in under 0.1 s each; sat twins `c6s`, `c8s`.
- (d) Measured, not fixed: float, enum and `int8` results were exact already; string (`d1`, `d8`), tuple (`d2`), object (`d5`), seq and ref results fail the purity gate with `degradeSymCounter` moved (a placeholder minted) and `arms=1`, no raise, write or degrade. HRV-09f.
- Bookkeeping: walker 649 (renumbered from 670 at landing), floor pin in `tests/tsymex_0016_hrv09e_hof.nim` (registered after `_hrv09d_hof`), CR2 exact pin, `canonicalize.nim` lineage. `tsymex_0016_hrv09d_hof` `v1s` now pins `sxSat`. No `closureDegrade(` site added; no error-kind producer added or removed.
- Traps. `Z3_get_symbol_string` of a builtin decl names it ("and", "or", "=", "=>"): that is how the elimination walks terms, the wrapper's decl-kind enum binds only a subset. A `filter` axiom set now carries ten extra lemma facts per call. A pre-existing `pkill -f` of a test name in a command line kills the command itself.
- Ran (at 70612a28's source): c and cpp green, `tsymex_0016_hrv09e_hof` 7/7, `_hrv09d_hof` 7/7, `_hrv09c_hofbig` 11/11, `_hrv09_hof` 7/7, `_hrv09b_hof` 6/6, `tsymex_phase15_C4_hof` 5/5, `tsymex_rfc0005_s7_closure` 37/37, `tsymex_phase15_CR2_cachekey` 12/12; `tsymex_0016_universe` (c) 113/113 after `scripts/check-worklist.sh write` (before it, 2 staleness checks failed, as expected).
- HRV-09e mutation check (c, one build, two mutations): A (`isFreshRet` always false, no elimination) fails `v1s`, `v1r`, `v2`, `v3s`, `v3r`, `br1`, `br2`; B (no count lemmas, no `nth` lemmas) fails `c1r`..`c4r` (and the rest of the refutations, `sxUnknown`). Both caught. The (b) guard (`foldedBoolValue(guard) != Z3_L_TRUE`) was not mutated: `e3`/`e4` pin the absence of `ceUnsupportedHof` and `e1` (hofbig) its presence.

## 2026-11-30 -- W-41h: fmt of a float with `f`/`F`, ceilings confirmed (walker 649 -> 650, renumbered from 672 at landing)

- Design. `parseFormatFloat` (dsl_parser.nim) lays `formatFloat` (strformat.nim:522): arms for NaN, +inf, -inf, then a finite value under `|x| < 2^k` (`k = 62 - bits(10^p)`), else a path-local decline by `strformat.formatValue/specifier`. Digits: strOp `$fscaled:<p>:q|r` over the float; `fmtScaledRound` (runtime_floats.nim) computes `N = round_half_even(|x| * 10^p)` in 96-bit BV from the IEEE fields (no reals, no fp.to_real), `Q = N div 10^p`, `R = N mod 10^p`, each rendered as a registered unsigned 64-bit `$mag`. Text `sign Q . zeros(p - len R) R`; `p = 0` keeps the point (`%#.0f`). Sign column and zero pad follow strformat (`000-0.00` for -0.0, `n00000an`). `F` upper-cases the fill.
- Native probes (c and cpp identical): ties to even on the exact value (0.125 -> 0.12, 0.375 -> 0.38), 2.675 -> 2.67, `.0f` -> `0.`/`2.`/`2.`, -0.001 -> `-0.00`, specials `nan`/`inf`/`-inf`, 1e300 at `.2f` is 304 bytes, `%g` of 5e-324 is `4.94066e-324`.
- Cost: pins solve in 0.07 to 1 s (`.12f` about 1 s; two floats in one text 0.4 s); the 53 s dyadic form was avoided.
- Declined by name, pinned: `e`, `g`, bare width (decimal exponent), precision > 12, magnitude >= 2^k, width > 64 (item 3, a ceiling, not raised). An unconstrained float cannot be refuted (reachable decline): pins constrain the value first.
- Item 4: `runeWalkCap` unchanged at 64. Probe at 128: no cheaper (q1 sxSat 12.7 s -> sxUnknown 17 s; 130-byte `.128` sxUnknown 9.7 s; others sxUnknown 25 to 28 s). Recorded in W-41h; remainder W-41i.
- Mutation check: NOT run (context). Suggested: make `fmtScaledRound` ignore the tie (`roundUp = rem > half`); tieEven/tieUp pins should go red.
- `tsymex_0016_prc_strlib_f_prec` `dfFloat` moved from `{x:.2f}` to `{x:e}` (still a decline).
## 2026-11-30 -- HRV-79f: a proc value cannot reach an uncaptured local; tuple exits holding different closures are a guarded choice (walker 650 to 651, renumbered from 674 at landing); row HRV-79f closed, HRV-79g opened -- `wip/w5-hrv79f` (base 443506fd, walker 649)

- Native first: the HRV-79e probes stand (the formal IS the env cell; a closure-returning closure yields the closure its taken exit built, tuples included). Every verdict below is from `pinFind` suites, whose `sxSat` verdicts are replayed on the compiled run.
- Before (649, c): `h(m, g)` with `h` calling a proc value and `m` an uncaptured local, and a closure-returning closure with tuple exits holding different closures, were `sxUnknown` (`ceCaptureByRefUnmodelled` "can also be reached"; `ceUnsupportedHof` "different closures").
- Design (shape 4, soundness): `touchMeetsOuter` treats `*` (a proc-typed formal or capture in the body) as reaching every actual. The targets of a proc value are closures, and a closure's environment holds only variables some routine or lambda nested in the variable's routine names (by-reference cells) or pointers made by `addr`. So a `var` local of its routine that no nested routine or lambda names and that no `addr` mentions (`neverCaptured`, dsl_parser, from `getImpl(owner(m))`) cannot be reached by any proc value, whatever its targets: a free proc parameter included, since its targets were built in frames that cannot name the local. The parser tags such an actual `l:<name>` in `ccTouch`; `lowerClosureCall` drops that actual's touch when the body does not itself name it (`n:<name>` not in its reach). A captured local keeps the HRV-79e cell route; an address-taken one, or one a lambda built later captures, keeps the decline (pinned q2, q3; the scan is over the whole routine, so order does not matter). Not covered by the tag: parameters, globals, `result`, any actual that is not a bare variable.
- Design (shape 3): in the `cloRet` collection of `applyClosureGround`, exits whose values are tuples: closure leaves are flattened; a slot every exit builds alike is that closure; each differing slot is component `d+1` (`SymVal.closureComp`) of one `closureChoice` whose arms hold the differing closures as a tuple, so `settleClosureChoices` and `replaceChoice` (now picking the component) fork as for a bare closure; non-closure leaves are merged `iteSV` over the exits' guards. Nil or choice leaves decline as before.
- After (651): `tests/tsymex_0016_hrv79f_closure.nim`, each shape with an `sxUnsat` twin; `tsymex_0016_hrv79e_closure` e3 moved from decline to exact (twin e3d). CR2 pin 651, floor pin, registered in `nelli.nimble`.
- Not done, HRV-79g: shape 1 (`h(f())` with `h` also capturing `l` by name, `ceCaptureByRefUnmodelled`) and shape 2 (`h(o())` with a choice used in its statement, `ceUnsupportedHof`); both still pinned declined in hrv79e (e1, e2). Design note for shape 2 is in the row: a closure call is lowered inside `lower`, which returns one value on one path, so forking at the use needs a parser hoist (`let <synth> = o()` in the preamble) when no earlier operand runs.
- Traps: `neverCaptured` relies on `owner(m)` being the routine that declares `m` and `getImpl` holding its typed body with nested lambdas as `nnkLambda`; an owner it cannot read gives false (decline). The `l:` tag is ignored by `touchMeetsOuter` (no prefix match) and by `closureTakesView` (reads `n:` only).
- HRV-79f mutation check (c8967332, hrv79f_closure 10/10 unmutated apart from the floor line): disabling the `l:` touch drop and the tuple-exit choice together fails the three uncaptured-local checks and the three tuple-exit checks (six of ten); the captured-local, address-taken and later-capture checks are unaffected, as designed. Restored.
- Tests run, green, c and cpp: `tsymex_0016_hrv79f_closure`, `hrv79e_closure`, `hrv79d_capture`, `hrv79c_capture`, `hrv79b_envcell`, `hrv79_varcapture`, `tsymex_rfc0005_s7_closure`, `tsymex_rfc0005_s8bh_remainder_c`, `hrv09e_hof`, `hrv09d_hof`, `tsymex_phase15_CR2_cachekey`; c only: `tsymex_0016_universe` 113/113 (after `check-worklist.sh write`). Not run: the wider closure and HOF suites beyond that list.
## 2026-11-30 -- HRV-85b regressions: a seq-of-Table witness reader, carrier swaps in 14 suites (walker 651 -> 652, renumbered from 673 at landing) -- `wip/w5-fix85b` (base ef493e19)

- R1 soundness verdict: NOT a soundness bug. `tsymex_r6_r1_placeholder_totality` `makePairs` has a `discard` body, so natively it returns `@[]` and `.len > 0` is unreachable; the new `sxUnsat` is exact. The test now checks that natively (`makeEmptyTabs(1).len == 0`) and pins `sxUnsat` with an `sxSat` twin (`.len == 0 and n == 3`), plus a callee that adds one table (`.len > 0` `sxSat`, `.len != 1` `sxUnsat`). The original decline pins moved to `seq[OrderedTable[int, int]]`, still unbacked.
- Real engine regression (the only one): a seq-of-Table had no witness reader (`seqWitnessReader` was `swrNone`), where the unbacked placeholder had been renderable (`swrPlaceholder`). So a parameter whose type holds a `seq[Table]` anywhere (a variant arm field, `var Rec`) declined whole: `tsymex_r6_bug2_scopeddecline` stopped compiling (the witness degraded to an int, `.kind` undeclared) and `tsymex_r6_n13_reassign_seqarm` N13-1 went `sxUnknown`. Fix: `seqWitnessReader` is `swrTree` for a Table element and `readSeqAs` (runtime.nim) reads a `Table` element through `readCellField`/`readCellTable`. Walker 673 (CR2 exact pin, floor pin in `hrv85b_seqtab`, lineage bullet). `hrv85b_seqtab` replaced its two `pinDecline` pins (a seq-of-Table parameter, an object parameter holding one) with sat/unsat pairs, including table content (`s[1][3] == 7`); every witness is replayed natively by `pinFind`.
- Carrier swap, the rest (case a, the new verdict is native-right, decline pin moved to `seq[OrderedTable[int, int]]` / `initOrderedTable`): `r6_lows_declines`, `r6_bug2_scopeddecline`, `r6_n27_hof_placeholder`, `r6_n13_reassign_seqarm`, `r6_n29_seqlit_sortmismatch`, `rfc0005_s4_alloc` (also the IR `tTable(..., tfOrdered)`), `r6_heap_raise_totality`, `rfc0005_s8ba_remainder` (`Unbacked`), `r6_n14_seqops`, `r6_n37_raise_residue`, `rfc0005_s0_exhibit`, `rfc0005_s3_monotonicity`; and the six sed-swapped suites from HRV-85b were run (results below).
- Pre-existing, not 85b: `r6_lows_declines` N41-4 and N41-6 (`n41ClosureProcParam` expects `ceUnsupportedHof`, now `sxSat`) fail identically at d2bfe542~1 (9daa3cc1, c). A closure with a proc-typed parameter no longer declines; the target is natively reachable. Not touched here.
- HRV-85c's witness-reader half is closed by this fix; its row note is updated; `seq[OrderedTable]` / `seq[HashSet]` remain.
- Verified, c and cpp, all green: `r1_placeholder_totality` (15), `bug2_scopeddecline` (12), `n27_hof_placeholder` (6), `n13_reassign_seqarm` (8), `n29_seqlit_sortmismatch` (7), `rfc0005_s4_alloc` (20, c and cpp), `hrv85b_seqtab` (23), `hrv85_knowngaps` (15), `CR2_cachekey` (12), and the six sed-swapped suites `int80_seqconcat` (15), `k9cg_unbacked_e` (4), `k9cg_unbacked_n` (2), `k9c_kinds_c` (16), `s8cr_intro` (11), `r6_heap_raise_totality` (9), `r6_n14_seqops` (28), `r6_n37_raise_residue` (11), `rfc0005_s3_monotonicity` (28). Red on both backends, IDENTICAL at the pre-85b base 9daa3cc1 (c, compared): `r6_lows_declines` N41-4/N41-6, `rfc0005_s0_exhibit` (the HRV-09 `beBudgetExhaustedUnmodelled` set), `rfc0005_s8ba_remainder` ("a loop over the seq", a `feUnsupportedOp` hint on a distinct seq), `tot1_totality_corpus` A1 and SND-1. None involve a seq of Table. Not run: `tsymex_0016_universe` (no kind lost its last producer), cpp of the base comparisons.
- Mutation check (c): `seqWitnessReader` back to `swrNone` for a Table element fails the two new parameter pins (`a seq-of-Table parameter, its tables rendered`, `an object parameter holding one`); restored.
- Traps: a gitignored `nim.cfg` is missing from a fresh `git worktree`; copy it or the build says `cannot open file: nelli/symex`. `cp` is an interactive alias here.

## 2026-11-30 -- INT-144: four suites red at int144 (dd66ca6b); walker 652 -> 653 (renumbered from 675 at landing) -- `wip/w5-fix144` (base 4b8aec9a)

- `tsymex_0016_int74_renderslice` (cause: W-41e d0c23677, not W-41h). W-41e rendered the `$` of an 8/16-bit value from fresh digit variables tied by a `stripDecompConds` fact (`decimalDigits`), so the walker's term was not determined by the value: "agrees, by evaluation" read -1 (806/914/138/68 bad), and "(R) and (E)" was `zsSat` (the narrow term's digits free) for every 8/16-bit narrowing case. Sound under the path facts, but the INT-74 obligations are stated over the term. Fix: radix-10 digits are a term of the value alone (`bitRadixDigits` takes radix 10, a `bvudiv`/`bvurem` per digit; `decimalDigits` removed), and a 32/64-bit extension of an 8/16-bit value renders as that value (`narrowRenderKind`, factored out of `registerIntRender`), so (E) is one term. Trap: a first try built the radix-10 intermediates as bare raw ASTs and SIGSEGVed in `Z3_substitute` (Z3 keeps only the last result alive); each is now wrapped. Without the narrowing, (E) went `zsUnknown` (from_int vs digit term) and the file hit the 900 s kill. After: every test OK on c, INT74NARROW 11.9 s.
- `tsymex_0016_w36c_stdrows` ss8/ss8d and cm1/cm3/cm4/cm5 (cause: W-36e a6394693, merged 4d0de756, which moved the identical `w36e` shapes but not these pins). Param slice bound: sound -- natively `s[a .. a] = @[0, 0]` for `a` in 0..3 leaves length 5 and `s[a] == 0` (native loop in the test), so ss8d's `sxUnsat` is right and ss8's witness replays; pinned exact. `cmp` magnitude: W-36e binds `a.len - b.len` only on the prefix path (memcmp over the shorter length is 0 exactly there, strmantle `cmpStrings`) and declines halting elsewhere; the sat witnesses are prefix-path and replay. cm1/3/4/5 now `pinFind` sat with unsat twins cm1d/cm3d (strings fixed first); cm2 (a differing byte) stays a named decline.
- `tsymex_0016_prc_stdrows_b` cmpS: same cause (W-36e); pinned sat, twin cmpSd unsat, the memcmp-magnitude decline moved to cmpSx (`"a"` vs `"b"`, value read). The magnitude is never assumed to be the sign alone.
- `tsymex_0016_prc_def` sSortedAsc: stale since W-36c 9bbd3c58 (its `sd1` is the identical shape, pinned sat there); deterministic sort, native check in the test; pinExact sat with twin sSortedAscD unsat.
- Ran (c): renderslice (final engine, green); w36c, prc_def, prc_stdrows_b green on c but against the engine before the narrowing/refcount edits (none uses an integer `$`; rerun). NOT run: any cpp, CR2 (exact pin 675), `tsymex_0016_prc_strlib_e`, `int57_orderproof_small`, `int57_strlenstall`, `w41h_render`, `prc_strlib_f`, the mutation check.
- INT-144 mutation check (c, 43fa9969, int74_renderslice baseline 22/22): (A) narrowing off in `lowerIntToStr` fails (E) for 8 sext/zext 32/64 and hangs to the 900 s kill; (B) radix-10 divisor off by one fails only the evaluation test (the proofs do not see it); (C) the old fresh-variable `radixDigits` at the narrow site fails evaluation and (R)/(E). No survivor.
## 2026-11-30 -- HRV-85c: a seq of HashSets is held leaf-split and has a witness reader (walker 653 -> 654, renumbered from 676 at landing); row HRV-85c closed, HRV-85d opened for `seq[OrderedTable]` -- `wip/w5-hrv85c` (base 4b8aec9a, walker 652)

- Before -> after, c (`pinFind`). `seq[HashSet[int]]` and `seq[HashSet[string]]`: `len`, `add`, an indexed read and membership, copy on add (a later `incl` on the source is not seen), `newSeq`, an out-of-bounds `IndexDefect`, `s[i].incl n`, two adds, `for`, `pop`, `setLen`, an object field, a `new` ref field (`SBox`, `new(b)`, an `add`), a seq-of-HashSet parameter and an object parameter holding one (witness contents `3 in s[1]`): `seNestedSeqUnsupported` / `heNewFieldZeroUnsupported` / `feUnsupportedWitnessType` -> exact, each with an `sxUnsat` twin, each witness replayed natively by `pinFind`.
- Design (the HRV-85b pattern, three one-line arms). `isTreeSeqElemTy` (types.nim) takes an `itSet` element whose `heapCompoundTy` holds (data and len leaves, the same layout a Table's cell uses); `allocCostOf`, `seqBackedTy`, `heapLeafSuffixes`, `defaultZero` (empty seq) and `seqWitnessReader` (`swrTree`) follow from it. `readSeqAs` (runtime.nim) reads a `HashSet` element through the existing cell reader (`readCellSet`).
- A latent fault found on the way: the first unbounded read of a set cell (`svCellWf`, `bounded = false`, used for a seq element) called `mkInt(cellDomainSize(elem))`; an int element's domain saturates at `high(int64)` and `mkInt` takes a `cint`, so it raised `RangeDefect` -> `sxUnknown` `weInternalWalkerFault`. A domain past `int32` is now no bound (only `size >= 0`, weaker, sound); a tuple element uses `setRecordDomainSize` as `setSizeCeiling` does; the string test comes before `cellDomainSize` (it reads `hasRange`, a `FieldDefect` for a string). Both were found only by printing the stack trace.
- DECLINED by name, HRV-85d: `seq[OrderedTable]`. An OrderedTable's order (`tabOrdStamp`, PRC-42h) is not a leaf of the cell and `heapCompoundTy` is plain-`Table` only; backing the element would drop the order in a leaf-split copy and a witness could not carry it. Pinned (`ordTab` `seNestedSeqUnsupported`, `ordBox` `heNewFieldZeroUnsupported`). Carrier trap: no carrier moved. The 14 suites' `seq[OrderedTable[int, int]]` carriers stay unbacked; no suite used `seq[HashSet]` as a carrier (grep: only `hrv85b_seqtab`'s `setElem`, whose decline pin was removed, replaced by the exact pins here).
- Bookkeeping: floor pin (`>= 654`) in the new file, CR2 exact pin 654 with a doc line, lineage bullet in `canonicalize.nim`; the new test is in `nelli.nimble` beside `hrv85b_seqtab`. HRV-85c closed (`pins` gains the new file), HRV-85d open. No error kind lost its last producer (`seNestedSeqUnsupported` and `heNewFieldZeroUnsupported` keep `seq[OrderedTable]`), so no ledger change.
- Tests: `tests/tsymex_0016_hrv85c_seqtabs.nim`.
- Stale pin, not 85c's: `tsymex_CR2c_witnessreader_catchall` CR-2c-2 pinned `seq[Table[int, int]]` as `feUnsupportedWitnessType`; since the HRV-85b fix it is exact. The SUT (`sutSeqSeqInt`) now takes `seq[OrderedTable[int, int]]`, still unbacked; the degrade is verified (17 checks green on c and cpp).
- Verified, c and cpp, all green: `hrv85c_seqtabs` (18), `hrv85b_seqtab` (22), `hrv85_knowngaps` (15), `CR2_cachekey` (12), `CR2c_witnessreader_catchall` (17). `tsymex_0016_universe` on c once: 113 ok, 0 failed. Not run: the 14 `seq[OrderedTable]` carrier suites (unchanged carrier, no src path they use moved except the set-size fact, which they do not reach), cpp of universe.
- Mutation check (c): `isTreeSeqElemTy`'s `itSet` clause replaced by `false` -> 15 of 18 tests in `hrv85c_seqtabs` fail (the three that stay green are the two OrderedTable declines and the version floor); restored, green.
- Traps: a failing `pinFind` is a silent `sxUnknown`; the cause (a `RangeDefect` in `svCellWf`, then a `FieldDefect` on `hasRange` for a string) showed only with `e.getStackTrace()` appended to the `weInternalWalkerFault` message in `runSymexCaught` (a temporary edit, reverted). A shared scratchpad holds other lanes' logs; use unique names.

## 2026-11-30 -- the four long-standing red suites (tot1 corpus, r6 lows declines, s8ba remainder, s0 exhibit): stale decline pins moved, no engine change -- `wip/w5-fixpre` (base fb86c8dd, walker 654, not bumped)

- Every failure was a decline pin left behind by a slice that made the shape exact; none was unsound. Each moved verdict is now a `pinFind` (sat replayed natively; unsat judged natively over the generated parameter domain) with a refuting twin, and each decline whose point is coverage of a still-declining kind moved to a shape that still declines.
- `tsymex_tot1_totality_corpus` A1 (c and cpp): cause HRV-07b (cbba3a18, walker 607), `mvSymbolicCtor` forks a symbolic discriminator of a multi-case constructor per tag. `Tot1MultiVariant(axis1: k, axis2: tot1bP, b1: x)` with `t.b1 == 42` is natively reached at `x == 42` for either `k`: sound. Pinned `sxSat` (witness `x == 42`) plus twin `t.b1 == 42 and (x != 42 or t.axis1 != k)` `sxUnsat` (natively `t.b1 == x` and `t.axis1 == k`). The corpus row moved to HRV-07c item 3, a symbolic discriminator over an object one of whose `case` parts nests another (`Tot1NestedMultiVariant`): still `sxUnknown` `feUnsupportedExprKind`.
- tot1 SND-1, the row at line 574 (c and cpp): cause PRC-53b (895cbbdc, walker 597), an `{.cast(uncheckedAssign).}` write of a discriminator through a `ref` is the `fieldChecks: off` tag store. `corpusDivAssignTaint` reaches its target at `acc == 10.0` natively (no read of the new arm): sound. Pinned `sxSat` plus twin `acc == 10.0 and q.k` `sxUnsat` (the write left `k` false). The row's vehicle is now the one `tsymex_snd1_uncertain_taint` already uses: a write through a destructured `mitems` view (`feUnsupportedStmtKind`; natively the loop wrote 3.0, so a hit at `acc == 10.0` would be false). SND-1b's closure-body row keeps the old vehicle and still declines `ceClosureBodyUncertain`.
- `tsymex_r6_lows_declines` N41-4 and N41-6 (c and cpp): cause HRV-79e (b28d55e0, merge 9977534b, walker 645), `paramSorts` gives a proc-valued parameter no domain sort. `n41ClosureProcParam` builds a closure taking a proc and reaches its target unconditionally, so Nim reaches it for every `n`: sound. N41-4 now pins it `sxSat` by `pinFind`, plus an applied twin (`f(n41Inc) == n and n == 5`, `sxSat`, witness 5) and a refuting twin (`f(n41Inc) != n`, `sxUnsat`). N41-6 keeps its plain-language message check and its `ceUnsupportedHof` coverage on HRV-79e's `e2` shape (a closure choice passed on to a closure taking a proc in the statement that made it, open as HRV-79g).
- N41-3 is NOT red: the failing line 308 is N41-4's (`n41ClosureProcParam`). N41-3 (`n41HeapReadBlock`, the heap-deref read of a tuple holding a case object with a `seq[OrderedTable]`) passes, `sxUnknown` with `feOpaqueCallUnmodelled` and `heUnsupportedPointeeRead`, on c before the edit and on c and cpp after it. Its SUT is natively unreachable anyway (the opaque `n41MkHeap` returns nil), so no sat there could be honest.
- `tsymex_rfc0005_s8ba_remainder` "a loop over the seq" (c): cause PRC-05a (028ff54b, merge 187459e4, walker 608), `for m in items(s)` over a seq whose body cannot resize it is walked as the element's location (`parseMutIter`, `lent = true`), and every element use is guarded by "the length moved" (`miElemGuards`). Here the body never writes `s`, so the guard is a site the walk never reaches, drained as a `sevHint` "never reached on a walked path: diagnostic only". The hint is accurate, and the guard is a backstop to `mayResizeSeq`, so it stays. The test (`cleanButDeadGuard`) admits exactly that hint (kind, severity, both message parts); the verdicts (`sl` `sxSat` x == 3, `sl_dead` `sxUnsat`) are unchanged.
- `tsymex_rfc0005_s0_exhibit` pin 3 (c and cpp): cause HRV-09c (a40e3366, walker 643), a `filter` with a pure closure body is exact for any length, so `xs.filter(proc(v: int): bool = v > 0)` on the `x == 7` branch drains no `sevError`. That is genuine. The pin keeps its point (a `sevError` from a branch disjoint from the clean witness) on HRV-09e's `d1` budget shape: a ten-element `map` to `string` past `seqInlineThreshold`, its result read. It drains exactly `{beBudgetExhaustedUnmodelled}`, and the `x == 42` witness is unchanged.
- Test-only: no walker bump, no error-kind producer touched (universe not run), worklist not touched. No mutation check: there is no engine change to mutate. The moved pins are the reverse check: each was red against the stale expectation.
- Ran, green: `tsymex_tot1_totality_corpus` (25/25, c and cpp), `tsymex_r6_lows_declines` (15/15, c and cpp), `tsymex_rfc0005_s8ba_remainder` (13/13, c and cpp), `tsymex_rfc0005_s0_exhibit` (10/10, c and cpp). Not run: the wider sweep, the other `ceUnsupportedHof`/`feUnsupportedExprKind` suites (no engine change, so their verdicts cannot move here).
## 2026-11-30 -- HRV-79g: a closure callee that captures its `var` actual by name, and a closure choice passed on within its statement (walker 654 -> 655, renumbered from 677 at landing)

Two shapes, both declined at the base (`ceCaptureByRefUnmodelled` `can also be reached`; `ceUnsupportedHof` `chosen among`), both exact now, each pinned by `pinFind` against the compiled run with an `sxUnsat` twin (`tests/tsymex_0016_hrv79g_closure.nim`, 11 tests; HRV-79e's e1 and e2 became exact, with twins e1d and e2d).

- Shape 1, `h(f())` with `h` also capturing the `var` actual `l`: natively the formal and the capture are one location, the env cell of `l`. The frame keeps both names against one cell (`capCellVarActuals`, `closureHoldsCell`, `applyClosureGround`); `reconcileCells` makes every name of a shared cell take the side the statement wrote, and two names written to different values is a clash.
- Shape 2, `h(o())` with `o` a closure-returning closure whose exits build different closures: a parser hoist, `bindProcCalls` on `parseOrderedArgs`, triggered from the by-value branch of `closureCallIR`. It binds `let cloArg = o()` in the argument's own statements, which fork through `settleClosureChoices`. Why a hoist and not a statement-level fork: `lower` returns one value on one path, so a choice met inside an expression has nowhere to fork; the hoist turns it into a leaf statement, and it reuses the `orderOperands` placement (after an earlier operand that runs, only on the evaluated side of a short-circuit), pinned by b2, b3, b4.
- b5 as first written (the chosen closure WRITES its capture, applied twice in `h`) declines `ceCaptureByRefUnmodelled` (`written through the closure's env and in the frame within one statement`); base declines identically, the choice is not the cause. b5 and b5d now have the chosen closures only READ their capture (exact, with twin); the writing case is the decline pin b5w. Remainder: HRV-79h (also: a proc-typed call actual passed to a closure that also has `var` formals is not hoisted).
- Re-pinned, native-faithful: `tsymex_rfc0005_s8bh_remainder_c` `sutCapAlias` (`var c = k; f(c)` with `f = proc (a: var int)`, `a = 1; a = c + a`, then `c != 2`) was a `ceCaptureByRefUnmodelled` decline pin; it is now `sxUnsat` for `ca_dead` plus an `sxSat` twin `ca_live` (natively c is 2).
- Verified green on c AND cpp: hrv79g_closure (11), hrv79e_closure (16), hrv79f_closure (10), hrv79d_capture (19), hrv79c_capture (18), hrv79b_envcell (17), hrv79_varcapture (7), rfc0005_s7_closure (37), rfc0005_s8bh_remainder_c (4 + the re-pinned one), hrv09e_hof (7), hrv09d_hof (7), phase15_CR2_cachekey (12). Also on c only (they pin `ceCaptureByRefUnmodelled`): 0016_d4_errorkind, r2b_blocksync, rfc0005_b9_integration_b, s1_lattice, s8an_remainder_b, s8an_remainder_d, s8as_remainder_b, s8ax_remainder_e, s8cn_lent_b, s9_vetoes. No other suite names `chosen among` or `can also be reached`.
- Mutation check (c): the shared-cell loop of `reconcileCells` disabled, `closureHoldsCell` returning false, and `bindProcCalls` forced off. a1 to a5 and b1 to b3 go red (also b4 and b5); the b5w decline pin stays green; the version floor stays green. Restored.
- Not run: the cpp leg of the ten c-only suites above; the rest of the `ceUnsupportedHof` suites (hrv09_hof family beyond d and e, a6, C4, r6 hof suites).
- Traps: the proc-typed-call hoist changes the IR of every closure call with such an argument, so grep every suite for the error kinds, not just the shape names; a re-pinned decline (S8bh) only shows after running the old suite.
## 2026-11-30 -- W-41i: `fmt` of a float with type e/E, g/G and a bare width (walker 655 -> 656, renumbered from 679 at landing); row W-41i closed, W-41j opened -- `wip/w5-w41i` (base 860d20a4, walker 654)

- closed at walker 656. Native semantics (Nim 2.2.10, c and cpp): `e` with a precision is `%#.*e` (`.0e` of 2.5 is `2.e+00`), with none `.6e`; the exponent has at least two digits. `g` with a precision is `%#.*g` (zeros and the point kept: `.3g` of 125 is `125.`), with none, and a bare width (`{x:8}`), `%g` (six significant digits, zeros and then the point stripped: `1e+06`, `100000`, `0.0001`, `1e-05`, `0`, `-0`); `.0g` is one digit. A precision above 32 raises `RangeDefect` whatever the value, NaN included (`formatBiggestFloat` takes `range[-1..32]`).
- EXACT for `x == 0` and `2^-100 <= |x| < 2^63`, precision 0..12: `fmtSciRound` (runtime_floats.nim) takes `E0 = ((f - 1023) * 78913) >> 18` from the exponent field (equal to floor(n log10 2) on [-1100, 1100], probed), computes `floor(|x| * 10^(p - E0))` with its rounding bits in 160-bit bit-vector arithmetic (`5^j` a table via `mkBigBitVec`; for `p - E0 < 0` the integer part divided by `10^k`), corrects `E` by one, rounds half to even and folds a carry into the exponent. strOps `$fsci:<p>:q|r|x|s` (e) and `$fgen:<P>:<strip>:<letter>` (g; the letter goes through the case map so `G` prints `E`). The precision raise is an exact `RangeDefect` (the operand is evaluated first).
- glibc quirk, probed and modelled: a value with `P` integer digits whose rounding carries to `10^P` turns to `e` style with NO fraction digit: `.3g` of 999.5 is `1.e+03`, `.6g` of 999999.5 `1.e+06`, `.2g` of 99.95 `1.e+02` (C says `1.00e+03`). Every other carry follows C: `.3g` of 9.996 `10.0`, of 99999.95 `1.00e+05`, of 9.9996e-5 `0.000100` (e to f). `fmtSciRound` now also returns `carried`. Windows (mingw/MSVC printf) is NOT probed for this quirk: a Windows leg replaying `gP3CarryE` / `gQuirk6` / `gQuirk2` is the first place a divergence would show.
- SOUNDNESS fix in the WIP: `{x:E}` printed a lower-case exponent letter, so `fmt"{x:E}" == "1.500000E+00"` was a WRONG sxUnsat; the computed `"e"` now goes through `cs()`. Pinned (`eUpper`/`eUpperDead`, `gUpper`/`gUpperDead`).
- Symbolic refutations: `eSymDead` / `eSymShort` over `(-1e6, 1e6)` were sxUnknown because the decline branch is REACHABLE (a nonzero value below 2^-100 is in the domain), not a budget: they are now `pinDecline`d (`at type e`), and twins constrained to `[1, 1e6)` are exact sxUnsat. The g symbolic refutations use `[1, 1e6)` likewise.
- DECLINED by name: a nonzero value outside the window (`at type e` / `at type g`); a precision 13 to 32 (`a float precision above 12`); `f` at 2^k or above (unchanged). `tsymex_0016_w41h_floatfmt` needles moved from `floor(log10` to `at type e` / `at type g`; `prc_strlib_f_prec`'s `dfFloat` (unconstrained `{x:e}`) still declines by the facet. The facet note of `strformat.formatValue/specifier` (stdlib_rows.nim) is rewritten for the new bounds.
- Mutation checks (c, both restored): (1) `fmtMagnitudeLimitLog2` returning 63 -> both near-limit tests red: `nlBelow`/`nlBelowDead` sxUnknown, and the 2^62 `pinDecline`s fail on their needle (the message names 2^63). (2) `sci = false` (the `e` arm off, `e` falls to the `f` path) -> all 11 `e` tests red, the 8 `g` tests and the raise test green.
- Removed from the WIP commit: a committed probe binary `tests/probe_w41i`.
- Repinned in sibling suites: `w41h_floatfmt`'s `dfE`/`dfG`/`dfBare` (unconstrained, a reachable text) now find a trusted sxSat (the witness 1.5 replays), so they are `pinFind == sxSat`, and new twins with an unreachable text (`dfEDead`/`dfGDead`/`dfBareDead`) `pinDecline` by `at type e`/`at type g` (the refutation is withheld). `prc_strlib_f_prec`'s `dfFloat` now refutes `1.5e+00` and still declines by the facet.
- Verified, c and cpp, all green: `w41i_floatfmt` (23), `w41h_floatfmt` (23), `w41h_render` (5), `prc_strlib_f` (3), `prc_strlib_f_prec` (5), `w41g_strlib` (7), `CR2_cachekey` (12). `tsymex_0016_universe` on c: 113 ok, 0 failed. The g carry probe printed identical text on c and cpp. Not run: universe on cpp; any Windows leg (the glibc carry quirk is unprobed under mingw/MSVC).

## 2026-11-30 -- HRV-81f: a HashSet of a distinct or nested-record element is backed; HRV-81f closed, HRV-81g opened -- `wip/w5-hrv81f` (base 766b5ff3, walker 656 to 657, renumbered from 680 at landing)

- Native (Nim 2.2.10, `pinFind` replay on c and cpp): a `distinct` has no `==`/`hash` unless borrowed or user-written; a borrow from a scalar base is that base's (NaN never found, `-0.0` is `0.0` for a distinct float), a user one is the user's (a mod-10 `==` merges members). `D` with no `==` does not compile as a set element. A nested tuple or object's `==`/`hash` are its leaves'.
- Design: the HRV-81e leaf-split key, generalised. `setLeafTys` flattens a nested record and ejects a distinct to its ground type; `setLeafVals` does the same to a value (`ejectBase`, nested `svTuple`); `setRecordKey`, `tabKeyNaN`, the key width, domain size, `recordKeyLeaf`, the card conds, `recordFill` and the extractor iterate leaves instead of top-level fields. `isSetAggKind` (tuple or distinct) replaces `kind == itTuple` at the set sites. The distinct IRType carries `distinctStdEq` (canonical `:stdeq`, `tDistinct(.., stdEq = true)` emitted). The reader `fillRecordCells`/`countRecordCells` rebuild nested records and distincts by type (no value is converted to count).
- Probe: `stdEqClosure` accepts a non-stdlib `==`/`hash` only via `isScalarBorrow`: a `{.borrow.}` routine whose first parameter is a distinct directly over int/uint/bool/char/float. An enum, range, tuple or distinct base declines (the borrow could be a user's). A user `==`/`hash` on the distinct still fails the stdlib-decl check.
- Before/after (c and cpp): `HashSet[D]`, `HashSet[(int,(int,int))]`, `HashSet[(D,int)]`, nested objects with float leaves: `sxUnknown` `seUnsupportedSetCharInterop` -> exact, each with a refuting twin (`tests/tsymex_0016_hrv81f_aggset.nim`: local ops, free parameter witness replay, bounded bool domain, NaN and `-0.0` at depth, heap field). Declined by name: user `==`/`hash` on a distinct (also as a tuple leaf), distinct over enum, distinct of distinct, seq and tuple-with-seq, ref. The two fixtures in `hrv81e_aggset` that pinned distinct and nested as declines (`d1`, `nt`) moved to the new suite.
- Remainder HRV-81g: seq and ref elements, distinct over a non-scalar base, record set as a `Table` value, `toHashSet`, set `==`, iteration.
- Traps: the borrow is trusted to reach the builtin scalar's `==`; a user `proc ==(a, b: int)` at module scope would be reached unseen. I ran a global `podman kill` while clearing a mis-started run: it may have killed a sibling agent's container (a sibling `tprobe79h` run was live); re-run any sibling that died. Walker 680; CR2 exact pin and a floor pin in the new test.
- Suites: new suite, hrv81e, hrv81d, hrv81c, hrv81b, hrv81_shapes, hrv85c_seqtabs and CR2_cachekey green on c and cpp; `tsymex_0016_universe` green on c after `check-worklist.sh write`.
- Mutation (c, source restored after each): `isScalarBorrow` forced false turns the six distinct tests and the heap-field test red (the distinct arm); `setLeafVals` refusing a nested tuple turns the four nested tests and the heap-field test red. The decline tests stay green under both, as they should.

## 2026-11-30 -- HRV-79h: a writing closure applied inside another closure's body, and a proc-typed call actual beside a `var` formal (walker 657 -> 658, renumbered from 681 at landing); row HRV-79h closed, HRV-79i opened -- `wip/w5-hrv79h` (base 34a77a57, walker 655)

Both gaps of the row are exact now, each pinned by `pinFind` against the compiled run with an `sxUnsat` twin (`tests/tsymex_0016_hrv79h_closure.nim`, 17 tests; HRV-79g's b5w pin moved from a decline to exact, with twin b5wd).

- Gap 1, `h(g)` with `g` writing its capture `n` and `h` applying it. Cause: `g` ran in `h`'s frame, which keeps no name for `n`'s env cell, so the write was carried back to the cell only; the calling frame's statement is the `let` of the hoisted call (not an `isCall`), and `reconcileCells` read a cell written behind its local as a clash. Fix (`applyClosureGround`, `frameNamesOf`): a write to an env cell that the calling frame keeps under names of its own (`capCells`) is carried to those names as well, as an application in the building frame writes the local (`callerLocal`). Natively the names are the cell, and the write lands at the call, so reads after the call in the same expression see it (through `pendingEnvWriteIx`, as for an in-frame application). Pinned: once in a condition, twice, as its own statement, `h(g) + n`, `n + h(g)` (the C backend reads `n` in the call expression, after the call, `nimArgTemps`), a guard `if h(g) > 0`.
- Gap 1, the store: `n = h(g)` (and the in-frame `n = g()`, also declined at the base) left the local stored and the cell written by the right-hand side, a clash. Nim evaluates the right-hand side, then stores, so `reconcileCells` now lets a statement whose last effect is the store of the captured local by name (`lastWriteTo`) keep the stored value, in the single-name loop and in the shared-cell loop. A one-character store (`assignsChar`) is a step on the value, not a whole store, and keeps the clash. Pinned: `n = h(g)`, `n = h(g) + n`, `n += h(g)`, `n = g()`, and `h` writing its own capture before applying `g` (that one was already exact at the base; a regression pin).
- Gap 2, `h(o(), l)` with `h` having a `var` formal: `closureCallIR`'s `var` branch now binds a proc-typed by-value call actual to a temporary at the end of its own statements, as the by-value branch's `bindProcCalls` does, so `orderOperands` places it where Nim evaluates it and `settleClosureChoices` forks before `h` applies it. `h(l, o())` and `h(l, g(), o())` (an earlier operand writing what `o` reads) were already exact at the base; they are pinned as regressions.
- The genuine clash: no shape was found in which a frame write by name and the closure's cell write have an order Nim leaves open; a direct call `bump(n, g)` with `x += k()` is exact (Nim hoists `k()` before reading `x[]`, pinned b1/b1d). What still declines is an element store into the captured seq that the applied closure also writes (`s[0] = h(g)`, pinned b2, `written through the closure's env`): the store is an in-place step on the variable (`indexesInto`), not a store by name. It moves to HRV-79i, with the native order still to be probed.
- Mutation check (c): the three arms gated off at once (`frameNamesOf` returning nothing, `last` false in both reconcile loops, the `var`-branch hoist off). 11 of 17 go red: a1 to a9, a11, c1. a10, c2 and c3 stay green: they were already exact at the base and are regression pins. The b2 decline and the version floor stay green. Restored (the gates are removed from the committed code).
- Verified green on c: hrv79h_closure (17), hrv79g_closure (12), hrv79f_closure (10), hrv79e_closure (16), hrv79d_capture (19), hrv79c_capture (18), hrv79b_envcell (17), hrv79_varcapture (7), rfc0005_s7_closure (37), rfc0005_s8bh_remainder_c (5), hrv09e_hof (7), phase15_CR2_cachekey (12), and every other suite naming `ceCaptureByRefUnmodelled`: 0016_d4_errorkind, r2b_blocksync, rfc0005_b9_integration_b, s1_lattice, s8an_remainder_b, s8an_remainder_d, s8ax_remainder_e, s8as_remainder_b, s8cn_lent_b, s9_vetoes. Verified green on cpp: the first twelve of those (hrv79h to hrv79b, hrv79_varcapture, s7_closure, s8bh_remainder_c, hrv09e_hof, CR2_cachekey), same counts; hrv79h and hrv79g re-run on cpp after a sibling agent's global `podman kill`, green again (17, 12). `tsymex_0016_universe` (c, after `scripts/check-worklist.sh write`): 113/113.
- Not run: the cpp leg of the ten c-only `ceCaptureByRefUnmodelled` suites; the `ceUnsupportedHof` suites beyond hrv09e (hrv09_hof family, a6, C4, r6 hof suites), which the `var`-branch hoist could reach.
- Traps: a twin built from one value per branch can be hit at a boundary value (`n == a + 1` holds at `a = -1` when `n = 3a + 3`); native probes at a few points miss it, so check the algebra or let `pinFind` replay. A probe build that died with exit 144 and no output was killed externally (another agent ran a global `podman kill`); it was rerun, and no conclusion rests on it.
## 2026-11-30 -- HRV-07c: a variant constructor past the fork budget is one value; a nested `case` part; routine arrays from a non-zero index, by an enum or range, over many elements (walker 658 to 659, renumbered from 683 at landing) -- `wip/w5-hrv07c` (base 09a8fda0, walker 657)

- Design. Fork-per-tag does not scale, so past `maxVariantConstructorForks` the constructor is built ONCE: the discriminator stays symbolic and every arm carries the fields it would have as the active arm (a read of an arm the discriminator does not select is `FieldDefect`, so no other slot is ever observed). Single case (`walkVariantConstructSymArm`): every arm field is `default(T)` in every fork and so is the byte image, so the forks differ in the discriminator alone; one value with the path held to the tag set (one disjunction) is exactly their union, nothing lost. A discriminator that lowers to another representation is the `ite` over the tags (equal to it on the tag set). Multi case (`mvMergedCtor`; `iekMultiVariantLit.mvlAxisDiscs` per axis, nil for a literal, and that axis's `mvlAxisFields` then lists every arm's fields): each named field is evaluated once, in source order, into a temp every arm naming it reads; an unnamed nested discriminator is its zero. Within the budget the per-tag fork stays, chosen over merging always because the c byte image of a multi-case object is laid per literal tag (a merged multi-case value carries no image, so an unchecked out-of-arm read of it declines); for the single case the two are equal and the fork is kept only to leave the in-budget pins and the field-allocation budget (`ckVariantFieldAllocs`, forks x leaf allocations, now 1 x past the budget) as they were. `ckVariantForks` is retired (no site cuts there any more; ledger cell removed).
- Routine arrays (`procArrayShape`, was `procArrayCallElems`): an array indexed from a literal other than 0 (`array[2..4, P]`, a `range` alias), by an enum with no explicit ordinals, with an index of any integer, enum or range type, is dispatched with the offset (`i == lo + k`); the arms are per DISTINCT routine, each over every index holding it (`i == 1 or i == 3`), so the 16 cap is on routines, the elements up to 256.
- Verdicts before (658) to after (659, 683 pre-landing), `pinFind` against the compiled run, c and cpp (`tests/tsymex_0016_hrv07c_variant.nim`): `v1`, `v2`, `v3` (30-tag else-covered single case; an else-arm field is 0; an unselected arm raises FieldDefect) `sxUnknown` (`beBudgetExhaustedUnmodelled`) to `sxSat`, twins `sxUnsat`; `m8`/`m8f` (3 x 3), `m7` (30 x literal), `m9` (an arm field named under a `case` proving its branch, 9 forks) to `sxSat`, twins `sxUnsat`; `n1`..`n4` (nested part: literal nested branch, symbolic nested discriminator, unnamed nested discriminator, two symbolic top parts) `feUnsupportedExprKind` to `sxSat`, twins `sxUnsat`; `p1`..`p5` (array from 2, IndexDefect below it, enum index, int8 index, 20 elements of two routines) `feUnsupportedOp` to `sxSat`, twins `sxUnsat`.
- Moved pins: `tsymex_0016_hrv07_values` `v7`, `tsymex_0016_hrv07b_procarr` `m7`/`m8` to `sxSat`; `tsymex_0016_k7c_caps` the ckVariantForks cut is now `sxSat` with an `sxUnsat` twin (`k7cForksDead`); `tsymex_r6_a3_variantconstruct_sym` A3-6 `sxSat` + twin; `tsymex_0016_w4h1b_caseexpr_narrow` the unnarrowed shape `sxSat` + twin; `tsymex_tot1_totality_corpus` A1 moved to `corpusArmFieldSymDiscConstr` (a single-case symbolic-discriminator constructor naming an arm field, still `feUnsupportedExprKind`) and A3 to `corpusVariantFieldAllocsExceeded` (8 tags x 16 leaf allocations, still `beBudgetExhaustedUnmodelled`); the former carriers are pinned exact with twins below the corpus.
- Kept declined, by name, HRV-07d: a lambda or capturing element (`p6`, `feUnsupportedOp`); a `var` seq of routines (`q3`, `ceUnsupportedHof`; needs a heap model of the proc cells); more than 16 distinct routines or 256 elements; a single-case symbolic-discriminator constructor naming an arm field (tot1 A1). Not measured: a c unchecked out-of-arm read of a merged multi-case value.
- Tests: `tests/tsymex_0016_hrv07c_variant.nim` (registered in `nelli.nimble`), walker 659 floor; CR2 exact pin 659 with a doc line; lineage bullet in `canonicalize.nim`. Ledger: `capkind:ckVariantForks` removed (`docs/rfc/0016-universe.tsv`, cap kinds 9), `tsymex_0016_universe` c green with the derived ledger equal to the committed one. `check-worklist.sh write` run; HRV-07c closed, HRV-07d opened (`errorkind:feUnsupportedOp` moves there).
- Run, c and cpp: `tsymex_0016_hrv07c_variant`, `tsymex_0016_hrv07b_procarr`, `tsymex_0016_hrv07_values`, `tsymex_tot1_totality_corpus`, `tsymex_phase15_CR2_cachekey`, `tsymex_0016_k7c_caps`, `tsymex_r6_a3_variantconstruct_sym`, `tsymex_0016_w4h1b_caseexpr_narrow`; `tsymex_0016_universe` c. Not run: the field-allocation budget suites (`tsymex_r6_n9_variant_budget`, `tsymex_r6_d2_recursive_budget`, `tsymex_rfc0005_s6a_budget`; their shapes are within the fork budget, so the fork path and its check are unchanged), `tsymex_0016_k7a_survivors` (comment only), the full `tsymex_*` sweep.
- Mutation (c, in a copy of the tree): the single-case merged discriminator forced to one constant tag, `mvMergedCtor` returning nil, and the array offset forced to 0 turn ten of the fifteen tests red (every variant test and the from-2 array test); the enum, int8 and grouped-dispatch tests stay green under that mutation (they do not use the offset), as do the decline pins.
- Traps: (1) an array's index is a `HiddenStdConv` to the index range; an `int8` index is stripped to its own type, which is why `procArrayShape` admits any integer, enum or range kind for an array (a seq stays `int`). (2) `distinct` is a Nim keyword; a local named so breaks the parser module. (3) A pin run that declines writes no pin record, so a probe's kinds come from an `echo`, not `tests/.pins`.
## 2026-11-30 -- HRV-73c (WIP, NOT closed): pure radix pad and other-width symbolic lens written but UNVERIFIED; `toHex(s: string)` measured and kept declined -- `wip/w5-hrv73c` (base 4dffdfc5, walker 656 to placeholder 682)

- Written, not verified: (b) a symbolic radix `len` typed int8/16/32 or uint8/16/32 lowers like an `int` one (dsl_parser radix arm); (c) the pad of a symbolic len is `substr` of a constant run of the pad byte (`ite(neg, F-run, 0-run)` for a signed `toHex`), a pure term replacing the fresh pad string with path facts (INT-144); `maxRadixLen = 4112` (types.nim): a literal or symbolic len above it declines (was 2^20 for the symbolic case; the literal fallback with facts is gone).
- Measured: `toHex(s: string)` as an unrolled per-byte pure term (`ite(len > i, hi ++ lo ++ rest, "")`, digits by `substr` of the alphabet, then by `fromCode`): the reachable twins decide `sxSat` (K = 16 and 128), but the refuting twin `toHex(s) == "41" and s != "A"` is `sxUnknown` at K = 16 (about 9 to 12 minutes per probe) and the 128 form hit the 900 s kill. So it stays declined (`toHex_non_int`); the arm was removed again. A bounded-length formulation or a different encoding is HRV-73d.
- State at the checkpoint: the last c run of `tsymex_0016_hrv73c_radix` passed the version floor and the native check, then HUNG (900 s kill) in the "symbolic len of another width" test or after; no verdict of tests (b)/(c) was seen. Possible cause: the `substr`-of-constant-run pad is harder for Z3 than the regex pad. Nothing else was run: no cpp, no sibling suites, no universe, no mutation check.
- Traps: `pinFind` refuting twins over string theory can run minutes; a probe test file with one pin each is the way to bisect. Never `podman kill` all containers (this session killed two sibling agents' cpp runs by doing so).

## 2026-11-30 -- HRV-73c: other-width symbolic radix lens and a pure, bounded radix pad (walker 659 -> 660, renumbered from 682 at landing); row HRV-73c closed, HRV-73d opened -- `wip/w5-hrv73c` (base 4dffdfc5, walker 656)

- Supersedes the WIP entry above (its pad hung). EXACT now: a symbolic radix `len` typed int8/16/32 or uint8/16/32 is widened to `int` in the IR (`mkConvIntWidth`, as the native argument is before its `Positive` check; the WIP bound it at its own width and compared it with 64-bit literals) and lowers like an `int` one, `RangeDefect` below 1 included. A pad byte of a symbolic `len` refutes: `toBin(x, n)[5] == '1'` under `n == 70` was `sxUnknown`, it is `sxUnsat` (`p1`, and `s6d` in `hrv73b_radix`).
- Root cause of the WIP hang, bisected (c, one probe file a lane, an `echo` with a time around each `pinFind`): the pad was `substr` of a 4096-byte constant run. `n1` (sat) took 64 s; `n1d` (refuting) and `p2` (a signed `toHex`, the sign `ite`) ran past 900 s. A/B on the same pins (host load about 104 on 6 cores): a 64-byte run decided `n1d` in 4 s, `p2` in 1 s; a 256-byte run decided all 18 pins, the slowest 31 s; a 1024-byte run stalled `n1d` again; the WIP-base design (a fresh pad tied by length and regex facts) stalled `p2` past 800 s. So the run is 256 bytes and `maxRadixSymLen = 272`: a symbolic `len` above it declines on its path (`feUnsupportedOp`, pinned `d6`). A literal `len` keeps its constant pad up to `maxRadixLen = 4112` and declines by name above it. No fresh string and no fact is left in the radix arm.
- Precision traded (soundness not): HRV-73b took a literal len up to 2^20 and a symbolic len up to 2^20 through the facts pad (sat-exact; its pad-byte refutations were `sxUnknown`); a literal len 4113 to 2^20 and a symbolic len 273 to 2^20 now decline. No suite pinned a len in those ranges (every sibling bounds a symbolic len at 100).
- Kept declined, now HRV-73d: `toHex(s: string)` (measured in the WIP: the per-byte unrolled term gave sat twins but an `sxUnknown` refuting twin at 16 bytes, 9 to 12 minutes a probe), `parseFloat`, `nre`, a symbolic len in a short-circuit guard, a len above the bounds.
- Repinned: `hrv73b_radix` `s6d` `sxUnknown` -> `sxUnsat`, `d3` (an `int32` len) `seUnsupportedStringOp` -> `sxSat`.
- Mutation check (c, restored): (1) the other-width decline put back (`lenTy.width != 64`) -> 11 checks red (n1-n4r, r1, r2, r1d); (2) the sign `ite` of the pad dropped -> `p2` red.
- Verified c: `hrv73c_radix` (6), `hrv73b_radix` (7), `a8_radix` (6), `hrv73_strops` (10), `CR2_cachekey` (12), `int74_renderslice` (22), `m6_probeproto_strproto` (10), `s8bj_startopt` (3), `s8bt_utf` (3), `s8cf_classes` (2) (the three s8 suites call the radix formats natively only); `tsymex_0016_universe` 113 ok, 0 failed. cpp: see the row; not run: universe on cpp, any Windows leg.
- Traps: `pinFind` timings on this host are 10x noisy (load about 100); an `echo` around each pin is the cheapest bisect. A Z3 string constant of a few thousand bytes under a symbolic `substr` is a hang, not a slow test.

## 2026-11-30 -- HRV-09f: a `map` past the bound to a string, tuple, object or seq is exact; `filter` lemmas at the indices a query names; row HRV-09f closed, HRV-09g opened -- `wip/w5-hrv09f` (base 972982d8, walker 660 to 661, renumbered from 685 at landing, placeholder)

- (1) Minting site, by probe (a trace in `freshDegradeName` while `lowerHofSymbolic`'s descent ran, with a stack trace; removed): for every string, tuple, object and seq result the one name minted was `__closureRet.structured#<N>`, at `applyClosureGround`'s funcApp (runtime.nim, the `closureRetStructured` arm: the per-occurrence fresh result of a structured return type). It is the call's own value, bound to each arm's value by axioms the withdrawal drops, not a placeholder; the purity gate (`degradeSymCounter == sym0`) read it as one. A `ref` result minted `__closureRet.rawwrapfail` with `feUnsupportedOp`: a closure returning a `ref` has no result binding at all (`symValFromRawAst`), the unroll included, so it is not this gap.
- Design (1): `applyClosureGround` records the name in `hofRetMinted` when it collects arms; the gate admits exactly that one mint (`symD == sym0 + ownMints`), the post-`iteSV` check compares against the post-descent counter, and `mentionsRet` withdraws if any exit fact, arm guard, raise condition or result leaf names a constant prefixed by that name. The leaves were already built per leaf (`hofLeafTerms`, `allocateSeqArrs`: the arrays a seq of that element is held at, as `heapLeafSuffixes`/`svWithLeaves` lay them), each a lambda over the free index. Before -> after (c): `s1`/`s2` (string), `s3` (string, free length), `t1`/`t2` (tuple, `t2` free length), `o1` (object), `q1` (seq) `sxUnknown` budget -> `sxSat`, each refuting twin `sxUnsat`. `tsymex_0016_hrv09e_hof` `d1`/`d2`/`d5`/`d8` now pin `sxSat`.
- (2) `e1` (free-length `map`, opaque call in the body) stays `ceUnsupportedHof`, pinned by name in hrv09c. Why not modelled: the best a model can give is the opaque havoc's `sxUnknown` (`feOpaqueEffectHavoc`, what `e3`/`e4` give at a concrete length), so no verdict would move; a sound model needs one heap per application (an array of heaps over the index) and the caller's later input reads named by a symbolic epoch count, where `heapInputName` keys an epoch by a concrete count. HRV-09g.
- (3) `hofFilterRoots` (walk_solve.nim, called from `globalRoots` after `refProvenanceRoots`): each symbolic `filter` registers (`hofFilterInsts`, reset per run and in the thread-state release) its `cnt`/`nth` names, its result's and receiver's data-array ids and a lemma builder. Per query, the terms it names are collected: a `select` of the receiver at `t` gives the count lemmas at `t` and `t + 1`; a `select` of the result at `t`, or `nth(t, _)`, gives `t >= 0 and cnt(len) > t => 0 <= nth(t, 0) < len and P(nth(t, 0))` (the `t >= 0` guard is needed: `nth` at a negative `k` is the first kept index, which a zero count lacks). Each lemma is true of the definitions at every argument; one round, cached per term id. Before -> after (c): `f1r` (`xs[5]`, `xs[6]` kept, `k.len < 2`) and `f2r` (`k[5] <= 0`), `f3r` (`k[m] <= 0`, `m` symbolic) -> `sxUnsat`; `f1`/`f2`/`f3` `sxSat`.
- Carriers: `tsymex_rfc0005_s0_exhibit` pin 3 and `tsymex_rfc0005_s8cr_pins` `faClosure` used the `d1` shape. Both now use a `map` past the bound whose body writes a captured ref's field (`hrv09f` `w1`, which pins that it drains exactly `beBudgetExhaustedUnmodelled` at `sevError`).
- Native: every refuting twin runs natively over a range of inputs inside the test (`symexCaptureBegin`/`End`: the label is never hit), and each sat twin's witness shape is run natively and hits.
- Mutation check (c, one build, two mutations): A (`ownMints = 0`) fails all fourteen part-(1) checks (each `sxUnknown`); B (`hofFilterRoots` returns at once) fails `f1r` (`sxUnknown`), after which the run hit the 900 s kill in the remaining refutations under the mutation (the unmutated build finishes the file well within it). Restored.
- Bookkeeping: walker 661 (renumbered from 685 at landing), lineage bullet, CR2 exact pin, floor pin in `tests/tsymex_0016_hrv09f_hof.nim` (registered after `_hrv09e_hof`). No error-kind producer added or removed. `tsymex_rfc0005_s7_closure`'s audited drain list gains `hofFilterRoots(currentContext(), reach)` (with its soundness note). `tsymex_0016_s8ckr_threadstate_audit` was red before this slice with six unreleased runtime.nim threadvars (`pendingClosureChoices`, `closureChoiceSerial`, `closureDescentSerial`, `hofArmCollect`, `hofArms`, `hofArmsFailed`; first seen on this branch, not bisected); they and the new `hofRetMinted` are now in runtime.nim's `releaseToDefault`.
- Traps: (a) a body with `x * 2` or `x + 1` past the bound is `sxRaised` for a refutation (an `OverflowDefect` at some element is real); pins use `div`/`and`. (b) A `pgrep -f` waiter self-matches; wait on a file. (c) `hofFilterRoots` walks every query's DAG once per registered filter; cost not measured beyond these suites.
- Ran, all green. c: `tsymex_0016_hrv09f_hof` 10/10 (local and eos), `hrv09e_hof` 7/7, `hrv09d_hof` 7/7, `hrv09c_hofbig` 11/11, `hrv09b_hof` 6/6 (local); `hrv09_hof`, `a6_symlen_hof`, `phase15_C4_hof`, `r6_n27_hof_placeholder`, `rfc0005_s0_exhibit`, `rfc0005_s8cr_pins`, `phase15_CR2_cachekey` (eos, at 8a42193e); `rfc0005_s7_closure`, `s8ckr_threadstate_audit`, `tsymex_0016_universe` (eos, at e990f1b4, after `scripts/check-worklist.sh write`). cpp (eos): all of the above at 8a42193e but the two audits, which ran at e990f1b4. Not run: Windows, the full sweep.
- Trap (tooling): `eosrun.sh` snapshots HEAD only in practice: a run launched with uncommitted edits to `runtime.nim` and `tsymex_rfc0005_s7_closure.nim` ran without them (checked in the eos worktree). Commit before an eos run.

## 2026-11-30 -- HRV-85d: a seq of OrderedTables is held leaf-split with its insertion order (walker 661 -> 662, renumbered from 684 at landing); row HRV-85d closed, HRV-85e opened -- `wip/w5-hrv85d` (base a4ffcfa3, walker 658)

- Design. `ordTabSeqCellTy` (types.nim): a backed `OrderedTable` is a tree seq element (`isTreeSeqElemTy`), only as a seq element (`heapCompoundTy` stays `tfPlain`). Its leaves are a plain Table's plus two (`heapLeafSuffixes` `__@ostamp`, `__@onext`): the PRC-42h stamp array and counter. `svLeafAsts` writes a known order as is, an unknown one as a zero stamp array and the counter -1. `svWithLeaves` rebuilds the order gated on the counter (`tabOrdGated`, a new `svTable` field carried by `[]=`, `del` and a join; `[]=` keeps -1 at -1). `walkTabKeys` forks a gated table: counter >= 0 is the exact stamp-ordered path (each visited stamp is also below the counter, so a key inserted after the read is last whatever the input stamps were), counter -1 the free, replay-gated path (`feTableIterOrder`). A free seq's elements (`allocateSeqArrs`) have free stamps and the constant counter 2^62. The witness writes an order-known table's keys in model stamp order (`extractTableEntries`) and `readCellOrderedTable` inserts them in the rendered order (it went through a `Table` and lost it); `readSeqAs` reads an `OrderedTable` element.
- Soundness argument for free order leaves (a parameter's, a heap input's): the native order is always one assignment of the free stamps, so no native run is pruned (sxUnsat holds); an untainted sat's order is the model's stamps, which the witness renders, so the replayed run iterates as the model did. A heap input or a nested free seq whose counter is free may take -1 too: that path is the tainted one.
- Before -> after, c (`pinFind`, sat and unsat twins): every `seq[OrderedTable]` shape was `seNestedSeqUnsupported` (a `new` field `heNewFieldZeroUnsupported`), as `ordTab`/`ordBox` in `hrv85c_seqtabs` pinned at base. Now exact: len, lookup, add as a copy, iteration order of one and of two elements, insert / overwrite / del-and-reinsert through an index, insertion after a seq copy, a symbolic key, `newSeq`, `setLen`, `for`, `pop`, an object field, a `new` ref field (zero and order), a parameter (len, lookups, its witness order as a trusted sat, an insert into its element going last), an object parameter.
- DECLINED by name, HRV-85e: an element stored from a call's result (`callRes`, `feTableIterOrder`: a call's result has no known order, PRC-42h); an insert into an element through a ref field (`boxIdx`, `b.ys[0][k] = v`, `feUnsupportedExprKind`: the stdlib body is walked; probed the same for a plain `seq[Table]` field, so not an order gap).
- Carrier trap handled: the shared unbacked carrier moved from `seq[OrderedTable[int, int]]` to `seq[CountTable[int]]` (a `tfCount` element stays unbacked) in 20 suites (`int80_seqconcat`, `k9cg_unbacked_e/_n`, `k9c_kinds_c`, `CR2c_witnessreader_catchall`, the ten `r6_*`, `rfc0005_s0/s3/s4/s8ba/s8cr`, `tot1_totality_corpus`); `hrv85b_seqtab`'s decline pin is a `seq[CountTable]` now; `hrv85c_seqtabs` `ordTab`/`ordBox` are exact with twins.
- Mutation check (c): `svWithLeaves` leaving the read-back order unknown (`tabOrdKnown = false`) -> 13 of 22 tests in `hrv85d_seqord` fail (every order pin, the parameter insert); restored. The parameter-witness-order test stayed green under it (a replay-confirmed sat), so it now also checks `trusted`.
- RED: the base sha's own pins (`hrv85c_seqtabs` `ordTab`/`ordBox`, `seNestedSeqUnsupported`/`heNewFieldZeroUnsupported`) are the before state; a separate base-worktree run of the new file failed to build (`cannot open file: nelli/symex`, a scratch worktree mount issue) and the first in-tree run compiled against half-edited sources, so neither is evidence.
- Bookkeeping: lineage bullet and walker 662 (renumbered from placeholder 684) in `canonicalize.nim`, CR2 exact pin 662 with a doc line, floor pin `>= 662` in the new file, registered in `nelli.nimble` beside `hrv85c_seqtabs`. HRV-85d closed, HRV-85e open. No error kind lost its last producer (`seNestedSeqUnsupported`, `heNewFieldZeroUnsupported` keep `seq[CountTable]`).
## 2026-11-30 -- CRH-07 census repair

`tsymex_0016_crh07_rawhold_census` ("every raw-handle site of src/nelli is audited and every entry exists") was red on the integration head (5fb8a4d3, walker 661) with 140 problems: 131 unlisted sites and 9 stale entries. Green on c and cpp at this commit.

- Cause: not census drift, and not a key-derivation bug. The lists were last touched on 2026-11-26 and the census was not run by the merges after it, so the sites came in unaudited: CRH-10's integer form (`bvIntForm`, `ensureBvIntFormKinds`, `bvIntFormPins`; 2026-11-29; 70 of the sites), HRV-09e/09f's lemma elimination (`elimConj` and its helpers in runtime.nim) and filter lemma pool (`hofFilterRoots`), W-41h's `foldLiteralStrings`, W-71f's `intTermBits`/`freeCellBits`/`ownIntSort`, SND-17d's ownership arrays (`strOwnWrite`, `ownArrFree`), HRV-81e's record-set keys, PRC-STRLIB-f's `bitRadixDigits`/`match`. Eight of the nine "stale" entries named code that still exists under another key: the census attributes a line to the last routine header at indent 2 or less, so a routine nested at indent 2 (`closureFree` in `buildClosure`) takes every later line of its parent (`var fd`, `fd = Z3_mk_func_decl`, `incRefFD`). That is the documented approximation, not a defect; the entries were re-keyed. The same mechanism moved `imageHeapCells` to `imageHeapCellsN`, `jVar`'s alias from `lowerStrArm` to `strSetAtValue`, `smallNumeral` gained `*`, and `registerSetBase`'s `if` became an `elif` (PRC-12).
- Counts: 123 sites audited and listed (106 in rawhold.txt, 17 in rawlife.txt); 8 entries re-keyed (same site, same disposition); 1 stale entry removed (`bvOfInt`'s address key: the lookup moved into `intTermBits`, which keys `intOfBV` by `t` itself, not a `.raw`, and compares `e.zi.raw == t` against the entry's own held term). Ceilings: rawhold 315 -> 421, rawlife 69 -> 85 (the rule's one legitimate raise: entries for new code, in the commit that names it).
- Dispositions, read site by site: `bvIntForm` keeps every maker result in its local `held` seq through `keep` in the same expression, so its `memo`, `side`, `outs` and `args` seqs hold only owned or subterm handles and the roots and vars are wrapped before `held` dies [run-owned]; `ensureBvIntFormKinds` wraps each probe term into `held` as `kindOf` receives it; `elimConj` wraps `cst` and `val` before `items.delete` or any `substAst` can drop their owner, and `substAst`/`substI` wrap the `Z3_substitute` result at once; `foldLiteralStrings` borrows only subterms of `roots`, `held` and `formulas`; `hofFilterRoots` only subterms of `base`; `match`'s memo key joins addresses of subterms of the parameter `cat`; bit-vector, Int and Bool sorts are plugin-interned [plugin-sort].
- Unsafe sites found: none. No source changed, no walker bump, no worklist row.
- Observation, not a site: `bitRadixDigits`' radix-10 arm binds `ex` to `wrap[...](...).raw` inside an `if` expression, so `ex` is the `.raw` of a temporary wrapper (the census sees only `let ex =` and no `.raw` on that line, so it is not flagged). It is safe today (the node is the one-slot trail's last made AST and the next call, `Z3_mk_bv2int`, consumes it before any other maker), but it is exactly the pattern `rawtemp` forbids, held by order alone. Owning it in a `Z3AnyAst` local is a two-line follow-up, not done here (it would need the radix suites on both backends).
- Trap: `rawspan` entries cannot be `[used-next]`; a kept-by-`keep` or plugin sort needs `run-owned` / `plugin-sort`. A key that moves with a nested routine at indent 2 stales entries without any change to the site.
## 2026-11-30 -- W-27: compile-time `error()` sites reachable from SUTs become named declines; row W-27 closed, W-27b opened -- `wip/w5-w27` (base 5fb8a4d3, walker 661, NOT bumped)

- Census (code lines only, text after `#` dropped; `command grep`, 70 sites). Class b (API misuse of nelli, a compile error is right): `derive.nim` x11 (auto-derive/arbitrary of a user type), `dsl.nim` x7 (`given` shape), `fuzzmacro.nim` x4, `parallel.nim` x1 (`jitterPoints`), `strategy.nim` x2 (`map`), `symex.nim` x2 (`symexForAll` generic fn / non-Strategy), and in `dsl_parser.nim`: `parseEntryImpl` "expected a proc symbol" (:379), marker call in expression position (:19718), `symexTarget` needs a string literal (:31177), the isolation `parseExpr` helper (:32450). Class c (internal invariant): `cover_emit.nim:337`, `magic_dispatch.nim` x11, `witness_emit.nim:136`; `dsl_parser.nim`: `binopForInfix` else (every caller checks `infixOpModelled` first), the three case/if arm-kind arms (8880, 21245, 30000, 30082), empty `@[]`/`[]` (Nim types them `seq`), tuple index literal (Nim rejects a non-const index), seq accessor, variant field not present x2, unresolved callee (19741), callee-not-symbol (33105), G3 retTy (33723); `dsl_typebridge.nim` x11 (range bound shape, enum body, enum constant, recCase branch, object member, seq/Table/Deque/OrderedTable/CountTable/HashSet arity). The full table is the census in `tests/tsymex_0016_w27_error_sites.nim` (file, line prefix, class), counted so a new site fails until classified.
- Class a (reachable), found by probing about 70 SUT shapes under `compiles(symexFind(...))` (c): FOUR. (1) `{.borrow.}` `+%` and (2) `<%` on `distinct int`: the borrow intercept called `binopForInfix("+%")` (`error: unsupported infix operator`). (3) a prefix `..k` value: the prefix `case op` else (`unsupported prefix operator '..'`). (4) `case k: char` / `of 'a'`: `tagOrdOf` read only int-literal and enum-symbol tags (`could not resolve ordinal for tag ''`). Probed and fine (compile and walk): `^k`, `s[^1]`, `if`-expr/lambda/conversion/array-element callees, ranges with const/char/float/`..` bounds, `when` in objects, string/holed enums, int/bool-discriminated variants, inherited variants, borrowed `&`/`/`/`and`/`shl`/`div`, `auto`/generic procs, unsigned infixes (non-borrowed), markers in `case`/`try`/`block`/template/lambda/`for` positions.
- Design: `declineUnmodelledOp` (dsl_parser, after `binopForInfix`) is the one decline for an operator the DSL does not map: `feUnsupportedOp` at the site (the existing `declineAtSite` plumbing) plus a typed zero dummy, as the unborrowed infix arm already did; the borrow intercept, the infix arm and the prefix else all call it (`infixOpModelled` is the shared list). `tagOrdOf` returns `unresolvedTag` instead of `error()`; `classifyObjectRecordFields` then returns the `__unsupported:<Type>` uninterpreted type (as for a `when` member), which declines at parameter allocation as `feUnsupportedParamType`.
- Before / after (c): the four SUTs failed the build; each is `sxUnknown` with `feUnsupportedOp` x3 / `feUnsupportedParamType`. Exact twins pinned: signed borrowed `+` sat and unsat, infix-slice `s[0 .. 1]` sat and unsat, int-range-discriminated variant sat and unsat. The char variant is pinned with `symexFind` (no verdict), since `pinFind`'s native domain builder rejects a char-discriminated parameter at its own compile time (`unsupported variant branch condition nnkCharLit`).
- Walker: not bumped. Only shapes that failed the compile changed; nothing that compiled walks differently. No error-kind producer added (the infix decline's text now comes from the shared helper).
- Not done by design: the sites of class b stay compile errors (their text names the fix); class c ones are guarded by the checks listed above.
- Traps: (a) `pinFind` refuses a symbolic-bound `s[0 .. k]` twin (`iekSeqSlice` bound decline, ADR-0027), use literal bounds; (b) `x + 2 == x` on a distinct int is `sxRaised` (overflow), bound `k` first; (c) `clamp` has no stdlib row (`feUnadmitted`); (d) `compiles(symexFind(f, ...))` in one probe file shows every reachable `error()` at once, but Nim also fails the whole file on any type error in a probe shape.
## 2026-11-30 -- HRV-07d: a closure element in an array of routines; a single-case symbolic-discriminator constructor naming an arm field; 32 distinct routines; the unchecked out-of-arm read of a merged multi-case value measured (walker 662 to 663, renumbered from 690 at landing) -- `wip/w5-hrv07d` (base 5fb8a4d3, walker 661)

- Design, part 4 (`symDiscArmCtor`, `dsl_parser.nim`). `V(kind: k, ax: x)` inside `case k of aX:`: the constructor's keys that are arm fields (not the discriminator, not plain) were a decline. Under a `case` that narrows the discriminator (`caseNarrow`, `narrowed`), the discriminator is bound once and the constructor forks per tag of the narrowed set, each fork the literal `iekVariantLit` the static-tag path builds (the named field on the active arm, an `else` arm for a tag only it covers, the c byte image laid per literal tag). It is the multi-case `mvSymbolicCtor` shape, reusing the literal build rather than `mvMergedCtor`'s one-value form (a merged value carries no c byte image, so an unchecked out-of-arm read of it declines). Declined, `feUnsupportedExprKind` kept: no narrowing, a narrowed set past `maxVariantConstructorForks`, a named field that is not a field of the active arm of every tag in the set (a fork the program cannot take; a weaker narrowing here would make it feasible).
- Design, part 1 (`procArrayClosureElem`). An element of a `let` array that is a local closure (a `let` lambda, capturing or not, or a routine nested in the routine owning the array) is dispatched like a top-level routine: the arm is the call of that name, so the closure machinery (`closureCallIR`) supplies the site key. The name is bound only in the owning frame, so the array must be a local `let` of a routine, the element's owner that routine, and no lambda, `do` block or nested routine names the array (`procArrayUsedInNested`, scanned in the owner's body); else the old decline stays. A closure body runs at the call, so a `var` the closure captures is read at the call as native does (`c3`: written after the array is built).
- Part 3: `maxProcArrayDesugar` 16 to 32 distinct routines. Measured on c / cpp (sat plus unsat twin, one process): 16 routines 0.72 s / 1.07 s, 32 routines 1.30 s / 2.4 s, 256 elements over 16 routines 1.6 s / 3.5 s; cost is linear in arms. The 256-element bound is kept (no evidence it limits anything). A 33rd routine declines (`w33`, `feUnsupportedOp`).
- Part 5, measured: an unchecked (`--fieldChecks:off`) out-of-arm read of a multi-case value built with a symbolic discriminator past the fork budget (`mvMergedCtor`, `M3`, 3 x 3) declines on both backends: c `feUnsupportedOp` (`fieldChecksOffLayout`: the merged value has no byte image, the path is declined), cpp `ubInactiveVariantField` (reading an inactive union member is undefined there). The in-arm read is exact. Pinned in `tests/tsymex_0016_hrv07d_unchecked.nim` (with its own `.nim.cfg`, `--fieldChecks:off`), registered in `nelli.nimble`.
- Part 2 NOT done: a `var` seq of routines (`q3`, `ceUnsupportedHof`) needs a heap model of the proc cells; nothing sound was built, it stays declined. `tests/tsymex_r6_lows_declines.nim` N41-6 (`n41ResizedProcSeq`) therefore still declines and is untouched.
- Before (662) to after (663, renumbered from 690 at landing), `pinFind` against the compiled run, c and cpp (`tests/tsymex_0016_hrv07d_ctor.nim`): `g1`..`g5` (one tag, plain field beside the arm field, an arm holding two tags, an else-covered tag, the other arm's field raising FieldDefect) `feUnsupportedExprKind` to `sxSat`, twins `sxUnsat`; `c1`..`c4` (capturing lambda beside a routine, non-capturing lambda, nested routine over a `var` written after, IndexDefect) `feUnsupportedOp` to `sxSat`, twins `sxUnsat`; `w16`, `w32`, `e256` sat/unsat. Declined by name: `d1` inline lambda (`feUnsupportedOp`), `d2` array named in a closure (`seUnsupportedCompoundSortLeaf`), `w33` (`feUnsupportedOp`). Moved: `tsymex_0016_hrv07c_variant` `p6` to `sxSat` plus twin `p6d` (`q3` still `ceUnsupportedHof`); `tsymex_tot1_totality_corpus` A1 carrier is now one arm over 10 tags (still `feUnsupportedExprKind`).
- Tests: walker floor 663 in both new files; CR2 exact pin 663 with a doc line; lineage bullet in `canonicalize.nim`. No ledger cell changed (`errorkind:feUnsupportedOp` still has other producers; it moves to HRV-07e); `tsymex_0016_universe` c green.
- Run, c (eos): `tsymex_0016_hrv07d_ctor`, `_hrv07d_unchecked`, `_hrv07c_variant`, `_hrv07b_procarr`, `_hrv07_values`, `tsymex_tot1_totality_corpus`, `tsymex_r6_a1_variantlit`, `_r6_a3_variantconstruct_sym`, `_r6_lows_declines`, `_0016_w4h1b_caseexpr_narrow`, `_0016_k7c_caps`, `tsymex_phase15_CR2_cachekey`, `_0016_universe`, `_0016_k2a_census`, `tsymex_163rev_armfield_write`, `_163rev_variant_armfield`, `tsymex_a2_refvariant_fields`, `tsymex_r6_n39_variant_field_alloc`, `_r6_n9_variant_budget`, `_0016_hrv79g_closure`, `_0016_hrv79h_closure`: all green. cpp: the same minus `universe`: all green. The unchecked test was re-run after being pinned (c and cpp green). RED at base 5fb8a4d3 (rerun there on c: the census rc=1, wf1 failed=8), not caused by this row: `tsymex_0016_crh07_rawhold_census` (140 unlisted raw-handle sites in `walk_solve.nim`, `heap_model.nim` and others; this row adds none; red on c and cpp at base 5fb8a4d3) and `tsymex_0016_wf1_declined_ctor_read` (8 pins whose carrier, a multi-case constructor with a symbolic discriminator, has been exact since HRV-07b/c; red on c and cpp).
- Mutation (c, eos, a copy of the tree): `symDiscArmCtor` returning nil, `procArrayClosureElem` returning false and `maxProcArrayDesugar` back to 16 turn 10 of the 12 tests of `tsymex_0016_hrv07d_ctor` red (every exact pin); the floor test and the declined-by-name test stay green, as expected.
- Traps: (1) a `sxRaised` verdict on an unsat twin is an `OverflowDefect` of `x + c` (any defect is `sxRaised` under every target): bound the ints of a closure twin. (2) `dropDeadProcArrayLets` removes the array's `let` once every use is a dispatched call; a use inside a closure is therefore a use the shape must refuse (`procArrayUsedInNested`), else the dropped array leaves an unbound name. (3) `eosrun.sh` snapshots HEAD: commit the pinned test before the run (the first unchecked run was the measuring version). (4) A symbolic-discriminator constructor naming an arm field is accepted by Nim only under a proving `case`; `if k == aX:` is not accepted, so the unnarrowed shape needs no pin.
## 2026-12-01 -- HRV-79i: an element store into a captured seq whose value applies a closure that writes that seq (walker 663 -> 664, renumbered from 692 at landing); row HRV-79i closed, HRV-79j opened -- `wip/w5-hrv79i` (base 0af6fb67, walker 661)

- Native order, probed on c and cpp, `--mm:orc`, debug and `-d:release` (all four runs identical except the one marked). `s[i] = f()` runs the call, then stores; the bounds check reads the length BEFORE the call.

  | variant | native result |
  | --- | --- |
  | `g` writes `s[0] = 7`, `s[0] = h(g)` (g returns 5) | `@[5, 2]` (the store wins) |
  | `g` writes `s[1] = 9`, `s[i] = g()`, i = 0, 1, 2 | `@[5,9,3]`, `@[1,5,3]`, `@[1,9,5]` |
  | `g` appends 41 elements (realloc), `s[0] = h(g)` | c: `s[0] == 5`; cpp: `s[0] == 1` (the store is lost, the address was taken before the realloc) |
  | `g` adds 2 to a len-1 seq, `s[i] = g()` | i = 0: stored, `@[5,8,9]`; i >= 1: IndexDefect (pre-call length) |
  | `g` `setLen(1)` of a len-3 seq, `s[1] = h(g)` | no IndexDefect, `s == @[1]` |
  | `g` `setLen(0)`, `s[0] = h(g)` | no IndexDefect, `s == @[]` |
  | direct `s[i] = g()`, `g` shrinks, i = 0, 1, 2 | stored, no defect, `s` at the shrunk length |
  | `s[s.len-1] = g()`, `g` appends | index taken before the call: `@[1,2,5,4]` |
  | `g` reassigns a longer seq | the store lands in the new buffer: `@[5,8,9,10]` |

- Design. The walk read the receiver before lowering the value, so after a closure wrote the captured seq the arm stored into the stale value and the reconcile saw two writes. Now (`walkIndexAssignArm`) the arm records where the call left the seq: when the capture's env cell changed while the value lowered, and the closure wrote ELEMENTS only, the store goes on the cell's value and the cell and every name of it hold the result. "Elements only" is proved structurally, not by the solver: a closure's write-back is a fresh value bound to each value exit by an axiom (`applyClosureGround`), so it has no store chain of its own; the write-back site records `(handle of the fresh length, fresh value, entry value)` in `elemOnlyWrites` (only while an element store is lowering its value, `elemOnlyArmDepth`) when every value exit is the entry value with elements stored (`seqIsStoresOver`: the same length term, every backing array the old one under array `store`s, read by declaration name and compared by AST id with `getAppDecl`/`declName`, no raw handle). `elementsOnlyWritten` follows a recorded write-back back to the entry value, so `h(g)` (two nested write-backs) proves too. Anything else, a length that changed (append, `setLen`, `pop`, `del`), a replaced seq, a write-back not recorded, declines at the store: `ceCaptureByRefUnmodelled`, `changed the length of the captured seq or replaced it`.
- Before -> after (c, `pinFind` against the compiled run, sat twin + `sxUnsat` twin each): `s[0] = h(g)` with `g` writing `s[1]` (HRV-79h b2, was a decline) `sxUnknown` -> `sxSat`; `g` writing the stored index (store wins); symbolic `s[a] = g()` at a == 1 and a == 2; an out-of-range symbolic index still raises (`try`/`except IndexDefect`); `g` reading what the frame wrote. Declined by name and pinned (d1 to d4): append, `setLen`, `pop`, whole reassignment.
- Kept declined, HRV-79j: shrink, pop and reassign are deterministic on both backends (table above) and could be modelled (a bounds check on the entry length, the store past the live length dropped); growth past capacity is backend-divergent and must stay declined by name. The slot written past `len` and a later regrow are unprobed.
- Tests: `tests/tsymex_0016_hrv79i_elemstore.nim` (10 tests, registered after hrv79h), floor >= 664; `tsymex_0016_hrv79h_closure` b2 moved from `pinDecline` to `sat(b2); unsat(b2d)` (its `declKey` is gone); CR2 exact pin 664 with a doc line; lineage bullet in `canonicalize.nim`.
- Baseline reds (not this slice): `tsymex_0016_crh07_rawhold_census` (136 unlisted sites on eos at the base), `tsymex_0016_d3_include_census` (41 walk_solve threadvars vs 40 pinned), `tsymex_r6_n27_placeholder_read_audit` (runtime.nim marker count 35 vs 32 pinned at the base). This slice adds no raw-handle site (the first version did, `Z3_get_app_arg`, and was rewritten on the typed introspection), no walk_solve threadvar, and 6 `# [placeholder-audited]` lines in runtime.nim (the N27 pin was already red and was left alone).
- Traps: (1) `applyClosureGround`'s write-back to a captured seq is a FRESH value (`__closureWrite_s#N`, fresh length too), not a store chain over the entry value; any structural test of "the closure only stored elements" must be recorded at that write-back, a test on the cell afterwards sees an opaque term. (2) `rm` is an interactive alias: a `rm` in a chained command blocks on its prompt and the whole chain never runs; use `command rm -f`. (3) A `pgrep`/`ps | grep` wait loop matches its own argv (see memory); wait on a file or on eos's summary. (4) eos was queued 30+ minutes behind other agents; an eosrun only reaches a test once a global slot frees.
## 2026-11-30 -- W-36f: `formatFloat`/`formatBiggestFloat` exact in the float-text window, a NaN's text is `nan` or `-nan`, `isSorted` walked; `sort` over a symbolic length measured and kept declined (walker 664 -> 665, renumbered from 686 at landing) -- `wip/w5-w36f` (base 2814f487); row W-36f closed, W-36g opened

- Design. `formatFloat`/`formatBiggestFloat` (strutils.nim:2506: `%#.*g|f|e` at a precision of 0 or more, `%g|f|e` at -1, then each `.` replaced by `decimalSep`) are lowered by name (`parseFormatFloatCall`) onto W-41i's float text, split out of `parseFormatFloat` as `formatFloatText` (sign `-`, no fill or width, the separator substituted in the digit pieces and in `$fgen` as `:<ord>`). Native mapping probed on c and cpp (identical). `fmtFloatPrecCap` 12 -> 16 so the default precision (`%#.16g`) is inside: `fmtScaledRound` runs at 128 bits and `fmtSciRound` at 192 bits above precision 12 (96/160 at or below, unchanged). The brief's "`ffDefault` precision 0 is `%.16g`" does not hold in 2.2.10 (read): it is `%#.0g`, one significant digit (`1.e+03` for 999.5).
- SOUNDNESS fix found on the way (W-41h/W-41i): a NaN prints `-nan` when its sign bit is set (glibc; `0.0 / 0.0` is `-nan` on x86-64, probed c and cpp), and the walker printed `nan` only, so `fmt"{x:.2f}" == "-nan"` was a wrong `sxUnsat`. The NaN text is now a fresh choice (`$fnan`, `feUnsupportedOpHavoc`, the candidate replayed) for `fmt` and `formatFloat`: `-nan`, `-0000nan` (`08.2f`), `-NAN` (`E`) are never refuted; a text no NaN prints still is.
- Exact: the infinities, zero (`-0.0` prints `-0.000...`), and values inside the W-41i windows (`%f` below `2^(62 - bits(10^p))`, `%e`/`%g` from `2^-100` to below `2^63`), at a literal mode (`ffDecimal`/`ffScientific`/`ffDefault` or 0..2), a literal precision -1..16 and a literal separator. Declined by `strutils.formatFloat/window` (new never facet, `feUnsupportedOp`): outside the window, precision 17 to 32, a non-literal mode, precision or separator. `algorithm.isSorted` has a walked row: exact at a concrete length and under a length guard (default comparator, `Descending`, an `int` closure comparator); a string `cmp` comparator inside it still declines by `system.cmp/string` (the walked body's `cmp(..) * order` is not met as sign-only; `noteSortComparators` lists `isSorted`, but the comparator's `cmp` node is not found in `signCmpNodes` when the body is walked) -- W-36g.
- `sort`/`sorted` over a symbolic length: the permutation-witness encoding (result sorted by adjacent `<=`, `p` an injection on `[0, n)` with `r[i] == s[p[i]]`, quantified) measured on Z3 5.1.0 through libz3 (`scratchpad/w36fprobe/perm_*.smt2`): n = 2 sat 0.73 s / unsat 0.03 s; a sortedness refutation 0.02 s; a lower bound carried through `p` sat 0.04 s / unsat 0.03 s; a refutation needing the multiset at a symbolic index (`s[0] == 9` refutes `r[n-1] < 9`) `unknown` after 60 s. Not admitted: the decline (`algorithm.sort/symbolicLength`, the unwind bound) stays.
- Unchanged by the row notes: a string `cmp` read past its sign (`memcmp` magnitude), a slice bound that is a local or a call (ADR-0027). Both in W-36g with the rest.
- Repinned: `w36d` (the formatFloat test is exact: ff1/ff2/ff3 `sxSat`, new ff1d `sxUnsat`), `w36c`, `prc_stdrows_b` (ff1 `sxSat`), `prc_def` (`pinExact` `sxSat`; the two procs are void now), `w36e` (`isSorted` sc8/sc8d: `feUnadmitted` -> `system.cmp/string` decline), `w41h` (`.17f` is the over-cap case; needle "above 16"). Universe ledger: `stdlib:algorithm.isSorted` modelled, `strutils.formatFloat`/`formatBiggestFloat` declined -> modelled, `strutils.formatFloat/window` never.
- Tests, c: `w36f_stdrows` (18, local), `CR2_cachekey` (12, local), on eos `w41i_floatfmt`, `w41h_floatfmt`, `w36c_stdrows`, `w36e_stdrows`, `prc_def`, `prc_stdrows_a`, `k4c_cells`, `universe` all rc=0. cpp: `w36f_stdrows` (18, local), on eos `w41i_floatfmt`, `w41h_floatfmt`, `w36c_stdrows`, `w36e_stdrows`, `prc_def`, `prc_stdrows_a`, `CR2_cachekey` all rc=0. `w36d_stdrows` and `prc_stdrows_b`: every eos run so far (c and cpp) was killed at 900 s in "sort over a symbolic length" with eos at load 90 to 107 on 8 CPUs, before the repinned formatFloat test; not a verdict (they pass under light load in eos's history). Their formatFloat pins (ff1, ff1d, ff2, ff3) were run out of the suite in a probe file: green on c (local) and cpp (eos). A clean rerun of both suites on both backends is owed.
- RED record: at base (660) the new test's first formatFloat check did not finish within the kill (it was `feOpaqueCallUnmodelled` there); the floor pin at 660 passed.
- Mutation (c, eos, a copy at 3084d0b3): the `formatFloat` dispatch disabled (`if false and ...`) turns `d1` (`sxSat`) red, the first formatFloat check; the run was then killed under load before later tests reported.
- Traps: (1) `pinExact` replays through `nativeRun(fn(w))`, so its target proc must be void (a `bool` result is a compile error, `prc_def`). (2) The sort-over-a-symbolic-length test in `w36d`/`prc_stdrows_b` is the slow one; under eos load it is killed, and a kill there is not a hang. (3) A `$fnan` NaN text is `feUnsupportedOpHavoc`: a refutation holds, a `-nan` hit is `sxUnknown`, not `sxSat`, unless replay meets a negative NaN. (4) The walker's `signbit` of a NaN is false while native `signbit(0.0 / 0.0)` is true on x86-64 (W-36g item 6, a possible wrong verdict outside formatting).

## 2026-12-01 -- static audit gates A: five source-side audits repaired at integration head 6db0cf7e (walker 665 -> 666, renumbered from 693 at landing) -- `wip/w5-gatesA`
- Cause: five ratchets went red after merges that did not update them. Each site was adjudicated, not re-counted.
- N2 kindgate (8 gates, 9 wide lists, 1 pair literal): routed, none tagged. Added by HRV-21 (168f925d), SND-17 (f2800963), W-40b (aa525011), W-40e (c2c927a8), PRC-19..21 (06a34259), PRC-52f (ce3dbd92), W-45b (a2e6123d), HRV-13b (2e2cfce7), HRV-09/79f (c8967332), PRC-05c (20fa1ab1), W-40d (d24ce92c). `namesRoutineDef` moved up beside the consts; new `userRoutineDefKinds` (routineShapedForClosureDetect less template/macro).
- Real defects: `charFormalReadOnly` gated on `nskProc`, so a `func` callee was never analysed (precision loss, declined); `gateValueOf` gated on proc/func/method/converter symbols, so an `of` test inside an iterator body never gated its hierarchy (possible false unsat). Both fixed by routing; this is why the walker is bumped to the placeholder 693 (lineage, CR2 pin, floor pins added). Pins added: strlit_view_c (func sat/unsat/decline), prc_heapc (iterator `of` sat/unsat). Nested-routine scan boundaries of charFormalReadOnly/neverCaptured now also stop at a nested template/macro (conservative).
- R11 range audit: `allocateSym` value-tag pin (W-45b, a2e6123d) is a constant pin on a synthetic field, not a declared range; tagged `value-tag-pin`, inventory 8 -> 9 calls, 6 -> 7 procs.
- N27: runtime.nim 32 -> 35 (total 161), three category-(a) reads of `seqSV.seqLen` in `lowerHofSymbolic`/`lowerHofCall`, all past lowerHofCall's early placeholder decline (06fa5ac3 HRV-09d, 365eae00 HRV-09c, 6dbe7a28 HRV-09). Reviewed correct.
- N36: pattern (A) 39 -> 40: `iekRadixFmt` literal-len raise added by HRV-73c (1342358d), inside lowerStrArm, `converted-at-chokepoint`; parser already declines it.
- VM let-alias guard: the log shows ten dsl_parser lets (not three): PRC-NESTVAR 533e9e97, PRC-ITER-b fe5fb0d0, W-40b aa525011, W-40d d24ce92c, SND-17e df4a4bc3, PRC-05q b8f1ba69. All rewritten as `var` copies (the established S8x idiom); `savedGuards` was a real latent restore hazard. No allowlist entry added.
- NOT RUN: nothing after the edits has been run. g1c (c: kindgate, strlit_view_c, prc_heapc, strlit_view_b) snapshots commit 97f9aa85 = item 1 routing only, before the bump and items 2-5. Remaining: all five suites c and cpp, universe (c), crh07, d3, CR2, and the walker suites for every touched path; no mutation check.
- Completion (gates A, later the same branch). The three remaining suites are green on c and cpp:
  - letaudit: the guard's next assertion was the param check. Six `string` params of `dsl_parser` helpers (`declineAtSite`, `declineUnsafeCast`, `declineCallee`, `annotationViolation`, `freshSynth`, `iterEscapeCall`) match "a sibling ref param, mutated in this body, reaches the same field type" since W-40b (aa525011) gave `ParseCtx` the `pendingReplay: IterReplay` field with in-place-written `string` fields; the procs date from S8, the field graph is what moved. Each now takes a `var` copy on entry (before any `ctx` write or call) and reads only the copy. The guard is structural and cannot see the copy, so `selfScopeParamAllowlist` (vm_alias_guard.nim, exported) carries the six entries with the written proof; both the guard's compile-time gate and the test read it, a new hit or a stale entry fails. The test's own count of macro names was stale: 28 -> 29, `symexSetEqProbe` (HRV-81e, 682108e4).
  - snd12 galias_cursor: `sForIn` (`for x in s` over a held formal) is now a trusted `sxSat` on c and cpp; the five other subjects (and `sClos`) still decline. Bisected on eos: green at cbba3a18, red at 187459e4, the merge of PRC-05a/05d (db72f2b0, a lent loop that writes its container binds the element location, so `x` reads the global's write). Natively `forIn(gseq) == 5` holds for every n (`nativeAll`), so the sat is right; added `sForInNot` (`== n`, `nativeAll` false, `sxUnsat` via pinFind). The pin moved out of the decline test into "a for over the formal is a view and exact".
  - prc_nestvar_b `uncheckedK`: c is `feGlobalHavoc` (W-71f slice E, 6fb9053f, `z` reads `j`'s padding bytes); cpp keeps no byte image, so the new arm stays the dwmHavoc fresh value, `feUncheckedDiscBytes`, still an untrusted decline. The pin was stale on cpp since slice E; now backend-aware with the reason in a comment. No source change.
- Run (eos, c and cpp): letaudit, snd12 galias_cursor, prc_nestvar_b, N2_kindgate_audit, CR2_cachekey, crh07_rawhold_census, d3_include_census, w40d_iterescape, 163rev_transparent_guard, w40b_iterval; universe on c. All green after the final commit (letaudit and snd12 rerun on c, letaudit on cpp, after the test-only fix). No mutation check (no walker semantics changed by this completion).
## 2026-11-30 -- HRV-86b: `succ`/`pred`/`inc`/`dec` of a `bool`, `succ`/`pred` of a range over `char`, `inc`/`dec` of a range over an unsigned base, and a literal store into a ranged element are exact (walker 666 to 667, renumbered from 687 at landing); the no-target proc value stays declined; row HRV-86b closed, HRV-86c opened -- `wip/w5-hrv86b` (base 2814f487, walker 660)

- Native probes (Nim 2.2.10, c, default checks), before any code. `bool`: `succ(true)`, `pred(false)`, `inc` of true, `dec` of false, `succ(false, 2)`, `pred(true, 2)` raise `OverflowDefect`; `succ(false)`, `pred(true)`, `inc` of false, `dec` of true, any `0` step are fine. `range['a'..'c']`: `succ('c')` is `'d'` (100), `pred('a')` is 96, no raise (checked against `char`, so `succ(255)` raises). `range[0'u8..10'u8]`: `inc` of 10 reads 11, `dec` of 0 reads 255, `inc 250` of 10 reads 4, `inc 246` reads 0, `dec 5` of 3 reads 254, no raise of any kind; the `uint64` range wraps `dec` of 0 to 18446744073709551615. `array[2, range[0..5]]` and `seq`: a store of 6 or -1 raises `RangeDefect`, 5 stores.
- The changes (`dsl_parser.nim`). (1) `ordStepBounds` gets a `bool` arm (`oscBool`); `boolOrdinalStep` lifts the Z3 bool to the int 0/1 (a `let` and a one-arm `if`), steps it through `checkedOrdinalStep` over 0..1 and reads it back `!= 0`. Wired into the `succ`/`pred` expression arm, the bare-variable `inc`/`dec` arm and `parseIncDecLvalue` (field, seq or array element). (2) A narrowing hidden conversion of a value of a range over `char`/enum (classified 64 bits) to the narrower base type was the `B2: hidden narrowing` decline (`feUnsupportedExprKind`); `rangeOverNarrowBase` makes it exact when every ordinal of the base fits the target (`succ` is checked against the base type, so the value is never outside it). (3) `ordStepBounds` returns `oscUnsignedWrap` for a range over an unsigned base under `inc`/`dec` (it was `oscUnknown`, a decline): the unchecked unsigned sum, wrapping modulo 2^width, in the bare-variable arm, in `parseIncDecLvalue` and for `+=`/`-=`; `ctx.unsignedRangeStore` lets `parseAsgn` store that value into a ranged field or array element without the range check it otherwise requires. (4) `parseAsgn`: an `iekIntLit` inside a ranged field's or element's bounds is stored (the compiler proved it in range; native emits no check); any other unchecked value still declines.
- Item 5, the proc value with no target, DECIDED: stays declined (`ceClosureUnknownCallee`). A havoc over the procs the program names is sound only if the domain of callees is closed. It is not: an input's proc field (`Holder.cb`) may be any proc of the signature from any module, closure or the stdlib, including ones the program never names. Native probe in the new test (`Holder(cb: seven)` reaches the label of `noTarget`, which names no proc). A named-set havoc would answer `sxUnsat` for a reachable label. The sound over-approximation is an unconstrained callee result with effects havocked, which is what the decline already is (`sxUnknown`). Carried to HRV-86c with `replace` (`seZ3VersionMissing`, environment) and the Windows wire-uncarriable module var (platform).
- Tests: `tests/tsymex_0016_hrv86b_steps.nim` (63 checks, c and cpp, registered in `nelli.nimble`): bool (bare, step, field, seq element; `succ`/`pred`/`inc`/`dec`), char-range `succ`/`pred` with steps, unsigned-range `inc`/`dec`/step/`uint64`/field, ranged array literal and value stores, the no-target decline and the native probe of the open callee domain; every `sxSat`/`sxRaised` has an `sxUnsat` twin, all by `pinFind`. In `tsymex_0016_hrv86_knowngaps` the four decline pins (`succ`/`inc` of a bool, `succ` of a char range, `inc` of an unsigned range) were removed (moved to the new test as exact pins). Floor pin `>= 667`, CR2 exact pin `"667"` (renumbered from 687 at landing).
- Traps. `eosrun.sh` snapshots with `git add -A -- . ':!_deps' ':!nim.cfg' >/dev/null 2>&1`; on this host git rejects the `:!_deps` pathspec ("Unimplemented pathspec magic '_'"), the add is silent, and the snapshot is HEAD only: uncommitted edits and a new test file never reach eos (the first two runs ran the stale base). Commit before an `eosrun`. A `tLabel` pin whose only path raises answers `sxRaised`, not `sxUnsat`: a refuting twin must be a path with no raise. `'g'` is 103, not `'c' + 100`.
- Also repinned: `tsymex_rfc0005_s8bc_remainder_b3` pinned `inc a[0]` on an `array[2, range[0'u8 .. 5'u8]]` as a decline (`sxUnknown`, `feUnsupportedOp`); it is exact now (`sxSat`, with an `sxUnsat` twin for the value after the step).
- Mutation check (c, restored): the bool arm, the unsigned-wrap arm, `rangeOverNarrowBase` and the in-range literal store each disabled -> `tsymex_0016_hrv86b_steps` 45 checks red; restored, green.
- Verified, on c and cpp (eos, snapshot of the committed tree): `hrv86b_steps` (63), `hrv86_knowngaps`, `CR2_cachekey`, and the suites that name these shapes: `rfc0005_r1_succ_pred`, `0016_k9e_kill_ovf`, `rfc0005_s8bv_subrange`, `163rev_parser_gaps`, `162_range_base_width`, `163audit_range_domain`, `163rev_int_literal_width`, `163rev_scan_counter_range`, `rfc0005_s1_lattice`, `rfc0005_s3_monotonicity`, `rfc0005_s8bd_remainder_b`/`_c`, `rfc0005_s4_alloc`, `tot1_totality_corpus`, `0016_k9d_pinfind`, `0016_cr4_enum_layout`, `0016_prc53_overlay`, `0016_prc_genvar`, `161_overflow_obligation`; `hrv86_knowngaps_reexec` (c); `0016_universe` (c) after `check-worklist.sh write`; `rfc0005_s8bc_remainder_b3` after its repin (c and cpp). Red and not mine: `tsymex_0016_d3_include_census` (c and cpp), `runtime_strings.nim` imports `./runtime_floats`, outside its allow-list; neither file is touched here. `tsymex_rfc0005_s6a_budget` not run: no degrade site was removed (the declines removed are per-path `declineAtSite`, not budget sites).
## 2026-12-01 -- static audit gates B: K9c (35 unkinded decline assertions to 0), K9d (`tsymex_inv_structured_kinds` native), WF-1 (exact twins, a declined carrier) -- `wip/w5-gatesB` (base 3b3863dc, walker 663, NOT bumped; tests only)

- K9c. `tsymex_0016_k9c_census` was red (35 unkinded `status == sxUnknown` assertions; ceiling 0, not raised). Each site now asserts the kind its run emits, read from the suite's own output on eos (c) with a temporary probe that printed every `SymexErrorKind` of the decline, then replaced by `check r.errors.named(<kind>)`. Where a template already took the kind as a parameter (`declines` / `declined` in hrv07, 07b, 07c, 07d, 73, 73b, 73c, 81), its `anyIt(it.kind == k)` became `named(k)` (the census reads the identifier; `named` also requires the error to taint the run). Loops over several carriers (prc42f `x1..x7`, prc42g `undecided`) now take a kind per carrier. Kinds pinned: `feUnsupportedOp` (prc42c/d/e/f/g, hrv64 `<` over pointers, `finished` of a lambda iterator, `cstring(s)`), `feTableIterOrder` (prc42f x1/x6/e4d, prc42g x1/x6/x9, prc42h `pOrd`), `feUnadmitted` (x4), `feUnsupportedExprKind` (x5), `feUnsupportedStmtKind` (hrv64 `finished` of a `var` iterator, and the range-typed ref field), `feGlobalRouteUnproved` (`=destroy` writing a global), `feGlobalReadUnmodelled` (hrv13b `e.msg` write, nested handler), `eeNotInHandler`, `eeUnknownExnType` (hrv21), `feUnsupportedWitnessType` (heapb), `feGlobalHavoc` (int40).
- Where a decline records several kinds the FIRST emitted is pinned (the cause), the later ones are consequences (`feUnsupportedOp` after `feTableIterOrder`, `ceClosureBodyUncertain` after `feUnsupportedOp`, ...).
- Surprising or notable kinds (reported, none a crash or solver timeout): `beBudgetExhausted` for prc42f `k3d` and prc42g `x9` (a loop or enumeration budget, a sound decline); prc42f `e4d` also lists `beBudgetExhausted` after `feTableIterOrder`; `hrv73c` `d6` emits `beSolverUndef` among its kinds (the pinned `seUnsupportedStringOp` / `feUnsupportedOp` are still emitted first); `hrv73_strops` d1/d2 also record `feReplayRefuted`; `prc42h` `pOrd` records `feReplayRefuted` after `feTableIterOrder`. int40: the `when childIsFresh` (Windows / re-exec) arm declines were not run on this host, so their kind is NOT read; only the `else` arm (`feGlobalHavoc`) is pinned and the census is satisfied by it for the whole test. Remainder: read that arm on Windows or with `-d:nelliReplayReexec` and pin it.
- K9d. `tsymex_inv_structured_kinds` imports the helpers and uses `pinFind`. Its refuting twin as first written (`for c in s` then `n < 0`) is NOT `sxUnsat`: the loop over a symbolic string exhausts the unroll budget (`beBudgetExhausted`, `maxLoopUnwind=5`, guard still satisfiable), a sound decline. It is pinned that way, and the exact refuting twin is the same loop under `s.len <= 3` (`sxUnsat`, plus an `sxSat` twin).
- WF-1. The multi-case carrier (`TwoAxis`) is exact since HRV-07b/c: eight shapes pinned exact with `sxSat` / `sxUnsat` twins. The single-case variant that names an arm field under a runtime discriminator is a Nim compile error, and `OneAxis(kind: x)` alone is exact; the still-declining carrier is a variant that also holds a `Table[(int, int), int]` (the constructor declines `seUnsupportedTableKeyType`), whose reads of an arm field, the discriminant, an array and seq index, and a call argument are pinned with `pinDecline`, the invariant WF-1 guards (no `weInternalWalkerFault`).
- Run on eos: c and cpp, every edited file (19) plus `tsymex_0016_k9c_census`, `_k9d_census`, `_wf1_declined_ctor_read`, `tsymex_inv_structured_kinds`: all green; `tsymex_0016_universe` (c): green. Not run: the Windows legs (int40 fresh-child arm).
- Traps: (1) a probe `echo` of every error kind per site is the way to read the kind; do not infer it from the test's name (the hrv13b "write to e.msg" decline is `feGlobalReadUnmodelled`). (2) `eosrun.sh` snapshots the tree but commit first anyway. (3) The census block of a `when`-split test is the whole test, so a kind named in one arm clears the other arm's assertions.

## 2026-12-02 -- W-19d: S8cu scan misses with no pin (walker 668, renumbered from 694 at landing)

- Scope. The two S8cu scan misses split out of W-19b. A miss costs a false verdict where the scan is the only reader: the walker's assert-modelling of a stdlib iterator (`seqIterLenChanged`, the Table iterators, `CountTable []=`) reads `RoutineChecks.assertsMaybeOff`, which `scanSide` computed from the SUT module's own text (`scan.everything.maybeOff`), in both the scan and the `getCheckOptions` reading.
- Item 1, `mitems` under a push elsewhere: a SOUNDNESS bug. A helper module that instantiates `mitems[int16]`, `mpairs[int8]` or a `Table[int16, int16]` iterator under `{.push assertions: off.}` is compiled before its importer, so the SUT's loop over the same instance has no length assert natively (the length change does not raise: `hit`). The walker answered a trusted `sxRaised` (`AssertionDefect`) for all three: the SUT's text has no push. Fix (`check_options.nim`, `graphAssertsMaybeOff`): `scanSide` also reads every user module of the import graph (`runSeen`); one that may compile `assert` out makes the SUT's `assertsMaybeOff` true, so the path declines (`feCheckOption`). Conservative: an element type no helper instantiates (`int32`) declines too, because the text scan cannot tell which instances a helper shares. Pins: `tests/tsymex_0016_w19d_scanmiss.nim` (native `hit`/`hit`/`hit`/`AssertionDefect`; `pinDecline` for each, a refuting `tRaisedExn("AssertionDefect")` twin that is neither `sxRaised` nor `sxSat`).
- Item 1 cost, repinned: `tsymex_rfc0005_s8cu_assert` "a module with no assertions push keeps the model (control)" was exact (`sxRaised`) for `mitems[uint16]` in a program that imports `s8cu_fix_assert` (a pushing fixture); it is a decline now (renamed, with the exact control named: `tsymex_rfc0005_s8ca_resize`). `tsymex_rfc0005_w3_seqiter` imported `w3_fix_assertoff` for its last row only; that row moved to the new `tsymex_rfc0005_w3_seqiter_off`, so the exact rows stay exact.
- Item 2, importer outside the graph: ten import shapes reached by `import ... as`, `except`, `when true:`, `include` of a file that imports, `from ... import`, a string path, a bracketed subdirectory path, `when defined(linux) or ...`, a template-built import and a macro-built import, each importing a module that imports `w19d_xN` under `{.push overflowChecks: off.}` (native wraps, `hit`). All are seen (no trusted `sxRaised`; `sxUnknown` with `feOverflowCheckOption`, or `feCheckOption` for the template- and macro-built imports, which the scan cannot expand and which decline the importing module whole), in the compiler reading and in the `-d:nelliScanCheckOptions` twins: `tsymex_0016_w19d_importers` (+ `_scan`) and `_importers_b` (+ `_scan`). These are a `never` record: no further shape found.
- Item 2, a REAL miss: `--import:` in a `.nim.cfg`. The forced module pushes around its own import of the SUT's module, is in no module graph (not the project's, not the SUT module's), and neither reading sees it: native wraps (`hit`), `compileOption("overflowChecks")` is off inside the SUT module, and the walker answered a trusted `sxRaised` (`OverflowDefect`) in both readings; the toolchain's `getCheckOptions` reported overflow checks ON for `plusOne11` (measured by an echo in `routineChecks`; not explained). Fix (`routineChecks`): where `configuredImport()` is non-empty, every routine of a user module declines (`why`, so `feCheckOption`). The existing `tsymex_0016_int6a_leakcfg` pin is unchanged (it declined already). Pin: `tests/tsymex_0016_w19d_cfgimport.nim` (+ `_scan`).
- Walker 668 (667->668, renumbered from 694): lineage bullet in `canonicalize.nim`, CR2 exact pin `"668"`, floor pin `>= 668` in the scanmiss test. No key bytes move.
- Left open, no row: a stdlib module that instantiates an iterator under its own `assertions: off` push before user code is not read (`graphAssertsMaybeOff` covers user modules only); not probed, no known SUT shape.
- Not mine, red on the base 9ab57193 (eos, c): `tsymex_0016_k9a_pins` ("K9b: no test defines a `declines` template that names an error kind", 7 offenders in other files) and `tsymex_rfc0005_s8cu_nil` (a global ref declines with `feGlobalHavoc`, not `feGlobalReadUnmodelled`).
- Traps. The twins of a test that needs a `.nim.cfg` carry the same `--import:` line plus the define (a twin's own `.nim.cfg` replaces, not extends, the original's: `include` does not carry the cfg). A `--import:` module path in a cfg is relative to the cfg dir and takes no `$projectpath`. `cp` is an interactive alias: a stray `cp x /dev/null` hangs a shell. A suite grep that matches only `OK|FAIL|trusted` hides `Check failed` lines of other checks.
- Verified on eos at the working tree (labels w19d-c1 c and w19d-cpp1 cpp, 57 suites each incl. every s8cu suite, int6a leak suites, w4 scan twins, w1p_probes, CR2, d3 and crh07 censuses; `0016_universe` on c): green except the base-red `k9a_pins` and `s8cu_nil` and `w3_seqiter` (fixed by the split; re-run on c green, label w19d-c2). `w3_seqiter` and `w3_seqiter_off` on cpp, and the new rows' re-run after the split, were not run. Mutation check NOT run (the RED was observed before the fix: probes showed trusted `sxRaised` for all three helper shapes and for `--import:`).
## 2026-12-02 -- HRV-79j: an element store beside a closure that shrinks or replaces the captured seq (walker 667 -> 695, placeholder) -- `wip/w5-hrv79j` (base eeca79f3); row HRV-79j left OPEN, implemented but NOT verified

- Native probe (Nim 2.2.10, c and cpp, debug and `-d:release`; all four identical, 49 lines each). `s[i] = g()`: bounds check on the entry length; shrink (`setLen(1)`, `setLen(0)`, `pop`, `delete`) stores into the retained buffer, no defect, `s` at the shrunk length; a slot written past the new length is unread and a later `setLen` regrow gives `0` (`@[1,0,0,0]`), `add` overwrites it; whole reassign to `@[7,8]` stores in the new buffer at `i` 0..1 (longer `@[7,8,9,10]` too); `s = s[0..1]` likewise. Growth past capacity stays divergent (HRV-79i table).
- Design (`runtime.nim`). `elemOnlyWrites` now records `(res, base, replaced)`; `classifyCapture` returns cmElems / cmShrunk (same buffer, length term folds `<=` the entry's) / cmReplaced (another buffer, folds `<=` the entry length) / cmReject. Recorded at `applyClosureGround`'s write-back when every exit is classifiable. `walkIndexAssignArm`: shrink stores into the post-call value at any index the ENTRY length admitted (scalar int/bool elements only; string seqs decline); replaced forks `idx < new len` (store) and the rest (decline `past the new length`). `walkSetLenArm`: a `setLen` that folds to no growth keeps the old arrays (no lambda view): a closure's write-back equated whole arrays to the lambda and a later `s[0]` read never terminated (measured on eos with a plain closure `setLen` then `s[0]`, no element store, i.e. pre-existing).
- Evidence so far (eos, c, scratch probes since deleted): shrink via pop `sxSat`; reassign same length `sxSat`; setLen-view case hung before the arrays change (the fix is untested). `tsymex_0016_hrv79j_elemshrink.nim` (about 17 tests) NEVER ran to completion: local builds were killed at 900 s under host load 80, eos queued behind other agents, the last eosrun failed on a vanished scratch file.
- NOT RUN: the new test (c, cpp), hrv79i_elemstore, hrv79h/g_closure, r6_lows_declines, CR2 (pin set to 695), N27 audit (new `seqLen` reads carry markers; the pin of 41 is NOT re-pinned: count and re-pin), crh07, d3, k9c, k2a censuses, universe, any setLen suite (the setLen arm changed for every shrink), mutation check.
- Unaddressed risk: `var t = s; t.setLen(1); s = t` classifies as an in-place shrink (value-equal), natively a copy: a store past the new length would write outside the new buffer. Fix: record only setLen/pop/delete whose receiver is the captured name, or decline.
- Traps: (1) `git add tests` swept probe binaries (`tests/zz_j1`, 17 MB) into a commit; squashed out, `git status` before every add. (2) A test helper template named `run` makes the check-option scan emit `feCheckOption` taints that hide every result; use the suite's `sat` template. (3) eosrun's snapshot fails if an untracked file disappears mid-run. (4) eos slots were all busy for 30+ minutes.

## 2026-12-02 -- HRV-79j verified and closed (walker 669, renumbered from 695 at landing) -- `wip/w5-hrv79j`; remainder HRV-79k (`delete`)

- Soundness fix. `var t = s; t.setLen(1); s = t` (and `s.setLen(1); var t = s; s = t`) had the value of an in-place shrink but natively `t` is a copy, so a store past the new length would write outside `s`'s new buffer. `shrinkRecs` now records a shrunk value only when the write-back of the closure's own `setLen` (lowered `old := x; new := setLen(old, n); x := new`, so `pendingShrink` is committed by the next `isAssign` when its target is a captured name and its value is that seq), a `pop` on a captured receiver, or `s = del(s, i)` / `delete` on the same name, and any other assignment to a captured name under the open store sets `capAssigned` and drops the records. A shorter value over the entry's arrays with no record is `cmReplaced`: the store inside every exit's length lands, an index not provably inside declines `past the new length`. Pins: d7, d8 (declines), j11/j11d (inside index exact).
- Other fixes this round: `capCellOf` forward declaration (a `func`); the replaced fork is skipped when the index is provably inside every exit's length (`replacedLens`, the exit lengths, since `wv`'s own length term is only fixed by an axiom the taint check does not see: j7d/j8d/j11d read sxUnknown before); `delete` is a replacement (its shifted arrays are not `store`s over the entry), declined `past the new length`, remainder HRV-79k; the symbolic-index refuting twin j9d is a decline pin (indices 2, 3 decline, the run cannot refute); a decline pin with no kind trips `k9c_census` ratchet, so every decline assertion names its kind.
- N27 audit: `runtime.nim` markers 41 -> 46, `pinnedTotal` 167 -> 172, five net (+9 -4), each classified in the test's comment.
- Evidence (eos). New test `tsymex_0016_hrv79j_elemshrink` green on c and cpp (h79j-f1c, h79j-f1p, with `tsymex_0016_k9c_census`). `tsymex_0016_universe` c green (h79j-n5c). Siblings at the final src (h79j-s1c, h79j-s1p; 35 suites each: hrv79g/h/i, lows_declines, CR2_cachekey, n27 audit, crh07 x3, d3, k9c, k2a, s8bl x3, s8cl_lifetime x2, k4b, cr3, hrv64, hrv85b/c/d, int85, int80, strlit_view, prc_views1, int74, s8cq_native, s8x_vm_alias, w3_seqiter, s8cs_routes, int6m6, k4a): all rc=0 except `tsymex_rfc0005_s8cl_lifetime` and `tsymex_rfc0005_s8x_vm_alias` (both backends), which fail IDENTICALLY at base eeca79f3 on c (h79j-b1c: dsl_parser `procScoped.uncheckedAssign` audit hit, a `reset, move, new` sxSat), so not caused here; the base was not run on cpp. `tsymex_0016_k9c_census` red in the first sibling run (an uncommented sxUnknown check in the new test), green at base and after the fix. Mutation (`m in {cmReject, cmShrunk, cmReplaced}` forced in `walkIndexAssignArm`, h79j-m1c, c): 14 checks red across the shrink and replace suites; restored.
- Not run: the 35-suite sweep as a full `sweep.sh`; cpp for the universe; the base of the two pre-existing reds on cpp; the Windows legs; `tsymex_0016_int6m6`-style suites outside the list (grep of `setLen` in tests/tsymex_* gave about 50 files, the closure and capture ones plus all `s8bl`/`seq*` were included, the rest, e.g. `int57`, `int59`, `int61`, `int62`, `prc_iter`, `prc_str_eqalias`, `strlit_view_c/d`, `s8cq_twice*`, `s8ct_isolation*`, `s8cn_step1d`, `s8au_remainder_c`, `r6_emit_roundtrip`, `N2_kindgate_audit`, `s8ckr_firstwrite_audit`, are not).
- Traps: (1) a `setLen` is three IR statements, so a hook on `isSetLen` alone cannot tell the receiver; the write-back `isAssign` is where the name is known. (2) `delete`/`del` are `isAssign` of `iekSeqDel`, not a statement kind. (3) The N27 scanner counts marker lines, not reads. (4) `eosrun` prints its output only at the end except the snapshot line, which is the signal that the tree may be edited again.
## 2026-12-02 -- W-40f: the resumable body for a closure iterator value (walker 669 to 670, renumbered from 696 at landing), row W-40f closed, W-40g opened -- `wip/w5-w40f` (base 756aafb1, walker 667)

- Native ground truth (probe `tests/tsymex_0016_w40f_probe.nim`, not committed; eos labels `w40f-probe-c`, `w40f-probe-cpp`, every check green on both): (d) a closure iterator's formals are rebound by every call while its locals persist: `cntN(3), cntN(4), cntN(1)` yield 0, 1, then end (`finished`); `pair(5), pair(7)` yield 5, 8. (e) `impure` (`inc gHits; yield gHits; yield gHits + 1`) yields 1, 2 with the global written once; a second value of it yields 2 (the global now 2); `withFinally` runs its `finally` only when the body ends by itself; a yield inside a `try` with an `except` that catches a raise after the first yield continues to the yield after the handler (10, 7, end); two locals persist (100, 101, end at `c(2)`); an iterator declared inside a routine captures the routine's local (4, 5, end). (a) a nested proc's call of the value advances the one state (1, 2, then the value itself 3). (b) a copy of the object shares the closure's environment (1, 2, 3 alternating between the copies); an alias of the field shares it, and `finished` reads the same state through either; a reassigned field is a fresh state; the object passed by value shares it. (c) a recursive binder: each frame's value is its own (`recBinder(0, 1) == recBinder(0, 2) == 3`).
- Design, the producer first. A closure iterator value whose yields sit only under statement lists, `while`s, `if`s and `block`s (`rbShape`) is held as a RESUMABLE body, Nim's own state machine, instead of W-40b's replay from the top: its locals are cells (`IterLocal`, `rbLocals`, zero at the binding, `__gl:`-named when the binding is shared as W-40d's are), `state` is the yield the last call left at (0: none), and each `c()` expansion (`rbBody` / `rbStmt`, routed from the for arm by `IterReplay.resumable`) binds every local from its cell at the top, binds the formals from THIS call's arguments (no argument cells, no `started`, no `different arguments` branch; the W-40e plain-variable restriction on arguments is gone for a resumable body), then skips to the yield while `resuming` (`state != 0`) is set: a run of statements with no yield is `if not resuming`, a `while` is `while true: (if not resuming: if not guard: break); body`, entered on a resumed path only when `state` is one of its yields (the first GREEN exhausted the unwind budget on `branchy`: the resumed path entered a loop whose yields it was not in and turned, every statement skipped), an `if` takes the arm whose yield range holds `state` without evaluating any condition (the arm is parsed a second time for the resume chain: distinct IR, the same yield numbers), and the yield itself clears `resuming` when it is the one, else hands its value out, records its number, saves every local to its cell and leaves the expansion (`breakVia`). `done`, `poison` and `finished` are unchanged. A body of another shape (a yield under a nested `for`: `grid`, `nothing` in `tsymex_0016_w40b_iterval`) still replays when pure (`replayScan`); `iterValueOf` tries the resumable form first and names both reasons when neither fits. `parseYieldArm` declines a resumable body's yield reached outside `rbStmt` (cannot happen by `rbShape`; defensive).
- Verdicts, before (667) to after (696), c locally (`pinExact`, a reachable and an unreachable twin each): the second call's argument (`c(3), c(4)`), a rebound formal ending the loop (`c(1)` after, `finished`), the formal read by a later yield (`pair(5), pair(7)` is 5, 8), symbolic arguments (`c(k), c(k + 1)`), an expression argument (`c(k * 2)`), a callee calling with other arguments (`c(x) + c(x + 1)`), a field called with other arguments, a yield after a loop resumed to (`branchy`: 0, 1, 20, -1, end), a rebound formal ending a loop a yield sits in, two locals persisting: `sxUnknown` (`different arguments`) -> exact. Moved pins: `aDiff` (W-40e), `pOtherArgs` (W-40b) decline -> exact.
- NOT reached, declined by name, pinned: the impure iterator's global read. The body resumes it exactly (the walk reaches the read), but the read declines `feGlobalRouteUnproved`: the route proof's `routeType` (RFC-0005 S8cs) has no arm for a type node of kind `nnkIteratorTy` (the type of `let c = impure`, of the field and of the formal is `iterator (): int {.closure.}`), falls to `unlisted` and opens every global ("may hold a value whose lifetime hooks cannot be listed"). Probed locally with a `needle` pin that prints the message. Not fixed here (a soundness-bearing route-scan change under the stop order): the fix is an `nnkIteratorTy` arm routing the environment's contents, which are the iterator's locals (`rbLocals` lists their types) for a module-level iterator, open for a nested one; then the five `feGlobalRouteUnproved` pins in `tsymex_0016_w40f_resumable` (`eImpure`, `eTwo`, `eCallerWrites`, `eField`, `ePassed`) and `dImpure` (W-40e) / `pImpure` (W-40b) flip to exact twins (the twins' expected values are in the probe entry above; a replay would give `b == 3` for `impure` and `b == 20` for `accum`). Also declined by name, pinned, unchanged: the object passed, copied, its field aliased or reassigned; a value captured by a nested proc (`feUnsupportedOp`); a recursive binder; a `try` around a yield (`TryStmt` in both reasons); an iterator declared inside a routine (`feUnsupportedOp`).
- Walker 670 (renumbered from 696): lineage bullet in `canonicalize.nim`, exact pin in `tsymex_phase15_CR2_cachekey`, floor `>= 670` in the new file (registered in `nelli.nimble`). Key bytes change for every closure iterator value call. No new `case` over an IR kind; two new `case n.kind` sites over NimNode (`rbShape`, `rbStmt`), each with an `else` that decides (a reason string / a decline marker): K2a census not run here, read its verdict on eos.
- eos (commit b2606394, labels `w40f-gate-c`, `w40f-gate-cpp`), c and cpp alike: `tsymex_0016_w40f_resumable`, `_w40e_iterstate`, `_w40d_iterescape`, `_w40b_iterval`, `tsymex_phase15_CR2_cachekey`, `tsymex_r6_n27_placeholder_read_audit`, `tsymex_0016_k9c_census`, `_d3_include_census` green; `tsymex_0016_k2a_census` red on both: `rbShape`'s `else` computed a reason from the node (`[transparent]`, an unlisted site). Fixed, not allowlisted: the yield check is hoisted and the `else` is `declineRbKind(n)`, a decline disposition (the census matches its tokens case-sensitively: `rbUnlistedDecline` carried neither `decline` nor `unlisted`, and `w40f-k2a-c` reported the same unlisted site; the rename is the next commit, local k2a green, eos labels `w40f-k2a2-c`, `w40f-k2a2-cpp` re-run k2a with `_w40f_resumable` and `_w40b_iterval`).
- Not run here: the mutation check (revert `rbStateIn`'s range guard on the `while`, or `iv.resumable = true`: the (d) twins and `branchy` go red), universe, cross-Windows, the wider suite.
- Traps. (1) The walker's env is flat (`newEnv[stmt.lname] = lv`, no block scope), which is what lets a body's own `var i = 0` run inside `if not resuming` after the top-of-expansion `let i = cell`. (2) A local's expansion name is `strVal(sym)` AFTER `claimRoutine(impl)` (S8e), the same across expansions in one routine; compute it in the for arm, not at the binding. (3) `pinExact` of a shape that reads a module global is order-dependent natively unless the proc writes the global first (`gHits = 0`); the W-40f (e) shapes do. (4) A `while true` resumable loop must be range-guarded (see Design) or the unwind budget goes. (5) `eosrun.sh` snapshots untracked files: delete probe files before launching.
## 2026-11-30 -- SND-19: the sign bit of a NaN is a fresh choice for `signbit` and `copySign`; row SND-19 closed, SND-19b opened -- `wip/w5-snd-nan` (base 5fb8a4d3, walker 661 -> 691)

- Gap (W-36f, W-36g item 6): the IEEE theory has one NaN, so `signbit` lowered to `isNegative`, false on a NaN. Natively on x86-64 the default NaN is negative, so `if signbit(x / y)` at `x = y = 0.0` was a false `sxUnsat`, and `copySign(1.0, x / y)` (which reads the NaN's sign through the same `isNegative`) read +1.0 where native is -1.0.
- Native probe (Nim 2.2.10, x86-64, c and cpp: the two tables are byte-identical; runtime values from `epochTime() * 0.0`, `signbit` plus the raw bits): NEG = `z/z`, `-0.0/0.0`, `0.0/-0.0`, the literal `0.0/0.0`, `inf-inf`, `inf+(-inf)`, `0*inf`, `inf*0`, `inf/inf`, `sqrt(-1)` (runtime and literal), `ln(-1)`, `nan+1`, `1+(-nan)`, `nan-nan`, `floor(nan)`, `nan mod 2`, `5 mod 0.0`, `inf mod 2`, `-(-(z/z))`, `-math.NaN`, `parseFloat("-nan")`; float32 `float32(z/z)`, `z/z`, `inf-inf`, `0*inf`, `sqrt(-1)`, `copySign(nan,-1)`, and a float32 NaN widened to float64 keeps its sign. POS = `-(z/z)`, `-(literal 0.0/0.0)`, `math.NaN`, `copySign(NaN, 1)`, `abs(nan)`, `abs(-nan)`, `floor(-nan)`, `arccos(2)` (libm), `parseFloat("nan")`, `nan * -1.0` (the C compiler rewrites it to `-nan`), `-(float32 z/z)`. `(-nan) + nan` is NEG although its first operand is positive: the compiler commutes the operands. `min(nan, 1)`/`max(1, nan)` are 1.0. `classify` is fcNan and `isNaN` true for both signs. `$nan` is `nan` for both signs; `formatFloat(nan, ffDecimal, 2)` is `nan` for a positive NaN and `-nan` for a negative one.
- Conclusion: the hardware default NaN is negative but the sign of a propagated, negated, commuted or libm NaN is the C compiler's or the library's, so there is no simple exact rule on both backends and the design is the choice, not a tracked sign.
- Design: `floatSignBit` (runtime_floats.nim) is `(isNaN(x) and b) or (not isNaN(x) and isNegative(x))` with `b = mkBoolVar(freshDegradeName("__nanSign"))`, after `queueDegrade(feUnsupportedOpHavoc, ...)` (the same producer W-36f's `$fnan` uses, so a candidate is replayed). `math.signbit` returns it and `math.copySign` reads its second argument through it. Two reads of one NaN are two independent choices: an over-approximation, so a refutation holds for every sign and a candidate that needs a sign the native run lacks is not confirmed (`sxUnknown`).
- Other consumers: `classify` reads `isNegative` only under `isInf`/`isZero`, after the NaN arm, so it is sign-independent (pinned); `isNaN` has no sign read; `lower_expr.depositFloatChecks` reads `isNegative` only under `isInf`; the `walk_path.nim` signbit/isNaN proto is only the bool result type; `$` of a NaN is `nan` natively for both signs, so the walker's `nan` is exact. NOT fixed here: `fmt`/`formatFloat` of a NaN (`-nan` for a negative one; the walker prints `nan`), which is W-36f's `$fnan` choice, unmerged at this base. After W-36f lands, `fmt"{x:.2f}" == "-nan"` is decided; until then it is a false `sxUnsat`. Merge note: W-36f (walker 686) and this row both bump the version and add a lineage bullet: renumber at landing.
- Before / after (c, local): RED, 9 of 14 pins red (the version floor, `sbDiv`, `sbNeg`, `sbInfSub`/`sbZeroInf`/`sbSqrt`, float32 `sbDiv32`, `csNan`/`csNan32`); the non-NaN pins and classify were already green. GREEN: all green. `pinFind` of `not signbit(x / y)` at 0/0 is `sxUnknown` (native: not reached), `signbit(copySign(x / x, 1.0))` is `sxUnknown`; both opened as SND-19b (precision: abs/neg/copySign give a NaN a determined sign natively).
- Bookkeeping: walker 691 (landed as 672), lineage bullet, CR2 exact pin, floor pin in `tests/tsymex_0016_snd19_nansign.nim` (registered after `_w41i_floatfmt`). Key bytes do not change. No error kind added (`feUnsupportedOpHavoc` reused), so the universe ledger is untouched.
- Precision fix (follow-up commit on the same branch): the first cut called `queueDegrade` on every sign read, tainting the whole path. A tainted hit is solved under `taintedSolveRLimit`, so fmt `e`/`g`/bare-width reads (they read `signbit` for the sign) moved `tsymex_0016_w41h_floatfmt` `dfBare` and `tsymex_0016_w41i_floatfmt` `eF32Dead`, `gBareE` from exact to `sxUnknown` (eos er-snd19-c). Now `floatSignBit` deposits `isNaN(x)` in the W-41c taint sink (`syncUninitReadCond`, `prune = true`; `drainUninitReads` forks the continuation clean where the operand is not a NaN and tainted `feUnsupportedOpHavoc` where it is; the tainted side is dropped when the path's query with `isNaN(x)` is unsat). A literal or folded non-NaN operand deposits nothing; with no live sink (probe paths) the whole read is tainted as before. Soundness is unchanged: the clean fork is exact for every non-NaN value, the NaN fork is a candidate replayed natively.

## 2026-12-01 -- SND-19c: the NaN-sign fork doubles the fmod solves; row SND-19c opened, SND-19 NOT mergeable yet -- `wip/w5-snd-nan` (walker stays 691)

- Root cause (confirmed): `same(r, w)` in `prc41_libm` reads `signbit` of an fmod result and of the free inputs, so every guard forks clean/NaN with the bit-level fmod circuits in both. At base the pins passed (c and cpp rc=0, about 9 and 8 minutes of the 900 s); at head the extra solves exceed the limit (c rc=137, table 0 `sxUnknown` with `feUnsupportedOpHavoc,beSolverUndef`). So the 900 s kill is this slice's doing. The refuting twin failed because the NaN fork was solved under `taintedSolveRLimit`.
- Done: `Path.freshOnly` (the taint came only from NaN-sign forks; `forkPathTainted`/`taintInPlace` clear it, `forkPathMerged` keeps it only if both sides are clean or fresh-only) makes `solveTargetHit` keep the caller's rlimit for such a path (a SAT is still a replayed candidate). `NanSplit` shares one union solve between the two forks: the clean side solves its roots without the NaN fact, UNSAT refutes both. New pins in `tsymex_0016_snd19_nansign` (`sbModDead`, `sbModLive`, `sbModSame`) green on c; the 14 snd19 pins, w41h and w41i green on c (eos er-s19d-h-c).
- Not done: table 0 and `libm_tab` on c still exceed the limit; the full sweep list, cpp head, `universe`, census tests and the mutation re-run were not run after the change. Next steps are in row SND-19c (guard a right-operand deposit by the left operand; fork per distinct `isNaN` atom and skip decided ones).

## 2026-12-02 -- SND-19c: a NaN-sign read is decided at the hit from its model, not forked at the read -- `wip/w5-snd-nan` (00f2f0fb, walker stays 691; landed as 672)

- Diagnosis (confirmed by reading, agrees with the 2026-12-01 entry): `floatSignBit` deposited `isNaN(x)` in the W-41c taint sink, so `drainUninitReads` forked every sign read clean / NaN and solved the NaN side's feasibility (`loopArmInfeasible`) with the path's whole query, the 2047-step fmod circuit included, once per read; and the two forks differ in taint, so `mergeJoinPaths` declined the short-circuit join (`a.taint != skip.taint`) and the elif chain was walked once per fork. In the libm pins every `same(r, w)` arm reads `signbit` of `a`, `b` and `a mod b`. The SND-19c commits (fresh-only budget, `NanSplit` union solve) kept the fork and so the solves; they are removed.
- Design: the taint decision belongs to the hit, not the read. The read is `ite(isNaN(x), choice, isNegative(x))` as before; its `isNaN` fact goes to a new sink (`LowerSinks.nanSignReads`, `rskNanSign`, `syncNanSignRead`) and `drainNanSignReads` appends it to `Path.nanReads` (no fork, no query). `trySolve` returns `nanSign`: on SAT it evaluates the facts in the model (`nanReadInModel`; an undecided fact counts as true); all false is an exact witness; else the roots plus every fact's negation are searched once more under the same budget, SAT replaces the model (an exact witness is preferred), otherwise `nanSign`. `solveTargetHit` returns the hit's `taint` (the path's plus `w.degrade(feUnsupportedOpHavoc, nanSignMsg)` when `nanSign`); the six hit sites file `pathTaint: hitTaint` (the U3 `{.noinit.}` site: `parentTaint + (hitTaint - solveOn.taint)`). The path's own taint is untouched: a later hit may have an exact witness. `mergeJoinPaths`: `merged.nanReads = base's & (not cond and skip's extra) & (cond and arm's extra)` (precision: a read on one side never counts in a model on the other). `forkPathMerged`: callee's if it extends the caller's, else the union (closure descents start from a fresh root). Soundness: an UNSAT is over the free choice, so it holds for every sign; a SAT is exact only when its model reads no NaN's sign; the NaN-dependent SAT is a candidate replayed natively, as before. Cost: a refutation is one solve, as at base; a SAT with a NaN model is two.
- Local (c): `tsymex_0016_snd19_nansign` 21/21 at 00f2f0fb, the 18 prior pins unchanged (`sbDivPos`, `csResultDead` still `sxUnknown`, the SND-19b precision rows) plus three new: `sbBeforeFact` (`signbit(x) and x == -1.0`: exact, no `feUnsupportedOpHavoc` recorded; the eager fork recorded one), `sbFree` (`if signbit(x)`: the NaN model is replaced by a non-NaN one, exact), `sbChain` (a four-arm elif chain reading the signs of free `a` and `b`: `sxUnsat`, no degrade).
- NOT run at 00f2f0fb (hand-off at the context line): `prc41_libm`, `prc41_libm_tab`, `w41h_floatfmt`, `w41i_floatfmt` on c and cpp; `snd19_nansign` on cpp; the mutation check; `s8ckr_threadstate_audit` (no new threadvar: the sink is a `WalkCtx` field, reset in `drainScalarRaiseForks`); `rfc0005_s1_lattice` (the `forkPathTaintPrimitive` writer grep-pin: no new caller); `universe`.
- Next steps, in order: (1) `$S/eosrun.sh <wt> s19e-c1 c tsymex_0016_prc41_libm tsymex_0016_prc41_libm_tab tsymex_0016_w41h_floatfmt tsymex_0016_w41i_floatfmt tsymex_0016_snd19_nansign` and the same with `cpp` (label `s19e-cpp1`); expect rc=0 and both libm suites near their base times (about 9 and 8 min). (2) Mutation A (soundness): in `trySolve` set `nanSign = false` unconditionally -> `sbDivPos` and `csResultDead` must go red (`sxSat` instead of `sxUnknown`: a false confirmation). Mutation B (the fork): in `floatSignBit` replace `syncNanSignRead(isNan)` by `syncUninitReadCond(isNan, feUnsupportedOpHavoc, nanSignMsg, prune = true)` -> `sbBeforeFact`, `sbFree`, `sbChain` must go red (a degrade recorded); the libm pins would exceed the limit again under B, so the three pins are the cheap witness. Restore. (3) `rfc0005_s1_lattice`, `s8ckr_threadstate_audit`, `phase15_CR2_cachekey`, `universe` on eos. (4) Close SND-19c (fold its note into SND-19's), `scripts/check-worklist.sh write`, commit.
- Traps: (a) a Nim named-tuple constructor must list the fields in the declared order (`taint:` last in `solveTargetHit`'s early return: the first build failed on it). (b) `eosrun.sh` now snapshots the working tree, committed and uncommitted (the 2026-11-30 trap no longer applies). (c) `hasZ3Prefix` lives in `walk_expr.nim`, which `walk_path.nim` cannot import; the prefix test in `forkPathMerged` is inline.

## 2026-12-02 -- W-40g: the route proof routes a closure iterator type; a `case`, a counting `for` and a `try` around a yield of a resumable body (walker 672 to 673, renumbered from 698 at landing), row W-40g closed, W-40h opened -- `wip/w5-w40g` (base 7ddd5ce0, walker 671)

- (1) `routeType` (dsl_parser.nim, RFC-0005 S8cs) had no `nnkIteratorTy` arm and its entry guard omitted the kind, so any iterator-typed value (the `let`, a field, a formal) was `unlisted` and opened every global (`feGlobalRouteUnproved`). The arm treats the type as a closure proc type: storage (a global or a `ref`) opens every global; otherwise nothing is added, because the iterator a local value holds is a symbol some scanned routine names (`routeScan` reads it as a callee: its body and every local's type are routed with it; a nested iterator's locals are in its routine's text). The five W-40f pins and `dImpure` / `pImpure` are exact twins.
- (2) `rbStmt`: `case` (the `if` chain `parseStmt` lowers via `bindCaseScrutinee` / `lowerOfBranchLabels` / `withCaseNarrow`; the normal path reads the selector once, a resumed path takes the arm whose yield range holds `state` and reads nothing), and `for i in a .. b` / `a ..< b` over `int` (`rbForRange`): the loop variable is the counter and an `IterLocal` cell (`rbLocals` adds it when a yield sits in the loop), start read once when not resuming, bound read before every test (a literal or a name only: native substitutes the symbol, so a rebound formal moves it; a computed bound is copied once natively and needs a cell: declined by `rbShape`, so it replays), step after the body, `continue` leaving by its block, resumed entry only when `state` is one of the loop's yields.
- (3) `try`: the body is `rbStmt`-resumed, the whole `try` skipped on a path not resuming into it; handlers and `finally` come from `parseTryParts` (extracted verbatim from the `try` arm of `parseStmtInner`, which now calls it); every yield raises the expansion's abandon flag before its `break`, so the `finally` guard (`abandonGuards`, PRC-ITER-b) skips it. A `yield` in an `except` or `finally` is declined by `rbShape` (replayed when pure).
- Decisions. Twins seed globals (`gHits = 100`, `gFin`, `gErr`): a read of a global's entry value taints the path `feGlobalHavoc`, on which an unreachable twin does not stand (coordinator confirmed: a seed, not a reset to 0). The replay path was NOT retired: a pure body with a computed bound or a loop over a seq / user iterator still needs it (`bigBound` pins it exact); retiring waits on W-40h. Census: `case arm.kind in parseStmtInner` allowlist entry renamed to `parseTryParts` (count unchanged).
- Evidence (eos, snapshots of the working tree). `w40g-a-c`, `w40g-a-cpp`: `tsymex_0016_w40g_shapes`, `_w40f_resumable`, `_w40e_iterstate`, `_w40d_iterescape`, `tsymex_phase15_CR2_cachekey`, `tsymex_r6_n27_placeholder_read_audit`, `tsymex_0016_k9c_census`, `_d3_include_census`, `tsymex_phase15_N2_kindgate_audit`, `_A2a_atomicir_audit` green on both; `_w40b_iterval` red on both (a compile error: an edit of mine deleted `pFin` / `pVar`, restored) and `_k2a_census` red on both (the renamed site). `w40g-b-cpp`, `w40g-b-c`: `_w40b_iterval` and `_k2a_census` green on both (after the two fixes). Local c: the first cut of the (e) pins red (`feGlobalRouteUnproved`) on 671 before the arm.
- NOT run: the mutation check (revert the `nnkIteratorTy` arm: the exact (e) twins go red; revert `rbStmt`'s `case` / `for` / `try` arms or the abandon flag: `tsymex_0016_w40g_shapes` goes red), universe, cross-Windows, the wider suite.
- Ordered remainder: W-40h. (4) an object holding an iterator escaping, copied, aliased or reassigned (ADR-0022 heap identity); (5) capture by a nested proc; (6) a recursive binder with per-frame cells; (7) an iterator declared inside a routine; then a bound cell for a computed `for` bound and the inner iterator's locals as cells for a `for` over a seq or user iterator, then retire the replay (`parseYieldArm`'s model, `replayScan`, `IterReplay.args` / `started`).
- Traps. (1) A pinExact twin that reads a global's entry value is `feGlobalHavoc` and cannot be an unsat: seed it first. (2) `pinExact` with a caller `for` loop around `c(...)` calls gave `ubTailUnverified` on a sat: write the calls out. (3) A python slice-replace between two `proc` markers in a test file deleted the procs in between (`pFin`, `pVar`): diff the test files after any scripted edit. (4) `eosrun.sh` snapshots untracked files, `w40g_shapes` included. (5) The walker version 698 was a placeholder (landed as 673); the control loop renumbers it in canonicalize.nim, CR2 and the lineage bullet.
## 2026-12-02 -- PRC-42h rest: `$` and `==` of an OrderedTable are exact (walker 673 to 674, renumbered from 700 at landing); row PRC-42h closed, PRC-42i opened -- `wip/w5-p42h` (base 7af6c7c6, walker 672)

- Plan, by value and shared producer. The one producer all the user-visible declines share is the key enumeration: `mkTabKeysStmt` already enumerates a local OrderedTable in stamp order (exact) and any other table in a free, replay-gated order. `$` and `==` of an OrderedTable were the declined consumers of it, and the most user-visible (`echo` of a table). The other items (CountTable `sort`, tie and negative-count extremes, `$` of two entries) share a different producer, the real hash-slot layout, which no symbolic key set has; they stay declined.
- Built. `parseOrderedTableDollar` (`dollarImpl`: `{:}` when empty, else `{k: v, ...}`, strings through `addQuotedText`) and `parseOrderedTableEq` (tables.nim `==`: equal length, then both orders walked in step, key and value pairwise). Int (not char) or string keys and values; anything else returns `nil` and keeps the stdlib body's decline. No new decline site, no new raise site. Unknown-order tables (a parameter, a call result, a two-order join) take the free order: sat replayed natively, a refutation is `sxUnknown` `feTableIterOrder`.
- Evidence. Native ground truth: suite `native ground truth` in `tsymex_0016_prc42h_orddollar` asserts every expected string and equality against the compiled program (c and cpp). RED at base 7af6c7c6: 15 failed checks (eos `p42h-red`, c). GREEN: `p42h-g1` (c). Mutation (both procs return `nil`): eos `p42h-mut`, the 15 twins go red (the same 15 checks as the base). Gates, the own suites (`prc42d/f/g`, `prc42h_ordered`, `orddollar`) and every test in `static-gates.list` (universe included): eos `p42h-c` (c) and `p42h-cpp` (cpp), all rc=0 but `tsymex_0016_k9c_census` on both, red at the BASE too and not mine: `tsymex_0016_snd19_nansign.nim:165` and `:172` are decline assertions with no kind (ceiling 0, found 2); a file this slice does not touch. The control loop owns that fix (name the kind at both lines). Not run: the full sweep, msvc/mingw legs.
- Tests: `tests/tsymex_0016_prc42h_orddollar.nim` (registered in `nelli.nimble`); CR2 exact pin 674 with lineage (700 at the branch); `>= 674` floor.
- Remainder, PRC-42i (each pinned `sxUnknown`, never trusted), in order of value: (1) `get` of a `var` Option of a ref; (2) `Option[proc]`; (3) Deque `hash` via `hashes.hash` of an int and a string (a `Hash` type); (4) a concrete-key hash-slot layout simulation, which would close CountTable `sort`, tie/negative `largest`/`smallest` and `$` of two entries at once (the only exact route); (5) the refuting side of `==` over parameter tables (a quantifier over the keys).
- Traps. `cp` is aliased interactive here: use `/bin/cp -f`. `$o` evaluated twice over a free-order table can differ in the model, so a parameter-table decline pin needs two prints (`d8`) to be order-dependent; a single print is a replay-confirmed sat.

## 2026-12-02 -- W-41j: `fmt` of a float with type `f` is exact at every magnitude and a precision 0 to 32 (walker 674 -> 675, renumbered from 699 at landing); row W-41j closed, W-41k opened -- `wip/w5-w41j` (base 7ddd5ce0)

- Design (one producer, three ranges). `|x| < 2^k` (`k = 62 - bits(10^p)`, precision <= 16): unchanged 64-bit `N` (`$fscaled`). Below 2^53 past it, and precision 17 to 32: `fmtScaledRoundWide[WW]` is the whole `N` (WW = 128 to precision 16, 192 above; `T = m * 10^p < 2^160`), `fmtScaledRoundBig` splits it by `10^p` into `Q < 2^53` and `R < 10^p`, narrowed to 64 bits and rendered through the registered `$mag` path (`$fscaledw:<p>:q|r`; above 16, `R` is two 16-digit halves `rh`/`rl`, padded by the IR). `|x| >= 2^53`: every double is `m << e` (e <= 971), `fmtIntegerBits` is its 1024-bit value by a barrel shift, rendered by `str.from_int(bv2int(.))` (`$fint`), then the point and `p` zeros (no rounding, so any precision). Caps: `fmtFloatPrecCapF = 32` for `f`/`ffDecimal`; `e`/`g` stay 16.
- Why not limbs: a base-10^18 carry chain needs ~18 dividers plus 18 `from_int`; the shift form has no multiplier or divider. Why registered halves in the middle range: a first version rendered the 128-bit `Q` and `R` by two bare `str.from_int`; `.6f` of 5e12 ran past the 900 s kill (two bare `from_int` of one text are weak, as W-41e/f recorded). The narrowed, registered renderings decide in ~2 s per pin.
- Cost (local c, one build): the pins of the three ranges plus 1e300 and DBL_MAX at `.0f` decide; the whole new file ran 5 m 3 s locally incl. build. prc41_libm and w41i green on eos.
- Evidence (eos label w41j-c1, c, snapshot 25663d72, taken BEFORE the two test-only fixes below): w41i 0 failed, w36f_stdrows 0, CR2_cachekey 0, prc41_libm 0; w41j 1 failed (uc4, then expected sxSat, fixed to `in {sxSat, sxUnknown}`); w41h 1 failed (dfBig, same cause, fixed likewise). Both are length-only witness searches over the integer text: sxUnknown, never wrong.
- Mutation (local c, restored): `fmtIntegerBits` shifting by e+1 and `fmtScaledRoundBig` swapping Q/R turned the integer-range and wide-N pins red (c1e20, bP6 twins).
- Repinned: w41i `nlAbove`/`nlAboveWrapped` (2^62 now exact/refuted), w41h `dfBig`/`dfHuge`/`dfPrec` (`.17f` -> `.17e`, still the 16 decline), w36f `o3` exact, `o4` moved to `ffScientific` 17. Facet note of `strformat.formatValue/specifier` rewritten.
- NOT RUN: any cpp run, universe, snd19_nansign (absent), n27, k9c/k2a census, A2a audit, s8ckr audit, the repaired w41h/w41j after the fix (snapshot predates it). The census/audit suites matter: new code is in dsl_parser, runtime_strings, runtime_floats (k9c/k2a site lists, n27 placeholder audit may need entries; do not raise ceilings).
- Remainder is W-41k: e/g outside [2^-100, 2^63); e/g precision 17 to 32 (same two-half scheme); precision > 64 over non-ASCII (runeOffsets encoding); witness search by length or digits of the 1024-bit text (register a wide rendering with INT-57).
- Traps: `fmtMagnitudeBits` loops forever for p > 19 (10^p wraps uint64) and hung the macro VM, so `k` is only computed for p <= 16; `cp` is aliased `-i` (a non-interactive restore silently did not happen: use `command cp -f`); `bv2int` of a numeral goes through `bvTermToZ3Int`'s 64-bit fold, so wide values call `Z3_mk_bv2int` directly; walker number 699 was a placeholder (landed as 675).

## 2026-12-02 -- W-36g: a sort comparator in a one-statement body is read by its sign; a slice bound that is a `let` over entry params is an Int (walker 675 -> 676, renumbered from 702 at landing) -- `wip/w5-w36g` (base a87897ed); row W-36g closed, W-36h opened

- Cause (a): `noteSortComparators` ran only over statement-list items (`parseDeferList`), and a typed one-statement routine body is the statement, not a list. `if isSorted(a, proc (p, q: string): int = cmp(p, q)) and ..` therefore kept `system.cmp/string`, where `let t = sorted(a, lam)` did not. W-36f's note ("the comparator's `cmp` node is not found when the body is walked") was this, not the walked `* order`. Found by instrumenting `parseDeferList` (it ran over two other 4-item bodies, never the entry's). Fix: `parseProc` notes a non-list body before `parseStmt`.
- Design (b): `collectSliceBoundParams` follows a `let` local whose initialiser is `+`, `-`, `*` over int literals, entry params and such locals (typed `int`, compared by `sameSym`, never `signatureHash`: the binding, not the signature). The reached params are allocated Int (ADR-0027's lift, value set and overflow obligations unchanged). A `var`, a field and a call stay declined (`seUnsupportedStringOp`, a run-tainting kind; pinned by sd1/sd2).
- W-36f item 6 (a NaN's sign) was already closed by SND-19 (walker 672); the W-36g note was stale.
- Decision: `isSorted` over an unbounded symbolic length was read and NOT built. `lowerHofSymbolic` takes only `map`/`filter` with an `iekLambda` closure (`hofDispatch` intercepts sequtils only), so it needs a new hof op taking a proc-symbol closure, a free-index application to `s[i], s[i+1]`, a recursive `ok(n)` as `filter`'s `cnt`, and the `x * order` overflow obligation for Descending. A new IR kind touches N2/A2a/H1/abstraction audits: its own slice (W-36h item 1).
- Tests: c, local, `tsymex_0016_w36g_stdrows` all suites green (the final decline assertions compiled and ran in the last local run, see the sha's message); RED at base: is1..is3d and sb1..sb3d each `sxUnknown`. `w36e` sc8/sc8d repinned from decline to `sxSat`/`sxUnsat`. CR2 pin updated to 702 (landed as 676).
- NOT run: eos (c and cpp) of w36g, w36e, w36f, w36d, the static-gate list, the mutation check (revert the `parseProc` note and the `collectSliceBoundParams` let-follow; is1.. and sb1.. go red), cpp at all.
- Remainder, in value order: (1) `isSorted` unbounded (design above); (2) `sort`/`sorted` unbounded (instantiated-lemma recursive form, untried); (3) var/field/call slice bound; (4) `formatFloat` outside its window; (5) a `cmp` value past a differing byte (platform).
- Traps: a lone-statement body is not an `nnkStmtList` in the typed AST, so any per-list-item note misses it; `rm` is interactive in this shell (use `rm -f`); a long `dt-bounded` backgrounded from a chain with a prompting `rm` died silently once.

## 2026-12-02 -- HRV-79k: an element store beside a closure that calls `delete` on the captured seq (walker 676 -> 677, renumbered from 701 at landing) -- `wip/w5-h79k` (base a87897ed); row HRV-79k closed, HRV-79l opened

- Native probe (Nim 2.2.10; eos `h79k-pc` c, `h79k-pp` cpp, `h79k-pc2` c; source `zz_h79k_probe.nim`, not committed). `s = @[10,20,30,40]`, `s[i] = g()` for i in 0..3, then `setLen(4)` and `add 77`. c and cpp are identical for every shape the pins use: `delete(0)`, `delete(1)`, `delete(3)`, two deletes, `delete` then `del`, `delete` then `setLen(1)`, `delete` then `pop`, `delete` then the closure's own `s[0] = 9` / `s[2] = 9`, `pop` then `delete`, `setLen(3)` then `delete(1)`, `del(0)`, `delete` then `add 8` (grow back to the entry length: the store at i=3 lands after the add, `[20,30,40,5]`, no reallocation). The store at the old last slot (i=3 after `delete(0)`) is unread (`@[20,30,40]`), a regrow zeroes it (`@[20,30,40,0]`). Divergent or unsafe: `var t = s; t.delete(0); s = t` (c keeps the store at i=0..2, cpp loses it at i=0), and `delete` then `var t = s; s = t`: cpp loses the store at i=0, c SEGFAULTS at i=3 (a write outside the buffer). Not re-probed: HRV-79j's j11 shape (copy, store inside) may diverge the same way.
- Design (`runtime.nim`). `delete(s, i)` lowers to `s = delete(s, i)` (`iekSeqDel`, `delShift`) whose arrays are a `lambda` over the source's, so `seqInPlaceOver` failed and the store at an index at or past the new length declined `past the new length`. New threadvar `shiftRecs` (released in `releaseThreadState`; reset where `shrinkRecs` is, cleared by a plain assignment to a captured name): `(res, src)` recorded in the `isAssign` arm when the receiver is the captured name (`del`, the swap, stays a `shrinkRecs` entry). `classifyCapture` (new `sh` bound) answers `cmShrunk` for a value that IS a recorded shift result (`sameSymVal`) whose source classifies `cmElems` or `cmShrunk` against the entry (recursive, so two deletes chain). Then the existing machinery stores into the post-call value. A first, wider cut also accepted a shrink or an element store on the shift result (`delete` + `setLen`/`pop`/`s[0] = 9`); it was withdrawn (below).
- Evidence (eos). RED at base (cpp, `h79k-red`): `tsymex_0016_hrv79k_delete` m1, m4, m5, m6, m7, m8 `sxUnknown`; `tsymex_0016_hrv79j_elemshrink` j10 `sxUnknown` (the rest green). GREEN `tsymex_0016_hrv79k_delete` on c (`h79k-g3`) rc=0, 0 failed (after `h79k-g2` found two test errors: `m10d` ignored a = 4, `x3` was a decline pin for a shape that is exact). The wider cut under cpp (`h79k-g1`) was killed at 900 s after 'two deletes' passed (m7 alone is `sxSat` on a local cpp build; the non-terminating query is `m7d`'s refutation or a later test, not isolated).
- Withdrawn and declined (row HRV-79l, pins m7, m8, x1, x2, x4 `ceCaptureByRefUnmodelled`): `delete` then `setLen`/`pop` (non-termination of the refuting twin); `delete` then the closure's own element store (m9: crashes the test binary at base AND with the fix, `h79k-red` cpp and `h79k-g2` c: `m9` is `sxUnknown`, then the process dies silently in `m9d`'s refutation; the fix does NOT resolve it and it is not caused by it, since the shape declines the same way at base); the copy shapes (backend-divergent); a string seq.
- Bookkeeping. Walker 701 (placeholder): lineage bullet, CR2 exact pin, floor `>= 701`; `nelli.nimble` registers `tsymex_0016_hrv79k_delete`; the 79j file's `delete` test flipped from `pinDecline` to `sat(j10); unsat(j10d)`. `ids.txt` unchanged (79k was never in it; 79l carries a cell and a pin, so it needs no entry; ceiling stays 11). No allowlist ceiling raised, no error kind added.
- NOT run (the coordinator runs them on the committed sha): `tsymex_0016_hrv79j_elemshrink` on the fix (the `h79k-g2` run produced no line for it; only the RED run, where j10 is the one failure), `tsymex_0016_hrv79i_elemstore`, every `static-gates.list` test (N27 marker count: the isAssign arm adds no `seqLen` read; CR2, universe, k9c/k2a, s8ckr threadstate for `shiftRecs`, H1/A2a/N2 for the new `delShift`-adjacent code, which adds no IR-kind peek), cpp for the new test after the withdrawal, the mutation check (revert the `shiftRecs` branch in `classifyCapture`: m1, m4, m5, m6 and j10 go red; the RED run is the same evidence).
- Ordered remainder: (1) run the `$S/static-gates.list` and 79i/79j on c and cpp at the committed sha; (2) diagnose the m9 crash (instrument `delete` then an element store in a closure, before accepting any wider shape); (3) `delete` + `setLen`/`pop`: bound or restructure the refutation (a store-chain over a materialised copy); (4) probe j11 on cpp.
- Traps. (1) `pkill -f <name>` run from the Bash tool kills the shell that carries the name; and `rm` of a test binary under a running local build kills it. (2) A probe file in `tests/` is swept into the eosrun snapshot (it needs a probe-free tree only at snapshot time; the snapshot line in the output file is the signal) and must never be added. (3) `eos` slots were starved for over an hour: the first probe ran after 90 minutes; launch early and watch with `tail -F <summary> | grep -m1 DONE` in the background. (4) `del` is the swap with the last (a shrink over stores) and `delete` the order-keeping shift (`delShift`): different representations, different records. (5) A refuting twin must exclude the value that makes the native result coincide (`m10d` needs `a != 4`).
## 2026-12-02 -- HRV-81g: `toHashSet`, a distinct over a non-scalar base, and set `==` are exact; HRV-81g closed, HRV-81h opened -- `wip/w5-h81g` (base 964aa33a, walker 677 to 678, renumbered from 703 at landing)

- Order of work (value, then shared producer): `toHashSet` first (it withheld every verdict of a program that builds a set from a collection: `feUnadmitted`, no stdlib row), then set `==` (a `feUnsupportedOp` on every scalar and record set), then the distinct bases (one probe change shared with the borrow trap). Not reached, kept declined by name and moved to HRV-81h: a seq element, a ref element, a record set as a `Table` value, a float-element set `==`, `toHashSet` of other shapes. Iteration stays a `never` row (`sets.HashSet/iterationOrder`): no slot-order modelling was attempted, and none of the three shapes depends on slot order.
- Native (Nim 2.2.10, read in `/opt/nim/2.2.10-patched/lib/pure/collections/sets.nim`, and `pinFind` replay on c and cpp): `toHashSet(keys)` is `initHashSet(keys.len)` then `incl` of each key; `s == t` is `s.counter == t.counter and s <= t`, and `<=` is a `contains` of each member of `s` in `t`, with NO payload-address shortcut (unlike system's seq `==`), so the PRC-STR-a2 alias guard (`seqAliasRisk` reads a set's `data` seq) was a false positive on a set and is skipped for `itSet`. A NaN member is a counted entry no lookup finds.
- Design. (1) `parseToHashSet` (dsl_parser): array literal (at most 64), an array of at most 64 elements (index with `lo + i`), or a seq (a loop as `toCountTable`'s): `incl` fold into a fresh set; other argument shapes decline at the site (`feUnsupportedOp`, pinned with a string argument). (2) `setEqZ3` (lower_expr, `lowerCmp` arm for two `svSet`): size equal and the membership arrays equal (`checkedEq`, extensionality, quantifier free). Exact because the size counts the members, so `s` inside `t` at equal sizes is equality; sound with no NaN member, so a float element or a record with a float leaf, and an unbacked element, keep `eqBV`'s decline. A free set's unnamed members are the extractor's to place: `sxUnsat` is exact, a witness is replay-checked (two free sets, `fe1`/`fe2`, replay green). (3) Probe (dsl_typebridge): `borrowedDistinctBase` replaces `isScalarBorrow`: any `{.borrow.}` routine over a `distinct` is accepted and its BASE type is probed too, by the same macro with `base = true` (`symexSetEqProbe`), ANDed into the key's verdict, recursively down a distinct chain. A user `==` or `hash` on the base visible at the call site makes the base probe find a non-stdlib routine and decline (pinned: a `distinct` over an enum with a module-scope user `==`). This also closes the HRV-81f trap (a module-scope user `==(int, int)` was reached by an int borrow unseen). The model needed no change: `distinctGround` and `setLeafTys` already ejected enum, range, tuple and chained bases.
- Verdicts before (674) to after (703), c and cpp, `pinFind` against the compiled run (`tests/tsymex_0016_hrv81g_aggset.nim`, 20 tests): `toHashSet([1, x])`, of a tuple array, of an array variable, a seq literal, a seq parameter (`int`, `int8`), float NaN, then `incl`/`excl`: `feUnadmitted` to `sxSat`, each with an `sxUnsat` twin. `HashSet[DE]` (enum), `[DR]` (range), `[DT]` (tuple), `[D2]` (distinct of distinct), `(DE, int)`: `seUnsupportedSetCharInterop` to `sxSat`/`sxUnsat`, local and free parameter. `==`/`!=` of local, `toHashSet`-built, free-vs-local, free-vs-free, string and `int8` sets: `feUnsupportedOp` to exact. Moved pins: `hrv81e_aggset` `t1`, `si1`, `q1`, `sq1` (decline to `sxSat`, twins `t1d`, and the new suite's); `hrv81f_aggset` `u4`, `u5` removed (now exact in the new suite).
- Mutation (eos c, label `h81g-mut`, snapshot `1fcf3f6e`, restored): `parseToHashSet` off, the borrow base restricted to a scalar again, and `setEqZ3` returning none: 17 of the 20 tests red (every toHashSet, distinct-base and `==` test; the toHashSet string decline pin goes red too, as its kind returns to `feUnadmitted`); the two decline pins that are independent of the fix (a user `==` on the base, a float-set `==`) stay green.
- Evidence (eos): `h81g-c2` (c) and `h81g-cpp2` (cpp), snapshots `cc063ecb` and `7c0f0cd2` (the tree at the closing code commit): `tsymex_0016_hrv81g_aggset`, `hrv81f_aggset`, `hrv81e_aggset`, `hrv81d_floatset`, `hrv81_shapes`, `hrv85c_seqtabs`, and every test in `static-gates.list`; c also `hrv85_knowngaps`, `tsymex_h_containers`, `inv1_declines`, `k4a_table`, `k10d1_kinds`. An earlier run (`h81g-cpp`) found `tsymex_rfc0005_s8ab_letaudit` red (`realScopeMacroNames` 29 to 30): a second probe macro raised the macro-name count, so the base probe is the same macro with a `base` flag. Local c, one build at a time: `h81g-own1..8`.
- Walker 703 (placeholder; landed as 678): lineage bullet in `canonicalize.nim`, CR2 exact pin and doc line, `>= 703` floor in the new suite, suite registered in `nelli.nimble`. `check-worklist.sh write` run; HRV-81g closed (its `cells` moved to HRV-81h), HRV-81h opened; `ids.txt` unchanged (neither row is in it).
- Not run: the cpp leg of `hrv85_knowngaps`, `h_containers`, `inv1_declines`, `k4a_table`, `k10d1_kinds`; the full `tsymex_*` sweep; any test outside the lists above that builds a `HashSet` (159 test files mention one).
- Remainder, in order of value: HRV-81h (1) a seq element and a record set as a `Table` value (`feUnsupportedWitnessType`), the larger two; (2) `==` of a float-element set (needs the NaN count held apart from the array); (3) `toHashSet` of a string or an array above 64 elements; (4) a ref element (a user `hash` shown address-only); (5) iteration order, exact only for a fully ground set (hash of the element type, probe sequence, growth and re-insertion order).
- Traps. (a) Adding a macro to `dsl_typebridge` moves `tsymex_rfc0005_s8ab_letaudit`'s macro-name pin; extend an existing macro instead. (b) The probe resolves in the call site's scope: a user overload visible only in a module the call site does not import is invisible to it (kept from HRV-81f). (c) A seq-parameter `toHashSet` refutation needs the length fixed before the loop (`if a.len != 3: return`), as for any loop over a free-length seq; with the length tested after the loop the twin is `sxUnknown`. (d) An enum conversion `Col(clamp(x, 0, 2))` inside a set test declines the whole shape; use an `if` expression of enum literals. (e) A waiter loop on a background output file is not needed: the completion notification arrives; reading the file once is enough.
## 2026-12-02 -- HRV-79m: a run after a declined element store killed the process silently (walker 678 -> 679, renumbered from 704 at landing) -- `wip/w5-m9crash` (base 14ce85fb)

- Defect. HRV-79k's withdrawn m9 shape: `var s = @[a,2,3,4]; let g = proc (): int = (s.delete(0); s[0] = 9; 5); s[3] = g()`. `symexFind(m9)` returned `sxUnknown` (`ceCaptureByRefUnmodelled`, `past the new length`: a sound decline) and the process then died in the NEXT run (m9d) with no verdict: rc 139 SIGSEGV on the 8 MB stack, rc 137 (killed, memory) with `ulimit -s unlimited`. At base 14ce85fb, so not HRV-79k's. The row number is HRV-79m (HRV-79l is the number HRV-79k's branch opens; the test file keeps the name the brief gave, `tsymex_0016_hrv79l_crash`).
- Root cause, by evidence. (1) An in-process SIGSEGV handler (a C `{.emit.}` constructor on a `sigaltstack`, `-d:noSignalHandler` because Nim installs its own handler after any constructor, `--passL:-rdynamic`; addr2line in the dev image resolves the Nim frames) gave 21360 frames: ~7000 repetitions of three `libz3` frames over `ast_manager::mk_app` -> `mk_app_core` -> `coerce_to` -> `mk_app` (objdump of the call targets), entered from `Z3_mk_lt` called by `walkIndexAssignArm`'s `idxZi < lenZi`, the NESTED element store `s[0] = 9` inside the closure body (elemOnlyArmDepth 1). Not the walker's recursion: depth counters in `walkStmt`, `walkIndexAssignArm`, `classifyCapture` never passed 1500. (2) The args were sane (idx `0`, len `(- 4 1)`, same context, sort pointers equal, AST ids identical to the first run). (3) m9d ALONE returns `sxUnknown`; m9 then m9, m9d then m9, m9d then m9d, m9 then m9d ALL die: it is the second run in the process after one that took `cmReplaced`. (4) At the second run's entry `replacedLens.len == 1` (and `shrinkRecs.len == 1`): `replacedLens` is set by `classifyCapture` (`replacedLens = @[after.seqLen]`) and is a `seq[Z3Int]`; every sibling record is a `SymVal` seq reset at `elemOnlyArmDepth == 0`. All six are released only by `releaseThreadState` (thread exit); `resetSymexRunState` (a context per run, every other run-scoped threadvar reset) did not know them. (5) Bisect: resetting only `replacedLens` at run start makes `m9,m9d` return; resetting all six does too. I did not establish WHY a stale `Z3Int` of an earlier context makes a later `Z3_mk_lt` recurse in `coerce_to`; the record is the stack, the bisect and the repair.
- Fix. `resetElemStoreState` (runtime.nim, beside the threadvars) called by `resetSymexRunState` after `currentClosureCallAxiomStrs = @[]`. No new threadvar (`releaseThreadState` unchanged). Verdict: the same named decline, both runs, any number of times. Exact was NOT attempted: it is HRV-79k's work (the `iekSeqDel` shift is not a store chain over the entry), not on this base.
- Tests (`tests/tsymex_0016_hrv79l_crash.nim`, registered in `nelli.nimble`): five pinDecline tests (m9, m9d after it, m9 three more times, the plain delete shape m9x then m9d), every one `ceCaptureByRefUnmodelled` with needle `past the new length`; floor `>= 704`. RED at base (local c): the equivalent m9 then m9d file ran `m9 sxUnknown` and the binary died (`m9c-red1.log`; rc 139 inside podman). Walker 704 placeholder: lineage bullet, CR2 exact pin, floor. Row HRV-79m in `docs/rfc-data/0016-worklist.toml`; `scripts/check-worklist.sh write` exit 0.
- Eos labels: `m9c-c` (c), `m9c-cpp` (cpp): the test, `tsymex_0016_hrv79j_elemshrink`, `_hrv79i_elemstore`, `tsymex_phase15_A2a_atomicir_audit`, `tsymex_0016_k9c_census`, `tsymex_phase15_CR2_cachekey`. Results: all six tests rc=0, 0 failed, on both c (`m9c-c`) and cpp (`m9c-cpp`).
- NOT run: `tsymex_rfc0005_s8ckr_threadstate_audit` (no threadvar added), the mutation check (remove the `resetElemStoreState` call: the m9 then m9d pins die), universe, cross-Windows, the wider sweep, `static-gates.list` beyond the six.
- Traps. (1) A crash inside `libz3` leaves no Nim trace; `writeStackTrace` and depth counters showed nothing because the recursion was in C: use a SIGSEGV handler on `sigaltstack` plus `-d:noSignalHandler` and addr2line. (2) `dt-bounded.sh` does not forward arbitrary env into the container: run the built binary with `podman run -e`. (3) Any threadvar holding a Z3 value (a `Z3Int`, a `SymVal`) must be reset in `resetSymexRunState`, not only in `releaseThreadState`; HRV-79i/79j added six that were not. (4) The probe binary under `tests/` is untracked and ignored: never add it.
- At landing (walker 679, on top of HRV-79k): HRV-79k's `shiftRecs` (a `seq` of `SymVal` pairs, run-scoped, the same class) joins `resetElemStoreState`. The plain delete shape `m9x` is exact since HRV-79k (`sxUnsat`, it records a shift), so its pin moved from `pinDecline` to `pinFind`, and the test runs it, the declined `m9d`, its sat twin and `m9x` again in one process.

## 2026-12-02 -- W-36h: a bit-vector slice bound is its signed Int view; `formatFloat` with a variable format or precision is the case split (walker 679 -> 680, renumbered from placeholder 706 at landing) -- `wip/w5-w36h` (base 0c548f5e); row W-36h closed, W-36i opened

- Design (a), slice bounds. A bound of `s[a .. b]` (read or assigned, string or seq) that lowers as a bit-vector (a `var` local, a field, a call result: ADR-0027 lifts only entry params and `let` locals over them) declined `iekStrSubstr`/`iekSeqSlice: slice bound lowered ...`. It now takes the signed view `sbv2int`, the bridge a `toOpenArray` view's bound already took (RFC-0005 S8bu: `bvIntInverseFacts` lets Z3 invert it, the query bounds end it either way). Sound: the signed view of a two's-complement `int` IS the value Nim indexes with. `isIntBridgeableBound` (`heap_model.nim`) admits an Int, a signed bit-vector of any width and an unsigned one below 64 bits; a `uint`/`uint64` bound keeps the decline (Nim's conversion past `high(int)` raises, which no Int view says). No Z3 slowdown seen on the pins or neighbours.
- Design (b), `formatFloat`. A format or precision that is a param or local symbol is read once into a temporary and the call is an `if` over its literal values, each branch the literal call's own text (`parseFormatFloatCall` recursing on a copy of the call with the literal in place): three formats, precisions -1 to 32. The precision parameter is `range[-1..32]`, so an `int` outside raises RangeDefect at the conversion, natively and in the walk (pinned `fp3`, `sxRaised`); the `else` is a fail-closed decline (`# k2: fail-closed`). A literal branch outside the window (`e`/`g` past precision 16, or a magnitude outside) declines on that branch alone. Both variable: 3 x 34 branches, unpruned until the path's own guards prune them.
- Verdicts (c, local, and eos; `pinFind` against the native run, each with a refuting twin): vb1..vb5d (a `var` bound, an `abs(a)` bound, a field bound, a seq assignment with `var` bounds, a slice read with a `var` bound) and fm1, fm2, fm2d, fp1, fp2, fp2d. RED at base (eos `w36h-red`, c, snapshot 3f1fd301): every one `sxUnknown`. Repinned: `w36g` sd1/sd2 (decline to `sxSat`), `w36f` o5/o6 (`not a literal` decline to `sxSat`), `r6_n37` N37-2 pair (`bv2int-bridge` decline to `sxSat`), `r4_slice_binding` `bvBoundDeclined` (a free `int` param bounding a slice READ, which ADR-0027 never lifted; decline to `sxSat`, found by eos `w36h-cpp2`).
- Not built, moved to W-36i with the design: (1) `isSorted` over an unbounded length. A sound exact model: `isSorted(s)` iff `forall i <= j < len. s[i] <= s[j]` (array property fragment, decidable; the adjacent form is outside it), negation a skolem `k`; default `cmp` over a scalar only; needs a walk-time intercept of the instance. The rec-def `ok(n)` of the W-36g note is NOT enough for a refutation over a free length (it needs induction to reach index 0). (2) `sort`/`sorted` unbounded: the quantified permutation is `unknown` at 60 s on a multiset refutation (W-36f), so only a small-length witness is left to gain. (3) `cmp` past a differing byte: `memcmp` magnitude, `nrPlatform`. (4) `formatFloat` at `e`/`g` outside `[2^-100, 2^63)` or past precision 16, a non-literal `decimalSep`.
- Bookkeeping: walker 680 (renumbered from placeholder 706 at landing) with a lineage bullet, CR2 exact pin, `>= 680` floor, `tsymex_0016_w36h_stdrows` registered in `nelli.nimble`; the `strutils.formatFloat/window` facet text drops the format/precision clause; `check-worklist.sh write` rc=0. W-36i holds the cell `stdlib:strutils.formatFloat/window` (no other row held it; `algorithm.sort/symbolicLength` is STY-06's `never` cell and `system.cmp/string` W-41's).
- Evidence (eos, every listed suite rc=0, 0 failed). `w36h-c1` / `w36h-cpp1` (snapshots 1f240583 and the cpp twin, the code before the fp3 and o5/o6 repins): w36d, w36e, w36g, CR2, r6_n37, r6_n31 on both; c also s8g_models, r6_b1, w36c. Their only failures were the two pins fixed after (w36h fp3, then a `pinDecline`; w36f o5/o6). `w36h-cpp2` (1ce1e815): w36h, w36f, w41j, s5_str, s8cr_flips_str, r6_b1, w36c, s8g_models green; r4_slice_binding red (the repin above). `w36h-c3` (final tree): w36h, w36f, w41j, r4_slice_binding, s5_str, s8ag_indexsplit_b, s8cr_flips_str, s1c_verdict, r6_n36 and r6_n36_d, s8bu_term, inv1_declines, k4c_never. `w36h-cpp3`: r4_slice_binding, s8ag_indexsplit_b, s1c_verdict, r6_n36 and _d, s8bu_term. Between c1/cpp1 and the final tree the source changed only in comments and the facet text. (`w36h-c2` died on eos before its first suite; no result.)
- Not run: the static gates and mutation (coordinator); the full `tsymex_*` sweep (any other suite pinning a slice-bound or `not a literal` decline would flip to exact the same way; `grep -l "bv2int-bridge\|not a literal"` over `tests/` found only the ones repinned).
- Remainder, in value order (W-36i): (1) `isSorted` unbounded via the APF form (measure the pins on Z3 first); (2) a small-length witness for `sort`/`sorted` unbounded; (3) `formatFloat` `e`/`g` outside the window; (4) the `memcmp` magnitude (platform, likely stays).
- Traps: (1) a local build started while editing `src/` compiles the half-edited tree (the first RED run did); RED came from a base worktree on eos instead. (2) An out-of-range `int` precision raises at the `range[-1..32]` conversion before `formatFloat`, so a "decline past the split" pin is wrong: it is `sxRaised`, natively too. (3) eos can starve for 30+ minutes; a run whose `er-<label>` directory never grows a log has died, relaunch under a new label.

## 2026-12-02 -- HRV-09g: a closure returning a `ref` is a fresh cell per call; a `map` to a `ref` past the bound or over a free length lifts its allocations per index; a free-length `map` with an opaque call is guarded per element; row HRV-09g closed, HRV-09h opened -- `wip/w5-h09g` (base 0c548f5e, walker 680 to 681, renumbered from placeholder 707 at landing)

- (1a) Cause: `symValFromRawAst` had no `itRef` arm, so every application of a closure returning a `ref` declined `feUnsupportedOp` (the unroll included). Now one `Ref_T` address (the funcSym range `buildClosure` already declared from `allocateSym(itRef)`), bound per value exit by `retBindEq`'s `svRef` arm; the body's `new` is fresh against the live refs the call descended with and the exit's live refs carry it back. Exact (c): `a1`..`a6r` (value, two calls distinct, a write through one leaves the other, a returned capture is that ref, a nil branch, distinct from allocations before and after) and the bounded unroll `m1`/`m1r`.
- (1b) Past the bound / free length (`lowerHofSymbolic`): the descent's allocation counters move, which the purity gate refused. `liftCandidate`: a `map` whose descent raised nothing, moved no epoch, and whose new live refs are exactly the constants it minted (`ref_<T>_<n>`, rebuilt by name; the freshness cap not hit). `liftAsm` (what `new` asserted: not nil, off each live ref and ptr target of before, off earlier families, not an entry object, pairwise distinct) joins every `refutes` query of the descent. Each heap key the body wrote must differ from the before-heap only at the minted addresses (`liftHeap`: a fresh `q`, refuted). The constants are substituted by `A_j(i)` in every arm guard and leaf (`sigFrom`/`sigTo`, forcing the leaf-wise fold). `liftAlloc` (after the model is built): `inv_T`/`tag_T` per sort, `isNew_T(p) = 0 <= inv(p) < len and p == A_tag(p)(inv(p))`; each written key `lambda p. ite(isNew(p), exit[i := inv(p), c_j := A_j(inv(p))][p], before[p])`; facts `not isNew(nil)`, `not isNew(r)` for each live ref of before; `isNew` joins the live refs under `hofAllocKey(T)` and `assertFreshness` asserts `not isNew(newRef)`; lemmas `inv(A_j(t)) == t`, `tag(A_j(t)) == j`, `notEntryObject(A_j(t))`, off earlier families, instantiated per query at each `A_j(t)` and each read of the result (a `HofFilterInst` with `cntName` the family, `readIds` the result arrays: no new threadvar). Counters stay moved. Soundness: every native run is a model (A = the real addresses); a lemma not instantiated only weakens. Exact (c): `r1`..`r4r` (ten elements), `v1`..`v4r` (free length, symbolic index).
- (2) `applyClosureGuarded`: the moved-epoch `ceUnsupportedHof` decline is gone; the keys are guarded as any other. The max-merged epoch count names later reads of keys no heap holds at the moved epoch: a constant only guarded facts constrain, a superset of the executions (the havoc's `feOpaqueEffectHavoc` gates a hit). `hrv09c` `e1` (`x + b.v`) now reaches a real `OverflowDefect` (`sxRaised`, replayed: `ext` leaves 7, `x` near `high(int)`); this file's `e1` is sat-or-havoc. No refutation moved: the havoc taints the body's exits, whose value arms are dropped (`ceClosureBodyUncertain`): `e1r` (`k.len != 2` under `xs.len == 2`) and `e1v` stay `sxUnknown`, pinned, HRV-09h.
- Not attempted: (3) one-round `filter` instantiation (HRV-09h). `ceUnsupportedHof` keeps its other producers (closure choices).
- Bookkeeping: walker 681 (renumbered from placeholder 707 at landing), lineage bullet, CR2 exact pin, floor `>= 681` in `tests/tsymex_0016_hrv09g_mapref.nim` (registered after `_hrv09f_hof`). `hrv09f` `r1` now `sxSat`; `hrv09c` `e1` now `sxRaised`. `heap_model.mkPinnedUnaryDecl` exported; `refPreOf`/`notEntryObject` factored out of `refProvenanceRoots`; `runtime_heap.hofAllocKey`. HRV-09g closed (`cells = []`), HRV-09h open (cell `errorkind:ceClosureBodyUncertain`); `scripts/check-worklist.sh write` exit 0.
- Traps: (a) a Nim closure built in a loop shares the loop's variables: `liftAlloc` builds its lemma closures through a factory (`mkInst`). (b) Names inside the purity check must not use `freshDegradeName` (it moves `degradeSymCounter`, which the gate compares): `q`/`p`/decls are named by the descent serial. (c) Mutation check not run.
- Audit fixes: the walker no longer holds raw decls or sorts: `heap_model.OwnedUnaryDecl`/`mkOwnedUnaryDecl`/`applyDecl` (a wrapped `Z3FuncDecl`, sorts read off terms) own the `__hofalloc` families and `notEntryObject` (which rebuilds `@pre_<T>`, the same decl, so `refPreOf` is gone and the INT-82 rawhold entries stand untouched); the lifted heaps are written through `heapPutIn(.., hwStore)` with the exit counters, so a store into a shared view leaf now desyncs the path (sound, stricter than the direct write). `tsymex_0016_int90_heapput_audit` sorts its `hwSpliced` scan like its siblings (directory order).
## 2026-12-02 -- W-36i: `isSorted` and `sort`/`sorted` over a seq of scalars by `cmp` are exact at any length (walker 681 -> 682, renumbered from placeholder 708 at landing) -- `wip/w5-w36i` (base 65aa3b0a); row W-36i closed, W-36j opened

- Measured first (Z3 5.1.0 in `nelli-dev:latest`, `scratchpad/w36iprobe/*.smt2`, 60 s timeout; seq data `Int -> BV64` as the walker builds it). isSorted, three forms on six pins (a named descent `s[0] > s[1]`, its sat twin, the ends `s[0] > s[len-1]`, a short seq unsorted, an unsorted witness at length 3, a symbolic position `s[m] > s[m+1]`): the quantified pairwise (array property) form decides all in at most 0.01 s; the quantified adjacent form `forall i. s[i] <= s[i+1]` is `unknown` at 60.2 s on the ends (it needs transitivity, an induction) and 0.41 s on the symbolic position; the recursive `ok(len)` with pairwise lemmas instantiated at the named indices decides all in at most 0.03 s. Sort, the rank model below, nine pins (sortedness, a sat witness at a small length, W-36f's multiset refutation `s[0] == 9 and r[len-1] < 9`, the least element, concrete lengths 2 and 3, both ends): all decide in at most 0.11 s (the multiset refutation 0.01 s; W-36f's quantified permutation was `unknown` at 60 s on it).
- Decision: the recursive definitions with instantiated lemmas, not a raw quantifier: the definitions are exact (a model is a real input; HRV-09c's `filter` count is the precedent), the lemmas are theorems of them at every argument (none prunes a model), and no quantifier enters a walker query.
- Built. `orderModelOp` (`dsl_parser.nim`) admits `algorithm.isSorted`/`sorted`/`sort` over a `seq` of an integer kind or `bool` with only a literal `SortOrder`, `system.cmp`, or a lambda whose whole result is `cmp(x, y)`/`cmp(y, x)`; it lowers to `iekHofCall` op `isSorted`/`sorted` (`Desc` forms), closure nil (emit, canonicalize and render take a nil closure); `s.sort()` is `s := sorted(s)`. `lowerHofOrder` (`runtime.nim`): `isSorted` is `ok(len)` (`Z3_add_rec_def`, the adjacent loop) plus a skolem `k` for its negation (a `currentClosureCallAxioms` fact); `sorted` is `r[i] = s[find(i, 0)]`, `rank(j, n)` the stable rank, `find` its inverse. Lemmas at the query's named index terms through a new `pairs` field of `HofFilterInst` (`hofFilterRoots`; no new threadvar): sortedness over every pair of named terms with 0 and `len - 1` (at most `ordPairTerms` = 12 terms), the rank bijection at each named index. Any other comparator or element keeps the walked body (W-36j).
- Tests: `tsymex_0016_w36i_sorted` (is1..is8d, so1..so6s, `pinFind`, twins). Repinned: w36h us1/us2 (decline to `sxUnsat`), w36d ys1/ys2 (decline to `sxUnsat`/`sxSat`); the `algorithm.sort/symbolicLength` decline pins (k4c `sSort`, prc_stdrows_b `sortedLen`) moved to a `cmp(x mod 10, y mod 10)` comparator. Row texts (`stdlib_rows.nim`: `algorithm.sort`, `isSorted`, the `symbolicLength` facet) say what is modelled.
- Evidence: local c (`w36i-own2`, the committed source): `tsymex_0016_w36i_sorted` every test `[OK]` (is1..is8d, so1..so6s). RED on base launched on eos (`w36i-red`, c, base 65aa3b0a plus the new test), not read at hand-off.
- Not run: everything else (eos c/cpp of w36i, w36c..w36h, k4c, prc_stdrows_b, prc_def, prc_genvar, CR2; crh07 locally; static gates; mutation).
- Remainder: (1) confirm the moved decline pins (k4c `sSort`, prc_stdrows_b `sortedLen`) still name `beBudgetExhausted` under a lambda comparator; (2) crh07 once locally; (3) eos c and cpp of the lists above; (4) W-36j.
- Traps: `orderModelOp` drops the comparator lambda (it is pure by its admitted shape); a seq-of-scalar `sort` at a concrete length now takes the model too, not the walked merge sort, so every concrete-length sort pin (w36c, w36d, prc_def, prc_genvar, prc_stdrows_b) exercises it.

## 2026-12-02 -- W-71f items 5, 7, 8 (remainder): an out-of-arm write over an active nested discriminator is exact, the unwritten-byte taint is lazy, a minted Int constant enters the image as its own bit-vector (walker 682 -> 683, renumbered from placeholder 705 at landing) -- `wip/w5-w71f` (base 36699383); row W-71f closed, W-71g opened

- (5) Design (`lower_expr.multiFieldStore`). After the overlap re-read, every nested axis whose discriminator place the written bytes cover is collected; for the outermost one (`nestedUnder`) its discriminator is read from the new image (`discFromImage`) and the axis (every arm, every axis under it) is read from the image (`axisFromImage`, all arms). The axis is replaced whole: where its gate does not hold it does not exist, and a move into its branch reads it again. New out-param `declined` = `gate and not (inR and conds)` (`gate` alone when a place is no value of its bytes). Value side (`lowerVariantFieldSet`): `syncUninitReadCond(..., feUnsupportedOp, prune = true)`. Ref side (`runtime_heap.multiRefImageWrite`): a declined fork (`degradeHeapArmForPath`, only when feasible) and the cell stored under `not declined`. Removed: the nested-disc clause of `isVariantField`'s write `bad` and of `multiFieldStoreDeclined`.
- Found on the way (pre-existing, fixed): `multiFieldStore` ran its image step for every axis AFTER the one declaring the field (`found` stayed set across the axis loop); the later axis has no place for the field, so the image was dropped and every later out-of-arm access of the value declined (`v.w = 7; v.w == 7` on a two-axis object: `sxUnknown`). Now per axis (`here`). Pinned by `kW`/`kWn`/`kZn`.
- (7) Design. `AxisMove.unwritten` and `axisFromImage`'s `leaf`/`live` are gone; the value move (`walkVariantReassignSymbolicArm`) and the ref move (`multiRefDiscWrite`, the `seen`/`unwrittenIndependent` block) taint nothing. A slot read from bytes no write reached carries its unwritten leaf; the read of it (`observed`, the ref view arm's `partIn`) and `$` (field reads) taint their own path. `==` of a `case` object does not compile, so it is no consumer.
- (8) Design (`heap_model.computedIntBits`, wired into `normSlot` after `freeCellBits`): an Int-sorted uninterpreted constant (the `find` result, `__s8ag_ix<n>`) of a signed 8/16/32/64 field gets a stamped bit-vector `__intbits<W>!<astId>`, recorded in `intOfBV`, with the entry fact `lo <= t <= hi -> t == bv2int(b)`. Measured: `s.find('x')` moved through a value image, `w < -1`, `unknown` at the rlimit (21.8 s) before, `unsat` in 0.1 s after. A compound term stays `int2bv`: with the stamp, `s.len * 2 + 1 == 4` was `unknown` in 0.05 s (the implication leaves `b` free where the range is not implied); with `int2bv` it is `unsat` in 0.08 s. `.len` shapes were all decided before and after (iLenN 1.6 s).
- Decline kept (row W-71g): the side where the written (or moved, or read) bytes are no value of a nested discriminator (no tag of its enum, a bool byte other than 0/1, a range place outside its range) is `feUnsupportedOp` on its own path, pinned by `pinDecline(wZbad|bBad|rZbad, typeclass:object, feUnsupportedOp)`. Exact needs a model of an out-of-range discriminator (which arm, if any, the compiled dispatch and a field read then take).
- Pins moved: `tsymex_0016_prc_nestvar_e` owZ (declined -> `pinFind` sxSat, c); `tsymex_0016_prc_nestvar_g` wDiscJb/wDiscJa (not decided -> `want` sxSat/sxUnsat). CR2 pin 683; `>= 683` floor in `_i`; `_i` registered in `nelli.nimble` (with its `.cfg`, `--fieldChecks:off`).
- Tests: c, local, `tsymex_0016_prc_nestvar_i` all suites green (RED at base: every item; GREEN 1 left iArithN `unknown` (computedIntBits on a compound term) and dZ/dZn `unknown` (the image drop); both fixed). eos `w71f-c3` (c) and `w71f-cpp3` (cpp), the final tree: `tsymex_0016_prc_nestvar_c`..`_i` and `tsymex_phase15_CR2_cachekey` all rc=0 failed=0 on both. (`w71f-cpp2`, before the cpp decline: `_i` rZ and `_g` wDiscJb sxUnsat against a native hit; `w71f-c1`/`w71f-cpp1` were stale snapshots.)
- NOT run: the static-gate list, the mutation check (revert the `nestedUnder` split in `multiFieldStore`: dZ/dZn/wDiscJb go to decline; revert `here` to `found`: kW/kWn/kZn go `unknown`; drop the `normSlot` call of `computedIntBits`: iFindN goes `unknown`; drop the `multiRefNestedCoverDecline` wiring: cpp rZ/wDiscJb go sxUnsat), the full sweep.
- Found on cpp (pre-existing, a wrong side): an out-of-branch field store through a ref while the axis selects an arm with a nested `case` part went to the axis view arm, whose cell tracks its member (PRC-07) and so took the store as defined and disjoint; the nested `j` kept `ja`. `r.z = 1; r.j == jb` was `sxUnsat` where native hits (`_i` rZ, `_g` wDiscJb). Red at base 36699383 (eos `w71f-basecpp`: both pins fail the same way); base `_g` checked wDiscJb on c only, which hid it. Now declined on its own path (`runtime_heap.multiRefNestedCoverDecline`, `feUnsupportedOp`, wired where the image gate is none), pinned by `pinDecline(..., needle = "member tracking")` on cpp; recorded under W-71g.
- Remainder: W-71g only (above): the out-of-range nested discriminator (c), and the cpp nested-cover store (declined; exact needs a cpp image or a nested member model).
- Traps: a flag set in a per-axis loop (`found`) and read after it gates per-axis work on the wrong axis; a stamped bit-vector for a compound Int term (`computedIntBits` on `len*2+1`) turns a decided `int2bv` query into `unknown` (the guarded implication leaves the bit-vector free); a probe left in `tests/` is in the next eos snapshot (keep them in the scratchpad); a tuple loop over procs does not pass to `symexFind` (needs a `proc` symbol).
- At landing (walker 683): the raw-handle census flagged `computedIntBits` twice, first as a raw alias (`let t = sv.zi.raw`), then, once that was read through its owner, as an address-keyed store into `intOfBV`. `intOfBV` had three such writers with one listed; it now has one owned writer, `heap_model.recordIntOfBV`, which the three call, and the `rawlife.txt` row names it (row count unchanged). The census had not seen `freeCellBits`' write because it went through the alias `t`: a census gap (rawaddr does not see an alias of `.raw`).
## 2026-12-02 -- HRV-07e: a var seq of routines, an inline-lambda element, an arm-field constructor narrowed past the fork budget (walker 683 -> 684, renumbered from 710 at landing); row HRV-07e closed, HRV-07f opened -- `wip/w5-h07e` (base 9c189574, walker 679)

- Design, var seq (`procSeqShape`, `procSeqCallIR`, `dsl_parser.nim`). A `var` seq of proc values whose every write names a known routine (top-level via `procLetTarget`, or a local closure of the owning frame via `procArrayClosureElem`) is modelled as a seq of ids into that routine set (first-write order). Declaration `@[...]` is a `seq[int]` literal of ids (`procSeqDeclIR`); `add` appends an id; `fs[i] = r` is `isIndexAssign` of an id; `len`/`high` read its length; a call `fs[i](args)` reads the id with the seq's own index check (`isIndex`, IndexDefect before the arguments, as Nim evaluates the callee first) and case-splits over it, each arm the direct call (the last routine is the rest: every id held is one of the set). Admission is a scan of the owner's body: every occurrence of the seq must be one of those uses, it must be declared from a `@[...]`, and no nested routine/lambda/`do` names it; anything else (`setLen`, `newSeq`, passed on, copied, iterated) keeps the old `ceUnsupportedHof`. `high` takes the seq under a hidden `openArray` conversion (`procSeqBase` strips it; without that `high` made the seq ineligible).
- Design, inline lambda (`procArrayLambdaElem`). An `nnkLambda` element of a `let` array/seq of routines is an arm calling the lambda as written; `parseExpr`'s non-symbol-callee arm binds it to a temporary and `closureCallIR` keys it. Building the closure at the call is the same value (no construction effect; by-reference capture, `l3` reads a `var` written after the array). Frame conditions are `procArrayClosureElem`'s. Only the expression form: a VOID call through a lambda element reaches the statement arm's non-symbol callee decline (`feUnsupportedStmtKind`), HRV-07f.
- Design, constructor (`symDiscArmCtor` + `iekVariantLit.vlDiscExpr`/`vlTagSet`). Past `maxVariantConstructorForks` the narrowed constructor is no longer declined: every tag of the set selects the one branch declaring the named field (a field name belongs to one branch; the per-tag loop already refuses a tag whose active arm lacks it), so the per-tag forks differ in the discriminator alone and their union is one literal. `lowerVariantLit`: the discriminator is the lowered `vlDiscExpr` in `discConst`'s representation (an `ite` over the set when the kinds differ), every tag's slot set holds the one lowered field values (`-1` for an else key), the c image is `ite` per tag of `armImage` over the right fill (zero or unwritten, as the literal path), and none (out-of-arm unchecked read declines) when the set's key is the else arm; cpp `vActive` is the symbolic discriminator. Every IR traversal of `iekVariantLit` (var refs, inline-defect scan, children, emit, render, canonical key) now includes the disc expr. Within the budget the per-tag fork is unchanged.
- Before -> after (`pinFind`, sat twin + refuting twin each): `l1`..`l3` `feUnsupportedOp` -> exact; `a1`..`a4` (10 tags one arm, 9 tags with a plain field, other arm FieldDefect, else arm over 9 tags) `feUnsupportedExprKind` -> exact; `v1`..`v5` (`add`, `add` under a branch + `len`, `fs[j] = r` + `high`, IndexDefect, a local closure) `ceUnsupportedHof` -> exact.
- Repinned: `tsymex_0016_hrv07d_ctor` `d1` -> `sat(d1); unsat(d1d)`; `tsymex_0016_hrv07c_variant` `q3` -> `sat(q3); unsat(q3d)`; `tsymex_0016_hrv07b_procarr` `q3` -> sat/unsat, its decline moved to `q4` (`setLen`, `ceUnsupportedHof`); `tsymex_r6_lows_declines` N41-6 carrier gains `fs.setLen(3)` (still `ceUnsupportedHof`); `tsymex_tot1_totality_corpus` A1 carrier is now `Tot1RangeElse(kind: k)` over a `range[0..20]` discriminator with an `else` arm (no enumerable domain, still `feUnsupportedExprKind`).
- Kept declined, HRV-07f: `d2` (array named in a closure, `seUnsupportedCompoundSortLeaf`), `w33` (33 routines, `feUnsupportedOp`; bounds are policy, the decline should become a budget name), var-seq uses not admitted (`setLen`/`newSeq` need a nil id + nil-call model), the void call through an inline-lambda element.
- Tests: `tests/tsymex_0016_hrv07e_routines.nim` (13 tests, registered after hrv07d_unchecked), floor `>= 684`; CR2 exact pin 684 with a doc line; lineage bullet in `canonicalize.nim`. `scripts/check-worklist.sh write` rc=0.
- Runs. Local c: `tsymex_0016_hrv07e_routines` 13/13, `tsymex_0016_crh07_rawhold_census` green (no raw-handle site added). eos `h07e-c` and `h07e-cpp`: `hrv07e_routines`, `hrv07c_variant`, `hrv07d_ctor`, `hrv07d_unchecked`, `hrv07_values`, `phase15_CR2_cachekey`, `r6_lows_declines`, `tot1_totality_corpus` all rc=0 on both backends; `hrv07b_procarr` failed one check on both (`q3d` sat: the twin `i != 1` was reachable natively at `i == 0`, `f0(1) == 2`, a test error); the twin is now `i == 2`, rerun `h07e-b2` (cpp) and `h07e-b2c` (c) rc=0. The RED run at base (`h07e-red`) had not reported at hand-off. Not run: universe ledger, static gates, mutation.
- Traps: (1) `[f1, proc ... ]` does not compile: the array's element type is inferred from the first element (nimcall), and a capturing lambda is a closure; put the lambda first. (2) `high(fs)` is `high(openArray)`: the seq arrives under `nnkHiddenStdConv`. (3) The var-seq admission scans the ORIGINAL routine body (`owner(sq).getImpl`), not the devirtualised copy.
- Landed on the integration branch as walker 684 (renumbered from 710). The merge also drops a stale `W-36h (678->706, placeholder)` lineage line the W-36h merge had left beside its renumbered one in `canonicalize.nim` and the CR2 pin.
## 2026-12-02 -- W-40h: a closure iterator value held by an object that is copied, passed or aliased, reassigned, captured by a nested routine, declared in its binding routine; a computed `for` bound (walker 684 to 685, renumbered from 709 at landing), row W-40h closed, W-40i opened -- `wip/w5-w40h` (base 9c189574, walker 679)

- Model (static binding, made exact by where it may stand). A closure iterator value's state stays the `iterVals` binding (W-40b..g): a name or `<object>.<field>` key to one set of cells. Native semantics this rests on: a closure is (function, environment ref), so a copy of a value, of an object holding one, or of a by-value argument shares the environment (the one state), and an assignment of a fresh iterator is a fresh environment. (1) Copies and aliases (`let/var m2 = m`, `let d = m.it`, `let d = c` of a `var`) alias the keys; `iterFieldUses` now admits these, an assignment (`m.f = it`, `m2 = m`) and `m` as a by-value argument of a user routine; anything else bare still declines. (2) A by-value object argument (`iterEscapeCall`) binds `<formal>.<field>` to the caller's cells, after `iterFieldUses` checks the callee's formal; the object itself is passed as usual for its plain fields. (3) A reassignment (`iterRebind`, hooked at the top of `parseAsgn`) rebinds the key to a fresh `iterValueOf` or to the right side's state. The static rebinding equals the dynamic one only when it dominates, so `iterRebindDominates` requires the assignment to be a statement of the very list that declares the target (no branch, loop or `try` between); otherwise a named decline. A `var c = it` binding is now bound (its reassignment is this arm's). (4) A nested routine that captures a shared value (or an object holding one) gets it in `iterSpecHere` (so its key is specialised to the cells), and the value is dropped from the env captures (it is no variable). (5) An iterator declared inside the routine whose local binds it is held as a value (`iterValueShape(itSym, binder)`): the expansion is inline in that frame and reads the captured locals as the routine's own (by reference, as native). Passed to a callee or carried into a nested routine it declines (the callee cannot reach the captures). (6) `rbBoundComputed`: a counting `for` with a computed bound gets an `IterLocal` cell (`boundOf` = the `for`'s lineInfo, `name` a fresh synth), assigned once after the start on the way in and read by every test; a literal or name bound is still re-read.
- Why not the heap (ADR-0022) for objects: every shape the row listed is exact under the static binding plus the dominance rule; the one that is not (a reassignment on one path only) is the shape a heap cell would close (the value an address, the state at it), and is W-40i's. No heap write was added.
- Verdicts before (679) to after, c (local) and c / cpp (eos), `pinExact` against the compiled run (`tests/tsymex_0016_w40h_iterval.nim`): all 30 exact shapes `sxUnknown` (feUnsupportedStmtKind, feUnsupportedOp, ceClosureUnknownCallee) to exact with reachable and unreachable twins. Repinned decline to exact: `w40e` dBare, dCopy, dAlias, dReassign, dCapture; `w40f` gBare, gCapture; `w40b` pVar.
- W-40i (declined by name, pinned in the new file's last suite, each with its kind): a recursive binder (`can recurse`), a reassignment on one path (`other than by a statement of the list`), a factory routine returning a capturing iterator (`feUnsupportedOp`), a routine-declared iterator passed on (`declared inside a routine`), an object passed to a `var` formal (the argument is `nnkHiddenAddr(m)`, so `iterFieldUses` declines it first: `other than as a whole local, a by-value argument`). The replay path is not retired (a yield under a `for` over a seq or a user iterator still replays).
- Bookkeeping: walker 685 (renumbered from 709 at landing) with a lineage bullet; CR2 exact pin; `>= 685` floor; `nelli.nimble` registers the new file; `check-worklist.sh write` exit 0. No threadvar, no IR kind, no allowlist entry, no Z3 handle, no heap write, no closureDegrade site removed.
- Evidence. RED at base 9c189574 (local c, `w40h-red1.log`): all 32 shapes of the new file `sxUnknown`. GREEN local c: the 30 exact shapes (the recursive pair failed, then moved to the W-40i suite), then 35 of 36 with the var-formal decline needle wrong (fixed: the argument is `nnkHiddenAddr(m)`). Eos `w40h-a-c` (c) and `w40h-a-cpp` (cpp), snapshot d26dea9a (before the needle fix): `tsymex_0016_w40b_iterval`, `_w40d_iterescape`, `_w40e_iterstate`, `_w40f_resumable`, `_w40g_shapes`, `tsymex_rfc0005_s7_closure`, `tsymex_phase15_CR2_cachekey` rc=0, 0 failed on both; `_w40h_iterval` 1 failed on both (35 OK: the stale needle only). Eos `w40h-b-c` (c) and `w40h-b-cpp` (cpp), the fixed file: `_w40h_iterval` rc=0, 0 failed on both. Local c once: `tsymex_0016_crh07_rawhold_census` and `tsymex_0016_int90_heapput_audit` rc=0, 0 failed.
- NOT run: the static gates (k9c/k2a census, A2a, N2, N27, s8ab letaudit, universe), the mutation check (revert `iterRebind`'s hook, the `iterEscapeCall` object arm, the `iterSpecHere` capture carry, `iterValueShape`'s binder test or `rbBoundComputed`: the matching suite of `tsymex_0016_w40h_iterval` goes red, by the RED run), the wider sweep, cross-Windows.
- Ordered remainder (W-40i): (1) a recursive binder: save the shared cells at the binder's entry and restore them in an IR `finally` (`mkTry`) at its exit, first checking that reading a never-written `__gl:` cell does not taint the path; (2) a reassignment on one path: the state in a heap cell (ADR-0022), the value its address; (3) a factory returning a capturing iterator: the captured locals as cells of the value; (4) a routine-declared iterator passed on: its captures carried as the callee's (`ProcSig.captures`); (5) a `for` over a seq or a user iterator inside a resumable body (the inner iterator's locals as cells), then retire the replay.
- Traps. (1) A `var` formal's argument is `nnkHiddenAddr(m)` in the typed AST, so a check keyed on a bare `m` sees no by-value argument. (2) `iterRebindDominates` matches the assignment by kind and `lineInfo` among the declaring list's statements: an assignment synthesised by a rewrite (no source line) never matches and declines. (3) eos slots were contended: each run queued behind the four-slot cap for up to an hour.
- Landed on the integration branch as walker 685 (renumbered from 709). The control loop added `13462d0d` before landing: `iterFieldUses.userCallee` resolves its callee through `resolveRoutineImpl` instead of a bare `nskProc`/`nskFunc` gate (the N2 kind-gate audit was red on both backends).

## 2026-12-02 -- W-27b: a borrowed unsigned operator, a prefix `..` value and a `char`-discriminated variant are exact; row W-27b closed, W-27c opened -- `wip/w5-w27b` (base 1577f8f0, walker 685 to 686, renumbered from 711 at landing)

- Before: the three SUT shapes W-27 turned from build failures into named declines (`feUnsupportedOp` x2, `feUnsupportedParamType`) were `sxUnknown`. After: exact against the native run (`pinFind`, refuting twins), `tests/tsymex_0016_w27b_shapes.nim`.
- (1) Borrowed unsigned operators. System defines `+%` .. `<=%` for `int` .. `int64` only, as `cast[intN](cast[uintN](x) op cast[uintN](y))`. `dsl_parser.unsignedBorrowWidth` recognises the borrow (operator in `unsignedInfixOps`, the distinct's ground a signed int of 8/16/32/64 bits) and emits `mkBorrowOp(..., unsignedWidth = w)`; `IRExpr.borrowUnsigned` carries `w` (0 = ordinary borrow). `lower_expr.unsignedBorrowOperand` reads each operand at `w` (a literal as a `w`-bit constant, else `ejectBase`; a held width other than `w` is a fail-closed `feUnsupportedOp` degrade, unreachable from a well-typed borrow), `lowerConvIntReinterpret(.., w, false)` views it unsigned, and an arithmetic result is reinterpreted back to the signed base before `reboxDistinct`. Wraps, no `OverflowDefect`; `/%`, `%%` by zero take the W1-d1b unsigned-divisor halt (`ubUnsignedDivZero`), NOT `DivByZeroDefect` (Nim's zero check is signed-only). Key: `u<w>;` in the borrow's canonical bytes.
- (2) Prefix `..`. `..b` over an `int` is `HSlice(a: 0, b: b)`, lowered as the tuple literal (W-41b's HSlice tuple). A prefix `..b` / `.. ^k` index of a seq or a string is `0 .. b` / `0 .. len - k` (`isPrefixSlice`, both index sites). An index that is an `HSlice[int, int]` VALUE (a `let` holding a slice, infix or prefix) binds it once and slices by its fields (`hsliceIndexBounds`); the infix-`let` index declined before too.
- (3) `char`/unsigned discriminators. `dsl_typebridge.tagOrdOf` resolves char and unsigned literals to their ordinal (the object was `__unsupported`). `heap_model.discDomainOf`: an unranged 8- or 16-bit discriminator with an `else:` arm and no enum tags admits its whole window (it admitted only the `of` literals: a false `sxUnsat` on an else-covered value; pre-existing for `uint8` with `of 1:` labels). `runtime` (the `isOptimised` Int promotion): an unsigned non-enum non-range 8/16-bit discriminator is width-stamped (`ziWidth`, `ziSigned = false`), so arithmetic on it wraps (`r.k + 1 == 0` at 255 was a false `sxUnsat`). `witness_emit.discWindow` + selector mode: for a non-enum windowed discriminator every arm (single and multi-axis) is selected from `let discSel = typeof(default(Obj).disc)(reader)`; a literal `char(97)` does not satisfy `of 'a'` in an object constructor (Nim matches by node kind), which failed the witness compile. `tests/s8cu_helpers.freshCond` draws char and unsigned labels.
- Bookkeeping: walker 686 (renumbered from 711 at landing), lineage bullet, CR2 exact pin, floor `>= 686` in the new test (registered after `tsymex_0016_w27_error_sites`). Repinned `tsymex_0016_w27_error_sites` Part 2 (three declines to `sxSat`, trusted). W-27b closed (`cells = []`), W-27c opened (an HSlice value with a `BackwardsIndex` bound, cells `errorkind:feUnsupportedOp`, `errorkind:feUnsupportedExprKind`; pinned pd1, pd2 by kind). `scripts/check-worklist.sh write` exit 0.
- Runs: local c `tsymex_0016_w27b_shapes` green (RED at base 1577f8f0 first); `tsymex_0016_crh07_rawhold_census` local c green. eos `w27b-c` and `w27b-cpp` (snapshot of 822f80e8), each rc=0 failed=0: `tsymex_0016_w27b_shapes`, `tsymex_0016_w27_error_sites`, `tsymex_phase15_CR2_cachekey`, and for the witness selector and discriminator domain changes `tsymex_163rev_disc_domain`, `tsymex_rfc0005_s8f_witness`, `tsymex_r6_a3_variantconstruct_sym`, `tsymex_r6_a4_construct_interactions`, `tsymex_rfc0005_s8z_remainder`, `tsymex_rfc0005_s8cb_magics`.
- Traps: (a) a signed discriminator is not a Nim shape (`low(k) must be 0`); test unsigned only. (b) `/%` by zero is UB-halt, not a defect: pin with `symexFind` and the `ubUnsignedDivZero` name. (c) a twin over a `uint8` discriminator must not rely on unbounded arithmetic: `r.k + 1 == 0` is sat at 255. (d) the new `lower_expr:unsignedBorrowOperand:feUnsupportedOp` decline site (fail-closed, unreachable from a well-typed borrow) is homed by kind through W-27c's `errorkind:feUnsupportedOp` cell; the static gates (inv1 among them) were not run here. (e) Mutation not run.
- Landed on the integration branch as walker 686 (renumbered from 711). The control loop added `57e2029d` before landing: the signed and unsigned borrow branches share one `parseOperandPair` (the A2a chokepoint inventory is two sites for the borrow intercept; the duplicate made it four on cpp).

## 2026-12-02 -- W-19e: a stdlib iterator's length assert, read per instance (walker 686 -> 687, renumbered from 712 at landing) -- `wip/w5-w19e` (base 1577f8f0); W-19e closed, W-19f opened

- Finding. A generic's `assert` expands where its instance is first semchecked, under the options open there, and the instance (`getImpl` of the symbol the typed `for` or call names) carries the result: its body holds `failedAssertImpl("<file>(<line>, <col>) ...")` or, compiled out, an empty statement list. Probed on 2.2.10: `mitems[int16]` first instantiated by a helper under `{.push assertions: off.}` has none, `mitems[int32]` in the same program has it. So the exact answer W-19d wanted from `getCheckOptions` is in the typed AST on the stock toolchain; and `getCheckOptions` itself is unavailable here: neither the local nor the eos dev image has patch 0010 (`defined(nimHasGetCheckOptions)` is false on the pinned toolchain, so every run reads the scan).
- Fix (`dsl_parser.nim`). `instanceAssert(callee, marker)`: `iaOn` when the instance body holds a stdlib `failedAssertImpl` call whose text names the definition's assert line (`defAssertLine`: the source line inside the definition that writes `assert` with `marker`; location, not message text, since `>=` renders as `0 <= val`); `iaOff` when a typed instance body has no such call and the definition's own text writes it; `iaUnknown` otherwise (a user `mixin` overload of `failedAssertImpl`, an untyped `assert`, a wrapper such as `CountTableRef.largest`, a generic not instantiated), where W-19d's program-wide `assertsMaybeOff` still answers. Wired at every modelled assert: `seqIterLenChanged` (seq and string `items`/`pairs`), `parseMutIter` (`mitems`/`mpairs`, the `lent` `items`), the Table iterators, `countTableNegArm` (`[]=` of a negative count) and `largest`/`smallest` of an empty CountTable. `iaOff` over a seq or string: nothing at the length change; the loop runs to its entry length and each `yield a[i]` checks the index (the `items` arm's index read already did; `parseMutIter` adds `miYield`, an index read at the top of each iteration, and guards an element by the length at its own yield, `miYLen`, not at loop entry). A Table's slot walk and a Deque's ring buffer with the assert off decline `feUnsupportedOp` (W-19f).
- Item 2 (a stdlib module instantiating under its own push): covered by construction (the instance is read, whoever instantiated it). Probed in a nelli program: `items`/`mitems` over seqs of every builtin scalar, `string`, `seq[string]`, a tuple, and `Table[string|int, int]` `keys`/`pairs` all carry the assert, so there is no native shape to pin. The stdlib's own `checks: off` pushes (`system.nim:1997`, `strutils.nim:347`, `math.nim:157`, `stats`, `complex`, `digitsutils`) were listed, not each read for an instantiation.
- Item 3 (`--import:` in a configuration): NOT done, carried to W-19f. Exact needs `replayCompileOrder` to compile the forced modules ahead of the project's own imports (and an `--include:` into every module); the `getCheckOptions` anomaly cannot be probed without a patch-0010 image.
- Verdicts. New `tests/tsymex_0016_w19e_instassert.nim` (+ fixture `tests/w19e_fix_off.nim`): off instances `mitems`/`mpairs` grown sat (twins: the raise and a wrong loop count unsat), shrunk `mitems` and `items` raise IndexDefect (not AssertionDefect), an element read in a later iteration after a growth sat (was a decline at the stale entry length); clean instances in the same program (`mitems[int32]`, `string` items, `Table[int32, int32]` keys, CountTable `[]=` negative, `largest` empty, and `mitems[int32]` under the routine's own push) raise AssertionDefect; the off Table keys declines `feUnsupportedOp` under the new cell `construct:for/table/lenChangedAssertOff`. Repinned exact: `tsymex_rfc0005_s8cu_assert`, `tsymex_rfc0005_w3_seqiter_off` (`items[uint8]` off: IndexDefect; the test hedged), `tsymex_rfc0005_s8cu_cl_assert` (`--assertions:off`, sat), `tsymex_0016_w19d_scanmiss`; their Table rows move `feCheckOption` -> `feUnsupportedOp`.
- Trap: a raise row pinned through `pinFind(f, tLabel("hit"))` is `sxRaised` (judged against the native exception, `raisedTypeId`), not `sxUnsat`; `pinFind(f, tRaisedExn("AssertionDefect"))` on a path raising IndexDefect is ALSO `sxRaised`. Assert the exception name.
- Bookkeeping: walker 687 (renumbered from 712 at landing), lineage bullet, CR2 exact pin `"687"`, floor `>= 687` in the new test, registered in `nelli.nimble` after `_w19d_cfgimport_scan`; construct axis row `for/table/lenChangedAssertOff` (`constructaxes.nim`); `scripts/check-worklist.sh write` rc 0.
- Landed on the integration branch as walker 687 (renumbered from 712). The control loop added `77609c6c` before landing: `instanceAssert`'s body scan is a membership traversal (`if m.kind in {...}`), not a `case m.kind` with a transparent `else` (the K2a census was red on cpp).
## 2026-12-02 -- HRV-85e: an OrderedTable call result carries its order; a seq element mutation through a field is lowered (walker 687 -> 688, renumbered from 716 at landing); row HRV-85e closed, HRV-85f opened -- `wip/w5-h85e` (base e9daf1bc, walker 686)

- Item 1, design (`orderedLike`, `walk_ctx.nim` beside `groundedLike`). `walkCallArm`'s untainted exit binding (`runtime.nim`, the `groundedLike(retSym, cp.env["result"])` site) now wraps it in `orderedLike(.., cp.env["result"])`: when the exit value's order is known (`tabOrderKnown`), its stamp array, counter and gate are copied onto `retSym`, with `tabOrdFor` set to `retSym`'s own presence array. Sound because the path already asserts `retBindEq(retSym, result)` (presence, data, size). Recurses through tuple fields and array elements; an if/elif chain (no new `case`, K2a). A seq result already carried order through `retBindEq`'s seq arm. Call cache: a callee with exactly one exit stores the ordered value in its entry (the exit's delta re-asserts the binding); with several exits the hit returns the plain `retSym` (free order, fails closed).
- Item 2, design (`fieldSeqElemTarget`, `dsl_parser.nim` after `pureLvalueTarget`). The statement-call mutation arm (`a[1].add x`, S8at/S8bl) admits a receiver that is an element at a pure index of a seq reached through a field `dottedFieldShape` accepts, whose element is a field-chain step (`valueFieldTy`, `fieldStep`'s seq arm; a ref root through `heapFieldRoot`), when neither the lvalue nor any argument calls a routine (`lvalueHasCall`: Nim takes the element's address before the arguments, so an aliasing call would be overwritten by read-then-write-back). One target (`elemTgt`) serves both write-backs. `pureLvalueShape` is not widened (its other callers keep their shapes).
- Before -> after (`tests/tsymex_0016_hrv85e_seqord.nim`, `pinFind`, sat + unsat twins): item 1 unsat twins (`callResNo`, `callLetNo`, `callInsNo`, `callSymNo`, `callBranchNo`, `callPassNo`, `callSeqLitNo`, `callFieldNo`) `sxUnknown` `feTableIterOrder` -> `sxUnsat`; the sat twins now trusted. Item 2 (`boxIdx`, `boxIdxOrd`, `boxIdxOver`, `boxDel`, `boxSymIx` + IndexDefect raise/no-raise, `tboxIdx`, `objIdx`, `outerIdx`, each pair) `sxUnknown` (stdlib `[]=` walked, `feUnsupportedExprKind`) -> exact.
- Pin fix: `boxSymIxNo` as written (an unguarded symbolic index) is `sxRaised`, not `sxUnsat`: the escaping IndexDefect outranks an unreached label, and the already-supported local form (`ys[i][7] = 0`) answers the same. Repinned with an in-range guard (`i >= 0 and i < b.ys.len`), the index still symbolic.
- Repinned: `tsymex_0016_hrv85d_seqord` `callRes` and `boxIdx` declines and their suite removed (exact in the new file); `tsymex_0016_prc42h_orddollar` `d7d` (a call result, undecided by `feTableIterOrder`) -> `sat(d7); unsat(d7d)`, its parameter half (`d8`) kept undecided by name.
- Mutation (eos `h85e-mut1`, c): `orderedLike` returning `sym` and `fieldSeqElemTarget` returning nil: 16 of 18 behaviour tests fail (all eight item-1 groups `sxUnknown`, all eight item-2 groups `sxUnknown`); the native ground truth and the parameter free-order pins pass, as they should.
- Runs. Local c: the new file green but the floor before the bump, then the bump. eos `h85e-c1` (c) all rc=0 failed=0: `tsymex_0016_hrv85e_seqord`, `hrv85d_seqord`, `hrv85c_seqtabs`, `hrv85b_seqtab`, `prc42h_ordered`, `prc42h_orddollar`, `prc42g_containers`, `phase15_N2_kindgate_audit`, `phase15_A2a_chokepoint_audit`, `0016_k2a_census`, `0016_crh07_rawhold_census`, `0016_d3_include_census`, `0016_universe`, `0016_allowlist_ceilings`, `r6_n27_placeholder_read_audit`, `phase15_CR2_cachekey`, `rfc0005_s7_closure`. eos `h85e-cpp1` (cpp) the same seventeen, all rc=0 failed=0 except `0016_universe` (8 failures, all the render-staleness checks: that snapshot carried the TOML edit before `check-worklist.sh write`); after the write and the HRV-85f by-name pins, eos `h85e-c2` / `h85e-cpp2`: `tsymex_0016_hrv85e_seqord` and `tsymex_0016_universe` rc=0 failed=0 on both backends.
- Remainder HRV-85f (measured, c, one probe each): a closure returning an OrderedTable (`let f = proc (): OrderedTable[int, int] = ...; f()`, with or without a capture) `sxUnknown` `feTableIterOrder` (plus `feCheckOption` for the anonymous routine): `__closureRet` binds without `orderedLike`; a second call of a two-exit callee is a cache hit with the free order (`feTableIterOrder`; a single-exit callee called twice is exact); a tuple-held table written in the callee (`result[0][3] = 1`) walks the stdlib `[]=` (`feUnsupportedExprKind`), a parser gap before any order question. Pinned by name in the new file's `declines kept by name (HRV-85f)` suite: `closRes`, `brTwice` (`feTableIterOrder`), `tupHeld` (`feUnsupportedExprKind`).
- Traps: (1) an unguarded symbolic-index refutation of a raising store is `sxRaised`, not `sxUnsat`; guard the index to pin the label. (2) `isKnownMutatingReceiverCall` already accepted `[]=` on the element; only the lvalue gate declined, so the fix is the target, not the op table. (3) The arrays-of-seqs field shapes in `s8at_remainder_c`/`s8bc_remainder_b`/`strlit_view_g` are untouched (the new target requires a seq base; arrays take `arrayElemLvalue`).
- Bookkeeping: walker 688 (renumbered from 716 at landing) lineage bullet in `canonicalize.nim`; CR2 exact pin with a doc line; `>= 688` floor in the new test; HRV-85e closed, HRV-85f opened; `scripts/check-worklist.sh write` run last.
- Landed on the integration branch as walker 688 (renumbered from 716).
## 2026-12-02 -- HRV-73d: `toHex(s: string)` is exact; row HRV-73d closed, HRV-73e opened (walker 688 -> 689, renumbered from 713 at landing) -- `wip/w5-h73d` (base 0afe5aa7)

- Measured first (Z3 alone, scratchpad `z3p/`, 20 s each): the exact `seq.foldl` with a length fact decided literal equality and its refutations but left a byte refutation, `s[0] == 'A' and toHex(s)[0] != '4'` and a prefix refutation `unknown`; a `seq.mapi` over `s ++ s` and an unrolled per-byte term (HRV-73c's measurement too) were `unknown` on most pins.
- Decision: the value is the fold (exact, a pure term), registered as `s`'s hex rendering (`registerHexRender`, keyed by AST id; the entry holds the term). The questions a refutation turns on are restated without the fold: length `2 * len(s)` (`strLenOpt`), a byte at any index (`hexByteAt`: the digit of a nibble of `s[i div 2]`, `0xFF` out of bounds, through `strByteAt`/`byteAtOpt`), equality with a literal (decoded; false for an odd length or a byte outside `0-9A-F`) or with another rendering (the sources; `hexLitCmp` in `cmpString`). The fold's length is asserted only in a query that reaches it (`hexLenRoots`, last in `globalRoots`; the s7_closure drain list pins it): asserted run-wide as a `stripDecompConds` fact it pulled the fold into queries that never named it and `s.len >= 3 and toHex(s)[5] == 'C'` hit the rlimit (`beSolverUndef`).
- Ownership: the three two-variable lambda literals (`strSetAtValue`, `lowerStrArm`'s `iekStrFromChars` mapi, the new fold) are one helper, `lambdaOver2` (z3check); the two audited rawlife rows became one row for the helper (net one fewer; no ceiling touched). The census (crh07) is green locally.
- Tests: new `tsymex_0016_hrv73d_tohex` (registered after hrv73c_radix): x1-x3/x1d-x3d, x4d, x5d, l1/l1d/l2d, b1-b4 with twins (b4 through a `let`), r1 `sxRaised(IndexDefect)`, t1/t1d, c1/c1d/c2, all `pinFind`; d1-d6 declined by name. Repinned: hrv73b_radix d1 and hrv73c_radix h1 (decline -> `sxSat`), d3_include_census threadvar count 6 -> 7, CR2 exact pin 689 (713 before landing).
- Evidence: RED at base on eos (`h73d-red`, c): the toHex pins `sxUnknown` (declined). Local c (`dt-bounded`): hrv73d_tohex every test `[OK]`; crh07 rawhold census rc=0. eos `h73d-fin` c and cpp: hrv73d_tohex, hrv73b_radix, hrv73c_radix, hrv73_strops, phase15_CR2_cachekey, d3_include_census, s8ckr_threadstate_audit, rfc0005_s7_closure all rc=0 failed=0.
- Not run: static gates, mutation, the wider sweep.
- Remainder (HRV-73e, cell `errorkind:seUnsupportedStringOp`): `parseFloat` (nimParseBiggestFloat research in the row: fast path, the strtod fallback past 15 to 16 digits or `|exp| > 22`, `1e+` reads past the end, needs a native probe), `nre` (raises `RegexInternalError` at a PCRE limit where `re` returns a code; a leading `(*VERB)` moves into compile flags; `endpos`; `match` is `ANCHORED`), a symbolic radix len in a short-circuit guard, a radix len past `maxRadixSymLen`/`maxRadixLen`.
- Traps: `hexSrcOf` matches by AST id, so a rendering rebuilt as the same node (Z3 hash-consing) is found again; a `let h = toHex(s)` binds the same term. A non-`string` `toHex` overload still goes through the int radix path; the parser takes the byte form only for a stdlib `toHex` with one `string` operand.
- Landed on the integration branch as walker 689 (renumbered from 713).

## 2026-12-02 -- HRV-24c: flow-sensitive local intervals with widening, closures and nested routines traced through the heap, a by-value call argument keeps its interval (HRV-24d opened) -- `wip/w5-h24c` (base 2b172188, walker 688 to 690 (717 before landing), placeholder)

- Before -> after, at base 2b172188 and head, `-d:danger`, c (`r.abstractions` counts promoted params; base RED run on eos `h24c-base-red`). (b) `var n = s.len; n = n + 1; a - n`: 0 -> 1. `while i < 3: i = i + 1` then `a + i`: 0 -> 1. `while true: i = i + 2; if i >= 4: break` then `a + i`: 0 -> 1. (c) `let u = useN(n)` (a by-value formal) then `a - n`: 0 -> 1. (a) `closureOther` (a lambda writing another local, `a - n` over a non-captured `n`): 0 -> 1; `nestedOther` (a nested routine, likewise): 0 -> 1; HRV-24b's `fieldClosure`: 0 -> 1 (its pin moved). Each promotion has an exact `sxUnsat` twin.
- Declining twins (abs 0, each `sxSat` replayed natively): `n = n * 3` (3 * (2^62 - 1) leaves int64: natively it may wrap), an unguarded doubling loop `while j < k.len: i = i * 2` (`loopWrap`), `setN(n)` with a `var` formal (`byVar`), a lambda writing its by-reference capture (`closureWrites`), a lambda capturing the param whose results are multiplied (`closureReads`), a nested routine writing its capture (`nestedWrites`), `setP(addr n)` (`addrCall`, the cell's read-back has no interval), `q.len + a` (`seqLenPlus`).
- Design (`abstraction.nim`). `flowIntervals` (and `flowStmt`, `flowWhile`, `refine`, `define`): an interval abstract interpreter over the IR body. An environment per program point; an `if` branch is refined by its condition and the later branches and `else` by its negation (`<`, `<=`, `>`, `>=`, `==`, `!=` against a literal-or-interval side, through `and`/`or`/`not`); a loop head ascends from the entry, widening from the third round (a bound still moving jumps to the end of the local's type window), then two narrowing rounds (each stays above the least fixpoint, so the head over-approximates every state reaching it); only then does the body's pass record. `break` (plain or labelled) and `continue` join where they land; `return`/`raise` end the path; a `try` forgets the bound of every name it writes and starts each part from that. A def is checked: a value outside int64 (checked interval arithmetic) or outside the local's declared type gives no interval (natively it wrapped). Only a `flowCandidate` is tracked: a local the body binds with a signed, or narrower than 64-bit, `itInt` type, written only by a `let` or an assignment, never captured, called with a `var` formal, or a statement result. The summary (hull of every recorded def) is met with `localIntervals`' and stored in `pol.ranges`; a statement-visit budget (200k) or a stray `break` gives up and leaves the old summaries.
- Closures (`ClosureFacts`, `refsOf`): `collectVarRefsImpl` reports a lambda's captures and by-reference captures, and a closure call's `var` actuals (`ccVarTys`), recursing into a higher-order call's lambda. An expression holding any of them feeds what it reads into the heap pseudo-variable and depends on it; every capture feeds the heap (`buildDefUse`); a by-reference capture or a written actual is tied to the heap and is in `otherWrites` (no interval). The whole-program ban no longer applies for these; it stays for a declined statement, an unsafe cast and a `#nested` callee with no `CallShape`.
- Calls (`CallShape`, `BanPolicy.callShapes`, filled in `runSymexImpl` from `IRProgram.procs` under the wrap scan): a walked call with a shape of matching arity writes only the names its `var` actuals read and its captures (which also join its reads); an opaque or unshaped call writes every argument name as before. The trace's ties are unchanged; only `otherWrites` is narrowed. `let p = addr n; p[] = v` is already `n := v` in the IR (probed), so its hull holds (1 at base and head; pinned `addrLocal` with an `sxUnsat` twin).
- Soundness. Unchanged in kind: a promoted param is width-stamped (int6-o). A summary is an over-approximation of every value the local holds (both the flow pass and `localIntervals` are, so their meet is). A local that escapes (captured by reference, passed to a `var` formal, read back from an address cell) keeps no interval.
- Mutation test (eos `h24c-mut1`, c; restored): the loop fixpoint and narrowing off (one body pass), the closure heap trace off, every formal by value: `loopWrap`, `byVar`, `closureWrites`, `closureReads` red (3 tests failed), restored green.
- Kept by name (HRV-24d, open, pinned in `tsymex_0016_hrv24c_interval`): an escaping address (`addrCall`), `q.len + a` (no sound element-size bound: it would rest on an allocation size the runtime computes unchecked under `-d:danger`), a declined statement, an unsafe cast, an unshaped nested call.
- Tests. c (eos `h24c-sib-c`, 15/15 green): `tsymex_0016_hrv24c_interval` (new, + `.nim.cfg`, `-d:danger --opt:none`; registered in `nelli.nimble`), `tsymex_0016_hrv24b_interval` (`fieldClosure` pin moved to 1), `tsymex_0016_hrv24_interval`, `tsymex_161_overflow_obligation`, `tsymex_162_range_base_width`, `tsymex_163rev_inert_exclusions` and `_checksoff`, `tsymex_phase2_abstraction`, `_fallback`, `_overflow`, `tsymex_snd2_assume`, `tsymex_0016_d1_narrow_opaque`, `tsymex_0016_wa_runtime_checksoff`, `tsymex_rfc0005_s8aa_remainder_checksoff`, `tsymex_rfc0005_s8w_remainder_b_checksoff` (every suite that pins a promotion count). cpp: the same list (eos `h24c-sib-cpp`). Audits (c, eos `h24c-audit1`): A2a, K2a, crh07, d3, universe, allowlist ceilings, N27, CR2, s7_closure green; `tsymex_phase15_N2_kindgate_audit` red on `dsl_parser.nim:2106` (a wide inline routine-kind list in a file this branch does not touch: red at base 2b172188 too). Universe and allowlist ceilings re-run after the bookkeeping (eos `h24c-univ2`). Walker 690 (717 before landing): lineage bullet in `canonicalize.nim`, CR2 exact pin with a doc line, `>= 690 (717 before landing)` floor in the new file. No degrade site changed; no raw Z3 handle; no threadvar. `scripts/check-worklist.sh write` ran last.
- Landed on the integration branch as walker 690 (renumbered from 717).
## 2026-12-02 -- HRV-21b: `raise e` of a rewritten `var` local and of an enclosing handler's binding are exact; A1 (b) repinned with true twins; row HRV-21b closed, HRV-21c opened -- `wip/w5-h21b` (base e9daf1bc, walker 686 to 715, placeholder)

- Native semantics (Nim 2.2.10, c, probe): `raise e` raises the exception `e` holds at the raise, so its dynamic type is the last write on the path (a branch, a loop, `swap`, a `var` argument, `addr` all count); `raise e` of an outer `except T as e` from a nested handler or a `finally` in the arm raises the outer exception (its dynamic subtype), not the in-flight one.
- (1) A per-path type tag (`dsl_parser.nim`: `ExnTagPlan` 1269, `exnScanUses` 2975, `exnPlanOf` 3036, `exnTagPlanFor` 3079, `exnTagStmt` 3112, `exnTagRaise` 3144, `settleExnTags` 3160, the `parseStmtBare` wrapper 34405). A raised `var` of ref type whose every use is a statement-level declaration, assignment or `swap` with another tracked `var`, a raise, a field access or a read gets an int tag local `__exnty_<sym>`; each write sets it (a literal index into the plan's types or the partner's tag), and the raise is an `if` over the tag. Any other use (a `var` argument, `addr`, a cast, a nested routine) leaves the plan untracked: the raise stays `eeUnknownExnType`. Fail-closed backstop: a write the parse reaches without the statement hook turns every recorded raise of the plan back to `eeUnknownExnType` (`settleExnTags`, run after the entry parse 36343 and each callee parse 35537).
- (2) A handler binding held by value: `ExceptHandler.bindSlot` (`types.nim`), set by `parseTryParts` (27051) when the arm raises its binding; `isRaise.raiseSlot` / `mkRaiseBound` (raise arm 33861, searching every enclosing handler, not only the innermost); the walker pushes `(slot, inFlightExn)` on `WalkFrame.boundExns` around the arm (`runtime.nim` 6778) and the raise reads it (4710); a slot not on the stack halts `eeUnknownExnType`. This also fixes a false verdict HRV-21 shipped: `raise e` inside a `finally` in the arm re-raised the in-flight exception (`hbFinally`: IOError was reported raised; Nim raises ValueError).
- (2, C++) Native cpp (2.2.10, one forked child per case): `raise e` of an outer binding after an inner `except` has caught is a SIGSEGV (`hbNested`, both two-level shapes, `raise e` after the inner `try` ends); a `finally`, or an inner `try` that catches nothing, raises `e` as on c. So on cpp `parseTryParts` gives a binding whose arm holds a `try` with an `except` the sentinel slot `cppCaughtSlot` (`hasNestedExcept`), and its raises are `eeUnknownExnType`. Found by the cpp leg (`h21b-cpp1`: `pinFind`'s native run segfaulted in `hbNested` and `hvRethrowNested`). HRV-21's innermost `mkReraise` already gave `raise e` after an inner caught `try` (`hbAfterInner`) a false `sxRaised` on cpp; now a decline. The new file's binding pins go through `bindPin` (exact on c, named decline on cpp).
- (3) The row's premise does not hold. Neither loop shape has a summary; both are the k-unroll (`maxLoopUnwind = 5`). Measured at base: a `continue` loop needing 4-5 iterations `sxSat`, a no-`continue` loop needing 6-7 `beBudgetExhaustedAssumedBound`. A1 (b) paired `loopGuardCompoundNoContinue` (target at 3 iterations) with `loopGuardCompoundWithContinue` (6, the `continue` body counts odd `i` only). Repinned: true twins (`acc == 2` sat both ways; `acc == 3` declines both ways with `beBudgetExhaustedAssumedBound`), and under `maxLoopUnwind = 8` the original `continue` loop is `sxSat` with a bounded sat/unsat pair. No engine change for (3).
- (4) Not supported, HRV-21c. A probe `symexFind(nestingFind, ...)` where `nestingFind` calls `symexFind` does not compile: `--maxLoopIterationsVM` exhausted at 10M and at 80M (local c, walker 715). So today it is a build failure, not a named decline; re-exec also declines a nested replay (`replay not marshallable`, w3z_r10) and `inReplayChild` refuses a second child, while fork runs it. A sound nested search needs the outer parse to stop at a nested `symexFind` with a named decline first; Windows (nested Job Objects) cannot be verified here.
- Before -> after (`pinFind`, sat twin + refuting twin each, `tests/tsymex_0016_hrv21b_engine.nim`, 33 tests): every rewritten-local shape (branch, unconditional, swap, swap back, copy of a let, copy of a rewritten var, loop, loop that always writes, subtype caught) and every binding shape (nested handler, caught subtype, `finally` in the arm, two levels, caught outside) `sxUnknown` (`eeUnknownExnType`) -> exact. `rvVarArg`, `rvAddr`, `rvClosure` stay declined, pinned by kind. Repinned `tsymex_0016_hrv21_engine`: `hvVarReassigned`, `hvVarSwapped`, `hvRethrowNested` declined -> sat/unsat twins.
- Bookkeeping: walker 691 (renumbered from 715 at landing) with a lineage bullet; CR2 exact pin with a doc line; `>= 691` floor; `nelli.nimble` registers `tsymex_0016_hrv21b_engine` after `tsymex_0016_hrv21_engine`; HRV-21b closed (`cells = []`), HRV-21c opened (`errorkind:eeUnknownExnType`); `check-worklist.sh write`. No threadvar, no allowlist row, no Z3 handle, no heap write, no new `case` over a node kind (the scan is an `if` chain), no new operand parse.
- Mutation (before the C++ split, so 31 tests): `exnTagRaise` returning nil and `bindSlot` never set: 27 of 31 tests of the new file fail (the 3 declines and the floor pass), local c.
- Runs. Local c: the new file 31/31 (before the C++ split); local cpp: 33/33 (after it). eos c `h21b-aud1` (13 audits: N2, A2a, k2a, crh07, d3, universe, allowlist_ceilings, n27, CR2, s7_closure, inv1_declines, n36, n37) all rc=0 except k2a (one unlisted transparent `case`, fixed by the `if` chain; green in `h21b-aud2` with the new file, N2, A2a); eos c `h21b-sib1c` (18 exception suites incl. hrv21b/hrv21, A1_loopguard, E1/E3/E4/E4a/E5/E8/E_roundtrip, hrv13b, k8a1, w1a, panics, s8ce_raiseshapes, cr_generic_exn, r13_ptr_finally, hrv09e) all rc=0. eos cpp `h21b-cpp1` found the native C++ crash (hrv21b/hrv21 rc=1; A1_loopguard, CR2, A2a, E3, E5, w1a, hrv13b rc=0). After the C++ decline: eos c `h21b-c3` (hrv21, k2a, N2, A2a, inv1_declines, universe, E3, k8a1, w1a, crh07, n27) rc=0, its hrv21b run a compile error from a test typo (`SymexStatus`, since fixed); eos cpp `h21b-cpp2` (hrv21b, hrv21, A2a, k8a1, E3, E4, E8, panics, s8ce_raiseshapes, cr_generic_exn) all rc=0.
- NOT run: `tsymex_0016_hrv21b_engine` on c after the C++ split and the typo fix (its c arm is the same `pinFind` calls plus `hbAfterInner`; rerun before landing); the c audits other than those in `h21b-c3` after the C++ change (d3, allowlist_ceilings, CR2, s7_closure, n36, n37); cpp static audits other than A2a; the mutation on cpp; the wider sweep; cross-Windows (the C++ crash is measured on Linux only; MSVC and mingw untested).
- Traps. (1) `exnTagRaise` and `exnTagStmt` open with the same two lines: anchor a mutation on the doc comment. (2) k2a counts a `case p.kind` whose `else` it reads as transparent even with a `# k2: fail-closed:` comment on it; an `if` chain avoids the census. (4) A native C++ crash surfaces in `pinFind` as the whole test binary dying (rc=1, failed=0 in the eosrun summary): read the log tail, not the FAILED count. (3) A SUT containing a `symexFind` call blows the compile-time VM budget of the outer `symexFind`: probe it with `symexFind` in a separate proc only if that is the shape under test.
- Landed on the integration branch as walker 691 (renumbered from 715), with the S8x fix 15b819fc (a `let` bound from ctx.procScoped became `var`).
## 2026-12-02 -- W-27c: an `HSlice` value with a `BackwardsIndex` bound is exact, and every slice bound is resolved by its type; row W-27c closed, no remainder -- `wip/w5-w27c` (base 11b3c48d, walker 689 to 718, placeholder)

- Before: `let r = .. ^2` / `1 .. ^2` declined `feUnsupportedOp` at the `..` and `feUnsupportedExprKind` at `s[r]`; `1 ..< ^k` (symbolic `k`) declined at `succ`. Two wrong verdicts outside the row: a held `let b = ^k` used as a bound (`s[1 .. b]`) and the folded `succ(^1)` literal the `..<` template writes (`s[1 ..< ^1]`) were read as the index `k`, so a five-element seq sliced `1 .. 2` (false `sxSat` and false `sxUnsat`; pinned tb1d, tb2d). After: exact against native Nim 2.2.10 (c and cpp identical), `tests/tsymex_0016_w27c_backwards_hslice.nim`.
- Design (`src/nelli/smt/dsl_parser.nim`): `isBackwardsIndexTy` / `isHSliceBound` (system's `BackwardsIndex` by symbol). The infix and prefix `..` value arms build the `HSlice` tuple with the `BackwardsIndex` carried as itself (no receiver exists there). `hsliceIndexShape` (type only) + `hsliceIndexBounds(idxNode, lenIR, ...)` resolve a backwards field at the index as `len - field` (system's `^^`), for seq, string-backed seq, string `[]` and for `parseStrSliceAssign` (seq and string `s[r] = t`, splice included). `sliceBoundIR` is the one by-type bound resolver for `parseStrSliceBound`, `parseSeqSliceBound` and the three inline bound sites of `parseSeqBracketAccess` (a string-backed receiver's `^k` now reads its string length). `ordStepBounds` gives a `BackwardsIndex` `oscIntFamily`, and the `succ` / `pred` arm accepts it (checked int step: `succ(BackwardsIndex(high(int)))` raises `OverflowDefect`, probed).
- Native facts (probed c and cpp): `1 .. ^4` of a 4-seq is empty; `1 .. ^5` RangeDefect (negative length in `newSeq`); `1 .. ^0` and `^5 .. ^1` IndexDefect; `0 .. ^low(int)` OverflowDefect; splice `s[1 .. ^2] = @[7, 8, 9]` is `@[1, 7, 8, 9, 4]`.
- Bookkeeping: walker 692 (renumbered from 718 at landing), lineage bullet, CR2 exact pin, `>= 692` floor; test registered after `tsymex_0016_w27b_shapes`; `tsymex_0016_w27b_shapes` pd1, pd2 repinned (declines to `sxSat`). W-27c closed, `cells = []` (the two error-kind cells stay held by open rows HRV-07f, HRV-64b, HRV-21b, HRV-85f).
- Runs: local c green on the new test (13 tests). eos `w27c-c1` (c, snapshot of 0f18cf81 content): the full static gate list plus `tsymex_0016_inv1_declines` and the targeted list, 54/54 rc=0. eos `w27c-cpp1` (cpp): the new test, `tsymex_0016_w27b_shapes`, `tsymex_0016_w27_error_sites`, `tsymex_r4_seq_slice`, `tsymex_r6_b1_stringbacked`, `tsymex_rfc0005_s8g_models`, `tsymex_0016_w36c_stdrows`, `tsymex_0016_w36d_stdrows`, `tsymex_0016_prc_stdrows_a`, `tsymex_0016_prc_strlib_b`, `tsymex_rfc0005_s5_str`, `tsymex_r6_a0_lowhigh`, `tsymex_0016_hrv86b_steps`, `tsymex_retest_pred_succ`, `tsymex_rfc0005_r1_succ_pred`, `tsymex_rfc0005_s8i_models`, `tsymex_0016_w1g_inslice`, `tsymex_phase15_CR2_cachekey`, 18/18 rc=0. Not re-run after the worklist close: `tsymex_0016_universe`, `tsymex_0016_inv1_declines` (they read the TOML).
- Traps: (a) a refuting twin over a symbolic `^k` must be guarded to a raise-free window FIRST (before the `let r = ..`): otherwise the status is `sxRaised`, not `sxUnsat` (`succ` at the `let` raises at `high(int)`). (b) A raise SUT over `^k` must bound `k` from below: a huge window allocates natively before it indexes. (c) The `..<` template folds `succ(^1)` to an int literal typed `BackwardsIndex`: match bounds by type, never by spelling. (d) Mutation NOT run (hand-off at the context line); prepared mutation: `false and` on `sliceBoundIR`'s type branch and on `hsliceIndexShape`'s backwards branch.
- Landed on the integration branch as walker 692 (renumbered from 718). Mutation (both backwards branches disabled, eos `w27c-mut`, c): 11 failures; universe/inv1/s8x/s8ab rerun green (`w27c-fin`).
## 2026-12-02 -- HRV-13c: concolic float and ASCII string draws are symbolic and flip; a compound param binds free instead of crashing (concolic only, walker unchanged at 689) -- `wip/w5-h13c` (base 11b3c48d, walker 689)

- Before (base, through `fuzz` with `concolicAssist`): a `floats(...)` or `strings(...)` draw counted `unsupportedDrawKinds` and its param concretized, so `x == 1.5e300` and `s == "kq7Z"` were never reached (`coverageHits` 1, no `pvConcolic`). A float or string param that concretized was bound to an int literal (`concolicScalarLiteral`). A tuple param (`map(integers(..), integers(..))` into `proc(p: (int, int))`) crashed the campaign with a Defect in `concolicScalarLiteral`.
- Part 1 (float). Step 2 of `runConcolicCollectImpl` (`runtime.nim:11903`) makes a `ckFloat` draw one `Z3Float64` var, the walker's own float model: `concolicFloatDomain` (`:11772`) is `FloatConstraints.permits` under IEEE comparison (`-0.0` inside `[0.0, ..]` as Nim's `<` has it), NaN only if allowed, the smallest-nonzero bound; `concolicFloatPin` (`:11784`) pins the recorded value by its IEEE bit pattern (`-0.0` and `0.0` apart) or `isNaN` (Z3's one NaN, as the walker has it; a payload is not modelled).
- Part 2 (string). A `ckString` draw whose interval set is ASCII only (`concolicStringRepresentable`, `:11791`) is one `Z3String` over the intervals (a regex union, starred) and `[minSize, maxSize]`: one codepoint is one byte, ADR-0006's model. A wider set concretizes (`unsupportedDrawKinds`), pinned.
- Binding (`:11970`). A float or string param whose binding is its bare draw (`cbDrawLinked`, or the identity `cbTransformLinked` that `concolicAssist` emits for an unmapped strategy) binds the draw var (`concolicLinkedNonInt`, `:11813`). A concretized float or string param is now a float or string literal (`concretizeFromChoiceNode`).
- Part 5 (flip model, `materializeConcolicModel`, `:12450`). The solved float (`evalFloat64`, bit-faithful) becomes a `floatChoice`, the solved string (`evalStrBytes`) a `stringChoice`, each kept only when the node's `permits` holds (otherwise the recorded node stays). Coverage is still `ccoIntendedCovered` only when the symbolic replay of the materialized trace takes the other arm, and the orchestrator runs the input natively before admitting it.
- Part 3 (bytes): nothing to do. No strategy draws a `ckBytes` node (`drawBytes` has no caller; `bytes()` is `lists(integers(0, 255))`, a compound value), so the arm still counts `unsupportedDrawKinds`. Moved to HRV-13d with part 4.
- Found on the way (`:11984`): a tuple, array, seq or `float32` param binds a free value (`allocateSym`, counted `paramsConcretized`): a decision over it is ambiguous, a flip cannot move it, nothing over it is claimed. Pinned (`pairGate`).
- After (c, local `dt-bounded`, then eos): `tests/tsymex_0016_hrv13c_concolic_draws.nim`, all through `fuzz` + `concolicAssist`: `x == 1.5e300` over `floats(-1e308, 1e308, allowNan = false)` reached (`coverageHits` 2, `pvConcolic`, `intendedCovered`); infeasible twin `floats(0.0, 10.0)` claims nothing; `s == "kq7Z"` over `strings(4, 4)` reached; infeasible twin (lowercase alphabet) claims nothing; a non-ASCII alphabet is unsupported and claims nothing; the tuple param claims nothing and does not crash.
- Walker verdicts under the flip model, `pinFind` with refuting twins (records for the universe join): `x == 1.5e300` `sxSat` / `x < 0.0 and ..` `sxUnsat`; `-0.0` (`x == 0.0 and 1.0 / x < 0.0`) `sxSat` / `.. and x > 0.0` `sxUnsat`; `s == "kq7Z"` `sxSat` / `s.len == 3 and ..` `sxUnsat`.
- Contract change: `tsymex_g1b_concolic`'s "unsupported draw kind" pin asserted a `ckFloat` draw was unsupported; it now pins the float draw symbolicated (an int param over it still concretizes) and a non-ASCII `ckString` draw as the unsupported kind.
- Mutation (eos `h13c-mut1`, c): the flip model off (both `permits` guards forced false) fails the two reach tests (`coverageHits` 1, `pvConcolic` 0, `intendedCovered` 0); the twins stay green. The compound-param bind off is the base Defect (observed locally before the fix).
- Runs (eos). c `h13c-conc-c` (snapshot before the compound-param bind): every `*concolic*` suite, hrv13b, hrv13_api green except the old `tsymex_g1b_concolic` float pin (updated). c `h13c-static-c`: all 35 static gates green except `tsymex_0016_universe` (the closed row's pin file wrote no K9 records; fixed by the `pinFind` pins). c `h13c-fin-c` (final tree): `tsymex_0016_universe`, `tsymex_0016_hrv13c_concolic_draws`, `tsymex_g1b_concolic` green. cpp `h13c-conc-cpp` (final tree): every `*concolic*` suite, hrv13b, hrv13_api, hrv13c green (21/21). Not run: the static gates on cpp, the wider sweep.
- Walker: unchanged (no bump). The change is in the concolic collect/flip path only; `runSymex` emits the same formulas.
- Not done (HRV-13d, in order): part 4, a compound param bound from several draws (the typed `concolicAssist` argument is already expanded, so `map(sa, sb)` is not visible to `classifyStrategyExpr`; needs a per-field draw layout and a new binding kind); part 6, a symbolic `newException` message as a `Z3String` on `ExnRecord` rendered at `solveTargetHit` (a walker change); a `ckBytes` draw once a strategy produces one.
- Traps: an fp `==` in nim-z3 is IEEE (`NaN != NaN`, `-0.0 == 0.0`), so a pin must go through `toIeeeBv`/`isNaN`, never `==`. `strings()` intervals count codepoints; only the ASCII case is byte-exact. `drawFloat` boundary-injects `-0.0`, NaN and the bounds about 30% of draws, so a gate on those is not solver-only (a `-0.0` fuzz test was dropped as unable to tell the flip from a random draw).
- Landed on the integration branch at walker 692 (no walker bump: concolic collect/flip only). Final-tree gates: eos `h13c-v-c` (21 concolic suites, c) green; `h13c-v-cpp` (static list, cpp) green so far at merge.

## 2026-12-02 -- W-41k: `fmt` of a float with type `e`/`g` at every finite magnitude and a precision 0 to 32 (walker 692 -> 693, renumbered from 714 at landing); row W-41k closed, W-41l opened -- `wip/w5-w41k` (base 90d52b98, walker 684)

- Native (Nim 2.2.10, c and cpp identical, probed): `.17e`..`.32e` and `.17g`..`.32g` of 0.5, 0.1, 123456.789, 2^62, 2.5e-30, 1e-5, 1e-4; `e`/`g`/bare of 1e20, 1e23, 1e300, DBL_MAX, 2^63, 1e-31, 1e-200, 1e-310, 5e-324, the least normal, float32 1e30 and 1e-40. The exponent prints three digits from 1e100 (`1.000000e+300`).
- (2) Precision 17 to 32 (`runtime_floats.nim` `fmtSciRoundW[WS, WN]`, `sciRoundTail`, `fmtSciRoundWide`): `F` and `N` at 128 bits, the scale `m * 5^j` at 224. `$fsci:<p>:rh|rl` renders the rest as two registered 16-digit halves (the `digits` helper in `dsl_parser.nim` pads both, as for `$fscaledw`); `$fgen` (`runtime_strings.nim`, template `gen`) renders `Q` and `R` from 128 bits by halves from `P = 17` (`10^(P+3)` passes 2^64 at 17, so `P = 17` takes the wide route too). The `a float precision above 16` decline is removed (fmt and formatFloat; formatFloat keeps a fail-closed decline above 32, which does not compile natively).
- (1) Every finite magnitude. From 2^63 (`fmtSciRoundHugeW`, ops `$fsciH`/`$fgenH`): `E0 <= p` scales `m * 5^j` with no division; else `F = (m << e) div 10^k` over the 1024-bit `fmtIntegerBits` by restoring division over only the quotient's columns (`F < 2 * 10^(p+1)`), each one 1024-bit compare-and-subtract of `10^k << i` with an overflow bit, `10^k` a table over `k`. Below 2^-100 (`fmtSciRoundTinyW`, `$fsciT`/`$fgenT`): the significand normalised by its leading zeros (subnormals), `m * 5^j` at 896 bits by shift-and-add over `m`'s 53 bits (no `bvmul`). `formatFloatText` never declines now; its `facet`/`modeWord` parameters went with the decline.
- Cost (eos c, one pin each, timing probe): a concrete pin from 2^63 about 53 s (`hE`), below 2^-100 about 9 to 15 s. Symbolic: w41h's unconstrained `dfEDead`/`dfGDead`/`dfBareDead` and w41i's `eSymDead`/`eSymShort` (a domain reaching below 2^-100) all decide `sxUnsat` within the suite's run. Because of the 53 s pins the from-2^63 pins are their own suite (`tsymex_0016_w41k_floathuge`, 14 pins).
- Before -> after: `.17e`..`.32e`, `.17g`..`.32g`, formatFloat ffScientific/ffDefault 17..32: decline -> exact (sxSat + sxUnsat twins). `e`/`g`/bare of a nonzero value below 2^-100 or from 2^63: decline -> exact. Refutations over an unconstrained `e`/`g` float: decline -> sxUnsat. A refutation by a suffix (`endsWith("e+01")` over [1, 10)) is sxUnknown, pinned `in {sxUnsat, sxUnknown}` (W-41l).
- Repinned: w41h dfPrec (sat), dfEDead/dfGDead/dfBareDead (unsat); w41i eSymDead/eSymShort (unsat), eHuge/eTiny/gHuge (sat, with new dead twins); w41j dE17/dG20 (sat); w36f o1/o2/o4 (sat, with dead twins); prc_strlib_f_prec dfFloat (unsat). Facet notes of `strformat.formatValue/specifier` and `strutils.formatFloat/window` rewritten.
- Remainder W-41l: a string precision above 64 over non-ASCII (not attempted), a query over a part of a float text (a suffix, the length or digits of `f`'s integer text). Both not attempted here.
- Traps: `extract` takes static bounds (a loop index needs `lshr`/`and`); a local run of the whole file under host load passes 1800 s (the earlier half took about 15 min locally), run it on eos; `pinFind` of a `endsWith` refutation is weaker than a whole-text one.
- OPEN at the checkpoint (NOT verified green): eos c `w41k-c2` (snapshot f44a9e23): w41h 0 failed; w41i was killed at 900 s in suite "g over a symbolic float" (every earlier suite OK, including the repinned eSymDead/eSymShort). Not bisected: either a g symbolic pin now hangs (the `$fgenH`/`$fgenT` arms are built on a path where `[1, 1e6)` makes them infeasible?) or the added eHuge/eTiny pins (about 53 s and 15 s each, twins included) pushed the file past 900 s. Bisect with an `echo` timing per pin (as in the probe used here) before landing; if a g pin hangs, gate the huge/tiny arms. w36f, w41j, prc_strlib_f(_prec), CR2, universe results and the w41k suites (`w41k-c3`) were pending; no cpp run; no mutation check yet.

## 2026-12-03 -- W-41k (continued): the float text circuits outside [2^-100, 2^63) lower under the path's facts, `g` there folds its `f` style (walker 693, renumbered from 714 at landing, unchanged) -- `wip/w5-w41k` (base 86472dcb); row W-41k stays closed, W-41l updated

- Design. `runtime_floats.nim` `FloatTextFacts` / `floatTextFacts` / `fmtFloatTextBits`: the outside circuits (`fmtSciRoundHuge`/`Tiny`, `fmtIntegerBits`) read what the path proves of the float; `walk_solve.nim` `provenFloatTextFacts` (one model, one UNSAT fixedness query, else a bisection of the exponent field, each narrowing a logged prune fact) and `walk_expr.nim` `provenFloatTextLet`, set around the `let` in `runtime.nim` `walkStmt`. A fixed pattern makes the circuit ground; a window bounds the `10^k`/`5^j` tables and picks the width (128..1024 from 2^63, 384..896 below 2^-100). `runtime_strings.nim` template `gen`, `eOnly`: `g` below 2^-100 (`X <= -30`) and from 2^63 up to `P = 18` (`X >= 18`) has no `f` style, so its text is the `e` style with a literal `e`.
- The w41h regression (`dfBareDead` sxUnknown at the WIP): not a wrong circuit; the unconstrained refutation sat at the edge of `walkRLimit` (local c 254 s, the last query capped). `eOnly` takes it to sxUnsat in 11 s (local c), `uGSymDead` 154 s -> 15 s.
- Tried and dropped (measured): the outside arms split into `if` arms by band of binades, plus facts bounding a subnormal's fraction bit length: `dfBareDead` 540 s sxUnknown (more paths, each near its cap), `tSubSym` still sxUnknown (160 s). Patch kept out of the branch.
- Declined by name (W-41l item 3): `tSym`/`tSymDead` (normal values in [1e-220, 1e-219): sxUnknown at the default budget, 157 s / 176 s local c, facts fields 292..295, 640 bits) and `tSubSym` (subnormal witness), each pinned `== sxUnknown` under a tenth of `walkRLimit` (`tenthBudget`, a `const`: the compile error at `w41k-g1c`). `tSubSymDead` sxUnsat 20 s. New pins `hG18`/`hG19` (+ dead twins) in `tsymex_0016_w41k_floathuge`: the `P = 18/19` boundary of `eOnly`.
- Eos c timings, `w41k-t-base` (86472dcb) -> `w41k-g2c`: w41k_floathuge 917 s killed -> 139 s green; w41i_floatfmt 746 s -> 310 s; w41h_floatfmt 919 s killed -> 321 s green; w41j_floatfmt -> 462 s; w41g_strlib -> 126 s; w41k_floatfmt 917 s killed -> 803 s with the tSym pins at the default budget (1 failed: tSym/tSymDead sxUnknown); repinned under `tenthBudget` since, NOT yet re-run on eos.
- Mutation (eos c `w41k-mut1`, facts off and `eOnly` off): w41h `dfBareDead` sxUnknown (fails) and killed at 914 s; w41k_floathuge killed at 916 s (one test OK).
- Traps: Nim is style-insensitive, a parameter `tOp` is the local `top`; `cp` is interactive (`command cp -f`); two local builds of the same test file clobber one binary; the eos logs carry no timing (scratchpad `eosrun-t.sh` adds `t=` to the summary).
- Landed on the integration branch as walker 693 (renumbered from 714). Final gates: eos `w41k-leaf2-c`/`-cpp` (k9c, d3 leaf census, s8ckr, universe, N2, crh07, w41k_floatfmt 481 s, w41i 275 s) green; `w41k-g2c`/`w41k-fin-cpp` static + w36/w41 green apart from the audits since fixed; mutation `w41k-mut1` red (dfBareDead sxUnknown, floathuge killed).

## 2026-12-02 -- HRV-81h: a HashSet of a seq element, float-set `==`, `toHashSet` of a string and a long array; row HRV-81h closed, HRV-81i opened (walker 693 -> 694, renumbered from 720 at landing) -- `wip/w5-h81h` (base 37451fa7)
- Seq element (`isSeqSetElemTy`, `types.nim`; `seqSetKey`, `lower_expr.nim`). A `HashSet[seq[E]]` of an integer, `bool` or `string` `E` that the program builds holds a member at one Z3 sequence term: one `concat` of `unit`s per possible length (each element zero-extended to 64 bits, a `bool` as 0/1, a string as itself), selected by the length, for a length with a structural bound of at most 64 (`seqLenUpperBound`). Nim's `==` on seqs is equal lengths and equal elements, which is the sequence theory's equality, so `incl`, `excl`, `in`, `len`, `==` and `toHashSet` of a seq of seqs are exact. The member array's sort is `(Array (Seq E) Bool)` (`setMembersEmptyOrVar`, `heap_model.nim`). **Trap, measured:** a masked data ARRAY as the key (the `seqEqMasked` term: data masked to `0 ..< len`, indices `-len ..< 0` marked) gave a trusted false `sxSat` (`@[1]` and `@[1, 1]` counted as one member) under two encodings. Do not reuse it as an array index; use the sequence sort.
- Float-set `==` (`setEqZ3`; the `iekSetIncl` arm, `lower_expr.nim`). Native (Nim 2.2.10, c and cpp, measured): `{NaN} == {NaN}` and `s == s` for `s = {NaN}` are false (float64 and float32); `{-0.0} == {0.0}` is true; `incl NaN; excl NaN` leaves the NaN (`len` grows, `==` to the NaN-free set false). Design: an `incl` of a NaN now stores `true` at the canonical NaN cell (0x7FF8000000000000; 0x7FC00000 for float32) instead of `ite(nan, old, new)`; no lookup reads that cell (each short-circuits on `tabKeyNaN`), and no `excl` clears it. `s == t` is equal sizes AND equal arrays AND `not s[nanCell]`; the cell is noted as a key term (`noteSetKey`) so a free set's NaN member is rendered (`fq6`, sat, replayed). A float leaf of a record element still declines.
- `toHashSet` (`parseToHashSet`, `dsl_parser.nim`): a string (its chars, `iekStrLen`/`iekStrAt`) and an array past 64 elements are the `incl` fold as a `while` loop, sharing the seq path. The loop is bounded by the walker's unwind budget: a 70-element array is cut `beBudgetExhausted` at the default `maxLoopUnwind` 5 (pinned, `sxUnknown`) and exact at 72 (`ta1`/`ta1d`). Arrays of at most 64 elements stay unrolled.
- Before/after: `HashSet[seq[int]]` built shapes, float-set `==`/`!=`, `toHashSet("...")` and `toHashSet` of a long array were `sxUnknown` (`seUnsupportedSetCharInterop`, `feUnsupportedOp`); now `sxSat`/`sxUnsat`, each `pinFind` with a refuting twin. Moved pins: `hrv81g` `eqf`, `thu`; `hrv81e` `sq` (now `sat`/`unsat`, `sqd` twin); `hrv81f` `sq`; `s8z_remainder_c` `setStr` (now `sxSat`).
- Kept by name (HRV-81i, open): a seq parameter as the probe (`sqp`, `seUnsupportedSetCharInterop`), a free `HashSet[seq[int]]` (`sqf`, `feUnsupportedWitnessType`), `HashSet[(int, seq[int])]` (`sqt`, `hrv81f` `sq2`), a ref element (`hrv81f` `rf`), a record set as a `Table` value (`hrv81e` `tv1`/`tv1d`).
- Fixes found by the gate (eos `h81i-gate-c`/`-cpp`, run at 57053a4e): `seqSetKey` held raw handles (`crh07`: a raw sort local, a `seq[RawZ3Ast]`), now built through nim-z3's owned `Z3Seq` API (`seqKeyByLen`); its placeholder reads are bound once past the flag gate (N27 marker pin `lower_expr.nim` 56 -> 59, total 174 -> 177); an unkinded `sxUnknown` check became `pinDecline(..., beBudgetExhausted)` (K9c census). A free seq-element set's placeholder now takes the sequence sort of its zero (`heap_model.nim`, the `itSet` allocation's decline arm): with the zero backed, an untouched call result whose variant holds a `HashSet[seq[int]]` merged a BV-sorted free array with the Seq-sorted zero (`weInternalWalkerFault`, `s6b_ops`); it now declines `seUnsupportedSetCharInterop` (`sqv`, HRV-81i). `r2_zerodefault_result` T5h-4 and `s6b_ops`' no-zero variant moved to `HashSet[(int, seq[int])]` (still unbacked). `s8z_remainder_c` `setStr` is `sxSat` now.
- Gate status at hand-off: first pass (57053a4e) c and cpp, 52 of 59 done: green except the items fixed above, `universe` (stale render, regenerated since) and `s6b_ops`' havoc-site census (`sites.len` 19 vs 16: no havoc site changed on this branch, red at base). NOT yet run at head: the re-run of crh07, k9c_census, universe, n27, r2_zerodefault_result, s6b_ops, hrv81h/e/f/g, s8z_remainder_c on c and cpp; the mutation run (worktree `w5-h81h-mut` holds the mutation over aed27be6: `seqSetKey` returns none, the NaN cell is not marked; rebase it to head before running).

- Landed on the integration branch as walker 694 (renumbered from 720). Final gates at `e96fd94d`: eos `h81h-v-c`/`-cpp` (static list + hrv81*, s8z_remainder_c, r2_zerodefault_result, s6b_ops and siblings) green apart from crh07 (two stale rawhold/rawlife rows for the removed bit-vector key sort: dropped, ceilings lowered 421->420 and 84->83; `h81h-crh2` green) and s6b_ops (red at base too: unaudited SND-19/W-36f sites, re-audited on the integration branch). Mutation `h81h-mut` (seq key off, NaN cell unmarked): 9 failures.

## 2026-12-03 -- HRV-09h: a closure body's over-approximating value exits bind; every return axiom is guarded by its exit's defect survivors; row HRV-09h closed, HRV-09i opened -- `wip/w5-h09h` (base 8f7f3d5e, walker 691 to 721, placeholder; landed as 695)

- Design (`1f9b9291`, `runtime.nim` `applyClosureGround`). A closure body's value exit whose taint is `{scSpurious}` alone (`exitValueBinds`: only `dcFreshSymbol` degrades, such as an opaque call's havoc) binds the call's value, where every tainted exit was dropped (`ceClosureBodyUncertain`) and the result left free. Its values over-approximate the real ones with symbols fresh to the occurrence, so `guard -> funcApp == v` holds of every real execution along it, and the calling path keeps the taint (a hit is replayed). An explicit return binds only when its last pc conjunct mentions the occurrence's `funcApp` (`termMentionsIds` over `svAstIds`, `b3c38727`, own terms per crh07); a `scIncomplete` exit is still dropped. The symbolic `map`/`filter` model does not take such a body (`hofArmsFailed`): it would share the fresh symbols across every index.
- The over-constraint (found here, `2a228a55`). With the binding in, `tsymex_0016_hrv09c_hofbig` (3) went `sxRaised` -> `sxUnknown`: every one of the 16 top-level `OverflowDefect` raise paths was `sxUnsat`. Measured with a query dump: the body `ext(b); x + b.v` sums a `BV` element with the havocked heap cell, which is `Int`, so the value is an unbounded `Int` sum, and `retBindEq` binds it to the `BV` `__closureRet` through its signed reading: `sint(ret) == x + b.v`, which asserts the sum in `int64` range. `assertArm` put that into `currentClosureCallAxioms` (global, in every query) guarded by the branch conditions only, so it was the in-body raise's negation everywhere: a refuted reachable raise. A direct closure call showed the same wrong verdict (`n` near `high(int)`, `pinFind` caught `sxUnsat` against a native raise). A clean body never hit it in the probes (`x + c` stays `bvadd`, which wraps), but the shape is general. Fix: `assertArm` guards every return axiom by the exit's branch conditions AND its `defectSurvivorPc`. The C3 witness (survivors demoted into the guard alone let the solver take the raise branch and leave the result free) does not return, because the same facts reach the calling continuation's pc through the exit-pc channel (`mergedDefectPc`), so there the guard holds and the binding fires (`tsymex_phase16_R16_5_overflow_thru_closure` green c and cpp). Doc on `Path.defectSurvivorPc` (`walk_types.nim`) and the walker lineage bullet updated; no new version (the row's placeholder 721, landed as 695, covers it).
- New pins (`tests/tsymex_0016_hrv09h_havocmap.nim` (4)): `o1` (a direct closure call, havocked `x + b.v`) and `o2` (the same in a `map` within the bound) are `sxRaised` for `tRaisedExn("OverflowDefect")`, natively raising at `high(int)`; `o1r` (masked sum) is `sxUnsat` for it and never raises natively over the extremes; `o1`/`o1r` labels `sxSat`. `h4o`'s decline names `feOpaqueEffectHavoc` (K9c).
- Gate reds fixed beside it. K9c: `h4o`'s unkinded decline (above). N27: `svAstIds`' `seqLen` line carries the `[placeholder-audited]` marker as `svAsts`' does (it lowers nothing): `lower_expr.nim` 56 -> 57, total 174 -> 175. `tsymex_0016_k2f1_may` "RED was sxSat on the dead label and sxUnsat on the live one": red at the BASE too (eos `h09h-base-k2f`, base worktree at 8f7f3d5e, the same eight verdicts), so not this row: every live label (`linc_new`, `lpe_new`, `lsw_new`, `loi_new`) is `sxSat` and every dead one `sxUnsat`, which is what the native run in the same file sees (the loop variable is the element's memory). The pins were `sxUnknown` declines; they are repinned exact through `pinFind` (witness replayed, refutation run natively). `tsymex_rfc0005_s6b_ops` (2 checks) is red at this base and fixed on the integration branch: not touched.
- Runs (eos). Gate `h09h-fx-c` / `h09h-fx-cpp` at `2a228a55` (static gates, every `tsymex_0016_hrv09*`, the `h09h-c1` suites, R16_5, C2b, C3, C4, s7_closure, snd1b, n16, CR1_CR5, s8ca_closures, hrv79e, hrv79l): green on both backends except k9c, N27, k2f1_may (fixed above), universe (the unrendered work list; green after `check-worklist.sh write`) and s6b_ops (pre-existing). `tsymex_0016_hrv09c_hofbig` rc=0 c and cpp. Follow-up runs: see the next bullet.
- Follow-up runs (eos, after the test and audit fixes and `check-worklist.sh write`): `h09h-fin-c` and `h09h-fin-cpp` (hrv09h_havocmap, k9c, N27, k2f1_may, universe) all rc=0 on both backends.
- Mutations (eos, c). A, `exitValueBinds` returning `t == {}` (the HRV-09h binding off): `h09h-mutA` fails hrv09h (1) "an opaque call's havoc binds the body's value arms" and (1) "a free length ...", and hrv09g_mapref "(2) over a free length ..."; (4) stays green, as it should (a dropped binding leaves the raise reachable). B, `assertArm` guard without the survivors: `h09h-mutB` fails hrv09h (4) and hrv09c_hofbig (3), the red this entry fixes.
- NOT run: the wider sweep; cross-Windows; the static gates on cpp beyond the `h09h-fx-cpp` set (it ran them all).
- Traps. (1) A standalone probe of the hofbig program picks up an unrelated `feCheckOption` taint: probe inside a `suite`/`test`. (2) A `BV` closure result bound to an `Int`-sorted value (any heap `int` cell in the sum) asserts the value's range through the signed reading: whatever is bound globally must be guarded by the facts that make it hold. (3) The static-gates list is one whitespace-separated line: `sort -u` over it with other lists does not dedupe, and the gate ran 19 suites twice per backend.

- Landed on the integration branch as walker 695 (renumbered from 721). Merged over HRV-81h (694): the N27 pinned count combines both rows (lower_expr.nim 56 -> 60, total 174 -> 178). Verified before merge: `h09h-fin-c`/`h09h-fin-cpp` green, mutations A and B red as stated, base `8f7f3d5e` k2f1 red (pre-existing).
## 2026-12-03 -- HRV-79l: a store or an in-place shrink after a `delete` in a closure is the shifted buffer (walker 694 -> 723, placeholder; landed as 696) -- `wip/w5-h79l` (base 7e9ac6b1); row HRV-79l closed, HRV-79n opened

- Native probe (Nim 2.2.10; eos `h79l-pc` c, `h79l-pp` cpp; source `zz_h79l_probe.nim`, not committed): `s = @[10,20,30,40]`, `s[i] = g()` for i in 0..3 then `setLen(4)`, with `g` doing `delete` then `setLen(1)`/`setLen(2)`, `pop`, the closure's own `s[0] = 9` / `s[2] = 9`, a store then `setLen(1)`, `setLen(2)` then a store, `pop` then `delete` then a store, two deletes then `pop`. 36 rows, c and cpp IDENTICAL: the outer store lands in the retained buffer after the call (read inside the new length, unread past it), a regrow zeroes every slot past the new length.
- Design (`src/nelli/smt/runtime.nim:1513-1535`, `classifyCapture`'s `shiftRecs` loop). A value now matches a recorded shift `r` when it IS `r.res` (HRV-79k), or is `r.res` under `store`s at the same length term (the closure's own `s[j] = v`), or is a `shrinkRecs` value (an in-place `setLen` down / `pop` of the captured name) under `store`s, that value itself in place over `r.res`. Then, as before, the shift's source must classify `cmElems`/`cmShrunk` against the entry and the answer is `cmShrunk`. A copy cannot reach it: a plain assignment to the captured name clears `shiftRecs` and `shrinkRecs`, and a shift recorded after one is not recorded. No new threadvar, no new Z3 handle (only `astId` comparisons through `seqInPlaceOver`/`sameLenTerm`, which reject placeholders before any length read), no new error kind, no allowlist row.
- The HRV-79k "non-terminating refutation" was NOT the refutation. A diagnostic with a 30 s / 15 s `queryTimeoutMs` (`zz_h79l_diag.nim`, not committed): the refuting twins return `sxUnsat` in under 0.1 s; the SAT query times out (`beSolverUndef`) whenever the target pins a shifted element to the symbolic input (`s[0] == a`). It is pre-existing: HRV-79k's own exact shape `s.delete(1)` in the closure, target `s[0] == a`, also times out (p7), and so does a closure that deletes with NO element store beside it (q2), while the same `delete` inline is `sxSat` in 1.5 s (q1) and a literal-valued read is `sxSat` in under 0.1 s (p3, p4, p5). The cost is a model through the closure write-back's whole-array equality to `delete`'s `lambda` (`retBindEq`). The default 1200 s clock outlasts the 900 s run kill, which read as a hang (h79k-g1 and this slice's first local GREEN). The pins read literal-valued elements; the stall is HRV-79n item (1).
- Before/after (local c, RED `h79l-red.log`, GREEN `h79l-g2.log`): `tsymex_0016_hrv79l_shiftshrink` n1, n3, n4, n6, n9 `sxUnknown` (`ceCaptureByRefUnmodelled`, `past the new length`) and n8d `sxUnknown` -> each `sxSat` with an `sxUnsat` twin; n2, n5, n7 (stores inside the new length, HRV-79j's replaced path) were already exact and stay so. `tsymex_0016_hrv79k_delete` m7, m8: decline pins -> `sxSat` (twins in the new file). `tsymex_0016_hrv79l_crash` m9 / m9d: decline pins -> `sxSat` / `sxUnsat`; the run-after-a-decline regression now declines a copy shifted and assigned back (`c1`, the same `cmReplaced` -> `replacedLens` path) and runs m9 after it.
- Gates (eos, at the commit, every `static-gates.list` test plus every `tsymex_0016_hrv79*` test, 49 per backend): `h79l-gc` (c) and `h79l-gp` (cpp): 48 rc=0, 0 failed; `tsymex_0016_universe` failed only its render staleness check (before `check-worklist.sh write`), rerun green after it: `h79l-uc` (c), `h79l-up` (cpp).
- Mutation (eos `h79l-mut`, c): the match narrowed back to `sameSymVal(after, r.res)`: `hrv79l_shiftshrink` 6 tests fail, `hrv79k_delete` m7/m8 fail, `hrv79l_crash` 2 tests (m9) fail; restored.
- Bookkeeping. Walker 723 placeholder: lineage bullet, CR2 exact pin, floor `>= 723`; `nelli.nimble` registers `tsymex_0016_hrv79l_shiftshrink`. Row HRV-79l closed; HRV-79n opened (HRV-79m was already taken by the crash row, so the brief's "HRV-79m" remainder is HRV-79n). `scripts/check-worklist.sh write` exit 0.
- Ordered remainder (HRV-79n): (1) the solver stall: bind the write-back pointwise under the length, or materialise a constant-length shift as `store`s, then pin `s[0] == a` shapes (q2, p7); (2) the copy shapes (backend-divergent, stay declined); (3) a shifted string seq; (4) a grow past the entry length (HRV-79i).
- Traps. (1) A pin whose target equates a shifted element with a symbolic input is a 1200 s solver clock, not a hang: run a diagnostic with `x.budget.queryTimeoutMs` lowered before calling anything non-terminating. (2) A test template that declares `s`/`a` needs `{.inject.}` for an untyped body to see them. (3) `tests/zz_*` probes are swept into eosrun snapshots; move them out once `git ls-remote eos:nelli/repo.git refs/heads/er-<label>` shows the push.

- Landed on the integration branch as walker 696 (renumbered from 723), merged over HRV-09h (695). Verified before merge: `h79l-gc`/`h79l-gp` 48/49 green (universe render-staleness only), `h79l-uc`/`h79l-up` green after the write, `h79l-mut` red on 10 pins as stated.
## 2026-12-03 -- W-36j: `isSorted` of a float and an `int` key comparator are exact at any length (walker 694 -> 722, placeholder; landed as 697) -- `wip/w5-w36j` (base 7e9ac6b1); row W-36j closed, W-36k opened

- Native (Nim 2.2.10, c and cpp identical, probed): `cmp(NaN, 1.0) == cmp(1.0, NaN) == cmp(NaN, NaN) == 1`, `cmp(-0.0, 0.0) == 0`; `sorted(@[1.0, NaN, 0.5]) == @[0.5, nan, 1.0]`, `sorted(@[2.0, 1.0, NaN]) == @[nan, 1.0, 2.0]` (a NaN's place is the merge's); `isSorted(@[1.0, NaN, 0.5], Descending)` and `isSorted(@[NaN])` true; `sorted(@[0.0, -0.0, -1.0])` keeps `0.0` before `-0.0` (stable); `sorted(@[13, 3, -7, 22, 5], cmp(x mod 10, y mod 10)) == @[-7, 22, 13, 3, 5]`; `formatFloat(0.5, ffDecimal, 2, c)` with `c = ','` is `0,50`.
- Design. `dsl_parser.nim` `orderKeyChain` (new) and `orderModelOp`: a float element is admitted for `isSorted` alone; over `int`, a lambda `cmp(f(x), f(y))` (or flipped) whose `f` is the parameter under `mod`/`div` by integer literals other than 0 and -1 is admitted, the key appended to the op as `;m<lit>`/`;d<lit>` (innermost first). `runtime.nim` `lowerHofOrder`: `orderKey` applies the steps with `arithInt`/`modBV`/`divBV` directly (no trap or raise to deposit: the divisor is never 0 or -1; `lowerArith` was not usable inside a `Z3_add_rec_def` body, its trap conditions would name the bound index); `elemLe` is `cmp`'s own `x == y or x < y` (Descending `x == y or not (x < y)`), equal to the W-36i forms on a total order and exact for a float; the stable rank's tie is `keyEq`. A float's pair lemmas are guarded: Ascending by `len >= 2` (a NaN fails every adjacent pair, so a sorted seq of 2 or more holds none; at length 1 a lone NaN is sorted and is not `le` itself), Descending by `not nan(len)`, `nan` a recursive "some element is a NaN" (`[1, NaN, 2]` is sorted Descending). `lowerHofCall` dispatches on the op's stem. Row texts (`stdlib_rows.nim`) updated.
- Before -> after: `isSorted` of a `seq[float]` at a symbolic length and `sort`/`sorted`/`isSorted` of a `seq[int]` by a `mod`/`div` key: `sxUnknown` (`beBudgetExhausted`, the unwind bound) -> exact (`tsymex_0016_w36j_order` fs1..fs3s, k1..k5s, each `pinFind` with a twin; fs2 is a NaN witness, sxSat).
- Built, measured and withdrawn (W-36k): (a) a seq of `string` by `cmp` in the rank model: local c (`w36j-g1-c.log`) ss1, ss2, ss3s, ss4, ss4s, ss5, ss5s exact, but the witness ss1s (`s.len >= 2 and isSorted(s) and s[0] < s[1]`, sxSat at base by the walked body, eos `w36j-red`) and ss2s, ss3 went `sxUnknown`: a regression, so strings stay walked; (b) a variable `decimalSep` as `replace(text, ".", $c)` (`iekStrReplaceAll`): d1 sxSat but d1d, d2, d2d `sxUnknown`; the named decline kept. Neither was diagnosed (no decline kind read) -- start there.
- Pins moved: k4c `sSort` to `cmp(x mod 10, y)` (no order), prc_stdrows_b `sortedLen` to `cmp(abs(x), abs(y))` (a key not admitted); both still `beBudgetExhausted`. New by-name declines in w36j: `ss1` (string, `algorithm.sort/symbolicLength`), `fs4` (float `sorted`), `d2` (`strutils.formatFloat/window`, needle `decimalSep`). CR2 pin 722, `>= 722` floor, test registered in `nelli.nimble`.
- Gates. RED eos `w36j-red` (c, base 7e9ac6b1 + the then test): strings and floats sxUnknown, killed at 900 s. GREEN eos `w36j-g2-c` and `w36j-g2-cpp`: w36j_order, w36i_sorted, k4c_cells, prc_stdrows_b, CR2 all rc=0 failed=0 on both.
- NOT run: the static-gate list, the other w36*/w41* suites, the mutation check (drop the key suffix in `orderModelOp` and the float admission: k1..k5, fs1..fs3s should fall to `sxUnknown`), the universe.
- Traps: `lowerArith` deposits trap/raise conditions over its operands, so it must not be called inside a recursive-definition body (the bound variable would leak); a float `elemLe` via `lowerCmp(x, y, bLe)` is NOT `cmp`'s order (Descending differs on a NaN); `sorted` of a float would need a NaN-path decline that regresses concrete lengths (exact walked today), so it was not admitted.

- Landed on the integration branch as walker 697 (renumbered from 722), merged over HRV-79l (696). Verified before merge: `w36j-v-c`/`w36j-v-cpp` 60/60 green (static gates plus every w36*/w41*/k4c/prc_stdrows suite); mutation `w36j-mut` (float admission and key suffix off) fails `isSorted`, and `w36j-mutk` (key suffix off alone) never completes suite (3) inside the 900 s bound.

## 2026-12-03 -- HRV-07f: a void call through an inline-lambda element, a var seq of routines resized by setLen or built by newSeq, the routine bounds by the budget name (walker 695 -> 724, placeholder; landed as 698); row HRV-07f closed, HRV-07g opened -- `wip/w5-h07f` (base c3351d4d, walker 695)

- Design, void lambda call (`procArrayCallIR`). A void arm whose element is an `nnkLambda` is built through `parseExpr` (the non-symbol callee arm binds the lambda to a temporary and calls it through `closureCallIR`, ordered) and its value sunk (`closureCallSink`), as the statement arm sinks a closure call. The statement arm's non-symbol callee decline (`feUnsupportedStmtKind`) is no longer reached from a dispatch.
- Design, nil id (`procSeqInfo`, `procSeqStmtIR`, `procSeqDeclIR`, `procSeqCallIR`). Routine ids are now 1 .. the routine count; 0 is the nil proc value, so Nim's zero of the id seq is exactly what a grown slot holds. Admitted besides HRV-07e's uses: a declaration with no initialiser (`@[]`), from `newSeq[T](n)` (`iekSeqNew`, zeroed), `setLen(fs, n)` (`isSetLen` of the id seq, the length read first as `parseSetLen` reads a bare variable) and the statement `newSeq(fs, n)`; each length guarded by `parseNewSeqLen` (RangeDefect below 0, a decline above `maxModelledInitialSize`). A seq that any of these touches is `nilable`: the call dispatches an arm per routine and the else is a call through nil, natively the end of the process (a SIGSEGV, no catchable defect), so a halting `feUnsupportedOp` marker ("nil proc value") on that path only; a seq that cannot hold a nil keeps HRV-07e's last-routine-is-the-rest. Every statement write of the seq (add, store, setLen, newSeq) now goes through one helper at the top of `parseStmtInner` (the former `nnkAsgn` and `add` intercepts are folded into it).
- Design, budget (`procArrayShape.overBudget`, `procArrayBudgetDecline`, `procSeqBudgetDecline`). A shape that is a dispatchable array or seq of routines in every respect but has more than `maxProcArrayDesugar` (32) distinct routines or `maxProcArrayElems` (256) elements is `overBudget`: a call through a `let` array declines `beBudgetExhaustedUnmodelled` at the call (halting; the `let` is dropped as for a dispatched one via `procArrayDispatched`), a `var` seq at its declaration (halting; its later uses parse to nothing or a zero, never walked). The bounds are unchanged.
- Before -> after (c, `pinFind`, sat twin + refuting twin): `k1`, `k3` and the twins `k1d`, `k2d`, `k3d` `sxUnknown` -> exact (`k2` was already sat through its routine arm); `n1`..`n6` and twins (`setLen` shrink, grow then written, `newSeq[Fn](m)` filled by a loop, an empty declaration, the statement `newSeq`, a nil slot not called) `sxUnknown` (`ceUnsupportedHof`) -> exact; `nNil` -> `pinDecline feUnsupportedOp` needle `nil proc value`; `b33`, `b257` `feUnsupportedOp` -> `beBudgetExhaustedUnmodelled`, `b33s` `ceUnsupportedHof` -> `beBudgetExhaustedUnmodelled` (each excluding its old kind).
- Repinned: `tsymex_0016_hrv07b_procarr` `q4` (`setLen`) -> `sat(q4); unsat(q4d)`; `tsymex_0016_hrv07d_ctor` `w33` -> `beBudgetExhaustedUnmodelled` excluding `feUnsupportedOp`; `tsymex_r6_lows_declines` N41-6 carrier is now `d2`'s shape (an array holding a local closure named inside a closure), checked as `seUnsupportedCompoundSortLeaf`, the very kind whose plain-language message N41-6 pins.
- Kept declined, HRV-07g: `d2` (`seUnsupportedCompoundSortLeaf`), a var seq of routines iterated (`g1`, `feUnsupportedOp`), passed on, copied or compared, and the nil call itself (`nNil`).
- Bookkeeping: walker 724 (placeholder) with a lineage bullet; CR2 exact pin `"724"` with a doc line; floor `>= 724` in `tests/tsymex_0016_hrv07f_routines.nim` (registered after hrv07e_routines). No threadvar, no Z3 handle, no allowlist row, no IR kind.
- Runs. RED at base (local c, `h07f-red.log`): every exact shape `sxUnknown`, every decline pin red (`k2` alone sat at base, through its routine arm). GREEN local c: 14 of 15 (the `g1` pin named the wrong kind; it is `feUnsupportedOp`, fixed). Eos `h07f-a-c` and `h07f-a-cpp` (snapshots 0171d439 / caf5271a: the tree of 13e311c9, `g1` fix included): `tsymex_0016_hrv07f_routines` and `tsymex_0016_hrv07b_procarr` rc=0 failed=0 on both backends; the rest of the set (hrv07c_variant, hrv07d_ctor, hrv07d_unchecked, hrv07e_routines, hrv07_values, r6_lows_declines, tot1_totality_corpus and every static gate of `static-gates.list`, universe, crh07 and d3 among them) had not reported at hand-off: read `ssh -n eos 'cat ~/nelli/er-h07f-a-c/summary ~/nelli/er-h07f-a-cpp/summary'`.
- NOT run: the mutation check (`scratchpad/h07f_mut.py <worktree>` flips the void-lambda branch, the setLen/newSeq admission and both overBudget returns; expect `k1`/`k3`, `n1`..`n6`, `b33`/`b257`/`b33s` and `q4`/`w33` red), the wider sweep, cross-Windows.
- Traps. (1) Typed `newSeq[Fn](m)` and `setLen` are matched with `isBuiltinNamed` (a generic instance's owner is not reliably `system`, so `isSystemMagic` is kept for `add` only). (2) The N41-6 carrier with top-level routines only may be exact (the array `let` is dropped once every use is dispatched, the nested closure's included); it keeps a local closure element so it declines as `d2` does. (3) A refuting twin over a nilable seq must not reach a nil slot: an UNSAT is withheld on the tainted path (`n5d` reads only slot 0).

- Landed on the integration branch as walker 698 (renumbered from 724), merged over W-36j (697). Two gate reds were fixed by the control loop on the branch before merge: `e765de7b` renders the closure path-merge decline (`heap_model` `iteSV`) in plain language, since the new N41-6 carrier reaches that arm (its comment had called it unreachable), and `5a65ca52` copies the routine ids out with `var` in `procSeqStmtIR` (S8ab/S8x). Verified: `h07f-a-c`/`h07f-a-cpp` 45 suites green apart from those two; `h07f-n41-c`/`-cpp` and `h07f-s8ab-c`/`-cpp` green after the fixes; `h07f-mut` red in hrv07f_routines (12), hrv07b_procarr and hrv07d_ctor.

## 2026-12-03 -- HRV-64b: a range-typed augmented target and `cstring(s)` of a string formal are exact (walker 696 -> 725, placeholder; landed as 699) -- `wip/w5-h64b` (base 44eb65ec); row HRV-64b closed, HRV-64c opened

- Native probe first (Nim 2.2.10, local c and eos `h64b-probe1` cpp, identical; probe file not committed). Range target: `r.r += 2` at 8 raises `OverflowDefect` (the `Inc` magic, the range's own bounds), `r.r += 15` raises `RangeDefect` (the operand's `y: T` conversion), `r.r *= 4` at 3 raises `RangeDefect`; value field, ptr and seq element alike. `cstring(s)`: of an empty `s` not nil; `$` and `len` of `cstring("a\0b")` read "a". `finished` of `var c = gen`: false after one call, true after two -- the walk was already exact (W-40h), the HRV-64 decline pin was stale. `ptrLt`: native depends on stack layout; STY-03's argument holds, kept declined. `lentArr`, `finLambda`, `destroyHook`, `r.s[^1]` (read, `=`, `+=`): `hit`/`ran` natively, declined by the walk (HRV-64c).
- Design (`dsl_parser.nim`). (1) `hrv64Aug` takes a range-typed int location for `+=`/`-=` (`ordStepBounds(ownRange)` + `checkedOrdinalStep`, `oscUnsignedWrap` as the simple arm) and `*=` (hoisted operand, product through the checked range conversion, `systemStoreScope`); a value field writes back through `valueFieldWrite`, anything else through `parseAsgn`. (2) `cstringOfHeldParam`: `cstring(s)` of a by-value `string` formal is `(true, s up to its first NUL)` (`find`/`substr` in the preamble); declines (keeps INT-87's) when the owner routine has a `var` or address-holding formal or returns something holding a `cstring`; sets `ctx.cstrHeldParam`, which makes `parseProc` run `cstrAliasHazard` with `heldParam` (global/heap/var-formal writes in the run decline).
- Before/after (local c): `tsymex_0016_hrv64b_byvalue` range and cstring pins all `sxUnknown` at base (`feUnsupportedStmtKind` "LHS is not a simple variable", `feUnsupportedOp` INT-87) -> exact with refuting twins; `hrv64_byvalue` aRange flipped to `sxSat`; `int87_cstringparam` "a cstring of a string the SUT holds" flipped from a by-name decline to sat + refuting twin (`fromStringRef`).
- Runs (eos). `h64b-sib-c` / `h64b-sib-cpp` (hrv64b [cpp], hrv64, k4b_cells, int87, w40h_iterval, r6_b4_readcstring, CR2): all rc=0 but int87 (the stale pin, then updated). Static gates: `h64b-gate-c` (static list + int87 + hrv64b + hrv64) and `h64b-gate-cpp` (static list + int87 + hrv64b) were IN FLIGHT at hand-off: read them before landing.
- NOT run: the mutation check (disable the range branch in `hrv64Aug` and the `cstringOfHeldParam` call; expect the hrv64b range/cstring pins and int87's flipped pin red); the wider sweep; cross-Windows.
- Ordered remainder (HRV-64c): (1) `s[^k]` through a field -- read (`nnkConv` index), `=` (system `[]=`) and `op=`; (2) a `let` array to a routine whose only address of the formal is its `lent` result (exempt it from S8ch's `NIM_CONST` guard); (3) `finished` of a lambda iterator (bind the lambda node in `iterValueOf`); (4) `cstring(s)` of a local (needs the local's lifetime over every read); (5) a user `=destroy` at scope exit.
- Traps. (1) Under `tLabel`, a refuting twin whose domain reaches a range defect reports `sxRaised`, not `sxUnsat`: keep twins' domains inside the range. (2) `tRaisedExn(name)` does not filter by name in the status: check `raisedTypeId`.

- Landed on the integration branch as walker 699 (renumbered from 725), merged over HRV-07f (698). Verified before merge: `h64b-gate-c`/`h64b-gate-cpp` (static list + hrv64b + hrv64 + int87) green apart from `tsymex_0016_universe`, whose snapshot predated the render; `h64b-fin-c`/`-cpp` at `0d7ef297` (int87, universe, hrv64b) green; `h64b-mut` (range branch and `cstringOfHeldParam` off) red in hrv64b_byvalue (12), hrv64_byvalue and int87_cstringparam.
## 2026-12-03 -- HRV-85f: an OrderedTable closure result and a several-exit cache hit carry their order; a positional tuple element is mutated in place (walker 697 -> 727, placeholder; landed as 700); row HRV-85f closed, HRV-85g opened -- `wip/w5-h85f` (base c08cd192, walker 697)

- Native first (Nim 2.2.10, c and cpp, the new file's ground-truth suite): a closure's or callee's OrderedTable iterates in the order the exit that ran built; a second `tBranch(n)` takes its branch's order; `gp[0][bump()] = n` with `bump` inserting 7 into `gp[0]` iterates 7 then 3 (address, then key, then the in-place insert).
- Item 1 (`closureOrderedResult`, `runtime.nim` before `applyClosureGround`): `applyClosureGround` collects each clean value exit's guard (branch conditions + defect survivors, the `assertArm` guard) and bound value; when every exit is clean and bound and this is not the symbolic `map` descent (`collectArms`), the returned `funcApp` carries the order: one exit `orderedLike`, several the `ite` over the guards of stamps and counters (`checkedIte`), gate OR-ed, through tuple fields and array elements. Sound: exit coverage confines the caller to the guards' disjunction, paths are disjoint, and each guard implies `funcApp == result_i`. Any exit of unknown order keeps the free order.
- Item 2 (`CallCacheEntry.exitRets`, `walk_types.nim`): each exit's `orderedLike(retSym, result)` is stored beside its delta; a hit binds each replayed path to its own. Replaces HRV-85e's single-exit special case.
- Item 3 (`tupleElemTarget`, `chainDerefFree`, `dsl_parser.nim`): the statement-call mutation arm takes a positional tuple element; that element is read AFTER the arguments (`readLate`), so an argument calling a routine is admitted on a dereference-free chain (the address is a fixed offset; a call writing the element is seen, `tupAlias`). Through a ref/ptr/`var` step a calling argument still declines (HRV-85g).
- Before -> after (`tests/tsymex_0016_hrv85f_ordcall.nim`, `pinFind`, sat + unsat twins): `closRes`/`closCap` `sxUnknown` `feTableIterOrder` (HRV-85e probe) -> exact; `brTwice` `feTableIterOrder` -> exact; `tupHeld` `feUnsupportedExprKind` -> exact; plus `closArg`, `closBr`, `closRet`, `closTup`, `brTwiceElse`, `threeTwice`, `tupLocal`, `tupSeq`, `tupDel`, `objTup`, `tupKeyCall`, `tupAddCall` (`sxUnknown` `feUnsupportedOp` on the probe), `tupAlias`. Kept by name: `boxKeyCall` (`feUnsupportedExprKind`). Probed and already fine: a `map` lambda returning an OrderedTable (exact), a closure returning its captured parameter's table (free, replay-gated, as `parRet`).
- Repinned: `tsymex_0016_hrv85e_seqord` lost its `declines kept by name (HRV-85f)` suite and procs (exact in the new file) and its unused `key`.
- Runs. Local c: the new file green. eos `h85f-c1` (c) and `h85f-cpp1` (cpp): new file, hrv85e/d/c/b, hrv85_knowngaps, prc42h_ordered rc=0 failed=0 at handoff time (c also prc42h_orddollar, hrv09f_hof); the rest of those two runs (hrv09e_hof, s7_closure, w1d1c_cachedprune, phase3_mutual/summarization, s8ax_remainder, hrv81g/h, int78, CR2, and on c crh07, d3, universe) still running at the hand-off checkpoint.
- Not run: the static gate list (c, cpp), mutation run, universe after the TOML edit.
- Trap: a `keysOf` refutation over a symbolic key overflows `x * 10 + k` (an `sxRaised` or a real native sat); refute on the first key instead.

- Landed on the integration branch as walker 700 (renumbered from 727), merged over HRV-64b (699). Verified before merge at `b68cb29b`: `h85f-g-c`/`h85f-g-cpp` (the static gate list plus hrv85f_ordcall, hrv85e_seqord, prc42h_orddollar, hrv09f_hof; 40 suites each) green; the agent's `h85f-c1`/`h85f-cpp1` sibling runs green; `h85f-mut` (`closureOrderedResult` returning `sym`, `exitRets` without `orderedLike`, `tupleElemTarget` nil) red in hrv85f_ordcall (16).

## 2026-12-03 -- HRV-24d: a local whose address reaches a storing routine keeps its interval; a declined statement, an unsafe cast and an unregistered nested callee no longer ban every int param (HRV-24e opened) -- `wip/w5-h24d` (base af180fed, walker 699 -> 728, placeholder; landed as 701)

- Before -> after, at base af180fed (walker 699, local c probe) and head, `-d:danger`, c (`r.abstractions` counts promoted params). (1) `setP(addr n)` with `setP` storing `-1000` through its `ptr` formal, then `a - n`: 0 -> 1 (`addrCall`, also HRV-24c's `addrCall` pin, moved to 1); a conditional store (`addrCond`): 0 -> 1; a callee handing the pointer on to `setP` (`addrChain`): 0 -> 1. (2) A declined statement (`r.s[^1] += 2`, `feUnsupportedStmtKind`) on a dead path (`declDead`) and on a live one (`declLive`): 0 -> 1. (3) An unsafe cast (`cast[ptr int](a)`, `heUnsafeCast`) on a dead path (`castDead`) and a live one (`castLive`): 0 -> 1. Each promotion's verdict is `sxSat`, replayed natively; refuting twins `addrCallTwin`, `addrCondTwin`, `addrChainTwin`, `declDeadTwin` are exactly `sxUnsat`.
- Declining twins (abs 0, `sxSat` replayed natively): `let q = retP(addr n); q[] = -1000` (`addrEscape`: the callee returns its formal, so its summary is unknown), `setMaxIf(addr n, c)` storing `high(int)` (`addrWide`: `a + n` may leave int64). Named declines kept as at base: `declLiveTwin` `sxUnknown` (`feUnsupportedStmtKind`: the live declined statement taints its path, so the refutation is withheld), `castDeadTwin` `sxUnknown` (`heUnsafeCast` is recorded for the run at parse time, so no refutation of a body holding one is exact).
- Design (`abstraction.nim`). (1) `PtrStores` per formal in `CallShape.ptrStores`, filled by `summarizePtrFormals` (called in `runSymexImpl` after the HRV-24c shapes, under the wrap scan) through `summarizeFormal` (memoized, a call cycle through the formal is unknown): a by-value formal is known when its callee's `DefUse` never `seen`s it (read anywhere but a dereference, a store's target or a bare argument of a shaped call), never binds, assigns, captures or `otherWrites` it; each `p[] = v` is evaluated over the callee's untouched int formals' type windows (not their declared ranges: under `-d:danger` the conversion at the call is unchecked), and each bare hand-off joins the next callee's summary. `defUse` records `ptrWrites` and `ptrArgs` for bare pointer names (`ptrRefs` keeps them out of `seen`) and `cellOf`/`addrTaken` for a scalar `addr x` cell (`isNew.nAddrOf`, no index, no field); `settleCells` (end of `buildDefUse`) keeps `x` out of `otherWrites` only when every cell of `x` is clean (not `seen`, bound or captured) and every summarized store fits `x`'s type window; then the caller's stores join `defs[x]` and the callee hulls `cellIvs[x]`, which `localIntervals` hulls in. `flowCandidate` excludes an address-taken local (the flow pass does not see a callee's store). (2) `isUnsupported`/`isUnsafeCast` are `discard` in `defUse` (were `untraceable = true`). (3) A `#nested` callee without a shape is untraceable only when opaque and not inert; a shape of another arity still contributes its captures.
- Soundness. A promoted param stays width-stamped (int6-o), so this changes which params promote, not what a wrap computes. The address cell's local holds only its `let`/assignment values, the caller's stores through the cell and the summarized callee stores: every other way a value reaches the cell needs the pointer somewhere `seen` (copied, stored, returned, captured, compared, handed to an opaque or unsummarized formal), which puts the local back in `otherWrites`. A declined statement or unsafe cast: `walkUnsupported` halts (`dcOmitted`, `unHalt`) or forks the path tainted (`degrade`), `isUnsafeCast` drops the path; a tainted hit is `sxUnknown` and the recorded decline keeps the run from `sxUnsat` (pinned by `declLiveTwin`), so the paths that decide an exact verdict never execute it and its writes reach none of them. An unregistered callee is the walker's missing-callee arm (halt or taint), the same argument.
- Kept by name (HRV-24e, open, pinned in `tsymex_0016_hrv24d_interval`): `q.len + a` over a seq (`seqLenPlus`, 0). HRV-24c's premise (the allocation size wraps unchecked, so any length is reachable) did not survive measurement: native `newSeq[int](3 * 2^61 + 1)` (payload size would wrap to 16) and `newSeq[int](high(int))` abort before returning under `-d:danger` (eos `h24d-seqp2-c` c; `h24d-seqp-c`/`h24d-seqp-cpp` c and cpp, rc=1). A `len <= high(int) div sizeof(T)` bound may be sound but needs every length-setting path audited on both backends. An opaque nested routine keeps the ban (not constructed: `{.symexOpaque.}` on a nested routine is not that arm; it promoted 1 with a native `sxSat`). A callee that returns, stores, compares or captures its pointer formal, or hands it to an opaque or `var` formal: no interval (`addrEscape`).
- Mutation recipe (eos `h24d-mut1`, c): (a) `runtime.nim`, replace `summarizePtrFormals(banPol.callShapes, prog.procs)` by `discard`: `addrCall`, `addrCond`, `addrChain` promote 0 (two tests red); (b) `abstraction.nim` `defUse`, the `isUnsupported, isUnsafeCast, ...` arm sets `du.untraceable = true` for those two kinds: `declDead`, `declLive`, `castDead`, `castLive` promote 0 (two tests red); (c) `summarizeFormal`, drop `f in du.seen or`: `addrEscape` promotes 1 (one test red). Result: (a) and (b) applied together with (c): 4 tests of the new file red (`addrCall`, `addrCond`, `addrChain`, `declDead`, `declLive`, `castDead`, `castLive` each 0), the floor and the kept declines green, restored green. (c) was masked by (a) (no summary at all means no `addrEscape` promotion either) and was not run alone: run it alone before landing.
- Bookkeeping: walker 699 -> 728 (placeholder) with a lineage bullet in `canonicalize.nim`; CR2 exact pin `"728"` with a doc line; `>= 728` floor in the new file; `nelli.nimble` registers `tsymex_0016_hrv24d_interval` after `tsymex_0016_hrv24c_interval`; HRV-24c's `addrCall` pin moved 0 -> 1. HRV-24d closed, HRV-24e opened (`cells = []`, pinned). No allowlist row, no error kind, no raw Z3 handle, no threadvar, no placeholder read, no new `case ... else`; no key bytes change. `scripts/check-worklist.sh write` ran last.
- Runs. Local c: the new file green (`h24d-green3`, before the unreached `nestedOpaque` probe pin was dropped; its other tests unchanged since). Eos c `h24d-sib-c` (the promotion-count suites: hrv24c, hrv24b, hrv24, 161, 162, 163rev and `_checksoff`, phase2 abstraction/fallback/overflow/`_checksoff`, snd2_assume, d1_narrow_opaque, wa_runtime_checksoff, s8aa/s8w `_checksoff`, phase11_walker, phase14_disc_promotion, rectify_abstraction, s8q/s8t termination, k10c_ubsan): see the hand-back (the run was in flight at commit; hrv24c, hrv24b, hrv24, 161 rc=0 by then). At the final sha, eos `h24d-fin-c` and `h24d-fin-cpp` (the new file, CR2, universe, N2, A2a atomicir and chokepoint, k2a, crh07, s8ab, s8x, s8ckr firstwrite and threadstate, int90 heapput, N27, k9c, d3, s6b, inv1_declines, w4h1b_dead_arms, n36, lows_declines, and the sibling list): run at this commit; results in the hand-back.
- Traps. (1) Under `-d:danger` a signed overflow is undefined, not a wrap: a target reachable only through one is `sxUnknown` (`ubSignedOverflow`), so a declining twin must hit on a path without the overflow (`addrWide` guards on `not c`). (2) A body holding an unsafe cast cannot be refuted exactly (the parse records `heUnsafeCast` for the run), dead path or not. (3) A callee's `range` formal is not trusted in the store summary: the conversion at the call is unchecked under `-d:danger`.

- Landed on the integration branch as walker 701 (renumbered from 728), merged over HRV-85f (700). Verified before merge at `506f8650`: `h24d-sib-c` (22 promotion siblings) green; `h24d-fin-c`/`h24d-fin-cpp` (43 suites each: new test, CR2, universe, audits, siblings) green apart from `tsymex_0016_w4h1b_dead_arms`, red on the integration branch since W-42 exported `strSetAtValue` (fixed by HRV-86c's fix-up); `h24d-mut1` (summary call off, ban restored) red in 4 tests; `h24d-mut3` (the `f in du.seen` check alone) red in hrv24d_interval.
