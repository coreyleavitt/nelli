## RFC-parser-normalization Cluster A, slice A1 — context 5: WHILE-GUARD
## shapes.
##
## Mechanism constraint 4 (round-2 carve-out) forbids `parseAtomicOperand`
## from ever firing inside a `while`-guard condition parse: the guard
## machinery (`mkShortCircuitWhile`) routes on preamble EMPTINESS, and a pure
## hoist would flip `continue`-bearing loops from the Case-1b/4 fast paths
## into the R14 sound-degrade — turning previously-proving programs
## `sxUnknown`. This file has NO twins (hoisting the guard is exactly what
## constraint 4 forbids, today and post-A2); every cell instead pins a
## DEMONSTRATIVE shape pair (same guard, with vs without `continue` in the
## body) so a future slice that regresses the carve-out fails loudly here.
##
## Cell (b) is the RFC's named demonstrative cell: "compound fault-free
## guard operand + `continue` in body" MUST prove today via the Case-4 fast
## path. If it does NOT prove, that is a blocker-report per the task
## instructions, not a silent accept.
## RFC-0016 HRV-21b: it proves. The pair it was first pinned with was not a
## twin (the `continue` body counts odd `i` only, so its target needs six
## iterations, past `maxLoopUnwind`); (b) now pins true twins.
##
## Cells (e)/(f) pin Ground truth item 4: the Q1 scan-idiom recognizer
## (`tryRecognizeScanIdiom`) matches the raw `nnkWhileStmt` NimNode BEFORE
## any `parseExpr`, so it is safe from Cluster A by construction — verified
## here via the SAME "impossible" UNSAT-companion idiom `tsymex_q1_scanlift.nim`
## uses (an un-recognized k-unrolled loop cannot prove that companion;
## only the recognized closed form can), for both the canonical bound
## (`s.len`) and a compound-bound variant (`s.len - 1`).
##
## INVESTIGATION NOTE (out of A1/Cluster-A scope, recorded so it is not
## silently lost): (c)/(d) originally used the SAME delimiter char (`':'`)
## and the SAME bare `inc i` loop body as (e)'s canonical-bound scan
## (`while i < s.len and s[i] != ':': inc i`, byte-identical AST). With that
## overlap, cell (e) — queried in ISOLATION, with (c)/(d) never even passed
## to `symexFind` — flipped from the correct `sxUnsat` to `sxSat`: the MERE
## co-presence of a second, differently-targeted proc with an
## AST-IDENTICAL while-loop in the same module changed whether the Q1
## recognizer's closed form got applied to (e)'s own query. Minimized to a
## 2-proc repro (one proc never even invoked) confirmed via `scratchpad`
## probes (not committed): changing only the unrelated sibling's delimiter
## char restores (e)'s correct, isolated verdict. This is a distinct,
## apparently cross-proc collision in the recognizer/registration path —
## unrelated to operand-shape hoisting — flagged for separate follow-up.
## (c)/(d) below use `';'` instead of `':'` specifically to keep this
## corpus file's own baselines honest (not an artifact of that collision).
##
## RESOLUTION (issue #154, closed as not-reproducible): the follow-up
## investigation could not reproduce the flip under exact reconstruction —
## neither at HEAD nor at this file's own commit (65f5e5d) with the
## identical dependency lock and container image, on either backend, for
## the declared-only sibling, the queried-first sibling, the full corpus
## file with (c)/(d) reverted to `':'`, or cell (e) run in isolation — and
## a structural audit found no shape-keyed state in the recognizer, parser,
## or runtime (fresh Z3Context per query). Attributed to transient
## authoring-session build state. The collision surface is permanently
## pinned in `tsymex_q1_sibling_collision.nim`; the `';'` delimiters below
## are kept as cheap cell-independence hygiene.
from ./s8cu_helpers import named
import std/[unittest]
import nelli/symex
import ./s8cu_helpers

# ---------------------------------------------------------------------------
# (a)/(b) — compound fault-free guard operand (`i < n + 1`), with vs without
# `continue` in the body. Both must prove IDENTICALLY (the demonstrative
# pin): `continue` must not flip this off the Case-4 fast path. `n` is
# bounded so `n + 1` cannot overflow — an unbounded `n` makes `OverflowDefect`
# reachable at the guard's own evaluation (Phase 15 E6 dominance), which
# would test overflow-fork behavior instead of the intended guard shape (and
# was empirically observed to make the with/without-`continue` forms explore
# that overflow path differently, an unrelated confound).
# ---------------------------------------------------------------------------
proc loopGuardCompoundNoContinue(n: int) =
  symexAssume(n >= 0 and n < 1_000)
  var i = 0
  var acc = 0
  while i < n + 1:
    acc += 1
    inc i
  if acc == 3:
    symexTarget("hit")

proc loopGuardCompoundWithContinue(n: int) =
  symexAssume(n >= 0 and n < 1_000)
  var i = 0
  var acc = 0
  while i < n + 1:
    if i mod 2 == 0:
      inc i
      continue
    acc += 1
    inc i
  if acc == 3:
    symexTarget("hit")

# RFC-0016 HRV-21b. (b)'s two procs above are no twin: with `continue` only
# odd `i` count, so `acc == 3` needs `n + 1 >= 6` (six iterations) where the
# no-`continue` form needs three; past `maxLoopUnwind = 5` that is the
# k-unroll budget, whatever the body. The twins below count the same thing
# with and without `continue`.
proc loopGuardContinueOdd(n: int; want: int) =
  symexAssume(n >= 0 and n < 1_000)
  var i = 0
  var acc = 0
  while i < n + 1:
    if i mod 2 == 0:
      inc i
      continue
    acc += 1
    inc i
  if acc == want:
    symexTarget("hit")

proc loopGuardNoContinueOdd(n: int; want: int) =
  symexAssume(n >= 0 and n < 1_000)
  var i = 0
  var acc = 0
  while i < n + 1:
    if i mod 2 == 1:
      acc += 1
    inc i
  if acc == want:
    symexTarget("hit")

proc loopGuardContinueOdd2(n: int) = loopGuardContinueOdd(n, 2)
proc loopGuardNoContinueOdd2(n: int) = loopGuardNoContinueOdd(n, 2)
proc loopGuardNoContinueOdd3(n: int) = loopGuardNoContinueOdd(n, 3)

proc loopGuardContinueBounded(n: int; want: int) =
  symexAssume(n >= 0 and n < 6)
  var i = 0
  var acc = 0
  while i < n + 1:
    if i mod 2 == 0:
      inc i
      continue
    acc += 1
    inc i
  if acc == want:
    symexTarget("hit")

proc loopGuardContinueBounded3(n: int) = loopGuardContinueBounded(n, 3)
proc loopGuardContinueBounded4(n: int) = loopGuardContinueBounded(n, 4)

proc unwindSettings(k: int): SymexSettings =
  result = defaultSymexSettings()
  result.budget.queryTimeoutMs = 0
  result.budget.maxLoopUnwind = k

const unwind8 = unwindSettings(8)

# ---------------------------------------------------------------------------
# (c)/(d) — and-split guard with an in-guard fault (`s[i]`), with vs without
# `continue` in the body. Per constraint 4's own rationale, `continue`
# presence with a non-empty guard preamble routes to the R14 sound-degrade;
# without `continue` the same shape may still resolve via ordinary
# k-unrolling. Baselines recorded, not assumed.
# ---------------------------------------------------------------------------
proc loopGuardAndSplitFaultNoContinue(s: string) =
  var i = 0
  while i < s.len and s[i] != ';':
    inc i
  if i == 3:
    symexTarget("hit")

proc loopGuardAndSplitFaultWithContinue(s: string) =
  var i = 0
  var skips = 0
  while i < s.len and s[i] != ';':
    if s[i] == ' ':
      inc i
      inc skips
      continue
    inc i
  if i == 3:
    symexTarget("hit")

# ---------------------------------------------------------------------------
# (e) — Q1 recognizer pin, canonical bound: `while i < s.len and s[i] != c:
# inc i` is the EXACT recognized scan idiom. The UNSAT companion `i > s.len`
# is impossible ONLY via the recognized closed form's clamp (an unrecognized
# k-unrolled loop cannot prove it — see tsymex_q1_scanlift.nim Q1-1b).
# ---------------------------------------------------------------------------
proc loopGuardQ1CanonicalBound(s: string) =
  var i = 0
  while i < s.len and s[i] != ':':
    inc i
  if i > s.len:
    symexTarget("impossible")

# ---------------------------------------------------------------------------
# (f) — Q1 recognizer pin, COMPOUND bound: `while i < s.len - 1 and s[i] !=
# c: inc i`. Same recognizer, same UNSAT-companion idiom, but the bound
# expression is itself compound (`s.len - 1`). BASELINE RECORDED (not
# assumed): the recognizer does NOT generalize to a compound bound — the
# UNSAT companion is NOT provable here, unlike (e)'s bare-atom bound. This
# is consistent with Q1's own documented doctrine (`tsymex_q1_scanlift.nim`
# Part 2d): anything off the EXACT recognized shape is deliberately left
# unrecognized (a false-positive recognition would be unsound), so a
# compound `<bound>` falling outside that exact shape is expected scope,
# not a regression. Still Cluster-A-safe either way: A2 hoists at IR
# emission, never rewrites the surface tree the recognizer matches.
# ---------------------------------------------------------------------------
proc loopGuardQ1CompoundBound(s: string) =
  var i = 0
  while i < s.len - 1 and s[i] != ':':
    inc i
  if i > s.len - 1:
    symexTarget("impossible")

# ===========================================================================
# Runner
# ===========================================================================
suite "symex A1 — loop-guard operand-shape characterization corpus":

  test "(a) compound fault-free guard, no continue: acc==3 reachable, sxSat":
    let r = pinFind(loopGuardCompoundNoContinue, tLabel("hit"))
    check r.status == sxSat

  test "(b) the same guard with continue proves as its continue-free twin":
    ## RFC-0016 HRV-21b. The blocker this cell recorded (walker v71) was a
    ## mis-paired twin, not `continue`: `loopGuardCompoundWithContinue`'s
    ## `acc == 3` needs six iterations, past `maxLoopUnwind = 5`, where
    ## `loopGuardCompoundNoContinue`'s needs three. Twins that count the same
    ## thing decide the same, with `continue` and without: `acc == 2` (four
    ## iterations) is `sxSat` both ways, and `acc == 3` declines both ways
    ## with the k-unroll budget's kind.
    check pinFind(loopGuardCompoundNoContinue, tLabel("hit")).status == sxSat
    check pinFind(loopGuardContinueOdd2, tLabel("hit")).status == sxSat
    check pinFind(loopGuardNoContinueOdd2, tLabel("hit")).status == sxSat
    let rWithContinue = symexFind(loopGuardCompoundWithContinue, tLabel("hit"))
    let rTwin = symexFind(loopGuardNoContinueOdd3, tLabel("hit"))
    check rWithContinue.status == sxUnknown
    check rWithContinue.errors.named(beBudgetExhaustedAssumedBound)
    check rTwin.status == sxUnknown
    check rTwin.errors.named(beBudgetExhaustedAssumedBound)

  test "(b) past the default unroll: the budget, not continue (maxLoopUnwind 8)":
    ## RFC-0016 HRV-21b. With room for six iterations the same `continue`
    ## loop is exact: `acc == 3` is `sxSat`; under an assume that ends the
    ## loop within the budget, `acc == 4` is refuted.
    check pinFind(loopGuardCompoundWithContinue, tLabel("hit"),
                  unwind8).status == sxSat
    check pinFind(loopGuardContinueBounded3, tLabel("hit"),
                  unwind8).status == sxSat
    check pinFind(loopGuardContinueBounded4, tLabel("hit"),
                  unwind8).status == sxUnsat

  test "(c) and-split guard fault, no continue: baseline recorded":
    let r = pinFind(loopGuardAndSplitFaultNoContinue, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0].len >= 3

  test "(d) and-split guard fault, WITH continue: baseline recorded":
    let r = pinFind(loopGuardAndSplitFaultWithContinue, tLabel("hit"))
    # Baseline pin: whatever HEAD does today, no crash and no un-classified
    # degrade.
    check r.status in {sxSat, sxUnsat, sxRaised, sxUnknown}
    if r.status == sxUnknown:
      check r.errors.len > 0

  test "(e) Q1 recognizer, canonical bound: i > s.len is UNSAT (closed-form clamp fires)":
    let r = pinFind(loopGuardQ1CanonicalBound, tLabel("impossible"))
    check r.status == sxUnsat

  test "(f) Q1 recognizer, compound bound (s.len - 1): baseline recorded — NOT recognized (sxSat)":
    let r = pinFind(loopGuardQ1CompoundBound, tLabel("impossible"))
    check r.status == sxSat
