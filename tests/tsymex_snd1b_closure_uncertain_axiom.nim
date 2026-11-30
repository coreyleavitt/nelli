## RFC-chapulin-hardening.md, Cluster 1 (Soundness), SND-1b — "closure body
## drops uncertain axioms → whole-run degrade" (CRIT).
##
## SND-1 taints every path `uncertain = true` when it crosses an unmodeled
## `isUnsupported` statement (or a `maxCallDepth` bail), and the existing
## `Path.uncertain` chokepoints (`isTargetLabel`, `routeRaise`) demote a
## downstream sxSat/sxRaised reached on that SAME path to sxUnknown. But the
## closure ground-axiom path (`applyClosureGround`) is a SEPARATE,
## parallel verdict-influencing mechanism: it descends a closure body ONCE via
## a raw (non-`forkPath`) `Path(...)` and folds the body's returned sub-paths
## into GROUND Z3 axioms pushed into the GLOBAL `currentClosureCallAxioms`
## threadvar — drained into EVERY subsequent `trySolve` for the rest of the
## run. `assertArm` (the axiom emitter) never consulted `cp.uncertain`, so a
## closure body that dropped a mutation (or bailed on `maxCallDepth`) still had
## its possibly-wrong return value asserted as an UNCONDITIONAL, PERMANENT
## fact — SND-1's own repro shape placed INSIDE a closure body still yielded a
## false sxSat.
##
## Fix (mirrors the call-cache's existing `not
## frame.returnedPaths[0].uncertain` gate, ~runtime.nim:5850):
## `applyClosureGround` now SKIPS `assertArm` for any returned sub-path whose
## `cp.uncertain` is true, and pushes a NEW `ceClosureBodyUncertain` error into
## `closureCallErrorsLive` so the EXISTING whole-run `closureForcedUnknown`
## degrade (already fed by `ceClosureUnknownCallee`/`ceInlineBudgetExceeded`)
## fires. Coarse (whole-run, not per-occurrence — there is no live `Path` at
## the `lower()` call site to taint per-occurrence, the same reason SND-1 uses
## chokepoints instead of threading a Path there) but sound. (RFC-0005 S7
## put the taint on the consuming path through `closureDegrade`; S9 deleted
## the whole-run `closureForcedUnknown`.)
##
## Walker version pin: "39" (SND-1b bumped 38→39 — this slice changes verdicts
## sxSat→sxUnknown for closure applications whose body drops a mutation or
## bails on maxCallDepth, so cached results must rotate out).
##
## UPDATE (Phase 16 M4, RFC-chapulin-hardening): SUT 1 below originally used
## SND-1's `&=` repro (`r &= "x"`) as its dropped-mutation vehicle. M4 added a
## type-classify branch that models `&=` on a string LHS as the in-place
## concat-assign `r := r & "x"` (`iekStrConcat`, walker v49→50) — it is no
## longer an unsupported statement, so it can no longer demonstrate the
## SND-1b closure-uncertain-taint mechanism. Retargeted to `r /= 2.0` (float
## div-assign), which stays outside the augmented-assign supported set
## ({+=, -=, *=, &=}) and is untouched by M4 — it keeps genuinely exercising
## the `applyClosureGround` uncertain-skip mechanism this file is about.
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers
import nelli/smt/canonicalize

# ---- SUT 1: a still-unsupported `/=` drop, wrapped INSIDE a closure body ---
# `f` is a closure taking the free float parameter `s`; its body copies `s`
# into `r`, then does `r /= 2.0` — `/=` is not in the augmented-assign
# supported set, so this is a bare `mkUnsupported` (Class B), which taints the
# closure's OWN descent path `uncertain = true` (SND-1) and continues with `r`
# UNMODIFIED (the mutation is silently dropped). Pre-fix: `applyClosureGround`
# asserted BOTH ground axiom arms (`implies(r==5.0, funcApp==1)`,
# `implies(not r==5.0, funcApp==0)`) unconditionally, so `f(t) == 1` reduced
# to the STALE comparison `t == 5.0` — directly satisfiable by choosing
# t==5.0 as the input, a false sxSat with a silently-wrong witness (real Nim
# needs `t == 10.0` for `t / 2.0 == 5.0`). Post-fix: both uncertain sub-paths
# are dropped from axiomatization and `ceClosureBodyUncertain` forces the
# whole run to `sxUnknown`. (The `/=` vehicle became a nested seq element's
# `*=` when PRC-07 modelled float `/=`, and that one is modelled too since
# RFC-0016 S8cp-r: the mechanism's exhibit is `closureDiscMutate` below.)
proc closureDivMutate(t: var float) =
  let f = proc(s: float): int =
    var r = @[@[s]]
    r[0][0] *= 2.0  # a nested seq element LHS: modelled since RFC-0016 S8cp-r
    if r[0][0] == 10.0:
      return 1
    return 0
  if f(t) == 1:
    symexTarget("closure_div_nested")

# RFC-0016 S8cp-r (walker 400) stores through the inner seq, so the nested
# element `*=` above decides (a positive pin below) and the dropped-mutation
# vehicle inside the closure body was a discriminator written through a ref
# under `{.cast(uncheckedAssign).}` (modelled since PRC-53, see
# `closureDiscMutateFormer`); it is now the shared Class-B exhibit of
# `tsymex_rfc0005_s8_scope.nim`.
type
  Snd1bDisc = object
    case k: bool
    of true: a: float
    of false: b: float
  Snd1bDiscRef = ref Snd1bDisc

## Modelled since RFC-0016 PRC-53 (walker 592; 2672cc49, walker 609, through
## a ref): the read after the write is the native `FieldDefect`, so the
## former vehicle is an exact trusted `sxRaised`.
proc closureDiscMutateFormer(t: float) =
  let f = proc(s: float): int =
    let r = Snd1bDiscRef(k: true, a: s)
    {.cast(uncheckedAssign).}:
      r.k = false
    if r.a == 10.0:
      return 1
    return 0
  if f(t) == 1:
    symexTarget("closure_disc_former")

## The dropped-mutation vehicle inside the closure body is now a write
## through the destructured `var` view of a tuple component, `for (a, b) in
## mitems(st)` (declined by name, `tsymex_0016_int75_fortuple.nim`): the stale
## walk reads the element as `s` and falsely accepts t == 10.0; natively the
## loop wrote 3.0.
proc closureDiscMutate(t: float) =
  let f = proc(s: float): int =
    var st = @[(s, 2.0)]
    for (a, b) in mitems(st):
      a = 3.0
    if st[0][0] == 10.0:
      return 1
    return 0
  if f(t) == 1:
    symexTarget("closure_concat")

# RFC-0016 PRC-07 models float `/=`: the old vehicle decides exactly.
proc closureDivModelled(t: var float) =
  let f = proc(s: float): int =
    var r = s
    r /= 2.0
    if r == 5.0:
      return 1
    return 0
  if f(t) == 1:
    symexTarget("closure_div_modelled")

# ---- SUT 2: a closure body whose internal call bails on maxCallDepth -------
# `alwaysRecurse` has NO base case — every call recurses unconditionally, so
# ANY call to it, at ANY depth, eventually hits `maxCallDepth` and bails,
# tainting that path `uncertain = true` with a fresh UNCONSTRAINED retSym
# (Phase 3 mechanism). The closure `f` just forwards to `alwaysRecurse`, so
# its own (single, unconditional) returned sub-path is uncertain too. Pre-fix:
# `applyClosureGround` asserted `funcApp == <fresh unconstrained sym>`
# unconditionally — a tautological equality between two free values that
# leaves `funcApp` itself completely unconstrained, so Z3 can freely pick
# `funcApp == 999999` to satisfy the target regardless of `x` (false sxSat,
# an arbitrary/meaningless witness). Post-fix: the arm is dropped and
# `ceClosureBodyUncertain` forces `sxUnknown`.
proc alwaysRecurse(n: int): int =
  return alwaysRecurse(n) + 1

proc closureDepthBail(x: int) =
  let f = proc(n: int): int = alwaysRecurse(n)
  if f(x) == 999999:
    symexTarget("closure_depth")

# ---- SUT 3 (regression): a FULLY MODELED (clean) closure application -------
# No unmodeled statement, no depth bail — every returned sub-path is certain.
# The fix must NOT over-degrade this: it should still axiomatize normally and
# yield a valid sxSat with the correct witness.
proc closureCleanCapture(x: int) =
  let offset = x * 2
  let f = proc(y: int): int = y + offset
  if f(3) == 13:
    symexTarget("closure_clean")

suite "symex SND-1b — closure ground-axiom path drops uncertain sub-paths (walker v39)":

  test "PRC-07: float `/=` INSIDE a closure body is modelled: exact sxSat, witness 10.0":
    let r = pinFind(closureDivModelled, tLabel("closure_div_modelled"))
    check r.status == sxSat
    check r.witness[0] / 2.0 == 5.0

  test "S8cp-r: a nested-seq element `*=` INSIDE a closure body is modelled: exact sxSat, witness 5.0":
    let r = pinFind(closureDivMutate, tLabel("closure_div_nested"))
    check r.status == sxSat
    check r.trusted   # so `pinFind` judged it against the native run
    check r.witness[0] * 2.0 == 10.0

  test "SND-1b: an unchecked ref discriminator write dropped INSIDE a closure body degrades to sxUnknown (no false sxSat)":
    let r = pinFind(closureDiscMutate, tLabel("closure_concat"))
    check r.status == sxUnknown
    var sawBodyUncertain = false
    for e in r.errors:
      if e.kind == ceClosureBodyUncertain: sawBodyUncertain = true
    check sawBodyUncertain

  test "the former vehicle (a ref discriminator write, then a read, in a closure body) is modelled since PRC-53: the native FieldDefect, trusted sxRaised":
    let r = pinFind(closureDiscMutateFormer, tLabel("closure_disc_former"))
    check r.status == sxRaised
    check r.trusted
    for e in r.errors:
      check e.kind != feUnsupportedStmtKind

  test "SND-1b: closure body's internal call bails on maxCallDepth degrades to sxUnknown":
    let r = pinFind(closureDepthBail, tLabel("closure_depth"))
    check r.status == sxUnknown
    var sawBodyUncertain = false
    for e in r.errors:
      if e.kind == ceClosureBodyUncertain: sawBodyUncertain = true
    check sawBodyUncertain

  test "SND-1b regression: a clean (fully-modeled) closure application still yields valid sxSat":
    let r = pinFind(closureCleanCapture, tLabel("closure_clean"))
    check r.status == sxSat
    check r.witness[0] == 5    ## x : 3 + x*2 == 13 ⇒ x == 5

  test "walker version floor: symexWalkerVersion >= 39 (SND-1b landed at 39)":
    # Floor-idiom pin (RFC §Version-pin discipline, Corey-decided synthesis):
    # incidental feature-test pins use a `>=` floor so they auto-track future
    # bumps; only the canonical tsymex_phase15_CR2_cachekey.nim keeps the
    # brittle `==` conscious-bump gate.
    check parseInt(symexWalkerVersion) >= 39
