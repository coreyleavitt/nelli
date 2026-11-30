## Phase 16 — Cluster A6: symbolic-length `filter` / `map` over `seq[T]`.
##
## A6 ships NO new encoding (see ADR-0016). The decidable cases already shipped
## under C4 (concrete/bounded inline; symbolic capture-free int→int map via
## `mapArray`/`Z3_mk_map`). A6 records the SCOPE DECISION and pins the one case
## C4 left implicit: a symbolic-length `map` whose closure CAPTURES a SUT
## parameter cannot use the unary-FuncDecl `mapArray` path and must degrade to
## `ceUnsupportedHof` → `sxUnknown` (Invariant 3 — classified, never a hang).
## RFC-0016 HRV-09 superseded this: the bounded guarded unroll models it.
##
## The probe behind ADR-0016 proved the alternative — a `seqFoldlBody`-based
## symbolic filter — HANGS (rc=137, both backends, SAT and UNSAT); refusing to
## add it is the sound choice. These tests assert the degrade is honest and that
## the decidable map path stays decidable (no regression to a hang).
##
## A6 is ADDITIVE under walker version "34" (no bump: no verdict flip, no new IR,
## no cache-key input change — see ADR-0016 §Scope).
import std/[unittest, sequtils]
import nelli/symex
import ./s8cu_helpers

# --- capture-free symbolic-length map (DECIDABLE, mapArray) ------------------
# `x + 1` closes over nothing; the symbolic map takes the decidable Z3_mk_map
# array path and must TERMINATE (the DoD: no Z3Error / no 137 hang).
proc sutMapCaptureFree(xs: seq[int]) =
  let ys = xs.map(proc(x: int): int = x + 1)
  if ys.len > 0:
    symexTarget("a6mapfree")

# --- capturing symbolic-length map (DEGRADE, ceUnsupportedHof) ---------------
# `x + cap` captures the SUT parameter `cap` (an env-leaf with no unary
# FuncDecl) — `mapArray` cannot represent it, so the walker degrades rather than
# guessing. Probe B confirmed sxUnknown + ceUnsupportedHof on c+cpp, NOT a hang.
proc sutMapCapturing(xs: seq[int], cap: int) =
  let ys = xs.map(proc(x: int): int = x + cap)
  if ys.len > 0:
    symexTarget("a6mapcap")

# --- symbolic-length filter (DEGRADE, ceUnsupportedHof) ----------------------
# No hang-free Z3 encoding exists (seqFoldlBody hangs; Z3Array/Z3Seq mismatch).
# The honest outcome is sxUnknown via a classified ceUnsupportedHof.
proc sutFilterSymbolic(xs: seq[int]) =
  let kept = xs.filter(proc(x: int): bool = x > 0)
  if kept.len > 0:
    symexTarget("a6filter")

suite "symex Phase 16 A6 — symbolic-length filter/map scope (ADR-0016)":

  test "A6-1: capture-free symbolic-length map TERMINATES (no Z3Error / hang)":
    let r = pinFind(sutMapCaptureFree, tLabel("a6mapfree"))
    # Decidable array-map path: verdict may be sat or unknown, never a crash.
    check r.status in {sxSat, sxUnknown}

  test "A6-2: capturing symbolic-length map is unrolled (RFC-0016 HRV-09), no longer ceUnsupportedHof":
    # HRV-09 (walker 636): `map` and `filter` over a symbolic length unroll to
    # `seqInlineThreshold` guarded elements, so a witness is found (sxSat);
    # a length past the bound is the tainted `beBudgetExhaustedUnmodelled`.
    let r = pinFind(sutMapCapturing, tLabel("a6mapcap"))
    check r.status == sxSat
    for e in r.errors:
      check e.kind != ceUnsupportedHof

  test "A6-3: symbolic-length filter is unrolled (RFC-0016 HRV-09), no longer ceUnsupportedHof":
    let r = pinFind(sutFilterSymbolic, tLabel("a6filter"))
    check r.status == sxSat
    for e in r.errors:
      check e.kind != ceUnsupportedHof
