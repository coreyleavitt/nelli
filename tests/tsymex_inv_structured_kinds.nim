## Phase 16 INV — wire never-emitted SymexErrorKinds to structured classification.
##
## This test file covers the INV (Invariant-3 consistency cleanup) slice, which
## wires five defined-but-never-emitted SymexErrorKinds and appends geVtableDispatch
## to the enum tail. All paths remain sxUnknown (verdict-stable); the change
## improves tooling that matches errors[0].kind.
##
## == KIND DISPOSITION ==
##
## WIRED — emission site found and connected (runtime tests below):
##   seByteIterUnsupported: left the enum at RFC-0016 HRV-81c, which models
##     `for c in s` (the index loop); the test below pins the modelled verdict.
##
## WIRED IN ENGINE (defensive crash-prevention), but NOT directly testable via
## symexFind (symexFind's emitTyAndReader fires a compile-time error for these
## parameter types before the walker runs):
##   seNestedSeqUnsupported:
##     Site: runtime.nim allocateSeqDataRaw, `else` arm for elemTy.kind == itSeq.
##     Was: `raise newException(ValueError, ...)` (engine crash).
##     Now:  raises SymexNestedSeqUnsupportedError → runSymex boundary → sxUnknown.
##     Blocked by: emitTyAndReader fires `error("seq witness reader ... not yet
##     implemented")` for seq[seq[T]] SUT parameters at compile time.
##   seUnsupportedTableValType:
##     Sites: runtime.nim allocateSym(itTable) else-branch AND isIndex/svTable
##     else-branch (both were ValueError crashes).
##     Now: SymexUnsupportedTableValTypeError → sxUnknown.
##     Blocked by: emitTyAndReader fires `error("only Table[string, int] supported")`
##     for Table[K, non-int-V] SUT parameters at compile time.
##   seUnsupportedSetCharInterop:
##     Sites: runtime.nim allocateSym(itSet) else-branch (ValueError crash) AND
##     iekContains/svSet doAssert → now guarded if-raise.
##     Now: SymexUnsupportedSetCharInteropError → sxUnknown.
##     Blocked by: emitTyAndReader fires `error("only HashSet[int] supported")`
##     for HashSet[non-int64-T] SUT parameters at compile time.
##
## DOCUMENTED RESERVED/UNUSED — no distinct degrade point reachable from symexFind:
##   seByteIndexUnsupported:
##     No distinct runtime degrade site; symbolic string index `s[i]` is handled
##     by the walker via a different path. Retained for enum ordinal stability.
##     (see types.nim comment)
##   geVtableDispatch:
##     Method/vtable dispatch fires a compile-time error() in ensureProcRegistered
##     rather than yielding a runtime classified error. No emission site today.
##     Appended at enum tail for ordinal stability.
##     (see types.nim comment)
##
## == VERSION / CACHE DECISION ==
## No symexWalkerVersion bump. Evidence: symexCacheKey is built from
## canonicalize(prog) + canonicalize(target) + canonicalize(settings) + versions
## (canonicalize.nim proc symexCacheKey). The RawResult.errors field is NOT part
## of this hash — only the INPUT program is canonicalized, not the output errors.
## The DB stores only verdict + witness choices, never errors. Error kind changes
## are output-only and do not invalidate any cached entry.

import std/unittest
import nelli/symex
import ./s8cu_helpers

# --- `for c in s` over a symbolic string (was seByteIterUnsupported) ---
# RFC-0016 HRV-81c: the loop is the index loop over the length read once; the
# empty string reaches the target after it.
proc iterStr(s: string) =
  for c in s:
    discard c
  symexTarget("itstr")

proc iterNeg(s: string) =
  var n = 0
  for c in s:
    inc n
  if n < 0: symexTarget("hit")

proc iterShortNeg(s: string) =
  if s.len > 3: return
  var n = 0
  for c in s:
    inc n
  if n < 0: symexTarget("hit")

proc iterShortLen(s: string) =
  if s.len > 3: return
  var n = 0
  for c in s:
    inc n
  if n == 3: symexTarget("hit")

suite "symex Phase 16 INV — structured SymexErrorKind wiring":

  test "`for c in s` over a symbolic string is modelled (RFC-0016 HRV-81c)":
    let r = pinFind(iterStr, tLabel("itstr"))
    check r.status == sxSat

  test "`for c in s` within the unroll bound never sees a negative length":
    check pinFind(iterShortNeg, tLabel("hit")).status == sxUnsat
    check pinFind(iterShortLen, tLabel("hit")).status == sxSat

  test "`for c in s` past the unroll bound declines, never a refutation":
    let r = symexFind(iterNeg, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(beBudgetExhausted)
