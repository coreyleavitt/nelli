import std/unittest
import std/macros
import nelli/symex
import nelli/smt/check_options   ## `compilerCheckOptions`: the resolver's own switch
import ./s8cu_helpers

# Phase 15 — Cluster L cycle L3: getAst / quote do macros (verification).

# (a) quote-do macro emitting a `len` call, beside a hand-written twin. The
# twin stands before the macro call: a routine after a module-level expansion
# the scan does not read declines without the compiler's check options
# (RFC-0016 W4, SND-13).
proc handWritten(s: seq[int]) =
  if s.len > 3: symexTarget("long")

macro withLenCheck(sutName: untyped): untyped =
  quote do:
    proc `sutName`(s: seq[int]) =
      if s.len > 3: symexTarget("long")
withLenCheck(quoteSut)

# (b) quote-do macro emitting a call to a user-defined generic proc. The parser
# monomorphizes generics before walking, so the inlined `doubleOrd[int]` body
# (`v + v`) is symexed concretely.
proc doubleOrd[T: Ordinal](v: T): T = v + v
macro withDouble(sutName: untyped): untyped =
  quote do:
    proc `sutName`(n: int) =
      if doubleOrd(n) == 10: symexTarget("doubled")   # reachable at n == 5
withDouble(genericSut)

suite "symex Phase 15 — L3 getAst/quote do macros":

  test "quote-do `len` SUT is walker-identical to hand-written (both sxSat)":
    let rq = pinFind(quoteSut, tLabel("long"))
    let rh = pinFind(handWritten, tLabel("long"))
    check rh.status == sxSat
    when compilerCheckOptions:
      check rq.status == sxSat
      check rq.status == rh.status
    else:
      # RFC-0016 W4: without `macros.getCheckOptions` (toolchain patch 0010)
      # the check options of a routine a macro or a template produced cannot
      # be placed by the text scan, so the routine declines, fail-closed.
      check rq.status == sxUnknown
      check rq.errors.named(feCheckOption)

  test "quote-do macro emitting a generic call monomorphizes and symexes -> sxSat":
    # doubleOrd(n) == 10 is reachable at n == 5; monomorphization + inlining
    # of the quote-do-emitted generic call must find it.
    let r = pinFind(genericSut, tLabel("doubled"))
    when compilerCheckOptions:
      check r.status == sxSat
    else:
      # RFC-0016 W4: without `macros.getCheckOptions` (toolchain patch 0010)
      # the check options of a routine a macro or a template produced cannot
      # be placed by the text scan, so the routine declines, fail-closed.
      check r.status == sxUnknown
      check r.errors.named(feCheckOption)
