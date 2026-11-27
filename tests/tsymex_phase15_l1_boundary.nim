import std/unittest
import std/macros
import nelli/symex
import nelli/smt/check_options   ## `compilerCheckOptions`: the resolver's own switch
import ./s8cu_helpers

# Phase 15 — Cluster L (templates/macros), cycle L1: boundary audit.
# Hypothesis (RFC §Cluster-L): Nim's semchecker expands all templates/macros
# before the typed AST reaches symex, so `fn.getImpl` always yields a plain,
# fully-expanded `nnkProcDef`. We verify the trust boundary BEHAVIORALLY — the
# strongest end-to-end proof, and independent of the internal `parseProc` —
# by symexing SUTs defined three ways. If any turns RED, the boundary broke.
# See docs/symex/templates-macros.md.

# (a) template-defined SUT
template defViaTemplate(sutName: untyped) =
  proc sutName(x: int) =
    if x == 42: symexTarget("thit")
defViaTemplate(templateSut)

# (c) {.dirty.} template-defined SUT (no gensym; injects into caller scope)
template defViaDirty() {.dirty.} =
  proc dirtySut(x: int) =
    if x == 9: symexTarget("dhit")
defViaDirty()

# (d) hygienic template spelling the routine's name itself: a routine in a
# template body is injected all the same, and placed at the call site, not
# the line its name is written on (int6-w's text guard declined it).
template defViaLiteral() =
  proc literalSut(x: int) =
    if x == 5: symexTarget("lhit")
defViaLiteral()

# The macro statement stands last: a routine after a module-level macro
# statement the scan does not read declines without the compiler's check
# options (RFC-0016 W4, SND-13), and (c) and (d) must stay read. They must
# stay read in `tsymex_phase15_l1_boundary_scan` too, which `include`s this
# file: an include's statements keep their own order (W4 review).
# (b) macro-emitted SUT (quote do)
macro emitSut(sutName: untyped): untyped =
  quote do:
    proc `sutName`(x: int) =
      if x == 7: symexTarget("mhit")
emitSut(macroSut)

suite "symex Phase 15 — L1 template/macro boundary audit":

  test "template-defined SUT reaches parser as expanded proc and symexes":
    let r = pinFind(templateSut, tLabel("thit"))
    checkpoint show(r.errors)
    check r.status == sxSat

  test "macro-emitted SUT reaches parser as expanded proc and symexes":
    let r = pinFind(macroSut, tLabel("mhit"))
    when compilerCheckOptions:
      check r.status == sxSat
    else:
      # RFC-0016 W4: without `macros.getCheckOptions` (toolchain patch 0010)
      # the check options of a routine a macro or a template produced cannot
      # be placed by the text scan, so the routine declines, fail-closed.
      check r.status == sxUnknown
      check r.errors.named(feCheckOption)

  test "{.dirty.} template-defined SUT also symexes soundly":
    let r = pinFind(dirtySut, tLabel("dhit"))
    checkpoint show(r.errors)
    check r.status == sxSat

  test "template spelling the routine's own name also symexes soundly":
    let r = pinFind(literalSut, tLabel("lhit"))
    checkpoint show(r.errors)
    check r.status == sxSat
