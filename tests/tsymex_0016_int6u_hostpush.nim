## RFC-0016 int6-u: a routine declared inside a region a template or a macro
## pushes check options around is placed under that push.
##
## int6-a5 made a routine declared inside a body that pushes check options
## decline ("declared inside ..."): it compiles under the push where it
## stands, which the scan of the module's statements never reads. The host
## was found by the definition's *text*, which a push a template expands or a
## macro emits is not in: such a routine was walked under its host's scope.
## int6-t read the opaque scan's pushes from the typed body; the host is now
## found there too.
##
## Native, on the pinned toolchain (c backend, x86-64 Linux): a routine
## declared inside a template's or a macro's `rangeChecks: off` region keeps
## `R(300)` unchecked (`outerTmpl(300)` and `outerMacro(300)` reach the
## label). Walked under its host's checks it raised `RangeDefect` there, and
## the label was a false sxUnsat. The control: a template that pushes nothing
## leaves the routine its host's checks (`R(300)` raises), and it is walked.
##
## The templates live in their own module (`int6tlib`): the check scan reads
## a push in a template's text as a possible state of its own module's
## positions, which would make this suite's routines deviate.
##
## CR4-H1 round 5: the module-level rule is structural. A routine's position
## is placed by the expansion closure of every statement spanning it, read
## whole or declined; a module whose own module-level statements expand a
## macro, or a template the scan cannot read whole, is an OPEN scope, in
## which a name no text defines may be the module's. This module keeps its
## scope closed (every module-level expansion here is read whole), so its
## precision controls stay read; the open-scope forms (a module-level macro
## call, a chain past the read depth, macro-built templates) are in
## `tsymex_0016_int6u_hostpush_open`, which pins their cost.
##
## RFC-0016 W4: on a toolchain with `macros.getCheckOptions`
## (`check_options.compilerCheckOptions`) the compiler places every routine
## here, and the declines are walks to the native verdict (`pinDeclineOrWalk`).
## The order rule (W4 review) must read `aliasOff` balanced: its push and pop
## are two late-bound helpers' texts, composed (`check_options.expEffect`), so
## the controls after it stay read; `tsymex_0016_w4_order_d` pins the shape.

import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6t_pushers
import ./int6tlib/s0016_int6u_transx
import ./int6tlib/s0016_int6u_zinc
import ./int6tlib/s0016_int6u_zrev
import ./int6tlib/s0016_int6u_latelib
import ./int6tlib/s0016_int6u_latehook
import ./int6tlib/s0016_int6u_exprlib
import ./int6tlib/s0016_int6u_tdeft
import ./int6tlib/s0016_int6u_injx
import ./int6tlib/s0016_int6u_cap
import ./int6tlib/s0016_int6u_transb
import ./int6tlib/s0016_int6u_blk
import ./int6tlib/s0016_int6u_walkpin

type R = range[0 .. 10]

const sk = cellKey(faGeneric, "int6u_hostpush")

proc outerTmpl(v: int) =
  rangeOff:
    proc inner(w: int): int = int(R(w))
  if inner(v) == 300: symexTarget("hit")

proc outerMacro(v: int) =
  emitRangeOff:
    proc inner(w: int): int = int(R(w))
  if inner(v) == 300: symexTarget("hit")

proc outerPlain(v: int) =
  plainRegion:
    proc inner(w: int): int = int(R(w))
  if inner(v) == 300: symexTarget("hit")

suite "int6-u: a routine declared inside a template's or macro's push":
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "a template's rangeChecks: off region":
    check native(outerTmpl(300)) == "hit"
    pinDeclineOrWalk(outerTmpl, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a macro's rangeChecks: off region":
    check native(outerMacro(300)) == "hit"
    pinDeclineOrWalk(outerMacro, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a template that pushes nothing (control)":
    check native(outerPlain(300)) == "RangeDefect"
    let x = pinFind(outerPlain, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

# CR4-H1, round 3: routines declared inside `suite` and `test` blocks, in a
# file that imports nelli, nelli/symex and the shared helpers, compile at the
# default `maxLoopIterationsVM` (the scan once walked every module reachable
# from the imports once per identifier of every template body it met).
suite "int6-u: routines inside test blocks (compile cost)":
  test "a routine in a test block is walked":
    proc innerBlk(w: int): int = int(R(w))
    proc outerBlk(v: int) =
      if innerBlk(v) == 300: symexTarget("hit")
    check native(outerBlk(300)) == "RangeDefect"
    let x = pinFind(outerBlk, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

# CR4-H1: the same region around a routine at the MODULE's level. The
# helper module's template is expanded here; the scan reads this module's
# text alone, in which the matched push and pop are not.
rangeOff:
  proc innerTmplTop(w: int): int = int(R(w))
proc outerTmplTop(v: int) =
  if innerTmplTop(v) == 300: symexTarget("hit")

plainRegion:
  proc innerPlainTop(w: int): int = int(R(w))
proc outerPlainTop(v: int) =
  if innerPlainTop(v) == 300: symexTarget("hit")

# CR4-H1, round 3: a template resolved by scope. The pushing template is
# defined in no module this one imports directly or defines itself.
wrapX:
  proc innerTransTop(w: int): int = int(R(w))
proc outerTransTop(v: int) =
  if innerTransTop(v) == 300: symexTarget("hit")

rangeOffInc:
  proc innerIncTop(w: int): int = int(R(w))
proc outerIncTop(v: int) =
  if innerIncTop(v) == 300: symexTarget("hit")

# CR4-H1, round 3 review: a template's helpers bind where it is instantiated.
aliasOff:
  proc innerLateTop(w: int): int = int(R(w))
proc outerLateTop(v: int) =
  if innerLateTop(v) == 300: symexTarget("hit")

# RFC-0016 W4 review: `aliasOff` is balanced by composition (a push in one
# helper's text, the pop in another's): no opener, and the routine after it
# is read.
proc innerAfterPairTop(w: int): int = int(R(w))
proc outerAfterPairTop(v: int) =
  if innerAfterPairTop(v) == 300: symexTarget("hit")

# A template that defines the pushing template.
defHelpers()
pushyT:
  proc innerTdefTop(w: int): int = int(R(w))
proc outerTdefTop(v: int) =
  if innerTdefTop(v) == 300: symexTarget("hit")

# The pushing template is injected by a module this one does not import.
pushyInj:
  proc innerInjTop(w: int): int = int(R(w))
proc outerInjTop(v: int) =
  if innerInjTop(v) == 300: symexTarget("hit")

# A pushing template named as a value in a template's body.
viaExpr:
  proc innerExprTop(w: int): int = int(R(w))
proc outerExprTop(v: int) =
  if innerExprTop(v) == 300: symexTarget("hit")

# CR4-H1, round 4 review (R4A-1): the injection is two instantiations deep
# (`viaTwo` calls the template-defining template; the module this one
# imports calls `viaTwo` at its level and re-exports nothing).
pushyR4:
  proc innerTwoTop(w: int): int = int(R(w))
proc outerTwoTop(v: int) =
  if innerTwoTop(v) == 300: symexTarget("hit")

# CR4-H1, round 4 review (R4A-2): the pushing template is written inside the
# block of a module-level template call (`wrapBlk:`), and a second block
# calls the template that defines another.
pushyB:
  proc innerBlkTop(w: int): int = int(R(w))
proc outerBlkTop(v: int) =
  if innerBlkTop(v) == 300: symexTarget("hit")

pushyBC:
  proc innerBlkCallTop(w: int): int = int(R(w))
proc outerBlkCallTop(v: int) =
  if innerBlkCallTop(v) == 300: symexTarget("hit")

# A chain of 10 templates, read directly: within the read depth, clean.
capA0(outerCapATop): acc = acc + 7

proc innerNoCallTop(w: int): int = int(R(w))
proc outerNoCallTop(v: int) =
  if innerNoCallTop(v) == 300: symexTarget("hit")

# A routine a module-local template produces at module level (the template's
# body declares `proc name`, so the scan finds no definition by that name),
# its body calling another module-local template and nelli's `symexTarget`.
# Neither pushes: the position is read, not declined.
template prodRow(acc) =
  acc = acc + 7
template prodProc(name, body: untyped) {.dirty.} =
  proc name(a: int) =
    var acc = 0
    body
    if acc == a: symexTarget("hit")
prodProc(outerProd): prodRow(acc)

# The same-module form stands last: a push a template's text holds is a
# possible state of every later position of its own module.
template rangeOffHere(body: untyped) =
  {.push rangeChecks: off.}
  body
  {.pop.}

rangeOffHere:
  proc innerTmplHere(w: int): int = int(R(w))
proc outerTmplHere(v: int) =
  if innerTmplHere(v) == 300: symexTarget("hit")

template sameVerdict(imported, here: untyped) =
  let a = symexFind(imported, tLabel("hit"))
  let b = symexFind(here, tLabel("hit"))
  checkpoint show(a.errors)
  checkpoint show(b.errors)
  check a.status == b.status
  check a.trusted == b.trusted
  # The kinds, not their count: the same-module form also declines the
  # caller, which stands after the template's text (a possible push).
  var ka, kb: set[SymexErrorKind]
  for e in a.errors: ka.incl e.kind
  for e in b.errors: kb.incl e.kind
  check ka == kb

suite "int6-u: a routine at the module's level inside a template's push":
  test "an imported template's rangeChecks: off region":
    check native(outerTmplTop(300)) == "hit"
    pinDeclineOrWalk(outerTmplTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a template that calls a pushing template of a module not imported":
    check native(outerTransTop(300)) == "hit"
    pinDeclineOrWalk(outerTransTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a pushing template a module defines by `include`":
    check native(outerIncTop(300)) == "hit"
    pinDeclineOrWalk(outerIncTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a routine in an included file, the template in its includer":
    check native(outerRev(300)) == "hit"
    pinDeclineOrWalk(outerRev, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a callee the template binds at its instantiation site":
    check native(outerLateTop(300)) == "hit"
    pinDeclineOrWalk(outerLateTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a template that defines the pushing template":
    check native(outerTdefTop(300)) == "hit"
    pinDeclineOrWalk(outerTdefTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a pushing template a template defines in an imported module":
    check native(outerInjTop(300)) == "hit"
    pinDeclineOrWalk(outerInjTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a pushing template named as a value, not called":
    check native(outerExprTop(300)) == "hit"
    pinDeclineOrWalk(outerExprTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a pushing template injected two instantiations deep (R4A-1)":
    check native(outerTwoTop(300)) == "hit"
    pinDeclineOrWalk(outerTwoTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a pushing template written in a module-level call's block (R4A-2)":
    check native(outerBlkTop(300)) == "hit"
    pinDeclineOrWalk(outerBlkTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a pushing template defined by a call in a module-level call's block (R4A-2)":
    check native(outerBlkCallTop(300)) == "hit"
    pinDeclineOrWalk(outerBlkCallTop, sk, feCheckOption, "declared inside",
                     tLabel("hit"), sxSat)

  test "a chain within the read depth is read, not declined":
    check native(outerCapATop(7)) == "hit"
    let r = symexFind(outerCapATop, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    var ks: set[SymexErrorKind]
    for e in r.errors: ks.incl e.kind
    check feCheckOption notin ks

  test "the walker version carries the round-3 scope index (floor)":
    check parseInt(symexWalkerVersion) >= 489

  test "a routine a non-pushing local template produces is read (control)":
    check native(outerProd(7)) == "hit"
    let r = symexFind(outerProd, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    var ks: set[SymexErrorKind]
    for e in r.errors: ks.incl e.kind
    check feCheckOption notin ks

  test "the verdict equals the same-module template's":
    check native(outerTmplHere(300)) == "hit"
    sameVerdict(outerTmplTop, outerTmplHere)

  test "an imported template that pushes nothing is walked (control)":
    check native(outerPlainTop(300)) == "RangeDefect"
    let x = pinFind(outerPlainTop, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "a routine in no template call is walked (control)":
    check native(outerNoCallTop(300)) == "RangeDefect"
    let x = pinFind(outerNoCallTop, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "a routine after a template balanced by two helpers is walked (control)":
    check native(outerAfterPairTop(300)) == "RangeDefect"
    let x = pinFind(outerAfterPairTop, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised
    var ks: set[SymexErrorKind]
    for e in x.errors: ks.incl e.kind
    check feCheckOption notin ks

suite "int6-u: walker version":
  test "walker version floor >= 486":
    check parseInt(symexWalkerVersion) >= 486

  test "walker version floor >= 492 (a template's product is not declined)":
    check parseInt(symexWalkerVersion) >= 492

  test "walker version floor >= 493 (late-bound callees, value idents, cap verdicts)":
    check parseInt(symexWalkerVersion) >= 493

  test "walker version floor >= 494 (the structural, fail-closed expansion rule)":
    check parseInt(symexWalkerVersion) >= 494

  test "walker version floor >= 495 (every definition in the text is the scope's)":
    check parseInt(symexWalkerVersion) >= 495

  test "walker version floor >= 506 (an import's {.all.} names its module in every form)":
    check parseInt(symexWalkerVersion) >= 506
