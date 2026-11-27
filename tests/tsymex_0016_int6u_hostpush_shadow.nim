## RFC-0016 CR4-H1 round 9: found wins over trust, inside a template's body.
##
## A toolchain block template trusted by name (`suite`, `test`) is trusted
## only where no text in scope defines the name. Round 9 extends the trust
## into a template's body (a `test` block there is its own position, left out
## of the template's closure), so the found-wins test must look where the
## body's names bind: in the template's own module AND in the root, where an
## undeclared name of the body binds at the instantiation. This module
## defines a `test` of its own (a pushing one; three arguments beside
## unittest's two, so every `test` call still resolves), so a `test` block in
## a template's body is that definition's: the template's product declines,
## whether the template's text is this module's or another's.
##
## Native, on the pinned toolchain: the products stand BEFORE the block in
## the template's text, so the push never reaches them (`R(300)` raises); the
## scan reads no order inside a body, and the decline is its cost.
##
## RFC-0016 W4: with `macros.getCheckOptions` the compiler places the
## products, and each decline is a walk to the native verdict (`RangeDefect`
## raised; `pinDeclineOrWalk`).

import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6t_pushers
import ./int6tlib/s0016_int6u_trustblk
import ./int6tlib/s0016_int6u_walkpin

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "int6u_hostpush_shadow")

template test(name: string; want: int; body: untyped) =
  ## A text of this module defines `test`: the trust by name is void here.
  rangeOff:
    body

# The template's own module defines `test`.
template cOwn(name: untyped) =
  proc name(w: int): int = int(R(w))
  test(astToStr(name), 0):
    discard
cOwn(shadowOwn)
proc viaOwn(v: int) =
  if shadowOwn(v) == 300: symexTarget("hit")

# The template's module defines no `test`; this module, where the template
# is instantiated, does.
cTrusted(shadowRoot)
proc viaRoot(v: int) =
  if shadowRoot(v) == 300: symexTarget("hit")

suite "int6-u (soundness): a text in scope defines `test`":
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "a `test` block of the template's own module declines":
    check native(viaOwn(300)) == "RangeDefect"
    pinDeclineOrWalk(viaOwn, sk, feCheckOption, "pushes check options",
                     tRaisedExn("RangeDefect"), sxRaised)

  test "a `test` block bound at the instantiation declines":
    check native(viaRoot(300)) == "RangeDefect"
    pinDeclineOrWalk(viaRoot, sk, feCheckOption, "pushes check options",
                     tRaisedExn("RangeDefect"), sxRaised)

  test "walker version floor >= 498 (a trusted block in a template's body is its own position; found wins over trust there too)":
    check parseInt(symexWalkerVersion) >= 498
