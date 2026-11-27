## RFC-0016 CR4-H1 round 6 (review round 5): every template or macro
## definition in a module's text is in its scope, and every call block in the
## text is judged by someone.
##
## Round 5 made the module-level rule structural: a routine is read only where
## every statement spanning its line has an expansion closure the scan reads
## whole and finds pushing nothing. Two paths still read clean without a proof
## (R5-1, R5-2):
##
## * a template DEFINED in the block of a call the scope does not resolve (a
##   `suite`, a `test`: exactly where a test file defines its local helpers)
##   was an entry only, never a definition of the scope, so a use of it in the
##   same block found nothing in a closed scope and was read as the
##   toolchain's. Now every definition found anywhere in the module's text is
##   the scope's (over-approximating its visibility to the whole module adds
##   pushers and opacity only), and a use is judged on its body.
## * a call block nested under a plain statement (a `block:`, an `if`, a
##   value) was skipped by the spanning statement's identifiers on the premise
##   that it was an entry of its own, which holds for the entry's OWN blocks
##   alone. Now a spanning statement's identifiers keep every block nested
##   below its own.
##
## Both triggers are the review's scratch repros, shape for shape. The
## controls: a routine inside a `test` block stays read when no definition of
## that block pushes; a routine in a nested call block under a non-pushing
## template stays read; a routine inside a module-level pragma block (whose
## pragma slot is an entry too, R5-6) stays read. This module keeps its scope
## closed.
##
## Native, on the pinned toolchain: `outerS(300)` and `outerB(300)` reach the
## label (the push is in force where the routines stand); the controls raise.
##
## RFC-0016 W4: with `macros.getCheckOptions` the compiler places every
## routine here, and each decline is a walk to the native verdict
## (`pinDeclineOrWalk`).

import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6t_pushers
import ./int6tlib/s0016_int6u_walkpin

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "int6u_hostpush")

template wrapIt(body: untyped) = body

# R5-2: a call block two deep under a module-level plain statement. The
# `block:` is the spanning entry; `wrapIt` and `rangeOff` are reached by no
# classification, so the spanning statement's identifiers must hold them.
block:
  wrapIt:
    rangeOff:
      proc innerB(w: int): int = int(R(w))
    proc outerB(v: int) =
      if innerB(v) == 300: symexTarget("hit")
    suite "r5b":
      test "double-nested call block":
        check native(outerB(300)) == "hit"
        pinDeclineOrWalk(outerB, sk, feCheckOption, "pushes check options",
                     tLabel("hit"), sxSat)

# The control for R5-2: the same nesting under templates that push nothing
# (a `block:` scopes its routines, so the test stands in it too).
block:
  wrapIt:
    plainRegion:
      proc innerBCtl(w: int): int = int(R(w))
    proc outerBCtl(v: int) =
      if innerBCtl(v) == 300: symexTarget("hit")
    suite "r5b (control)":
      test "a nested call block under non-pushing templates is read (control)":
        check native(outerBCtl(300)) == "RangeDefect"
        let x = pinFind(outerBCtl, tRaisedExn("RangeDefect"))
        checkpoint show(x.errors)
        check x.status == sxRaised

# R5-6: the pragma slot of a module-level pragma block is an entry spanning
# the block; its names are judged (here none is a template) and the routine
# is read.
{.cast(gcsafe).}:
  proc innerPB(w: int): int = int(R(w))
  proc outerPB(v: int) =
    if innerPB(v) == 300: symexTarget("hit")

# R6-1: a trusted block (`suite`, `test`) nested below a call block that is
# itself nested below a module-level plain statement. The spanning `block:`
# leaves the trusted blocks out of its identifiers, so they must be peeled
# into entries of their own at that depth, and the pushing `rangeOff` in the
# `test` judged there.
block:
  wrapIt:
    suite "r6a":
      test "a trusted block under a call block under a plain statement":
        rangeOff:
          proc innerP(w: int): int = int(R(w))
        proc outerP(v: int) =
          if innerP(v) == 300: symexTarget("hit")
        check native(outerP(300)) == "hit"
        pinDeclineOrWalk(outerP, sk, feCheckOption, "pushes check options",
                     tLabel("hit"), sxSat)

# R5-1: a pushing template defined inside a `suite` block, used there.
suite "r5a":
  template lpush(body: untyped) =
    {.push rangeChecks: off.}
    body
    {.pop.}
  lpush:
    proc innerS(w: int): int = int(R(w))
  proc outerS(v: int) =
    if innerS(v) == 300: symexTarget("hit")
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "suite-local pushing template":
    check native(outerS(300)) == "hit"
    pinDeclineOrWalk(outerS, sk, feCheckOption, "pushes check options",
                     tLabel("hit"), sxSat)

  test "a routine in a module-level pragma block is read (control)":
    check native(outerPB(300)) == "RangeDefect"
    let x = pinFind(outerPB, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "a routine in a test block is read when no local definition pushes (control)":
    proc innerBlk(w: int): int = int(R(w))
    proc outerBlk(v: int) =
      if innerBlk(v) == 300: symexTarget("hit")
    check native(outerBlk(300)) == "RangeDefect"
    let x = pinFind(outerBlk, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "walker version floor >= 495 (every definition in the text is the scope's)":
    check parseInt(symexWalkerVersion) >= 495

  test "walker version floor >= 496 (a trusted block is peeled at any depth)":
    check parseInt(symexWalkerVersion) >= 496
