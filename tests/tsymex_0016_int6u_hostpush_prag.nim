## RFC-0016 CR4-H1 round 5: a macro PRAGMA on a module-level routine opens
## the module's scope.
##
## The structural rule judges every statement at a module's scope: a routine
## definition's own statements are its own position's, but its pragma slot is
## not. A macro pragma rewrites the definition where it stands, and its output
## (never read) may define anything beside it: here `alsoDefines` hands the
## routine back with a call of a template-defining template it binds in a
## module this one never imports, so no text in scope holds `pushyPragTop`
## (the nested-definition over-approximation cannot find it). This module
## calls no user template or macro at its level by name, so the pragma is the
## only thing that can open its scope: unless it does, `pushyPragTop` is a
## name no text defines in a closed module, and `outerPragTop` is walked with
## its range check on, a false `RangeDefect`.
##
## Native, on the pinned toolchain: `outerPragTop(300)` reaches the label; the
## control raises.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/check_options   ## `compilerCheckOptions`: the resolver's own switch
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6u_pragmac

type R = range[0 .. 10]

const sk = cellKey(faGeneric, "int6u_hostpush")

# A plain module-level routine of an open module is read: it stands before
# the module's first statement whose expansion the scan does not read
# (RFC-0016 W4, SND-13: one after it declines).
proc innerNoCallPrag(w: int): int = int(R(w))
proc outerNoCallPrag(v: int) =
  if innerNoCallPrag(v) == 300: symexTarget("hit")

# The macro pragma: the module's scope is open from here.
proc anchorPrag() {.alsoDefines.} = discard

pushyPragTop:
  proc innerPragTop(w: int): int = int(R(w))
proc outerPragTop(v: int) =
  if innerPragTop(v) == 300: symexTarget("hit")

template walkedOrDeclines(name: untyped; why: string) =
  ## RFC-0016 W4: with the compiler's check options (`macros.getCheckOptions`,
  ## toolchain patch 0010) the routine is walked and trusted, reaching the
  ## label; without them the scan declines it.
  when compilerCheckOptions:
    let r = pinFind(name, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
  else:
    pinDecline(name, sk, feCheckOption, needle = why)

suite "int6-u (pragma): a macro pragma on a module-level routine opens the scope":
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "a pushing template a macro pragma defines beside its routine":
    anchorPrag()
    check native(outerPragTop(300)) == "hit"
    walkedOrDeclines(outerPragTop, "declared inside")

  test "a plain module-level routine is read (control)":
    check native(outerNoCallPrag(300)) == "RangeDefect"
    let x = pinFind(outerNoCallPrag, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "walker version floor >= 494 (the structural, fail-closed expansion rule)":
    check parseInt(symexWalkerVersion) >= 494

  test "walker version floor >= 502 (a routine after an unread expansion declines)":
    check parseInt(symexWalkerVersion) >= 502
