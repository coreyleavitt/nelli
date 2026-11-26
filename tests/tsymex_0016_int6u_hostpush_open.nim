## RFC-0016 CR4-H1 round 5: the OPEN-scope forms of the module-level
## expansion rule, and the cost of an open scope.
##
## A module whose module-level statements expand a user macro (its output is
## not read, so it may define anything), or a template whose closure the scan
## cannot read whole (a chain past the read depth), is an open scope: a name
## no text in scope defines may be the module's, so such a name is
## incomplete, and every routine spanned by a statement naming one declines.
## This module is open twice over (`emitRangeOff:` from the pushers module,
## its own `emitRangeOffHere`), so it holds the forms `tsymex_0016_int6u_hostpush`
## cannot without opening its own scope:
##
## * a macro's rangeChecks: off region at the module's level (imported, and
##   the same-module form);
## * a template chain past the read depth (`capB0`);
## * pushing templates a module-level MACRO call defines in an imported
##   module, by `quote do`, by `newCall(ident"...")`, by `bindSym`, and by a
##   body passed through (round 4 review, R4A-3 / R4B-2: a keyword heuristic
##   over the macro's text missed every one of them);
## * the cost: a routine a non-pushing local template produces (read in a
##   closed module, `outerProd` in hostpush) declines here, because the
##   template's body names identifiers no text defines (`acc`, `symexTarget`)
##   in an open scope. A plain module-level routine stays read;
## * round 6 (review round 5, R5-3): a module-level call block whose callee no
##   text in scope defines is placed only where the callee is a toolchain
##   block template the scan trusts (unittest's `suite` and `test`, which open
##   a plain block); any other (`once:` here, a callee the scan cannot spell)
##   is incomplete, and a routine in its block declines.
##
## Native, on the pinned toolchain: every pushed routine keeps `R(300)`
## unchecked (`outer*(300)` reaches the label); the controls raise.

import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6t_pushers
import ./int6tlib/s0016_int6u_cap
import ./int6tlib/s0016_int6u_mac

type R = range[0 .. 10]

const sk = cellKey(faGeneric, "int6u_hostpush_open")

# An imported macro's rangeChecks: off region, at the module's level.
emitRangeOff:
  proc innerMacroTop(w: int): int = int(R(w))
proc outerMacroTop(v: int) =
  if innerMacroTop(v) == 300: symexTarget("hit")

# A chain of 8 templates whose last calls a 10-chain: past the read depth.
capB0(outerCapBTop): acc = acc + 7

# Pushing templates a module-level macro call defines in `s0016_int6u_mac`.
pushyQ:
  proc innerQTop(w: int): int = int(R(w))
proc outerQTop(v: int) =
  if innerQTop(v) == 300: symexTarget("hit")

pushyN:
  proc innerNTop(w: int): int = int(R(w))
proc outerNTop(v: int) =
  if innerNTop(v) == 300: symexTarget("hit")

pushyS:
  proc innerSTop(w: int): int = int(R(w))
proc outerSTop(v: int) =
  if innerSTop(v) == 300: symexTarget("hit")

pushyP:
  proc innerPTop(w: int): int = int(R(w))
proc outerPTop(v: int) =
  if innerPTop(v) == 300: symexTarget("hit")

# The cost of an open scope: a non-pushing local template's product.
template prodRow(acc) =
  acc = acc + 7
template prodProc(name, body: untyped) {.dirty.} =
  proc name(a: int) =
    var acc = 0
    body
    if acc == a: symexTarget("hit")
prodProc(outerProdOpen): prodRow(acc)

# A plain module-level routine of an open module is read.
proc innerNoCallOpen(w: int): int = int(R(w))
proc outerNoCallOpen(v: int) =
  if innerNoCallOpen(v) == 300: symexTarget("hit")

# The same-module macro form stands last.
macro emitRangeOffHere(body: untyped): untyped =
  result = newStmtList(
    nnkPragma.newTree(ident"push",
      nnkExprColonExpr.newTree(ident"rangeChecks", ident"off")),
    body,
    nnkPragma.newTree(ident"pop"))

emitRangeOffHere:
  proc innerMacroHere(w: int): int = int(R(w))
proc outerMacroHere(v: int) =
  if innerMacroHere(v) == 300: symexTarget("hit")

suite "int6-u (open): a routine at the module's level inside a macro's push":
  test "an imported macro's rangeChecks: off region":
    check native(outerMacroTop(300)) == "hit"
    pinDecline(outerMacroTop, sk, feCheckOption, needle = "declared inside")

  test "the same-module macro form":
    check native(outerMacroHere(300)) == "hit"
    pinDecline(outerMacroHere, sk, feCheckOption, needle = "declared inside")

  test "a chain past the read depth declines":
    check native(outerCapBTop(7)) == "hit"
    pinDecline(outerCapBTop, sk, feCheckOption, needle = "declared inside")

  test "a pushing template a macro defines by `quote do` (R4A-3)":
    check native(outerQTop(300)) == "hit"
    pinDecline(outerQTop, sk, feCheckOption, needle = "declared inside")

  test "a pushing template a macro defines by `newCall(ident)` (R4A-3)":
    check native(outerNTop(300)) == "hit"
    pinDecline(outerNTop, sk, feCheckOption, needle = "declared inside")

  test "a pushing template a macro defines by `bindSym` (R4B-2)":
    check native(outerSTop(300)) == "hit"
    pinDecline(outerSTop, sk, feCheckOption, needle = "declared inside")

  test "a pushing template written in a passthrough macro's block (R4B-2)":
    check native(outerPTop(300)) == "hit"
    pinDecline(outerPTop, sk, feCheckOption, needle = "declared inside")

suite "int6-u (open): the cost of an open scope":
  test "a non-pushing local template's product declines (the cost, pinned)":
    check native(outerProdOpen(7)) == "hit"
    pinDecline(outerProdOpen, sk, feCheckOption, needle = "declared inside")

  test "a plain module-level routine is read (control)":
    check native(outerNoCallOpen(300)) == "RangeDefect"
    let x = pinFind(outerNoCallOpen, tRaisedExn("RangeDefect"))
    checkpoint show(x.errors)
    check x.status == sxRaised

  test "walker version floor >= 494 (the structural, fail-closed expansion rule)":
    check parseInt(symexWalkerVersion) >= 494

  test "walker version floor >= 495 (every definition in the text is the scope's)":
    check parseInt(symexWalkerVersion) >= 495

# R5-3: a toolchain block template the scan does not trust by name. Native:
# `once` pushes nothing, so the routine raises; the scan declines it. (`once`
# scopes its body, so the test stands in it too.)
once:
  proc innerOnceTop(w: int): int = int(R(w))
  proc outerOnceTop(v: int) =
    if innerOnceTop(v) == 300: symexTarget("hit")
  suite "int6-u (open): an untrusted toolchain block template":
    test "a routine in its block declines (R5-3)":
      check native(outerOnceTop(300)) == "RangeDefect"
      pinDecline(outerOnceTop, sk, feCheckOption, needle = "the scan trusts")
