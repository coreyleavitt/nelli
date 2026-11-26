## RFC-0016 CR4-H1 round 9: a module's openness is positional.
##
## A module-level statement whose closure the scan does not read whole (a
## user macro call, above all) opens the module's scope: a name no text
## defines may be the macro's output, so every closure spelling one is
## declined. The scope was open as a whole, so a template product
## instantiated BEFORE the macro call declined too, by its own name (the
## argument, looked up as a possible template) or by any name of the body.
##
## Nim sems a module's statements in order: a macro's output at statement k
## defines nothing a statement before k can see (a template must be declared
## before its use; a template body's names bind at its definition or at its
## instantiation, both before k when the instantiating statement is). So a
## lookup from a module-level statement before the first opening entry is
## closed, one at or after it open. The rule holds at the module's level
## only: inside a routine's body every lookup keeps the whole module's
## openness (a generic body is re-sem'd at each instantiation site), and an
## imported module's openness stays whole (its macro-emitted exports are
## visible at every statement after the import).
##
## This module is deliberately open from `makeByMacro(addByMacro)` on: the
## products before it read, the ones after it decline, a pushing template's
## product before it declines all the same. (The macro's own product is the
## macro-output class, pinned elsewhere; it is the opener here, nothing more.)
##
## Native, on the pinned toolchain: every product is checked (no push stands
## around the plain ones; `R(300)` raises under `rangeOff` only by the push
## the scan declines).

import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6t_pushers

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "int6u_hostpush_order")

template mkAdd(name: untyped) =
  proc name(v: int): int = v + 1

template mkR(name: untyped) =
  proc name(w: int): int = int(R(w))

# Precision: a template's product instantiated before the opener.
mkAdd(addBefore)
proc viaBefore(v: int) =
  if addBefore(v) == 8: symexTarget("hit")

# Soundness: a pushing template's product before the opener still declines
# (the push is in the text, not in the openness).
rangeOff:
  mkR(pushedBefore)
proc viaPushedBefore(v: int) =
  if pushedBefore(v) == 300: symexTarget("hit")

# The opener: a module-level user macro call. Its output is not read, and
# may define anything the statements after it name.
macro makeByMacro(name: untyped): untyped =
  result = quote do:
    proc `name`(v: int): int = v + 1
makeByMacro(addByMacro)

# Soundness: a template's product instantiated after the opener declines
# (its name, no text defines, may be the macro's).
mkAdd(addAfter)
proc viaAfter(v: int) =
  if addAfter(v) == 8: symexTarget("hit")

suite "int6-u (precision): openness is positional":
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "a template's product before the opener is read":
    check native(viaBefore(7)) == "hit"
    let r = pinFind(viaBefore, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    var ks: set[SymexErrorKind]
    for e in r.errors: ks.incl e.kind
    check feCheckOption notin ks

  test "a pushing template's product before the opener declines":
    check native(viaPushedBefore(300)) == "hit"
    pinDecline(viaPushedBefore, sk, feCheckOption,
               needle = "pushes check options")

  test "a template's product after the opener declines":
    check native(viaAfter(7)) == "hit"
    pinDecline(viaAfter, sk, feCheckOption,
               needle = "a name the scan cannot resolve")

  test "walker version floor >= 498 (openness is positional)":
    check parseInt(symexWalkerVersion) >= 498
