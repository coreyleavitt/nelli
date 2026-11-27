## RFC-0016 CR4-H1 round 8: the precision of the structural rule on two
## shapes that stand everywhere in ordinary code, and the soundness pins that
## bound the two fixes.
##
## The rule reads a routine only where every statement spanning its line has
## an expansion closure the scan reads whole and finds pushing nothing. Two
## shapes declined that no expansion touches:
##
## * a lambda inside an ordinary routine's body: the spanning entry is the
##   host's definition, which the placement skipped (a routine's body is
##   `pushingHost`'s), so the lambda, whose definition no text holds by name,
##   was spanned by nothing and declined as the product of an expansion the
##   scan cannot place. Now a routine lexically inside a routine of the text
##   takes the host's placement, and the host's body statements spanning it
##   are judged as module-level statements are (a macro call wrapping it
##   declines; a pushing template's push is the typed read's).
## * a routine a module-level template produces under a name that is a
##   template parameter: its definition keeps the template body's line, so it
##   was placed by EVERY statement of the module whose closure reaches the
##   template, and a statement anywhere in the module whose closure is not
##   read (a `check`, a `pinFind` in a test block) declined it. The name
##   symbol's position is the instantiating text's (the argument written at
##   the call), so the statements spanning the name's position are the
##   instantiation chain's outermost: those are judged, and must reach the
##   template. The coarse rule stays for a name written in the template's own
##   text (a literal or gensym name), which no position distinguishes from a
##   macro's emission of the same call.
##
## Native, on the pinned toolchain: the pushed routines keep `R(300)`
## unchecked (`outer*(300)` reaches the label); the controls read.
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

# Precision: a lambda inside an ordinary routine's body.
proc outerLam(x: int) =
  let offset = x * 2
  let f = proc(y: int): int = y + offset
  if f(3) == 13: symexTarget("hit")

# Precision: a module-level template whose product's name is a parameter,
# in a module whose test blocks expand macros (`check`, `pinFind`).
template pairP(name, neverName: untyped; call, hitV, neverV: untyped) =
  proc name(k {.inject.}: int) =
    if k > 50 or k < -50: return
    if call == hitV: symexTarget("hit")
  proc neverName(k {.inject.}: int) =
    if k > 50 or k < -50: return
    if call == neverV: symexTarget("hit")
proc twice(k: int): int = k * 2
pairP(eP1, eP1Never, twice(k), 2 * k, 2 * k + 1)

# Precision: a template instantiated inside a routine's body, its product
# named by a parameter (the name's position lies in the host's body).
template mkInner(name: untyped) =
  proc name(y: int): int = y + 10
proc outerNest(v: int) =
  mkInner(innerN)
  if innerN(v) == 13: symexTarget("hit")

# Soundness: the instantiating statement stands inside a pushing template.
template mkR(name: untyped) =
  proc name(w: int): int = int(R(w))
rangeOff:
  mkR(innerPushed)
proc outerPushed(v: int) =
  if innerPushed(v) == 300: symexTarget("hit")

# Soundness: a lambda inside a body statement that calls a pushing template.
proc outerLamPush(v: int) =
  rangeOff:
    let f = proc(w: int): int = int(R(w))
    if f(v) == 300: symexTarget("hit")

# Soundness: a lambda inside a body statement that expands a macro (its
# output is not read: it may lift the lambda anywhere, under anything).
macro passThrough(body: untyped): untyped = body
proc outerLamMac(v: int) =
  passThrough:
    let f = proc(y: int): int = y + 10
    if f(v) == 13: symexTarget("hit")

# Soundness: a routine a macro emits, positioned in the macro's own text.
macro emitProc(name: untyped): untyped =
  result = quote do:
    proc `name`(w: int): int = int(R(w))

# Precision (round 9): a template whose body declares the routine and then
# runs a toolchain block trusted by name (`test`) over it, instantiated in a
# suite (the shape of the RFC-0005 cell suites). The block's statements
# (`pinFind`, `check`: macros) are the block's own position, confined to its
# scope, not the template's closure.
template cT(name: untyped; body: untyped) {.dirty.} =
  proc name(x: int) = body
  test astToStr(name):
    check native(name(4)) == "hit"
    let r = pinFind(name, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    var ks: set[SymexErrorKind]
    for e in r.errors: ks.incl e.kind
    check feCheckOption notin ks

# Soundness: a macro call no text trusts at the template's top level, before
# the routine: its output may push around it.
template cMac(name: untyped; body: untyped) {.dirty.} =
  passThrough:
    discard
  proc name(x: int) = body
  test astToStr(name):
    check native(name(4)) == "hit"
    pinDeclineOrWalk(name, sk, feCheckOption, "a macro",
                     tLabel("hit"), sxSat)

# Soundness (a cost): the routine declared inside the trusted block of the
# template's body: the block's statements are left out of the closure and
# not placed, so nothing is read to stand around the routine.
template cIn(name: untyped; body: untyped) {.dirty.} =
  test astToStr(name):
    proc name(x: int) = body
    check native(name(4)) == "hit"
    pinDeclineOrWalk(name, sk, feCheckOption, "a trusted toolchain block",
                     tLabel("hit"), sxSat)

suite "int6-u (precision): a lambda in a routine's body":
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "a lambda inside an ordinary routine is read":
    check native(outerLam(5)) == "hit"
    let r = pinFind(outerLam, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    var ks: set[SymexErrorKind]
    for e in r.errors: ks.incl e.kind
    check feCheckOption notin ks

  test "a lambda under a pushing template in the body declines":
    check native(outerLamPush(300)) == "hit"
    pinDeclineOrWalk(outerLamPush, sk, feCheckOption, "pushes check options",
                     tLabel("hit"), sxSat)

  test "a lambda under a macro call in the body declines":
    check native(outerLamMac(3)) == "hit"
    pinDeclineOrWalk(outerLamMac, sk, feCheckOption, "a macro",
                     tLabel("hit"), sxSat)

suite "int6-u (precision): a template's product named by a parameter":
  test "a module-level instantiation is placed by the name's position":
    check native(eP1(7)) == "hit"
    let r = pinFind(eP1, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    var ks: set[SymexErrorKind]
    for e in r.errors: ks.incl e.kind
    check feCheckOption notin ks

  test "an instantiation inside a routine's body is placed by the host":
    check native(outerNest(3)) == "hit"
    let r = pinFind(outerNest, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    var ks: set[SymexErrorKind]
    for e in r.errors: ks.incl e.kind
    check feCheckOption notin ks

  test "an instantiation inside a pushing template's block declines":
    check native(outerPushed(300)) == "hit"
    pinDeclineOrWalk(outerPushed, sk, feCheckOption, "pushes check options",
                     tLabel("hit"), sxSat)

  test "a routine a macro emits declines":
    emitProc(innerMac)
    proc outerMac(v: int) =
      if innerMac(v) == 300: symexTarget("hit")
    check native(outerMac(300)) == "RangeDefect"
    pinDeclineOrWalk(outerMac, sk, feCheckOption, "macro",
                     tRaisedExn("RangeDefect"), sxRaised)

  test "walker version floor >= 497 (a lambda takes its host's placement; a template's product is placed by its name's position)":
    check parseInt(symexWalkerVersion) >= 497

suite "int6-u (precision): a trusted block inside a template's body":
  cT(cellT):
    if x == 4: symexTarget("hit")

  cMac(cellMac):
    if x == 4: symexTarget("hit")

  cIn(cellIn):
    if x == 4: symexTarget("hit")

  test "walker version floor >= 498 (a trusted block in a template's body is its own position; openness is positional)":
    check parseInt(symexWalkerVersion) >= 498
