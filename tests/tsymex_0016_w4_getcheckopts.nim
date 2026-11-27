## RFC-0016 W4 (getCheckOptions). The check-option resolver asks the compiler
## for a routine's options where the toolchain has `macros.getCheckOptions`
## (patch 0010, `defined(nimHasGetCheckOptions)`), and keeps the text scan,
## fail-closed, where it does not. On the one toolchain the routines a macro
## or a template produced are walked; on the other they decline
## `feCheckOption` as they did. Where both answers exist they must agree: the
## compiler's reading is one of the scan's possible readings, or the scan
## declined (strictly more conservative). SND-13, a push and its pop both
## built by module-level macro calls, is the shape that once broke this: no
## pragma stands in the text, and the module-level expansion rule (CR4-H1)
## judged the statements spanning the routine alone, so the scan asserted the
## build's checks where the compiler recorded the push. The rule now declines
## a routine that FOLLOWS a module-level statement whose expansion the scan
## does not read, with no written `{.pop.}` between them (walker 502): the
## hidden push cannot be bounded, so the fallback fails closed, and the API
## is what walks the routine. A plain routine written before the module's
## first such statement stays read (`plainR`, `pushedR` here;
## `tsymex_0016_int6u_hostpush_open`'s control).
##
## Walker version floor: 507 (the order rule's openers, by shape; W4 review).
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./int6tlib/s0016_int6t_pushers

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_getcheckopts")

# A plain routine: both readings place it.
proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# A written push: the scan reads it, the compiler recorded it.
{.push rangeChecks: off.}
proc pushedR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
{.pop.}

# A routine a macro emits inside the push the macro builds: nothing is written
# in this module's text at its position. The scan declines; the compiler
# recorded `rangeChecks: off` on the symbol.
emitRangeOff:
  proc macR(v: int) =
    if int(R(v)) == 300: symexTarget("hit")

# A template's product, instantiated inside a pushing template.
template mkHit(name: untyped) =
  proc name(v: int) =
    if int(R(v)) == 300: symexTarget("hit")
rangeOff:
  mkHit(tplR)

# SND-13's shape: a push and its pop both built by macros around the routine.
# No text shows either; the scan reads the routine as checked.
macro pushOffS(): untyped = parseStmt("{.push " & "rangeChecks: off.}")
macro popS(): untyped = parseStmt("{.pop.}")
pushOffS()
proc macPairR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
popS()

template walked(name: untyped) =
  ## The routine is walked and trusted, with no check-option decline.
  let r = pinFind(name, tLabel("hit"))
  checkpoint show(r.errors)
  check r.status == sxSat
  check r.trusted
  var ks: set[SymexErrorKind]
  for e in r.errors: ks.incl e.kind
  check feCheckOption notin ks

when compilerCheckOptions:
  type Agreement = tuple
    on: set[CheckOption]        ## the compiler's: the options on
    maybeOn, maybeOff: set[CheckOption]   ## the scan's readings
    leaked: set[CheckOption]    ## what the scan says an importer may push
    why, unreadable: string     ## the scan's decline, if any

  macro agreement(fn: typed): untyped =
    ## Both readings of `fn`'s position, as literals.
    let impl = fn.getImpl
    beginCheckOptionRun()
    let pos = scannedPosition(impl)
    let a: Agreement = (compilerChecks(impl), pos.st.maybeOn, pos.st.maybeOff,
                        pos.leaked, pos.why, pos.unreadable)
    newLit(a)

  proc agrees(a: Agreement): bool =
    ## The compiler's reading is one the scan allows, or the scan declined.
    if a.why.len > 0 or a.unreadable.len > 0: return true
    for co in CheckOption:
      if co in a.on:
        if co notin a.maybeOn: return false
      else:
        if co notin a.maybeOff + a.leaked: return false
    true

  macro cc(fn: typed): untyped = newLit(compilerChecks(fn.getImpl))

suite "W4 getCheckOptions: version floor":
  test "the walker is at or past the order rule's openers by shape":
    check parseInt(symexWalkerVersion) >= 507
  test "the resolver's switch: the API where the toolchain has it, unless the fallback is forced":
    # `-d:nelliScanCheckOptions` (the `_scan` twins' `.nim.cfg`) keeps the
    # fallback's branches covered on a toolchain that has the API.
    check compilerCheckOptions == (defined(nimHasGetCheckOptions) and
                                   not defined(nelliScanCheckOptions))

suite "W4 getCheckOptions: routines the compiler alone can place":
  test "the build checks range":
    check coRange in buildSemantics.checks

  test "a plain routine is walked on either toolchain":
    check native(plainR(3)) == "hit"
    walked(plainR)

  test "a written push is read on either toolchain":
    check native(pushedR(300)) == "hit"
    walked(pushedR)

  test "a routine a macro emits inside its own push":
    check native(macR(300)) == "hit"
    when compilerCheckOptions:
      walked(macR)
    else:
      pinDecline(macR, sk, feCheckOption, needle = "a macro")

  test "a template's product under a pushing template":
    check native(tplR(300)) == "hit"
    when compilerCheckOptions:
      walked(tplR)
    else:
      pinDecline(tplR, sk, feCheckOption)

  test "a routine between a macro-built push and pop (SND-13)":
    check native(macPairR(300)) == "hit"
    when compilerCheckOptions:
      walked(macPairR)
    else:
      # Without the API neither pragma is in the text: the routine follows a
      # module-level macro call with no written `{.pop.}` between, and the
      # scan declines it (SND-13's fallback fix).
      pinDecline(macPairR, sk, feCheckOption, needle = "follows")

when compilerCheckOptions:
  suite "W4 getCheckOptions: the compiler's reading":
    test "the symbol's options, as the walker's CheckOptions":
      check coRange in cc(plainR)
      check coRange notin cc(pushedR)
      check coRange notin cc(macR)
      check coRange notin cc(tplR)
      check coRange notin cc(macPairR)
      check coOverflow in cc(macR)

  suite "W4 getCheckOptions: the compiler and the scan agree":
    template agreeOn(name: untyped) =
      test astToStr(name):
        let a = agreement(name)
        checkpoint $a
        check agrees(a)
    agreeOn(plainR)
    agreeOn(pushedR)
    agreeOn(macR)
    agreeOn(tplR)

    test "macPairR: the scan declines after the unread expansion (SND-13)":
      # No written pragma stands at the position, and the routine follows
      # module-level macro calls (`pushOffS()`, and the fixture macros above
      # it) with no written `{.pop.}` between: the scan declines, which the
      # compiler's `rangeChecks: off` is consistent with. The agreement must
      # never be restored by the scan ASSERTING off: a reading here that
      # places `coRange` in `maybeOff` is a scan change to review.
      let a = agreement(macPairR)
      checkpoint $a
      check a.unreadable.len > 0
      check "follows" in a.unreadable
      check coRange notin a.on
      check coRange notin a.maybeOff
      check agrees(a)

    test "the scan's reading of a macro-emitted routine is the conservative one":
      # The scan declines or allows the compiler's answer; it never asserts the
      # opposite of what the compiler recorded.
      let a = agreement(macR)
      checkpoint $a
      check a.why.len > 0 or a.unreadable.len > 0 or coRange in a.maybeOff
