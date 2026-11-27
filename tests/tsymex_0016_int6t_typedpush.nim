## RFC-0016 int6-t: the opaque defect scan finds a check push in a routine's
## typed body, wherever the push came from.
##
## The scan reads a body under its owner's options, as one scope; a body that
## pushes check options is not one scope, so int6-a5 and int6-m6 made it
## unreadable ("may raise any Defect", "may be undefined"). They read the
## routine's definition *text*, which a push expanded from a template or
## emitted by a macro is not in: such a callee was read as one scope, and a
## label past an `overflowChecks: off` region was a trusted sxSat whose tail
## held an undefined signed overflow. The typed body keeps every push and pop
## as a pragma statement (template, macro or text), and the scan now reads it.
##
## Native, on the pinned toolchain (c backend, x86-64 Linux): a region a
## template or a macro pushes `overflowChecks: off` around is the plain C
## addition, so `v + 1` at `high(int)` raises no `OverflowDefect` (it is
## undefined; nothing is pinned about its value).
##
## The stdlib loop verdicts are pinned per toolchain on `compilerCheckOptions`
## (as `tsymex_0016_int6f2_finditems`, W4 round 11). `{ubSignedOverflow}` was
## the text scan's reading of `items(seq)`, `pairs(string)` and `items(array)`
## in `system/iterators.nim`: the push in the sibling template `unCheckedInc`'s
## text is a possible state of every position of that module to the scan, so
## the iterator's `overflowChecks` read as maybe off and its exempt counter
## step, read under the owner's options, deposited a wide signed overflow.
## The compiler records the instance's options exactly: the module has no
## push but the template's own, so overflow checks are on, the step is a
## checked `inc` and the verdict a trusted sxSat. Natively each step is
## bounded by the loop's own length test, so it overflows never.
##
## One push region is exempt, from an audited allowlist
## (`tests/0016-allowlist/pushexempt.txt`): the body of the toolchain's
## `system/iterators.nim` template `unCheckedInc`, inside a routine of that
## module, which steps a loop counter its loop has already bounded. Without
## the exemption every opaque `for x in s` was unreadable; with it their
## verdicts are those of int6-m6 (pinned below). A template of that name
## anywhere else is not exempt.

import std/[unittest, strutils, os]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/check_options
import nelli/smt/errorkind
import ./s8cu_helpers
import ./int6tlib/s0016_int6t_pushers

proc id(x: int): int {.noinline.} = x

proc opTmpl(v: int) {.symexOpaque.} =
  unchecked:
    discard id(v) + 1

proc sutTmpl(v: int) =
  if v == 5: symexTarget("hit")
  opTmpl(v)

proc opMacro(v: int) {.symexOpaque.} =
  emitUnchecked:
    discard id(v) + 1

proc sutMacro(v: int) =
  if v == 5: symexTarget("hit")
  opMacro(v)

proc helperTmpl(v: int): int =
  unchecked:
    result = id(v) + 1

proc opNested(v: int) {.symexOpaque.} =
  discard helperTmpl(v)

proc sutNested(v: int) =
  if v == 5: symexTarget("hit")
  opNested(v)

proc opUserInc(v: int) {.symexOpaque.} =
  var i = id(v)
  unCheckedInc(i)
  discard id(i)

proc sutUserInc(v: int) =
  if v == 5: symexTarget("hit")
  opUserInc(v)

proc opSeqLoop(s: seq[int]) {.symexOpaque.} =
  for x in s: discard id(x)

proc sutSeqLoop(v: int) =
  if v == 5: symexTarget("hit")
  opSeqLoop(@[v, 2])

proc opStrPairs(s: string) {.symexOpaque.} =
  for i, c in s: discard id(i + ord(c))

proc sutStrPairs(v: int) =
  if v == 5: symexTarget("hit")
  opStrPairs("ab")

proc opArrLoop(a: array[3, int]) {.symexOpaque.} =
  for x in a: discard id(x)

proc sutArrLoop(v: int) =
  if v == 5: symexTarget("hit")
  opArrLoop([v, 1, 2])

proc nativeOvf(f: proc (v: int) {.nimcall.}; v: int): string =
  try:
    f(v)
    ""
  except OverflowDefect:
    "OverflowDefect"

template untrusted(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors) & " " & $r.soundness
  check r.status == sxSat
  check not r.trusted
  check UbKind(ubTailUnverified) in r.soundness.undefinedKinds

template verdict(fn: untyped; trustedWant: bool; kinds: set[UbKind]) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors) & " " & $r.soundness
  check r.status == sxSat
  check r.trusted == trustedWant
  check r.soundness.undefinedKinds == kinds

template keepsVerdict(fn: untyped) =
  ## Never an unreadable tail. On the scan, int6-m6's verdict, recorded on
  ## its commit (986e77ab, walker 479): sxSat, untrusted, the run's undefined
  ## kinds exactly `{ubSignedOverflow}` (the scan's reading of the loop's own
  ## `inc`). With the compiler's check options a trusted sxSat (the module
  ## comment).
  when compilerCheckOptions:
    verdict(fn, true, default(set[UbKind]))
  else:
    verdict(fn, false, {UbKind(ubSignedOverflow)})

suite "int6-t: a push the typed body holds makes an opaque body unreadable":
  test "the build checks overflow":
    check coOverflow in buildSemantics.checks

  test "a user template's push in an opaque callee":
    check nativeOvf(sutTmpl, high(int)) == ""
    untrusted(sutTmpl)

  test "a macro's push in an opaque callee":
    check nativeOvf(sutMacro, high(int)) == ""
    untrusted(sutMacro)

  test "a template's push in a routine an opaque callee calls":
    check nativeOvf(sutNested, high(int)) == ""
    untrusted(sutNested)

  test "a user template named unCheckedInc is not the audited one":
    check nativeOvf(sutUserInc, high(int)) == ""
    untrusted(sutUserInc)

suite "int6-t: the stdlib loop counter stays readable":
  test "an opaque for over a seq":
    check native(sutSeqLoop(5)) == "hit"
    keepsVerdict(sutSeqLoop)

  test "an opaque pairs over a string":
    check native(sutStrPairs(5)) == "hit"
    keepsVerdict(sutStrPairs)

  test "an opaque for over an array":
    check native(sutArrLoop(5)) == "hit"
    keepsVerdict(sutArrLoop)

suite "int6-t: the exemption allowlist":
  test "the scan's exemptions are the audited allowlist's":
    let path = currentSourcePath().parentDir() / "0016-allowlist" /
               "pushexempt.txt"
    var listed: seq[string]
    for l in readFile(path).splitLines():
      let t = l.strip()
      if t.len == 0 or t.startsWith("#"): continue
      let f = t.split('\t')
      check f.len == 3
      check f[2].len > 0   # the justification
      listed.add f[0]
    var known: seq[string]
    for e in loopIncExemptions: known.add e.file & ":" & e.name
    check listed == known

suite "int6-t: walker version":
  test "walker version floor >= 481":
    check parseInt(symexWalkerVersion) >= 481
