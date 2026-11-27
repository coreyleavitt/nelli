## The audited stdlib sources behind the compiler-path stdlib-iterator pins.
##
## `tsymex_0016_int6u_seqinc`, `_int6f2_finditems` and `_int6x2_seqctr` pin,
## under `compilerCheckOptions`, a trusted walk (`ubSignedOverflow` dropped)
## for `system/iterators.nim`'s `items`/`pairs` and `std/sequtils`, where the
## text scan keeps a decline. That pin rests on a reading of those two files
## (audited on Nim 2.2.10, both toolchains' copies identical): the only
## `{.push.}` in either is the `unCheckedInc` template's own
## `{.push overflowChecks: off.}` ... `{.pop.}`, which is balanced and leaves
## no user step unchecked, and neither module has a `+%`-style operation.
##
## This module makes that reading a checked fact: `auditedStdlibPin()` fails
## when the compiler's `system/iterators.nim` or `pure/collections/sequtils.nim`
## is not the audited text, so a toolchain change cannot silently invalidate
## the pins. On failure: re-audit the pushes of the changed file(s), then
## update `auditedHashes` here.
##
## To refresh a hash: `sha1sum <libpath>/system/iterators.nim
## <libpath>/pure/collections/sequtils.nim`.

import std/[unittest, sha1, os, compilesettings, strutils]

const
  auditedNimVersion* = "2.2.10"
  libDir* = querySetting(SingleValueSetting.libPath)
  auditedHashes*: array[2, tuple[rel, sha1: string]] = [
    ("system/iterators.nim", "ed89b337fa7c0b156b5c9de2a9d89acf4c9c026f"),
    ("pure/collections/sequtils.nim", "168a605c665aca92b45fb100ceee0ddb4019c99f")]

proc auditViolations*(): seq[string] =
  ## One message per departure from the audited sources; empty when the
  ## compiler's stdlib is the audited one. Returns rather than `check`s: a
  ## `check` outside a `test` body does not fail the test.
  let fix = " Re-audit its {.push.}/{.pop.} (unCheckedInc must stay the only " &
    "push, balanced), then update auditedHashes in " &
    "tests/int6tlib/stdlib_audit.nim."
  if NimVersion != auditedNimVersion:
    result.add "STDLIB CHANGED: Nim " & NimVersion & " is not the audited " &
      auditedNimVersion & "; the compiler-path pins (int6u_seqinc, " &
      "int6f2_finditems, int6x2_seqctr) rest on its stdlib." & fix
  for (rel, want) in auditedHashes:
    let path = libDir / rel
    if not fileExists(path):
      result.add "STDLIB CHANGED: " & path & " does not exist." & fix
      continue
    let got = toLowerAscii($secureHash(readFile(path)))
    if got != want:
      result.add "STDLIB CHANGED: " & rel & " (sha1 " & got & ", audited " &
        want & ") is not the audited source the compiler-path pins " &
        "(int6u_seqinc, int6f2_finditems, int6x2_seqctr) rely on." & fix

template auditedStdlibPin*() =
  ## Call inside a `test`.
  checkpoint "Nim " & NimVersion & ", lib " & libDir
  let violations = auditViolations()
  for v in violations: checkpoint v
  check violations.len == 0
