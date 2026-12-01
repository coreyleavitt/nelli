## RFC-0016 W-27 (section 5.9, home K2a): a compile-time `error()` reachable
## from a SUT shape stops the user's whole build; the K2 contract is that a
## shape the engine cannot model declines by name at run time.
##
## Part 1, the census: every `error(` call in `src/nelli` that is code (comment
## text after `#` is dropped) is listed here with its class:
##   a  reachable from a SUT shape            (none may stay: converted)
##   b  API misuse of nelli itself            (a compile error is the answer)
##   c  an internal invariant                 (the type checker or an earlier
##                                             guard rules the shape out)
## A new `error(` site fails until it is classified; a class `a` entry fails.
##
## Part 2, the two shapes the census probe found reachable, each pinned as a
## named decline with an exact twin: a `{.borrow.}` of the unsigned `+%`/`<%`
## on a `distinct int` (`feUnsupportedOp`), and a variant object whose
## discriminator is a `char` (`feUnsupportedParamType`).
import std/[unittest, os, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

# ---- Part 1: the census ------------------------------------------------------

const srcRoot = currentSourcePath().parentDir.parentDir / "src" / "nelli"

type Site = tuple[file, prefix, cls: string]

const
  ## files whose every site is one class
  wholeFile = [
    ("derive.nim", "b"), ("dsl.nim", "b"), ("fuzzmacro.nim", "b"),
    ("parallel.nim", "b"), ("strategy.nim", "b"), ("symex.nim", "b"),
    ("smt/cover_emit.nim", "c"), ("smt/magic_dispatch.nim", "c"),
    ("smt/witness_emit.nim", "c")]
  ## files with mixed classes: one entry per site, by the start of its line
  mixed: seq[Site] = @[
    ("smt/dsl_parser.nim", "error(apiName &", "b"),
    ("smt/dsl_parser.nim", "error(\"symex: unsupported infix operator", "c"),
    ("smt/dsl_parser.nim", "error(&\"RFC-0005 s1: unexpected case-arm", "c"),
    ("smt/dsl_parser.nim", "error(\"symex: cannot infer element type of empty `@[]`", "c"),
    ("smt/dsl_parser.nim", "error(\"symex: cannot infer element type of empty `[]`", "c"),
    ("smt/dsl_parser.nim", "error(\"symex (Phase 4): tuple index must be a literal", "c"),
    ("smt/dsl_parser.nim", "error(&\"symex (Phase 5): unsupported seq accessor", "c"),
    ("smt/dsl_parser.nim", "error(&\"symex Phase 11: field `{fieldName}` not present", "c"),
    ("smt/dsl_parser.nim", "error(\"symex Phase 14: field `", "c"),
    ("smt/dsl_parser.nim", "error(\"symex: marker call", "b"),
    ("smt/dsl_parser.nim", "error(&\"symex: cannot resolve callee", "c"),
    ("smt/dsl_parser.nim", "error(&\"symex M5: unexpected if-expr arm", "c"),
    ("smt/dsl_parser.nim", "error(&\"symex: unexpected if-arm kind", "c"),
    ("smt/dsl_parser.nim", "error(&\"unexpected case-arm kind", "c"),
    ("smt/dsl_parser.nim", "error(\"symex: `symexTarget` requires a string literal", "b"),
    ("smt/dsl_parser.nim", "error(\"symex: isolation parseExpr", "b"),
    ("smt/dsl_parser.nim", "error(\"symex Phase 3: callee position", "c"),
    ("smt/dsl_parser.nim", "error(\"symex G3: type-substitution", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex (Phase 2): expected `..`", "c"),
    ("smt/dsl_typebridge.nim", "error(\"issue", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex Phase 11: unsupported enum constant", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex Phase 14: unsupported recCase", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex Phase 11: unsupported object member", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex (Phase 5): seq type must be", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex (Phase 5): Table type must be", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex (PRC-42c): Deque type must be", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex (PRC-42b): OrderedTable type", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex (PRC-42b): CountTable type", "c"),
    ("smt/dsl_typebridge.nim", "error(\"symex (Phase 5): HashSet type must be", "c")]

proc isIdentChar(c: char): bool = c in {'a'..'z', 'A'..'Z', '0'..'9', '_'}

proc codeSites(path: string): seq[string] =
  ## the trimmed text of every line whose code (before the first `#`) calls
  ## `error(` with no identifier character in front of it
  for line in readFile(path).splitLines:
    let code = line.split('#')[0]
    var i = code.find("error(")
    while i >= 0:
      if i == 0 or not isIdentChar(code[i - 1]):
        result.add code.strip
        break
      i = code.find("error(", i + 1)

suite "RFC-0016 W-27: the compile-time error() census":
  test "every error( site in src/nelli is classified, none is class a":
    var seen: seq[string]
    for f in walkDirRec(srcRoot):
      if not f.endsWith(".nim"): continue
      let rel = f[srcRoot.len + 1 .. ^1].replace('\\', '/')
      for text in codeSites(f):
        var cls = ""
        for (w, c) in wholeFile:
          if rel == w: cls = c
        for s in mixed:
          if s.file == rel and text.startsWith(s.prefix):
            check cls == ""          # one entry per site
            cls = s.cls
        checkpoint rel & ": " & text
        check cls in ["b", "c"]      # unlisted, or class a
        seen.add rel
    # no stale entry: every `mixed` row matches a site
    for s in mixed:
      var hits = 0
      for text in codeSites(srcRoot / s.file):
        if text.startsWith(s.prefix): inc hits
      checkpoint s.file & ": " & s.prefix
      check hits >= 1
    # the totals the handoff records
    check seen.len == 69

# ---- Part 2: the reachable shapes -------------------------------------------

type
  Meters = distinct int
  CharVar = object
    case k: char
    of 'a': x: int
    of 'b' .. 'z': y: bool
    else: discard
  RangeVar = object
    case k: range[0 .. 5]
    of 0 .. 2: x: int
    of 3, 4: y: bool
    else: z: int
proc `==`(a, b: Meters): bool {.borrow.}
proc `+`(a, b: Meters): Meters {.borrow.}
proc `+%`(a, b: Meters): Meters {.borrow.}
proc `<%`(a, b: Meters): bool {.borrow.}

proc bUnsignedAdd(k: int) =
  if Meters(k) +% Meters(2) == Meters(5): symexTarget("hit")
proc bUnsignedLt(k: int) =
  if Meters(k) <% Meters(2): symexTarget("hit")
proc bSignedAdd(k: int) =
  if Meters(k) + Meters(2) == Meters(5): symexTarget("hit")
proc bSignedAddNever(k: int) =
  if k > 100 or k < -100: return
  if Meters(k) + Meters(2) == Meters(k): symexTarget("hit")
proc prefixSlice(k: int) =
  let s = @[1, 2, 3, 4]
  let r = ..1
  if s[r].len == 2 and k == 1: symexTarget("hit")
proc prefixSliceTwin(k: int) =
  let s = @[1, 2, 3, 4]
  if s[0 .. 1].len == 2 and k == 1: symexTarget("hit")
proc prefixSliceNever(k: int) =
  let s = @[1, 2, 3, 4]
  if s[0 .. 1].len == 9 and k == 1: symexTarget("hit")
proc charVarSut(r: CharVar) =
  if r.k == 'c' and r.y: symexTarget("hit")
proc rangeVarSut(r: RangeVar) =
  if r.k == 4 and r.y: symexTarget("hit")
proc rangeVarNever(r: RangeVar) =
  if r.k == 4 and r.k == 3: symexTarget("hit")

suite "RFC-0016 W-27: SUT shapes that stopped the build now decline by name":
  test "a borrowed unsigned operator on a distinct int is a named decline":
    let a = pinFind(bUnsignedAdd, tLabel("hit"), pinSettingsConst)
    checkpoint show(a.errors)
    check a.status == sxUnknown
    check a.errors.named(feUnsupportedOp)
    let b = pinFind(bUnsignedLt, tLabel("hit"), pinSettingsConst)
    checkpoint show(b.errors)
    check b.status == sxUnknown
    check b.errors.named(feUnsupportedOp)

  test "the signed borrowed operator next to it stays exact (sat and unsat)":
    let s = pinFind(bSignedAdd, tLabel("hit"), pinSettingsConst)
    checkpoint show(s.errors)
    check s.status == sxSat and s.trusted
    check not s.errors.named(feUnsupportedOp)
    let u = pinFind(bSignedAddNever, tLabel("hit"), pinSettingsConst)
    checkpoint show(u.errors)
    check u.status == sxUnsat

  test "a prefix `..` slice value is a named decline, its infix twin exact":
    let a = pinFind(prefixSlice, tLabel("hit"), pinSettingsConst)
    checkpoint show(a.errors)
    check a.status == sxUnknown
    check a.errors.named(feUnsupportedOp)
    let s = pinFind(prefixSliceTwin, tLabel("hit"), pinSettingsConst)
    checkpoint show(s.errors)
    check s.status == sxSat and s.trusted
    let u = pinFind(prefixSliceNever, tLabel("hit"), pinSettingsConst)
    checkpoint show(u.errors)
    check u.status == sxUnsat

  test "a variant object with a char discriminator is a named decline":
    # `symexFind`, not `pinFind`: the helper's native domain builder cannot
    # draw a char-discriminated variant, and a decline has no verdict to pin.
    let r = symexFind(charVarSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedParamType)

  test "the range-discriminated variant next to it stays exact (sat and unsat)":
    let s = pinFind(rangeVarSut, tLabel("hit"), pinSettingsConst)
    checkpoint show(s.errors)
    check s.status == sxSat and s.trusted
    let u = pinFind(rangeVarNever, tLabel("hit"), pinSettingsConst)
    checkpoint show(u.errors)
    check u.status == sxUnsat
