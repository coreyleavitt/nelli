## RFC-0016 W4 (SND-13): the order rule's pragma keys, trusted callees and
## include ordinals (round 11). Once a module's scope is open (here from the
## `const` calling the macro `mkConst`, in the included file), a name no text
## defines may be an unread expansion's product and is an opener. Three
## readings keep that from closing every routine after it, each pinned here
## red on its removal:
##
## - a pragma key that is one of the compiler's pragma words (`noinline`,
##   and the camelCase `noSideEffect`, which `check_options.isNimSpecialWord`
##   compared unnormalised before round 11, F2) expands no template or
##   macro: `afterSpecialR` is read;
## - the callee of a toolchain block template trusted by name (`suite`) is
##   read by that trust (`expStmtNames`): `afterSuiteR` is read;
## - an included file's statements take ordinals of their own: `incR`, read
##   before the include's own `const` opens the scope, is read.
##
## And one that must NOT be skipped (round 11, F3): `new` is one of
## wordrecg's codegen keywords (`nonPragmaWordsLow..nonPragmaWordsHigh`),
## which `whichPragma` maps to `wInvalid`, so the compiler expands a user
## template `new` used as a pragma (`isPossibleMacroPragma`); `newT`'s
## pragma pushes `rangeChecks: off` and leaves it, and `afterNewR` runs
## unchecked natively. First opener of this module: `newT`'s pragma `new`.
## The drift pin of the compiler's pragma words is the last suite.
##
## Walker version floor: 508 (round 12: the callee and string-literal pragma keys).
import std/[unittest, strutils, macros, os]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./w4lib/s0016_w4_order_open
import ./w4lib/s0016_w4_order_pairs

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_order_h")
include ./w4lib/w4_order_harness

proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

include ./w4lib/s0016_w4_order_inc

proc idA(x: int): int {.noinline.} = x
proc idB(x: int): int {.noSideEffect.} = x
proc afterSpecialR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

suite "W4 order rule (h): a trusted block between":
  test "it runs":
    check idA(1) + idB(1) == 2

proc afterSuiteR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Round 12: the callee of a trusted block is the one `expTrustedBlock` trusts
# (`calleeName`), so a dotted `suite` is read as a plain one is
# (`expStmtNames`); and a string-literal pragma item (`deprecated"x"`, an
# `nnkCallStrLit`) has its word as its key, skipped as `noinline` is.
"W4 order rule (h): a dotted trusted block between".suite:
  test "it runs":
    check idA(2) == 2

proc afterDotSuiteR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

proc oldF(x: int): int {.deprecated"unused".} = x
proc afterStrLitR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

proc newT() {.new.} = discard
proc afterNewR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
# A helper's pop, not a written one: the scan reads every call statement
# before a written pop it cannot match as a possible push, the `suite` above
# among them.
popP()

suite "W4 order rule (h): version floor":
  test "the walker is at or past the pragma-word rule":
    check parseInt(symexWalkerVersion) >= 508

suite "W4 order rule (h): pragma keys, trusted callees, include ordinals":
  test "the natives":
    check coRange in buildSemantics.checks
    check native(plainR(3)) == "hit"
    check native(incR(3)) == "hit"
    check native(afterSpecialR(3)) == "hit"
    check native(afterSuiteR(3)) == "hit"
    check native(afterDotSuiteR(3)) == "hit"
    check native(afterStrLitR(3)) == "hit"
    check native(afterNewR(300)) == "hit"
  test "the control, before any opener":
    staysRead(plainR)
  test "an included statement before the include's opening entry":
    staysRead(incR)
  test "pragma words are no names (noinline, noSideEffect)":
    staysRead(afterSpecialR)
  test "a trusted suite's callee is no name":
    staysRead(afterSuiteR)
  test "a dotted trusted block's callee is no name (round 12)":
    staysRead(afterDotSuiteR)
  test "a string-literal pragma item's word is a pragma word (round 12)":
    staysRead(afterStrLitR)
  test "a user template named by a codegen keyword, as a pragma, is an opener":
    declinesAfter(afterNewR, "new")

# The drift pin. `check_options.nimSpecialWords` is wordrecg's `TSpecialWord`
# on Nim 2.2.10 less `wInvalid` and less `nonPragmaWordsLow ..
# nonPragmaWordsHigh` (the words `trees.whichPragma` maps to `wInvalid`, which
# `semstmts.isPossibleMacroPragma` accepts). With the compiler's source at
# hand (`-d:nelliNimCompilerSrc=<dir>/compiler`, or a `compiler/` beside the
# running compiler's `bin/`), the set is extracted from it and compared;
# without it, the toolchain is pinned to 2.2.10.
const nelliNimCompilerSrc {.strdefine.} = ""

proc compilerSrcDir(): string {.compileTime.} =
  if nelliNimCompilerSrc.len > 0: return nelliNimCompilerSrc
  let beside = getCurrentCompilerExe().parentDir.parentDir / "compiler"
  if fileExists(beside / "wordrecg.nim"): beside else: ""

proc pragmaWordsOf(dir: string): seq[string] {.compileTime.} =
  ## The words of `TSpecialWord` in order (`wX = "x"`), less `""` and the
  ## range between the names `nonPragmaWordsLow*` and `nonPragmaWordsHigh*`
  ## stand for; @["?"] where the source is not that shape.
  let text = readFile(dir / "wordrecg.nim")
  var names, words: seq[string]
  var lo, hi = ""
  for raw in text.splitLines:
    let ln = raw.strip
    if ln.startsWith("nonPragmaWordsLow* ="): lo = ln.split('=')[1].strip
    if ln.startsWith("nonPragmaWordsHigh* ="): hi = ln.split('=')[1].strip
  let body = text[text.find("TSpecialWord* = enum") .. text.find("TSpecialWords*") - 1]
  var i = 0
  while true:
    let eq = body.find("= \"", i)
    if eq < 0: break
    var s = eq - 1
    while s > 0 and body[s - 1] in IdentChars: dec s
    let close = body.find('"', eq + 3)
    names.add body[s ..< eq].strip
    words.add body[eq + 3 ..< close]
    i = close + 1
  let a = names.find(lo)
  let b = names.find(hi)
  if a < 0 or b < a: return @["?"]
  for k, w in words:
    if w.len > 0 and (k < a or k > b): result.add w

const srcDir = compilerSrcDir()
static: echo "w4 order h: pragma words ", (if srcDir.len > 0: "extracted from " & srcDir else: "pinned to NimVersion " & NimVersion)
const extracted = (if srcDir.len > 0: pragmaWordsOf(srcDir) else: @[])
const whichPragmaShape = (if srcDir.len > 0:
    "nonPragmaWordsLow..nonPragmaWordsHigh" in readFile(srcDir / "trees.nim") and
    "whichPragma(it) == wInvalid" in readFile(srcDir / "semstmts.nim")
  else: true)

suite "W4 order rule (h): the compiler's pragma words, pinned":
  test "the table is the compiler's set, or the toolchain is the one it was read from":
    if srcDir.len > 0:
      checkpoint "compiler source: " & srcDir
      check whichPragmaShape
      var missing, extra: seq[string]
      for w in extracted:
        if w notin nimSpecialWords: missing.add w
      for w in nimSpecialWords:
        if w notin extracted: extra.add w
      checkpoint "missing: " & $missing & " extra: " & $extra
      check missing.len == 0
      check extra.len == 0
    else:
      checkpoint "no compiler source: regenerate check_options.nimSpecialWords " &
        "from compiler/wordrecg.nim (TSpecialWord less wInvalid and " &
        "nonPragmaWordsLow..nonPragmaWordsHigh) on a toolchain move"
      check NimVersion == "2.2.10"
    check "new" notin nimSpecialWords
    check "noinline" in nimSpecialWords
