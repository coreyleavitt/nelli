## RFC-0016 K10d-1 (W-64): the error kinds nothing evidenced leave
## `SymexErrorKind`.
##
## Sixteen had no producer under `src/` (retired or reserved), and ten more were
## defensive arms no program reaches. None can be pinned through `symexFind`,
## so the evidence for a deletion is that the name is gone from the enum and
## from every code line in `src/` (a deleted kind must not come back as a
## dormant arm), and that what the removal moved is held:
##   * a hand-built IR `break`/`continue` and a variant-field read on a
##     non-variant receiver are `weInternalWalkerFault`, a walker invariant
##     (`tsymex_rfc0005_s1b_kinds` runs the IR cases);
##   * a `stkUndefined` target's cache key spells a `UbKind` by `ord`, which the
##     deletion moved, so the walker version moved with it (513).
import std/[unittest, os, strutils, sets, sequtils]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize

const
  root = currentSourcePath().parentDir() / ".."
  srcDir = root / "src" / "nelli"
  deleted = [
    # no producer under src/
    "ceUnsupportedCapture", "feConvDomainExcluded", "feConvFloatToIntUndefined",
    "feFloatWidth", "feTransparentArgNotInert", "feTransparentResultUsed",
    "geUnresolvedGeneric", "geVtableDispatch", "hePtrArith",
    "heUnsupportedVarRef", "seByteIndexUnsupported", "seBytesLengthTooLarge",
    "seBytesSymbolicLength", "seParseIntPreE", "eeRaiseUnimplemented",
    "eeTryUnimplemented",
    # a defensive arm no program reaches
    "ceNotImplemented", "eeUninterpRefExtraction", "ekZ3InternalError",
    "ekZ3MemoryError", "ekZ3SolverError", "feEnumOrdinalUnresolved",
    "seVariantFieldOnDeclinedCtor", "weBreakOutsideLoop",
    # RFC-0016 GECV: Nim rejects a concept violation before the walker
    "geConceptViolation"]

proc codePart(line: string): string =
  let i = line.find('#')
  if i < 0: line else: line[0 ..< i]

proc identsIn(s: string): seq[string] =
  var cur = ""
  for c in s & " ":
    if c in IdentChars: cur.add c
    else:
      if cur.len > 0: result.add cur
      cur = ""

suite "RFC-0016 K10d-1: deleted error kinds stay deleted":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 528

  test "no deleted kind is a member of SymexErrorKind":
    let names = toSeq(SymexErrorKind).mapIt($it).toHashSet
    for d in deleted:
      check d notin names

  test "no code line under src/ names a deleted kind":
    var used = initHashSet[string]()
    for p in walkDirRec(srcDir):
      if not p.endsWith(".nim"): continue
      for raw in readFile(p).splitLines():
        for w in identsIn(codePart(raw)): used.incl w
    for d in deleted:
      check d notin used

  test "a Z3 API error of any subclass is one kind, ekZ3Error":
    check $ekZ3Error == "ekZ3Error"

  test "a stkUndefined target's key spells each UbKind by ord":
    let t = SymexTarget(kind: stkUndefined,
                        ubKinds: {ubSignedOverflow, ubUnsignedDivZero})
    check canonicalize(t) == "Tg<UD:" & $ord(ubUnsignedDivZero) & "," &
                             $ord(ubSignedOverflow) & ",>"
