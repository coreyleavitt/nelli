## N36 (round-6 fix round 4) — permanent regression audit closing the
## raw-raise-in-lower CLASS (N31's root cause, generalized), not just the one
## `iekStrSubstr` instance N31 fixed. Sibling to `tsymex_r6_n27_placeholder_
## read_audit.nim` (same TOT-1 institutionalization rationale, same house
## scan-and-marker technique) rather than an extension of it: this audits a
## DIFFERENT vocabulary — raw `raise` STATEMENTS of a classified-decline
## error carrier, not field reads.
##
## ----------------------------------------------------------------------------
## N46 (round-6 re-review) — WIDENING: bare `raise newException(` + full file
## coverage
## ----------------------------------------------------------------------------
## The re-review's own framing: "bea6921 proved the audit has a blind spot —
## two `iekSeqAdd` sites used bare `raise newException(ValueError, ...)` —
## same hazard, invisible to the audit." This slice closes TWO distinct gaps
## in the ORIGINAL N36 scanner, not one:
##
##   1. VOCABULARY gap: the original scanner only matched the literal prefix
##      `raise (ref Symex` — a bare `raise newException(<AnyExceptionType>, ...)`
##      inside the SAME hazard zone was invisible to it. `scanForBareNewException
##      Raises` (below) closes this — it matches ANY line containing the
##      substring `raise newException(` (not a comment line), which also
##      catches the common `else: raise newException(...)` single-line-if
##      idiom the prefix-only match would have missed (`trimmed.startsWith`
##      would see "else:", not "raise", as the line's leading token).
##
##   2. FILE-COVERAGE gap: the original scanner never scanned
##      `runtime_heap.nim` AT ALL, for EITHER pattern — despite it being
##      `include`d directly into `runtime.nim` (between `walkBlock` and
##      `walk`'s own body) and its top proc `walkHeapArm` being called
##      directly from `walk`'s own statement dispatch (`of isDeref, isNew,
##      isDerefWrite: walkHeapArm(...)`), making it unambiguously part of the
##      SAME hazard zone as `runtime.nim`/`runtime_strings.nim`. Widening the
##      file list surfaced 13 UNMARKED, pre-existing `raise (ref Symex...)`
##      sites in `runtime_heap.nim`'s heap-deref/ref-variant-field machinery —
##      a real, previously-invisible instance of exactly the blind-spot shape
##      bea6921 already found once. These are marked `LEDGERED-LIVE` (see the
##      marker-reason vocabulary below) — plausibly live, NOT converted this
##      slice (nested ref/variant heap machinery; a careful conversion needs
##      its own dedicated scoping), and NOT silently dropped: the count is
##      pinned below so a future round must consciously address or
##      re-adjudicate each one.
##
## N46 TRIAGED every one of the (then-)81 bare-`raise newException(` sites
## across the three files into category (a) LIVE hazard / (b) parse-time-only
## / (c) documented invariant / (d) uncertain, per the class description's own
## framework. 15 confirmed category-(a) sites were CONVERTED to the in-band
## degrade idiom this slice (`allocDegrade`/`loweringDegradeErrors`+
## `loweringDidDegrade`, matching each site's own local siblings) — see
## `canonicalize.nim`'s `symexWalkerVersion` doc (109→110→111) for the full
## per-site list. Every REMAINING bare `raise newException(` site is tagged
## `category-c: <reason>` (documented/provable invariant — no repro
## constructed, but a concrete unreachability argument given) or
## `category-d: <reason>` (uncertain — the argument was not fully closed;
## LEDGERED, not claimed safe) per line, in the SAME `# [raise-audited: ...]`
## marker convention this file already established for the `raise (ref
## Symex...)` vocabulary — one scanner, one marker syntax, two target
## patterns.
##
## ----------------------------------------------------------------------------
## Why a permanent test, not a one-time grep (same TOT-1 rationale N27 cites)
## ----------------------------------------------------------------------------
## N31's own root cause was exactly this failure mode: a raw `raise (ref
## SymexUnsupportedStringOpError)` inside `lowerStrArm`, reached from inside
## nested `walkBlock` frames, silently lost by Nim's C-backend goto-exception
## unwind (ADR-0023/SND-3) — `walk()` returns as if nothing happened,
## `w.sawUnknown` stays false, and the walker's default-to-UNSAT fallback can
## report a false `sxUnsat` for a concretely reachable target. N31 fixed ONE
## site. A round-4 spot-check found 14+ further raw raises of the SAME
## carrier shape still live. N36 converts every one of those (either at a
## chokepoint — the string family — or at its own call site — `isVariantReassign`/
## `isIndex`). A slice-close grep proves the CURRENT inventory is complete
## once; it catches no future regression — nothing stops a later edit from
## adding a new unguarded `raise (ref SymexFooError)` OR bare `raise
## newException(...)` inside a walk-reachable arm. This test makes that
## impossible to do silently: every future compile of the test suite
## re-scans `runtime.nim`/`runtime_strings.nim`/`runtime_heap.nim` for both
## shapes.
##
## ----------------------------------------------------------------------------
## Scope: what this audits and what it deliberately does NOT
## ----------------------------------------------------------------------------
## SCANNED (two independent patterns, same three files):
##   (A) `raise (ref Symex` — a line whose TRIMMED text starts with this
##       literal: a raw construction of one of the dedicated classified-
##       decline error-carrier types (`SymexUnsupportedStringOpError`, …, all
##       `object of CatchableError`). Mechanically unambiguous: a genuine
##       `raise` STATEMENT always begins its own trimmed line for this
##       pattern in this codebase's style (verified: no `else: raise (ref
##       Symex...)` inline form exists anywhere in the three scanned files as
##       of N46), so a doc-comment merely MENTIONING the same text in prose
##       can never match (comments are always `#`/`##`-prefixed).
##   (B) `raise newException(` — ANY line (not a comment line) CONTAINING
##       this substring, regardless of leading tokens. Deliberately NOT a
##       strict `startsWith` check like pattern (A): this codebase commonly
##       spells a narrow decline as `else: raise newException(ValueError,
##       "...")` on one line, which `startsWith("raise newException(")` would
##       miss entirely (the trimmed line's first token is `else:`). A
##       `contains` check risks matching prose that merely NAMES the pattern
##       in a comment — excluded by requiring the line not be a comment line
##       (mirrors N27's `isCommentLine` discipline) — verified for this
##       specific codebase state: every non-comment occurrence of the
##       substring `raise newException(` in the three files is a genuine
##       `raise` statement (either at the trimmed line's start, or
##       immediately following `else:`/`else :`), not a string-literal
##       mention.
##
## NOT SCANNED (deliberately, out of THIS audit's net):
##   - `raiseAssert`/`doAssert` sites. The class description's own framing
##     excludes these: "Defect-class invariant raises (doAssert/raiseAssert/
##     width-mismatch ValueErrors on states the walker never produces) are
##     NOT in scope." Auditing them is a DIFFERENT, larger undertaking,
##     deliberately left to a future round.
##
## ----------------------------------------------------------------------------
## What counts as "exempt" (marker discipline)
## ----------------------------------------------------------------------------
## A matched line is EXEMPT (no violation) when the SAME raw line carries the
## marker comment `# [raise-audited: <reason>]`. `git log`/`git blame` on
## these markers is the audit trail for WHY each one is safe. Reason-text
## FAMILIES in use (free-form after the `raise-audited:` prefix, not a fixed
## enum — same discipline N36 originally established):
##   - `converted-at-chokepoint` / `param-boundary` / `verified-unreachable:
##     <gate>` — pattern (A)'s pre-existing N36/N37/N40 vocabulary, unchanged
##     by N46 except `runtime_strings.nim`'s count (19→20: N46 hardened one
##     previously-bare-`ValueError` site, `lowerStrArm`'s final `else`, into
##     the SAME classified-carrier + chokepoint shape its two siblings
##     already use — see that site's own marker for the "why", a defense-in-
##     depth close of a fragility note, not a proven-live conversion).
##   - `LEDGERED-LIVE` (N46) — pattern (A), `runtime_heap.nim` only (13
##     sites): plausibly-live, genuinely unconverted this slice. An honest
##     backlog entry, never a "verified safe" claim.
##   - `category-c: <reason>` (N46) — pattern (B): a documented/provable
##     invariant (width-exhaustive, op-narrowed-by-caller, discriminator-
##     kind, bijectivity-guarded, BV-arithmetic-only, index-must-be-int,
##     literal-index-OOB, test-injection-only, post-walk-witness-extraction,
##     caught-immediately-at-sole-call-site, or an explicit in-code
##     "walker/parser bug, not SUT-reachable" doc claim already present at
##     the site) — see each marker's own reason text for the specific
##     argument.
##   - `category-d: <reason>` (N46) — pattern (B): genuinely UNCERTAIN —
##     the reachability argument was not fully closed (e.g. not every call
##     site was enumerated, or a specific code path was not traced end to
##     end). LEDGERED, not claimed safe; the marker names exactly what is
##     still open.
##
## ----------------------------------------------------------------------------
## `staticRead` vs `readFile` (toolchain note, N27 precedent)
## ----------------------------------------------------------------------------
## Same MSVC C2026 ("string too big") risk N27's header documents — this test
## reads all three scanned files at TEST RUNTIME (`readFile`) rather than
## compile time (`staticRead`); the path is still resolved at compile time
## (`currentSourcePath`, pure string arithmetic, no file content embedded).
##
## ----------------------------------------------------------------------------
## Site inventory as of N46 (round-6 re-review)
## ----------------------------------------------------------------------------
## Pattern (A) `raise (ref Symex...)`: runtime.nim 7 (unchanged from N40) +
## runtime_strings.nim 20 (19 pre-existing + 1 N46 hardening) +
## runtime_heap.nim 13 (all new N46 `LEDGERED-LIVE`, file never previously
## scanned) = 40 marked lines.
## Pattern (B) `raise newException(...)`: runtime.nim 78 (72 category-c + 6
## category-d) + runtime_strings.nim 0 (its one bare-ValueError site was
## hardened into pattern (A) instead, see above) + runtime_heap.nim 3 (all
## category-c) = 81 marked lines. 15 further pattern-(B) sites were CONVERTED
## this slice (no longer raw raises, no marker, no longer scanned/counted):
## `iteSV` (3: svUninterpRef/composite/svClosure merge arms), `cmpBV`/`eqBV`/
## `neBV` (3: non-BV-kind else arms), `refEq` (1: ordering-op mismatch),
## `lowerCmp`'s bool-ordering else (1), `svLeafEq` (1: composite closure-env
## field), `retBindEq` (2: svSeq + final composite else), `iekTableSet` (1:
## unsupported val type), `iekSeqDel`/`iekSeqInsert`/`iekSeqPop` (1 combined
## arm), `iekContains` (1: final else), `iekBorrowOp` (1: unsupported base
## operator), `seqElemAt` (1: unsupported elem kind — a genuine itRef/itPtr
## read-side asymmetry vs. `storeSeqElem`'s write-side, which DOES handle
## them). A further site, `applyClosureGround`'s unguarded `defaultZero`
## fallback call, was closed by REPLACING the call with the proven-total
## `allocateSym` (N40) rather than converting a `raise newException(` line
## directly — it does not appear in either pattern's count.
## Exact counts are asserted below (a count drift in EITHER direction means a
## site was added, removed, or silently duplicated/split since this audit was
## written, and must be re-examined by a human).
##
## ----------------------------------------------------------------------------
## N46-followup-3 (round-6 raise-class-audit category-d closure) — the
## backlog CLOSED
## ----------------------------------------------------------------------------
## N46's own 6-site category-d backlog (`rawAnyAstOf` 1, `coerceIntLit` 3,
## `lower`'s `iekField` final else 1, `storeSeqElem`'s val-kind mismatch 1;
## all `runtime.nim`) is fully adjudicated — see `symexWalkerVersion`'s own
## doc comment (`canonicalize.nim`, walker v116->117) for the full per-site
## writeup. Outcome:
##   - `rawAnyAstOf`: CONVERTED. Confirmed LIVE by a container probe (a bare
##     `distinct seq[int]` parameter crashed the whole run pre-fix) — folded
##     into the existing `svTable`/`svSet` `allocDegrade` arm.
##   - `coerceIntLit` (x3): RECLASSIFIED `category-c` (not converted — the
##     "typed-macro invariant": `fn: typed` on `symexFind` means Nim's own
##     sem pass excludes a non-numeric `proto` before this DSL ever runs).
##   - `iekField`'s final else, `storeSeqElem`'s val-kind mismatch:
##     CONVERTED, defense-in-depth, no independently constructed repro for
##     either — same posture N46-followup-2 (heap-raise totality, v113)
##     already established for its own four unreproduced `refSV.kind`-
##     mismatch conversions.
## Pattern (B) `runtime.nim`: 78 -> 75 marked (3 sites no longer raw raises:
## `rawAnyAstOf`, `iekField`, `storeSeqElem` — not re-marked, no longer
## scanned/counted, same convention as N46's own 15 conversions above); all
## 75 remaining are `category-c` (the 3 `coerceIntLit` sites moved from
## category-d to category-c WITHOUT leaving the marked-line count, so the
## pattern-(B) `runtime.nim` total drops by exactly 3, not 6).
import std/[unittest, strutils, os]
import nelli/smt/canonicalize
import audit_scan_utils

# The files scanned are `n36Sources()` (tests/audit_scan_utils.
# nim): the whole `runtimeFamilyFiles`, including `runtime_exceptions.nim`,
# `runtime_floats.nim` and `runtime_closures.nim` (RFC-0016 D3-fix-c: they
# were `include`d files this audit's list never named, and are scanned now:
# 5 pattern-(A) sites marked `boundary-abort` and 5 pattern-(B) sites marked
# `category-c`, 10 in all). Read at
# TEST RUNTIME (see header). Counts are pinned over the whole family: a
# file move changes which file holds a site, not how many there are.
proc n36Sources(): seq[tuple[label, path: string]] =
  runtimeFamilySources()

const
  refSymexPrefix = "raise (ref Symex"
  newExcSubstr = "raise newException("
  auditMarker = "# [raise-audited:"
  knownOpenMarker = "# [raise-audited: known-open"
    ## N37 addition: the SPECIFIC `known-open` reason prefix, distinct from
    ## `auditMarker` (which matches ANY reason). Used by the zero-known-open
    ## enforcement test below. Distinct from N46's `LEDGERED-LIVE`/
    ## `category-d` reasons -- those are honest backlog markers TOO, but
    ## under a DIFFERENT name so they do not retroactively falsify N37's own
    ## "zero known-open markers remain" certification (a different, already-
    ## closed adjudication).
  ledgeredLiveMarker = "# [raise-audited: LEDGERED-LIVE"
  categoryDMarker = "# [raise-audited: category-d:"

type
  Violation = object
    file:     string
    lineNo:   int
    lineText: string

proc scanForBareRefSymexRaises(fname, contents: string,
                                violations: var seq[Violation]) =
  var lineNo = 0
  for rawLine in contents.splitLines():
    inc lineNo
    let trimmed = rawLine.strip()
    if not trimmed.startsWith(refSymexPrefix):
      continue   ## not a raw classified-carrier `raise` STATEMENT at all --
                  ## a `#`/`##`-prefixed comment mentioning the same text in
                  ## prose never starts its trimmed line this way.
    if rawLine.contains(auditMarker):
      continue    ## reviewed and marked -- see the marker's own reason text.
    violations.add Violation(file: fname, lineNo: lineNo, lineText: rawLine)

proc scanForBareNewExceptionRaises(fname, contents: string,
                                    violations: var seq[Violation]) =
  ## Pattern (B), N46. Unlike pattern (A) above, this is a CONTAINS check
  ## (not `startsWith`): the common `else: raise newException(...)`
  ## single-line-if idiom means the raise is often NOT the trimmed line's
  ## first token. Comment lines are excluded by `isCommentLine` (mirrors
  ## N27's discipline) -- verified for this codebase's current state that no
  ## non-comment line contains this substring without it being a genuine
  ## `raise` statement (see this file's own header note).
  var lineNo = 0
  for rawLine in contents.splitLines():
    inc lineNo
    let trimmed = rawLine.strip()
    if trimmed.len == 0 or isCommentLine(trimmed):
      continue
    if not trimmed.contains(newExcSubstr):
      continue
    if rawLine.contains(auditMarker):
      continue
    violations.add Violation(file: fname, lineNo: lineNo, lineText: rawLine)

proc countMarked(contents: string, prefix: string, useContains: bool): int =
  for rawLine in contents.splitLines():
    let trimmed = rawLine.strip()
    let isMatch = if useContains: (not isCommentLine(trimmed)) and
                                   trimmed.contains(prefix)
                  else: trimmed.startsWith(prefix)
    if isMatch and rawLine.contains(auditMarker):
      inc result

proc countKnownOpenMarkers(contents: string): int =
  for rawLine in contents.splitLines():
    let trimmed = rawLine.strip()
    if trimmed.startsWith(refSymexPrefix) and rawLine.contains(knownOpenMarker):
      inc result

proc countMarkersContaining(contents: string, needle: string): int =
  for rawLine in contents.splitLines():
    if rawLine.contains(needle):
      inc result

proc familyMarked(needle: string, newExc: bool): int =
  for (label, path) in n36Sources():
    result += countMarked(readFile(path), needle, newExc)

proc familyMarkersContaining(needle: string): int =
  for (label, path) in n36Sources():
    result += countMarkersContaining(readFile(path), needle)

suite "symex N36 — permanent raw-raise-in-lower CLASS regression audit":

  test "zero bare `raise (ref Symex*)` statements outside the reviewed, marked site inventory (the whole runtime family)":
    var violations: seq[Violation]
    for (label, path) in n36Sources():
      scanForBareRefSymexRaises(label, readFile(path), violations)
    if violations.len > 0:
      var report = "\nFound " & $violations.len &
        " bare classified-carrier raise (ref Symex...) statement(s) outside " &
        "the reviewed, marked site inventory:\n"
      for v in violations:
        report.add "  " & v.file & ":" & $v.lineNo & ":  " &
          v.lineText.strip() & "\n"
      report.add "Either convert this raise to the in-band degrade idiom, " &
        "route it through an existing chokepoint, or -- if genuinely safe " &
        "or a deliberately-deferred backlog item -- tag the line with the " &
        "exact trailing comment `# [raise-audited: <reason>]` after review."
      checkpoint(report)
    check violations.len == 0

  test "zero bare `raise newException(...)` statements outside the reviewed, marked site inventory (the whole runtime family)":
    ## N46 (round-6 re-review): the widened pattern (B) scan.
    var violations: seq[Violation]
    for (label, path) in n36Sources():
      scanForBareNewExceptionRaises(label, readFile(path), violations)
    if violations.len > 0:
      var report = "\nFound " & $violations.len &
        " bare `raise newException(...)` statement(s) outside the reviewed, " &
        "marked site inventory:\n"
      for v in violations:
        report.add "  " & v.file & ":" & $v.lineNo & ":  " &
          v.lineText.strip() & "\n"
      report.add "Triage into category (a) LIVE hazard -- convert via " &
        "allocDegrade/loweringDegradeErrors+loweringDidDegrade, matching a " &
        "local sibling's idiom -- (b) parse-time-only, (c) documented " &
        "invariant, or (d) uncertain, then tag the line with the exact " &
        "trailing comment `# [raise-audited: category-c: <reason>]` or " &
        "`# [raise-audited: category-d: <reason>]` after review, per N46 " &
        "(round-6 re-review)."
      checkpoint(report)
    check violations.len == 0

  test "pattern (A) site inventory: 39 marked lines across the runtime family (4 runtime.nim + 22 runtime_strings.nim + 6 runtime_heap.nim + 2 runtime_exceptions.nim + 3 runtime_floats.nim + 1 heap_model.nim + 1 lower_expr.nim)":
    ## A count drift means a site was added, removed, or silently
    ## duplicated/split since this audit was written -- re-examine by hand
    ## (bump this count deliberately, in the same commit as the review).
    ## runtime.nim/runtime_strings.nim counts are N40's own (7 unchanged;
    ## runtime_strings.nim 19->20, N46 hardened `lowerStrArm`'s final else
    ## from a bare ValueError into this SAME pattern + chokepoint shape;
    ## 20->18 in RFC-0005 S8c, which deleted the name-matched `bytes(s)` arm
    ## and its two sites -- `SymexBytesSymbolicLengthError` /
    ## `SymexBytesLengthTooLargeError`).
    ## runtime_heap.nim (13) is entirely NEW as of N46 -- this file was never
    ## scanned before this slice.
    let total = familyMarked(refSymexPrefix, false)
    checkpoint("runtime family total=" & $total)
    ## runtime_strings.nim 18 -> 16 (RFC-0005 S8g, walker 155). `split(s,
    ## "")` is `@[s]` in Nim, so its case (a) no longer declines: the
    ## symbolic-receiver `SymexZ3StringIncompleteError` and the empty-sep
    ## `maxSplitParts` one went with the byte-wise split. No site was added.
    ## runtime.nim 7 -> 6 (RFC-0005 S8u, walker 169): `defaultZero`'s
    ## `itRef`/`itPtr` arm returns `nil` instead of raising
    ## `SymexRefUnresolvedError`. No site was added.
    ## runtime_strings.nim 16 -> 17 (RFC-0005 S8aw, walker 196): the regex
    ## replace arm's `SymexZ3VersionMissingError` went with the
    ## `z3WithSeqReplaceRe` gate; `regexDecline`'s
    ## `SymexZ3StringIncompleteError` (every declined pattern shape) and
    ## `pcreClassSet`'s `SymexUnsupportedRegexError` (a reversed class
    ## range) were added. All three are reached only from `lowerStrArm`,
    ## through plain proc frames, so the chokepoint catches them.
    ## runtime_strings.nim 17 -> 18 (RFC-0005 S8ay, walker 198): five regex
    ## sites (`pcreClassSet`'s reversed range, the three
    ## `parseNimRegexToZ3Regex` declines, the `iekStrFindRe` deferral) went
    ## with the PCRE reader; `regexDecline` stays, and
    ## `regexOutcomeGate` (2: an undecided pattern, an unmodelled
    ## construct), `lowerRegexCall` (2: the entry formula's undecided /
    ## unmodelled outcomes) and `lowerRegexDecline` (2: a declined entry, a
    ## captures overload) were added. A REJECTED pattern is no raw raise: it
    ## deposits into `regexRaiseMsgs`, drained as the RegexError raise
    ## fork. All are reached only from `lowerStrArm`, through plain proc
    ## frames, so the chokepoint catches them.
    ## runtime_strings.nim 18 -> 20 (RFC-0005 S8ca): `iekStrFromChars`'s two
    ## (a view that is not a backed seq of chars), reached only from
    ## `lowerStrArm`, through plain proc frames.
    ## 6 (`runtime.nim`) + 20 (`runtime_strings.nim`) + 6 (`runtime_heap.nim`).
    # N46-followup-2 (round-6 re-review, heap-raise totality slice):
    # runtime_heap.nim's 13 LEDGERED-LIVE sites were adjudicated -- 7
    # CONVERTED to the in-band degrade idiom (no longer raw raises, no
    # longer marked/counted, per this file's own established convention for
    # a converted site) and 6 RECLASSIFIED `verified-unreachable` (still raw
    # raises, still marked -- 13 -> 6).
    ## 32 -> 37 (RFC-0016 D3-fix-c): `runtime_exceptions.nim` (2) and
    ## `runtime_floats.nim` (3) are scanned now. Each is a `boundary-abort`: a
    ## `SymexNotInHandlerError` / `SymexUnsupportedOpError` that
    ## `runSymexCaught` turns into sxUnknown, pinned from nested frames by the
    ## E8 and F6 suites. No site was added; five were newly scanned.
    ## 37 -> 40 (RFC-0016 PRC-41 part 1, 0e13c56f; PRC-STRLIB / W-41,
    ## b0012e0d0). Three new marked sites, each adjudicated by reading its
    ## call path, none converted:
    ##   - `runtime_floats.nim`'s `math.mod` float64 raise
    ##     (`SymexUnsupportedOpError`, PRC-41 part 1): `boundary-abort`. The
    ##     parser declines float64 `mod` by its `math.mod/float64` facet before
    ##     the node exists, so this is a defensive decline; `runSymexCaught`
    ##     turns it into sxUnknown + `feUnsupportedOpAborted`, the same
    ##     contract as the file's other two sites.
    ##   - `runtime_strings.nim`'s `split` unmodelled-separator raise
    ##     (`SymexUnsupportedStringOpError`, W-41): `converted-at-chokepoint`.
    ##   - `runtime_strings.nim`'s `split` symbolic-receiver / non-literal
    ##     separator raise (`SymexZ3StringIncompleteError`, W-41):
    ##     `converted-at-chokepoint`. Both string sites are reached only from
    ##     `lowerStrArm`, through plain proc frames, so `degradeStrArm` at
    ##     `lower()`'s call site catches them, as for every sibling.
    ## 40 -> 39 (RFC-0016 PRC-41 part 2, walker 644). One `boundary-abort`
    ## site is gone: float64 `mod` lowers through `fmodBits` now, so
    ## `runtime_floats.nim`'s `math.mod` float64 raise (the defensive decline
    ## of part 1) was deleted. `lower_expr.nim`'s float64 `bMod` raise, the
    ## second such raise, is outside this family's marked files (unmarked,
    ## never counted). No site was added.
    ## 39 -> 40 (RFC-0016 HRV-73c, commit 1342358d, merged at 2814f487; found
    ## red at integration head 6db0cf7e). One new marked site, adjudicated by
    ## reading its call path, not converted: `runtime_strings.nim`'s
    ## `iekRadixFmt` literal-`len` raise (`SymexUnsupportedStringOpError`, a
    ## `len` above `maxRadixLen`): `converted-at-chokepoint`. It is raised
    ## inside `lowerStrArm` itself, whose one call site (`lower`'s dispatch in
    ## `lower_expr.nim`) is wrapped by `degradeStrArm`, as every sibling in
    ## that file; the parser already declines a literal `len` above
    ## `maxRadixLen` by name (dsl_parser.nim), so this is the defensive
    ## second line. No site was removed.
    ## 40 -> 39 (RFC-0016 HRV-86c, walker 726). One `converted-at-chokepoint`
    ## site is gone: `runtime_strings.nim`'s `iekStrReplaceAll`
    ## `SymexZ3VersionMissingError` raise (a build without
    ## `-d:z3WithSeqReplaceAll`) was deleted with its carrier type; `replace`
    ## is strutils' loop as a recursive definition there. No site was added.
    ## The per-file split at 39 (counted, the name above): runtime.nim 4,
    ## runtime_strings.nim 22, runtime_heap.nim 6, runtime_exceptions.nim 2,
    ## runtime_floats.nim 3, heap_model.nim 1, lower_expr.nim 1.
    check total == 39

  test "pattern (B) site inventory: 95 marked lines across the runtime family (85 runtime.nim + 0 runtime_strings.nim + 3 runtime_heap.nim + 6 runtime_exceptions/floats/closures when pinned)":
    ## N46-followup-3: runtime.nim 78 -> 75 (rawAnyAstOf/iekField/
    ## storeSeqElem no longer raw raises, not re-marked -- see this file's
    ## own N46-followup-3 header note and `symexWalkerVersion`'s doc comment).
    let total = familyMarked(newExcSubstr, true)
    checkpoint("runtime family total=" & $total)
    ## 75 -> 76 (#163 /code-review round 4, finding R16). One new marked
    ## site: `runtime.nim`'s `bvEqConst`, added when concolic scalar params
    ## began binding at their declared width. It is category-c by the same
    ## argument as its neighbours -- `runConcolicCollectImpl`'s own `useBV`
    ## guard pre-selects a BV kind before the call, so the raise is
    ## unreachable from any live path. Adjudicated, not merely re-counted:
    ## the trip-wire fired, the new site was inspected, and it carries a
    ## correct marker.
    ## 76 -> 77 (#163 review round -- R24/R25/R26). One new marked site:
    ## `runtime.nim`'s `evalConcolicDrawInt64` (materializes a flip-solved
    ## draw back into a `ChoiceNode`, reading whichever Z3 representation
    ## -- `svInt` or a BV kind -- the draw actually used). Its `else` arm is
    ## category-c: every value it is ever called on comes from
    ## `drawVars`/`drawOverrides`, and `runConcolicCollectImpl`'s own
    ## construction sites populate both ONLY with `svInt` (Step 2's
    ## `mkIntVar`) or a `bvVar`/BV kind (the `useBV` binding arms) for a
    ## `ckInteger` draw -- no other `SymVal` kind is ever stored there, so
    ## the catch-all is unreachable from any live path, exactly the same
    ## argument `bvEqConst`'s own neighbour marker makes.
    ## 77 -> 76 (RFC-0005 S8f, walker 154). `defaultZero`'s float arm now
    ## returns Nim's `default(float)` (0.0) instead of raising, so its
    ## category-c marker went with the raise. No site was added.
    ## 76 -> 77 (RFC-0005 S8g, walker 155). One new marked site:
    ## `runtime.nim`'s `discFromRhs` (the discriminator a symbolic
    ## reassignment into the `else:` arm leaves behind). Its `else` arm is
    ## category-c by the same argument as `variantDiscEq`'s: `allocateSym`'s
    ## itVariant/itMultiVariant arms only ever allocate a BV or Int
    ## discriminator.
    ## 77 -> 78 (RFC-0005 S8i, walker 157). One new marked site:
    ## `runtime.nim`'s `divLowByMinusOne` (the `low(T) / -1` predicate).
    ## Its `else` arm is category-c: `lowerArith` calls it only for a signed
    ## BV or width-stamped svInt operand.
    ## 78 -> 76 (RFC-0005 S8u, walker 169). Two marked sites removed:
    ## `retBindEq`'s kind-mismatch raise (now an in-band
    ## `feUnsupportedOpHavoc` decline) and `defaultZero`'s `itDistinct` raise
    ## (now the base type's zero). No site was added; the multi-variant axis,
    ## container zero-init and `discFromRhs` sites kept their marks with
    ## the bool discriminator folded into their invariants.
    ## 76 -> 75 (RFC-0005 S8z, walker 172). `isIndex`'s array arm had two
    ## copies of the category-c "isIndex: non-int index kind" raise, one
    ## per bound. Its bounds moved to `arrayIndexConds` (the index range
    ## with its low bound), shared with `isIndexAssign`'s new array arm,
    ## which keeps one. No site was added.
    ## 75 -> 77 (RFC-0005 S8bx, walker 228). Two category-c
    ## test-injection-only sites, compiled out of every normal build: the
    ## witness-extraction raises `-d:symexTestInjectWalkerFault` injects
    ## (`extractLeaf`'s `injectExtractionFault` and
    ## `injectedExtractionFaultTerms`).
    ## 77 -> 79 (RFC-0005 batch 8, walker 241). The same for an own-context
    ## solve (`ownContextCheck`, `injectedSolveFaultTerms`).
    ## 79 -> 80 (RFC-0005 S8ce). One category-c test-injection-only site,
    ## compiled out of every normal build: the raise-shape fault
    ## `injectShapeFault`.
    ## 80 -> 81 (RFC-0005 S8cl). `storeOrdinal`'s range check, the check `F(v)`
    ## made implicitly: category-c.
    ## 84 -> 89 (RFC-0016 D3-fix-c): five newly scanned `category-c` sites, one
    ## each in `runtime_exceptions.nim` (`lowerExnArm`'s else), `runtime_closures.nim`
    ## (`lowerClosureArm`'s else) and three in `runtime_floats.nim`
    ## (`toBv64ForFp`'s else, `int()`'s non-float operand, `lowerFloatArm`'s
    ## else). No site was added.
    ## 89 -> 88 (RFC-0016 K9c-g): `storeSeqElem`'s unsupported-kind raise is
    ## gone (an element type the model does not back taints in-band).
    ## 88 -> 89 (RFC-0016 int6, 08039ffb; audited int6-r2, walker 480). One
    ## new marked site: `runtime_floats.nim`'s `iekConvFloatRange` arm of
    ## `lowerFloatArm`, the `else` of its case over the operand's kind. As
    ## landed its category-c argument was false: `U(i)` for an integer `i`
    ## passed the integer through `convIntoFloatRange` and reached this
    ## raise (probed: `weInternalWalkerFault`, "operand is not a float").
    ## int6-r2 made the argument true at the parser rather than re-wording
    ## the marker: an integer operand is converted to the range's base first
    ## (`iekConvIntToFloat`), the other float width is narrowed or widened
    ## (`toFloat32`/`toFloat64`), any other kind declines at parse time, and
    ## `augFloatRangeStore`'s value is the slot's own float op -- so the
    ## operand always lowers to svFloat32/svFloat64. Pinned by
    ## `tsymex_0016_int6p_floatrange_store`'s `U64(i)`/`U32(i)` cases. No
    ## existing helper keeps a lowering's unexpected-kind `else` out of
    ## pattern (B); its siblings in the same file (`float()`'s, `int()`'s,
    ## `lowerFloatArm`'s final else) are category-c the same way.
    ## 89 -> 90 (RFC-0016 PRC-STRLIB / W-41, b0012e0d0). One new marked
    ## site: `lower_expr.nim`'s bridged mixed BV/Int `bAnd`/`bOr`/`bXor` arm,
    ## the `else` of its `case e.bop`. Category-c, the same argument as its
    ## five `unreachable` siblings: the enclosing `of bAnd, bOr, bXor` arm of
    ## `lower` (`lower_expr.nim:6283`) is the only caller dispatch, so no other op reaches it.
    ## 90 -> 95 (RFC-0016 slices 114ad b63651aa and 114n'' f95deae4, audited
    ## 2026-12-16). Five new marked sites in `runtime.nim`'s concolic model
    ## materialization, all category-c and all after the solve, never in a
    ## lowering: `solvedFloatDraw`'s two "has no value" raises (a draw's domain
    ## is conjoined into every flip query through `unrepairableDomains`, so the
    ## variable is mentioned and the model assigns it; a none that is not the
    ## model's NaN is a broken invariant), `permittedFloatDraw`'s and
    ## `permittedStringDraw`'s "solved outside its domain" raises (every float
    ## a model hands back -- a recorded draw, a grown slot, a fresh payload --
    ## and a fresh string payload: the same conjoined domain excludes the
    ## value), and
    ## `float32Preimage`'s (a `v` satisfying `concolicFloat32Domain` is the
    ## image of a permitted draw: `v` itself, or, rounding being monotone, the
    ## rounding of an interval end, one of the endpoints it tries). Their
    ## siblings in the same proc (`booleanChoice`'s forced-draw assertion)
    ## carry the same argument.
    check total == 95

  test "N46-followup-3: pattern (B) category breakdown -- 95 category-c, 0 category-d (runtime family) -- category-d backlog CLOSED":
    ## Sub-breakdown of the pattern-(B) inventory above, pinned separately so
    ## a future slice that resolves a `category-d` (uncertain) entry into
    ## `category-c` (proven) -- or vice versa, if a `category-c` argument
    ## turns out to be wrong -- must deliberately update this count too.
    ## N46-followup-3 closed the LAST 6 category-d entries: `rawAnyAstOf`,
    ## `iekField`'s final else, and `storeSeqElem`'s val-kind mismatch were
    ## CONVERTED (no longer raw raises, no longer marked); `coerceIntLit`'s
    ## three sites were RECLASSIFIED category-d -> category-c (still marked).
    ## Zero category-d markers remain in the pinned inventory.
    let cCount = familyMarkersContaining("[raise-audited: category-c:")
    let dCount = familyMarkersContaining(categoryDMarker)
    checkpoint("category-c=" & $cCount & " category-d=" & $dCount)
    ## 78 -> 79: the same single R16 `bvEqConst` site counted above. No
    ## category-d site was added; that backlog stays closed.
    ## 79 -> 80: the same single R24/R25/R26 `evalConcolicDrawInt64` site
    ## counted above (also category-c). No category-d site was added.
    ## 80 -> 79: the same `defaultZero` float site removed above (RFC-0005
    ## S8f).
    ## 79 -> 80: the same `discFromRhs` site added above (RFC-0005 S8g).
    ## 80 -> 81: the same `divLowByMinusOne` site added above (RFC-0005 S8i).
    ## 81 -> 79: the same two sites removed above (RFC-0005 S8u).
    ## 79 -> 78: the same `isIndex` array-arm site removed above (RFC-0005
    ## S8z).
    ## 78 -> 80: the same two S8bx test-injection-only sites added above.
    ## 80 -> 82: the same two batch 8 test-injection-only sites added above.
    ## 82 -> 83: the same S8ce `injectShapeFault` site added above.
    ## 83 -> 84: the same `storeOrdinal` site added above (RFC-0005 S8cl).
    ## 84 -> 89: the five newly scanned pattern-(B) sites (D3-fix-c).
    ## 89 -> 88 (RFC-0016 K9c-g): see the inventory above.
    ## 88 -> 89 (RFC-0016 int6, audited int6-r2): the same
    ## `iekConvFloatRange` operand-kind site added above (category-c).
    ## 89 -> 90 (RFC-0016 W-41): the same `bAnd`/`bOr`/`bXor` bridge site
    ## added above (category-c).
    ## 90 -> 95 (RFC-0016 114ad, 114n''): the same five concolic
    ## materialization sites added above (category-c).
    check cCount == 95
    check dCount == 0

  test "N46-followup-2: pattern (A) LEDGERED-LIVE backlog CLOSED -- zero remain (runtime family)":
    ## The 13-site backlog N46 opened is fully adjudicated as of the
    ## heap-raise totality slice (walker v113): every site is either
    ## CONVERTED (no longer a raw raise, no longer marked) or RECLASSIFIED
    ## `verified-unreachable` (still a raw raise, still marked, but under a
    ## different reason -- see the pattern (A) site inventory test above,
    ## and `symexWalkerVersion`'s own doc comment for the full per-site
    ## writeup). Mirrors N37's own "zero known-open markers remain" closure
    ## discipline below -- a future regression that reintroduces a
    ## LEDGERED-LIVE marker (e.g. a careless revert) trips this immediately.
    let ledgeredCount = familyMarkersContaining(ledgeredLiveMarker)
    checkpoint("runtime family LEDGERED-LIVE=" & $ledgeredCount)
    check ledgeredCount == 0

  test "N36 house scanner demonstration (pattern A): an injected bare raise trips the audit, then reverts clean":
    ## Demonstrates the scanner actually catches the shape it claims to,
    ## mirroring N27's own red/green self-demonstration -- an in-memory
    ## injection (not a file mutation) so this test never leaves the tree
    ## dirty regardless of outcome.
    let injected = "src/nelli/smt/runtime.nim" & "\n" &
      "      raise (ref SymexClassifiedDegradeError)(kind: feUnsupportedOp, msg: \"x\")\n"
    var violations: seq[Violation]
    scanForBareRefSymexRaises("synthetic.nim", injected, violations)
    check violations.len == 1
    # Same injected line, now marked -- must revert to clean.
    let markedInjected =
      "      raise (ref SymexClassifiedDegradeError)(kind: feUnsupportedOp, " &
      "msg: \"x\")  # [raise-audited: synthetic demonstration]\n"
    var violations2: seq[Violation]
    scanForBareRefSymexRaises("synthetic.nim", markedInjected, violations2)
    check violations2.len == 0

  test "N46 house scanner demonstration (pattern B): an injected bare `raise newException` -- including the `else:`-prefixed idiom -- trips the audit, then reverts clean":
    ## Two shapes: the plain trimmed-line-leading form AND the common
    ## `else: raise newException(...)` single-line-if idiom this pattern's
    ## `contains`-based (not `startsWith`-based) scan exists specifically to
    ## catch (see this file's own header note on why pattern (B) differs
    ## from pattern (A)'s stricter check).
    let injectedPlain = "src/nelli/smt/runtime.nim" & "\n" &
      "      raise newException(ValueError, \"x\")\n"
    var v1: seq[Violation]
    scanForBareNewExceptionRaises("synthetic.nim", injectedPlain, v1)
    check v1.len == 1
    let injectedElse = "src/nelli/smt/runtime.nim" & "\n" &
      "    else: raise newException(ValueError, \"x\")\n"
    var v2: seq[Violation]
    scanForBareNewExceptionRaises("synthetic.nim", injectedElse, v2)
    check v2.len == 1
    # Both marked -- must revert to clean.
    let markedPlain =
      "      raise newException(ValueError, \"x\")  # [raise-audited: category-c: synthetic demonstration]\n"
    var v3: seq[Violation]
    scanForBareNewExceptionRaises("synthetic.nim", markedPlain, v3)
    check v3.len == 0
    let markedElse =
      "    else: raise newException(ValueError, \"x\")  # [raise-audited: category-c: synthetic demonstration]\n"
    var v4: seq[Violation]
    scanForBareNewExceptionRaises("synthetic.nim", markedElse, v4)
    check v4.len == 0

  test "walker version floor >= 101 (N36: raw-raise-in-lower class closure)":
    check parseInt(symexWalkerVersion) >= 101

  test "N40: allocateSym is total -- the param boundary raises by design [raise-audited: param-boundary]":
    ## Final certification for this audit file's own tracked class (see the
    ## module doc comment's "What counts as exempt" section, `param-boundary`
    ## entry, above): `allocateSym` (`runtime.nim`) no longer raises a
    ## classified-decline carrier for ANY classifiable input, at any call
    ## site -- walk-time or otherwise.
    check parseInt(symexWalkerVersion) >= 104

  test "N37: zero `known-open` markers remain (every N36 backlog item adjudicated)":
    ## N37's own DoD: every marker N36 left as `known-open` backlog must end
    ## that slice either CONVERTED or upgraded to `verified-unreachable:
    ## <gate>` -- never left as a bare, unadjudicated `known-open`. Distinct
    ## from N46's OWN, separately-tracked `LEDGERED-LIVE`/`category-d`
    ## backlog above -- this test's zero-count is about the OLD `known-open`
    ## name specifically, an already-closed adjudication N46 does not reopen.
    var knownOpenCount = 0
    for (label, path) in n36Sources():
      knownOpenCount += countKnownOpenMarkers(readFile(path))
    checkpoint("known-open marker count: " & $knownOpenCount)
    check knownOpenCount == 0

  test "N46: walker version floor >= 111 (round-6 re-review: 15 category-(a) sites converted to the in-band degrade idiom)":
    check parseInt(symexWalkerVersion) >= 111

  test "N46-followup-2: walker version floor >= 113 (heap-raise totality: runtime_heap.nim's 13-site LEDGERED-LIVE backlog closed)":
    check parseInt(symexWalkerVersion) >= 113

  test "N46-followup-3: walker version floor >= 117 (category-d backlog CLOSED: rawAnyAstOf/iekField/storeSeqElem converted, coerceIntLit reclassified)":
    check parseInt(symexWalkerVersion) >= 117
