## RFC-0005 (soundness channels) slice S5 -- classify the `degradeStrArm`
## funnel and the R1 placeholder funnel (§5 row S5, §3.1's substitution
## rule, §3.2's split discipline). Verdict-changing: walker 142 -> 143.
##
## What the site-by-site audit found (every row is pinned in suite (a)):
##
## `degradeStrArm` (`runtime.nim`) converts the classified raises of
## `lowerStrArm` (`runtime_strings.nim`) into a FRESH, per-read
## (`freshDegradeName`), unconstrained symbol of the op's result sort (its
## `allocateSym` init facts are discarded). The funnel's name still does not
## decide the class -- what the degraded op DROPS does:
##   - `seBytesLengthTooLarge` (`bytes(<literal>)` over the cap): the receiver
##     is a literal, nothing is dropped. `dcFreshSymbol` as found.
##   - `seBytesSymbolicLength`, `seZ3VersionMissing`, and the lowering-time
##     `seZ3StringIncomplete` sites RAISED BEFORE LOWERING THEIR OPERANDS, so
##     an operand's own effects -- a `div`-by-zero / `parseInt` / index raise
##     fork deposited during its lowering, a closure descent -- were DROPPED
##     with the op. That removes behaviours (a raise the real program takes),
##     i.e. an under-approximation hiding inside a "fresh symbol" site: under
##     `dcFreshSymbol` it proved a caught `DivByZeroDefect` unreachable (a
##     false `sxUnsat`, pinned RED in suite (d)). S5 lowers the operands
##     first (and, for regex replace, parses the pattern first, so an
##     unsupported pattern keeps its ⊤ `seUnsupportedRegex`), then declines.
##   - `seZ3StringIncomplete` was ALSO emitted by two PARSE-time sites
##     (`runeLen(s)` / `for r in s.runes` over a symbolic string), which
##     substitute a forced `0` / drop the loop body (`dcSubstituted`). §3.2
##     split: the minority funnel gets the tail-appended
##     `seRuneDecodeSymbolic` (`dcSubstituted`); the lowering-time majority
##     keeps `seZ3StringIncomplete` and becomes `dcFreshSymbol`.
##   - `seUnsupportedStringOp` stays ⊤: its catch-all carries ops whose real
##     counterpart RAISES (`parseFloat` -> `ValueError`) with the raise
##     dropped; its `requireStr` sites drop `s[i]`'s `IndexDefect` and
##     `parseInt`'s `ValueError` forks; `iekStrSubstr`'s bound decline names
##     every occurrence `__strSubstrBoundDegrade` (shared across reads); the
##     `strip` parse site substitutes `""`.
##   - `seUnsupportedRegex` stays ⊤: a MALFORMED pattern raises `RegexError`
##     in reality (`re"…"` compiles at run time), which the decline drops.
##
## The R1 placeholder funnel (`placeholderReadDeclineKind`) records
## `seNestedSeqUnsupported` or `weInternalWalkerFault` -- both stay ⊤, and
## RFC §3.1's "R1 placeholder funnel = fresh symbol" is corrected here:
## `iekSeqLen`'s decline names every occurrence `__seqLenPlaceholderDecline`
## (two placeholders' lengths correlate), `isIndex`'s decline continues
## WITHOUT binding the destination and WITHOUT the `IndexDefect` fork,
## `iekSeqSlice`/`.add`/`.del` return the flagged receiver without lowering
## their bound/argument operands, `iteSV` forwards one operand, and the kind
## has a parse-time statement-drop site. Suite (e) pins that a run through it
## keeps an unreachable target `sxUnknown`.
##
## Flip audit (§4.3): pins that flipped are rewritten through
## `checkUnsatOverTaintOnly` in the slice that flipped them.
##
## RFC-0005 S8c: this file reached three models through USER procs that
## shared a builtin's name (`replaceAll`, `bytes`, and a `re`/`replace`/`match`
## regex shim) -- the silent substitution S8c removes. `replaceAll` is gone
## (Nim's `strutils.replace` IS all-occurrence, so the real call now reaches
## `seZ3VersionMissing`); the `bytes(s)` model and its two kinds
## (`seBytesLengthTooLarge`, `seBytesSymbolicLength`) are deleted/retired, so
## their rows below are removed; the regex rows use the real `std/re`.
import std/[unittest, strutils, os, unicode, re, sets]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import audit_scan_utils
import ./s8cu_helpers

proc kindNames(errs: seq[SymexErrorInfo]): seq[string] =
  for e in errs: result.add $e.kind

proc hasKind(errs: seq[SymexErrorInfo]; k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

proc sevErrorKinds(errs: seq[SymexErrorInfo]): seq[SymexErrorKind] =
  for e in errs:
    if e.severity == sevError and e.kind notin result: result.add e.kind

# ---- (b) over-taint-only, target unreachable: one SUT per classified kind ---

proc s5DeadReplaceAll(s: string, n: int) =
  let t = s.replace("a", "b")
  discard t
  if n == 5 and n == 6:
    symexTarget("s5_dead_replace_all")

proc s5DeadReplaceRe(s: string, n: int) =
  # RFC-0005 S8ay: `re"a+"` is exact at every receiver length now (a
  # recursive function past the unroll), so it no longer declines; a
  # pattern that can match empty still did (`seZ3StringIncomplete`).
  # RFC-0005 S8bb: that is exact too (PCRE's priority run); one that can
  # match empty under a CRLF convention, where PCRE's bumpalong skip over a
  # CRLF's LF is its optimiser's call, still declined. RFC-0005 S8bj: that
  # is modelled too; a match-limit start option between 0 and PCRE's
  # default (whose effect counts `match()` calls) declines. RFC-0005 S8bt:
  # that count is modelled too, but not for a possessive `(*CRLF)` dot
  # repeat (`.*` at the end is auto-possessified), which declines.
  # RFC-0005 S8cf: a concrete call reads that, and what the automata decline
  # is read at points. A pattern the parser does not read still declines.
  let t = s.replace(re"(a)\1*", "b")
  discard t
  if n == 5 and n == 6:
    symexTarget("s5_dead_replace_re")

proc s5DeadSplit(s: string, n: int) =
  let parts = s.split(",")
  discard parts
  if n == 5 and n == 6:
    symexTarget("s5_dead_split")

proc s5DeadJoin(s: string, n: int) =
  let j = s.split(",").join("-")
  discard j
  if n == 5 and n == 6:
    symexTarget("s5_dead_join")

## The contradiction runs THROUGH the fresh value: no string is both.
proc s5DeadThroughValue(s: string) =
  let t = s.replace("a", "b")
  if t == "x" and t == "y":
    symexTarget("s5_dead_through_value")

# ---- (c) introduction invariant: fresh per read, no constraint -------------

proc s5TwoCellsReplaceAll(a, b: string) =
  if a.replace("x", "y") != b.replace("x", "y"):
    symexTarget("s5_two_cells_replace_all")

proc s5TwoCellsReplaceRe(a, b: string) =
  # RFC-0005 S8aw: an alternation still declines to a fresh value (`x+` is
  # now lowered, and its two cells differ for real).
  # RFC-0005 S8bb: an alternation is exact now (PCRE's priority run); a
  # pattern that can match empty under a CRLF convention still declines.
  # RFC-0005 S8bj: that is modelled too; a match-limit start option between
  # 0 and PCRE's default declines. RFC-0005 S8bt: modelled too, but not for
  # a possessive `(*CRLF)` dot repeat, which declines. RFC-0005 S8cf: as above.
  if a.replace(re"(a)\1*", "y") !=
     b.replace(re"(a)\1*", "y"):
    symexTarget("s5_two_cells_replace_re")

proc s5TwoCellsSplit(a, b: string) =
  if a.split(",").len != b.split(",").len:
    symexTarget("s5_two_cells_split")

proc s5TwoCellsJoin(a, b: string) =
  if a.split(",").join("-") != b.split(",").join("-"):
    symexTarget("s5_two_cells_join")

## Repeat hits of the SAME site across loop iterations.
proc s5TwoCellsLoop(a, b: string) =
  var first = ""
  var differ = false
  for i in 0 .. 1:
    let cur = if i == 0: a.replace("x", "y") else: b.replace("x", "y")
    if i == 0: first = cur
    elif cur != first: differ = true
  if differ:
    symexTarget("s5_two_cells_loop")

# ---- (d) operand effects survive the decline (RED before S5's fix) ---------

proc s5EffReplaceAll(s: string, a, b: int) =
  try:
    let t = replace($(a div b), "x", "y")
    discard t
  except DivByZeroDefect:
    symexTarget("s5_eff_replace_all")

proc s5EffReplaceRe(s: string, a, b: int) =
  try:
    let t = ($(a div b)).replace(re"x+", "y")
    discard t
  except DivByZeroDefect:
    symexTarget("s5_eff_replace_re")

proc s5EffSplitGeneral(s: string, a, b: int) =
  try:
    let t = ($(a div b)).split(",")
    discard t
  except DivByZeroDefect:
    symexTarget("s5_eff_split_general")

proc s5EffSplitSep(s: string, a, b: int) =
  try:
    let t = s.split($(a div b))
    discard t
  except DivByZeroDefect:
    symexTarget("s5_eff_split_sep")

proc s5EffSplitEmptySep(s: string, a, b: int) =
  try:
    let t = ($(a div b)).split("")
    discard t
  except DivByZeroDefect:
    symexTarget("s5_eff_split_empty_sep")

proc s5EffJoin(s: string, a, b: int) =
  try:
    let t = s.split(",").join($(a div b))
    discard t
  except DivByZeroDefect:
    symexTarget("s5_eff_join")

# ---- guard: reachable ONLY through the fresh value -------------------------

proc s5LiveReplaceAll(s: string) =
  if s.replace("a", "b") == "zzz":
    symexTarget("s5_live_replace_all")

proc s5LiveSplit(s: string) =
  if s.split(",").len == 2:
    symexTarget("s5_live_split")

## The regex replace whose pattern still declines to a fresh value (the
## `(a)\1*` pattern of `s5DeadReplaceRe`): the target is reachable only
## through that value.
proc s5LiveReplaceRe(s: string) =
  if s.replace(re"(a)\1*", "b") == "zzz":
    symexTarget("s5_live_replace_re")

# ---- (e) must-NOT-promote: the funnels' ⊤ kinds -----------------------------

proc s5ToOctDead(x: int, n: int) =
  let t = parseFloat($x)
  discard t
  if n == 5 and n == 6:
    symexTarget("s5_tooct_dead")

proc s5BackrefDead(s: string, n: int) =
  # RFC-0005 S8ay: a backreference is now a VALID pattern with an
  # unmodelled language (`seZ3StringIncomplete`, a fresh value, which does
  # not keep an unreachable target from sxUnsat). The ⊤ funnel this pins is
  # a pattern whose validity is undecided: `\X` (RFC-0005 S8bb reads named
  # groups, which this pinned before).
  if s.match(re"\X"):
    discard
  if n == 5 and n == 6:
    symexTarget("s5_backref_dead")

type S5Holder = object
  count: int
  opts: seq[seq[string]]   ## unbacked elem (a seq; a tuple is backed since RFC-0005 S8bc) -> R1 placeholder

proc s5PlaceholderLenDead(v: var S5Holder, n: int) =
  if v.opts.len > 0:
    discard
  if n == 5 and n == 6:
    symexTarget("s5_placeholder_len_dead")

proc s5RuneLenDead(s: string, n: int) =
  let k = runeLen(s)
  discard k
  if n == 5 and n == 6:
    symexTarget("s5_runelen_dead")

proc s5RunesLoopDead(s: string, n: int) =
  var c = 0
  for r in s.runes:
    c += 1
  discard c
  if n == 5 and n == 6:
    symexTarget("s5_runes_loop_dead")

## `seRuneDecodeSymbolic` substitutes: `runeLen(s)` is forced to 0, so a
## target reachable ONLY at a nonzero rune count must never go sxUnsat.
proc s5RuneLenLive(s: string) =
  if runeLen(s) == 2:
    symexTarget("s5_runelen_live")

# =============================================================================
# Oracles -- the same facts executed for real (house rule)
# =============================================================================

suite "RFC-0005 S5 -- oracles":

  test "oracle: n == 5 and n == 6 is a genuine contradiction":
    for n in [0, 5, 6, -1]:
      check not (n == 5 and n == 6)

  test "oracle: the degraded ops are total over these inputs (no raise to drop)":
    for s in ["", "a,b", "aaa", "x"]:
      discard s.replace("a", "b")
      discard s.replace(re"a+", "b")
      discard s.split(",").join("-")

  test "oracle: the two-cell targets are reachable (distinct inputs, distinct results)":
    check "a".replace("x", "y") != "b".replace("x", "y")
    check "a".replace(re"x|xy", "y") != "b".replace(re"x|xy", "y")
    check "a".split(",").len != "a,b".split(",").len
    check "a".split(",").join("-") != "b".split(",").join("-")

  test "oracle: every dropped-effect target is reachable (b == 0 raises DivByZeroDefect)":
    var hits = 0
    proc probe(body: proc ()) =
      try: body()
      except DivByZeroDefect: inc hits
    let z = 0
    probe(proc () = discard replace($(1 div z), "x", "y"))
    probe(proc () = discard ($(1 div z)).replace(re"x+", "y"))
    probe(proc () = discard ($(1 div z)).split(","))
    probe(proc () = discard "s".split($(1 div z)))
    probe(proc () = discard ($(1 div z)).split(""))
    # The separator is evaluated before the split: Nim 2.2.10 never destroys
    # an owned temporary (the seq `split` returns) when a later argument
    # raises a Defect from an inline check (tests/asan/nim_defect_temp_leak.nim;
    # 34 bytes under LeakSanitizer). The probe still raises at the same `div`.
    probe(proc () =
      let sep = $(1 div z)
      discard "s".split(",").join(sep))
    check hits == 6

  test "oracle: the live targets are reachable":
    check "zzz".replace("a", "b") == "zzz"
    check "a,b".split(",").len == 2
    check runeLen("ab") == 2

# =============================================================================
# (a) the classification rows S5 wrote (types.nim `classOf`, rows marked S5)
# =============================================================================

suite "RFC-0005 S5 (a) -- the degradeStrArm / R1 funnels' classOf rows":

  test "the fresh-per-read, effect-preserving kinds are dcFreshSymbol":
    for k in [seZ3VersionMissing, seZ3StringIncomplete]:
      checkpoint($k)
      check classOf(k) == dcFreshSymbol
      check channels(k).path == {scSpurious}
      check channels(k).run == {scSpurious}

  test "the rune-decode parse sites split off as seRuneDecodeSymbolic, dcSubstituted":
    check classOf(seRuneDecodeSymbolic) == dcSubstituted
    check scIncomplete in runTaint(classOf(seRuneDecodeSymbolic))

  test "the split is a TAIL append (ordinal stability, §3.2)":
    ## RFC-0005 S6a tail-appended after this kind; adjacency, not `.high`.
    check ord(heUnsupportedPointeeRead) + 1 == ord(seRuneDecodeSymbolic)

  test "the funnels' substituting / effect-dropping kinds stay ⊤":
    for k in [seUnsupportedStringOp, seUnsupportedRegex, seNestedSeqUnsupported,
              weInternalWalkerFault]:
      checkpoint($k)
      check classOf(k) == dcNoAnswer
      check scIncomplete in runTaint(classOf(k))

# =============================================================================
# (b) the flip: over-taint-only runs that prove the target unreachable
# =============================================================================

suite "RFC-0005 S5 (b) -- over-taint-only UNSAT, one SUT per classified kind":

  test "strutils.replace, all occurrences: -> sxUnsat, no decline":
    # RFC-0016 HRV-86c: was seZ3VersionMissing (a fresh string); strutils'
    # loop is a recursive definition now, so nothing is declined.
    let r = pinFind(s5DeadReplaceAll, tLabel("s5_dead_replace_all"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnsat
    check sevErrorKinds(r.errors).len == 0

  test "seZ3StringIncomplete (regex replace that can match empty): -> sxUnsat":
    # RFC-0005 S8aw: was seZ3VersionMissing (the gated `str.replace_re`);
    # then the walker's unroll, fresh past 16 bytes of a symbolic receiver.
    # RFC-0005 S8ay: exact past the unroll, so the site pinned here is the
    # empty-matching pattern's decline.
    # RFC-0005 S8bb: the CRLF-skip decline (`pcre_select.runTable`).
    # RFC-0005 S8bj: the limit start option's decline.
    let r = pinFind(s5DeadReplaceRe, tLabel("s5_dead_replace_re"))
    checkpoint($kindNames(r.errors))
    checkUnsatOverTaintOnly(r)
    check sevErrorKinds(r.errors) == @[seZ3StringIncomplete]

  test "seZ3StringIncomplete (general split): -> sxUnsat":
    let r = pinFind(s5DeadSplit, tLabel("s5_dead_split"))
    checkpoint($kindNames(r.errors))
    checkUnsatOverTaintOnly(r)
    check sevErrorKinds(r.errors) == @[seZ3StringIncomplete]

  test "seZ3StringIncomplete (join over a symbolic-length split): -> sxUnsat":
    let r = pinFind(s5DeadJoin, tLabel("s5_dead_join"))
    checkpoint($kindNames(r.errors))
    checkUnsatOverTaintOnly(r)
    check sevErrorKinds(r.errors) == @[seZ3StringIncomplete]

  test "a contradiction THROUGH the replace value is sxUnsat":
    # RFC-0016 HRV-86c: the value is modelled (it was a seZ3VersionMissing
    # fresh symbol), so the run is untainted.
    let r = pinFind(s5DeadThroughValue, tLabel("s5_dead_through_value"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnsat
    check sevErrorKinds(r.errors).len == 0

  test "guard: a target reachable ONLY through the fresh value is a candidate -- sxUnknown, never sxUnsat":
    # RFC-0016 HRV-86c: `replace` is modelled now: "zzz" is its own value
    # (exact `sxSat`); the declined regex replace stays a candidate.
    check pinFind(s5LiveReplaceAll, tLabel("s5_live_replace_all")).status ==
      sxSat
    let r = pinFind(s5LiveReplaceRe, tLabel("s5_live_replace_re")).status
    checkpoint("replace_re -> " & $r)
    check r == sxUnknown

  test "guard: a general split's target is a candidate the replay confirms -- sxSat (was sxUnknown), never sxUnsat":
    # The candidate's witness ("a,b" shape) is natively a hit, so the replay
    # confirms it: sxSat is true, and the candidate rule still never gives
    # sxUnsat. Once sxUnknown, before the replay confirmed a split's witness.
    let r = pinFind(s5LiveSplit, tLabel("s5_live_split"))
    checkpoint($r.status & " " & $kindNames(r.errors))
    check r.status == sxSat
    check r.status != sxUnsat
    check "a,b".split(",").len == 2

# =============================================================================
# (c) §2.1's introduction invariant for every dcFreshSymbol kind
# =============================================================================

suite "RFC-0005 S5 (c) -- introduction invariant: fresh per read, no constraint":

  test "two cells' replace results differ when their receivers do -- sxSat":
    # RFC-0016 HRV-86c: was a seZ3VersionMissing fresh value per read; the
    # value is modelled now, exact.
    let r = pinFind(s5TwoCellsReplaceAll, tLabel("s5_two_cells_replace_all"))
    checkpoint($kindNames(r.errors))
    check r.status == sxSat
    check not r.errors.hasKind(seZ3VersionMissing)

  test "seZ3StringIncomplete: two cells' declined regex-replace results are independent -- never sxUnsat":
    let r = pinFind(s5TwoCellsReplaceRe, tLabel("s5_two_cells_replace_re"))
    checkpoint($kindNames(r.errors))
    check r.status != sxUnsat
    check r.errors.hasKind(seZ3StringIncomplete)

  test "seZ3StringIncomplete: two cells' splits are independent -- never sxUnsat":
    let r = pinFind(s5TwoCellsSplit, tLabel("s5_two_cells_split"))
    checkpoint($kindNames(r.errors))
    check r.status != sxUnsat
    check r.errors.hasKind(seZ3StringIncomplete)

  test "seZ3StringIncomplete: two cells' joins are independent -- never sxUnsat":
    let r = pinFind(s5TwoCellsJoin, tLabel("s5_two_cells_join"))
    checkpoint($kindNames(r.errors))
    check r.status != sxUnsat
    check r.errors.hasKind(seZ3StringIncomplete)

  test "repeat hits of one site across loop iterations are independent -- never sxUnsat":
    let r = pinFind(s5TwoCellsLoop, tLabel("s5_two_cells_loop"))
    checkpoint($kindNames(r.errors))
    check r.status != sxUnsat

  test "structural: degradeStrArm allocates only through freshDegradeName and never asserts its init facts":
    const rtSrc = currentSourcePath.parentDir() / ".." / "src" / "nelli" /
                  "smt" / "lower_expr.nim"   ## RFC-0016 INT-34 B4: with `lower`
    var inBody = false
    var body = ""
    var freshUses: seq[string]
    for raw in readFile(rtSrc).splitLines():
      if raw.startsWith("proc degradeStrArm*("):
        inBody = true
        continue
      if inBody and raw.len > 0 and not raw.startsWith(" "):
        break                              ## next top-level decl ends the body
      if not inBody: continue
      let t = raw.strip()
      if t.len == 0 or isCommentLine(t): continue
      body.add t & " "
      if "fresh" in t and "freshDegradeName" notin t and
         not t.startsWith("var fresh"):
        freshUses.add t
    ## One chunk per `allocateSym(` call (a call may wrap across lines).
    let chunks = body.split("allocateSym(")[1 .. ^1]
    checkpoint($chunks)
    checkpoint($freshUses)
    check chunks.len >= 6
    for c in chunks:
      check "freshDegradeName(" in c
    ## `fresh` appears only as allocateSym's discarded out-param.
    for u in freshUses:
      check u.endsWith("fresh)") or u.endsWith("fresh,") or
            "fresh, intOffsetPositions" in u or "allocateSym(" in u

  test "structural: every lowering-time dcFreshSymbol raise lowers its operands first":
    ## The S5 audit's effect rule, as a source pin: in each of these arms the
    ## operand `lower(env, ...)` precedes the classified raise, so a raise
    ## fork the operand deposits is never dropped with the op.
    const strSrc = currentSourcePath.parentDir() / ".." / "src" / "nelli" /
                   "smt" / "runtime_strings.nim"
    let src = readFile(strSrc)
    ## RFC-0005 S8aw: the regex arm's decline is `regexReplaceShape`'s raise
    ## (S8ay: over `pcre_syntax`'s tree). RFC-0005 S8bb: every shape is
    ## lowered, and the decline is the priority run's (`runTable`).
    ## RFC-0005 S8bj: the first decline is the automaton's own (`n.why`).
    for (arm, raiseSite) in [
        # RFC-0016 HRV-86c: the replace arm declines only under the opt-in
        # native op (`Z3FeatureUnavailableError` from `replaceAll`).
        ("of iekStrReplaceAll:", "replaceAll(recv.str, old, neu)"),
        ("of iekStrReplaceRe:", "regexDecline(sp, n.why)")]:
      let a = src.find(arm)
      check a >= 0
      let r = src.find(raiseSite, a)
      # RFC-0005 S8bc (item 2): a string operand lowers through
      # `lowerStrOperand` (`lower` plus the distinct-base eject).
      let l = src.find("lowerStrOperand(env, e.strArgs[0])", a)
      checkpoint(arm & " lower@" & $l & " raise@" & $r)
      check r > a
      check l > a and l < r

# =============================================================================
# (d) operand effects survive the decline (RED before S5 lowered them first)
# =============================================================================

suite "RFC-0005 S5 (d) -- a caught operand raise is never dropped with the op":

  test "replace($(a div b), ...): the DivByZeroDefect handler is reachable -- never sxUnsat":
    let r = pinFind(s5EffReplaceAll, tLabel("s5_eff_replace_all"))
    checkpoint($r.status & " " & $kindNames(r.errors))
    check r.status != sxUnsat

  test "($(a div b)).replace(re, ...): never sxUnsat":
    let r = pinFind(s5EffReplaceRe, tLabel("s5_eff_replace_re"))
    checkpoint($r.status & " " & $kindNames(r.errors))
    check r.status != sxUnsat

  test "($(a div b)).split(\",\") (general path, receiver effect): never sxUnsat":
    let r = pinFind(s5EffSplitGeneral, tLabel("s5_eff_split_general"))
    checkpoint($r.status & " " & $kindNames(r.errors))
    check r.status != sxUnsat

  test "s.split($(a div b)) (general path, separator effect): never sxUnsat":
    let r = pinFind(s5EffSplitSep, tLabel("s5_eff_split_sep"))
    checkpoint($r.status & " " & $kindNames(r.errors))
    check r.status != sxUnsat

  test "($(a div b)).split(\"\") (empty-sep path, receiver effect): never sxUnsat":
    let r = pinFind(s5EffSplitEmptySep, tLabel("s5_eff_split_empty_sep"))
    checkpoint($r.status & " " & $kindNames(r.errors))
    check r.status != sxUnsat

  test "s.split(\",\").join($(a div b)) (join separator effect): never sxUnsat":
    let r = pinFind(s5EffJoin, tLabel("s5_eff_join"))
    checkpoint($r.status & " " & $kindNames(r.errors))
    check r.status != sxUnsat

# =============================================================================
# (e) must-NOT-promote: the funnels' ⊤ kinds keep blocking sxUnsat
# =============================================================================

suite "RFC-0005 S5 (e) -- the funnels' substituting kinds stay ⊤":

  test "seUnsupportedStringOp (parseFloat, the S3 F2 shape) keeps an unreachable target sxUnknown":
    let r = pinFind(s5ToOctDead, tLabel("s5_tooct_dead"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnknown
    check r.errors.hasKind(seUnsupportedStringOp)

  test "seUnsupportedRegex (backreference) keeps an unreachable target sxUnknown":
    let r = pinFind(s5BackrefDead, tLabel("s5_backref_dead"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnknown
    check r.errors.hasKind(seUnsupportedRegex)

  test "a seq of seqs field is backed: its unreachable target decides":
    ## RFC-0016 S8cp-r (walker 400, PRC-23): a `seq[seq[string]]` field is
    ## backed and its witness read, so this run no longer reaches the R1
    ## placeholder funnel (was `sxUnknown` with `seNestedSeqUnsupported`).
    var h = S5Holder(opts: @[@["a"]])
    for n in [5, 6, 0]:
      symexCaptureBegin()
      s5PlaceholderLenDead(h, n)
      check "s5_placeholder_len_dead" notin symexCaptureEnd()
    let r = pinFind(s5PlaceholderLenDead, tLabel("s5_placeholder_len_dead"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnsat
    check not r.errors.hasKind(seNestedSeqUnsupported)

  test "seRuneDecodeSymbolic (runeLen, forced 0) keeps an unreachable target sxUnknown":
    let r = pinFind(s5RuneLenDead, tLabel("s5_runelen_dead"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnknown
    check r.errors.hasKind(seRuneDecodeSymbolic)
    check not r.errors.hasKind(seZ3StringIncomplete)

  test "seRuneDecodeSymbolic (runes loop, body dropped) keeps an unreachable target sxUnknown":
    let r = pinFind(s5RunesLoopDead, tLabel("s5_runes_loop_dead"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnknown
    check r.errors.hasKind(seRuneDecodeSymbolic)

  test "seRuneDecodeSymbolic: a target live only past the forced 0 is never sxUnsat":
    let r = pinFind(s5RuneLenLive, tLabel("s5_runelen_live"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnknown

suite "RFC-0005 S5 -- walker version pin":

  test "walker version floor >= 143 (S5 classifies the degradeStrArm funnel)":
    check parseInt(symexWalkerVersion) >= 143
