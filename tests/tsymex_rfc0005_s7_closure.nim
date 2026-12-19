## RFC-0005 (soundness channels) slice S7 -- cross-path sinks and closure /
## HOF decline path taint (§2.4, §2.5; §5 row S7). Walker 145 -> 146.
##
## S9 deleted the closure veto (`closureForcedUnknown`) on the strength of
## this slice: every closure / HOF site that stands a value in for one the
## walk did not compute puts that fact on the PATH, not only in the closure
## error sink the veto read. Suites:
##   (a) classes -- the S7-owned kinds leave S1's ⊤ default;
##   (b) flips -- each false verdict the audit found, observed through
##       candidate placement / path taint (RawResult), so each test is red
##       before the change and green after it;
##   (c) guards -- clean closures stay clean, dead targets stay dead;
##   (d) the S9 precondition -- the verdict computed WITHOUT the vetoes is
##       never a clean `sxSat` for an S7 SUT;
##   (e) structural -- the solver-sink drain list, the closure-sink funnel,
##       the error-sink -> run-channel map, and the walker version floor.
from ./s8cu_helpers import named
from ./audit_scan_utils import runtimeFamilySources
import std/[unittest, sequtils, macros, strutils, os, sets]
import nelli/symex
import nelli/smt/types
import nelli/smt/runtime
import nelli/smt/dsl_parser
import nelli/smt/canonicalize
import audit_scan_utils
from ./s8cu_helpers import pinFind

macro progOf(fn: typed): untyped =
  ## The `SymexProgram` `symexFind` would build for `fn`, so a test can read
  ## the raw `RawResult` (its `candidates` / `pathTaint`), which `symexFind`
  ## folds away.
  let parsed = parseEntryImpl(fn, "progOf",
    defaultSymexSettings().budget.maxInstantiationsPerProc)
  let b = parsed.bodyNimNode
  let p = parsed.paramsNimNode
  let pr = parsed.procsNimNode
  let u = parsed.userExnHierarchyNimNode
  let pe = parsed.parseErrorsNimNode
  result = quote do:
    SymexProgram(params: `p`, body: `b`, procs: `pr`,
                 userExnHierarchy: `u`, parseErrors: `pe`)

proc hasKind(errs: seq[SymexErrorInfo]; k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

proc show(r: RawResult): string =
  var ks: seq[string]
  for e in r.errors: ks.add $e.kind
  var cs: seq[string]
  for c in r.candidates: cs.add $c.status & ":" & $c.pathTaint
  $r.status & " errs=" & $ks & " cands=" & $cs

proc spuriousCandidate(r: RawResult): bool =
  ## The hit is filed as a CANDIDATE on a spurious-tainted path -- the
  ## placement S10's replay gate consumes -- rather than as a clean finding.
  r.candidates.len > 0 and r.candidates.allIt(scSpurious in it.pathTaint)

const anyRaise = SymexTarget(kind: stkRaisedExn, typeFilter: "")

const inlineOne = block:
  var s = defaultSymexSettings()
  s.budget.maxClosureInlineCount = 1
  s

const axiomOnly = block:
  ## RFC-0016 HRV-09b: a concrete length past `seqInlineThreshold` is
  ## unrolled under the default policy (the budget deposit); the axiom path
  ## these SUTs pin is reached only where the policy asks for it.
  var s = defaultSymexSettings()
  s.inlinePolicy = ipAlwaysAxiomatize
  s

# =============================================================================
# SUTs
# =============================================================================

# ---- HOF declines -------------------------------------------------------------

proc s7Filter(a: int) =
  ## A filter past `seqInlineThreshold`: `__hofFilterUnsupported`, a fresh seq
  ## that is NOT the filtered one (the predicate is never applied). Reality
  ## never keeps a negative element; the walk's stand-in can. RFC-0016 HRV-09:
  ## a symbolic length is unrolled now, so the SUT's seq has ten elements.
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let kept = xs.filter(proc(x: int): bool = x > 0)
  if kept.len > 0 and kept[0] < 0:
    symexTarget("s7_filter")

proc s7MapCapture(a: int; k: int) =
  ## Capturing map past `seqInlineThreshold`: `__hofMapUnsupported`
  ## (RFC-0016 HRV-09: ten concrete elements; a symbolic length is unrolled).
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let ys = xs.map(proc(x: int): int = x + k)
  if ys.len > 0 and ys[0] != xs[0] + k:
    symexTarget("s7_map_capture")

proc s7MapArray(a: int) =
  ## Capture-free map past `seqInlineThreshold`: the `mapArray` axiom path,
  ## whose function symbol no axiom ever constrains. Reality: ys[0] is even.
  ## (RFC-0016 HRV-09: ten concrete elements; a symbolic length is unrolled.)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let ys = xs.map(proc(x: int): int = x * 2)
  if ys.len > 0 and ys[0] == 3:
    symexTarget("s7_map_array")

# ---- closure descent ---------------------------------------------------------

proc s7InlineLive(x: int) =
  ## maxClosureInlineCount = 1: `g`'s body reaches `f` over the budget, so
  ## `f(y)` is a value the walk never computed.
  let g = proc(y: int): int =
    let f = proc(z: int): int = z + 1
    f(y) + 1
  let r = g(x)
  if r != x + 2:
    symexTarget("s7_inline_live")

# RFC-0005 S8cb: an untouched multi-axis result with no modelled zero is a
# fresh symbol per call (this was bool ordering until the walker modelled it).
type
  S7FreshKind = enum s7fkA, s7fkB
  S7FreshResult = object
    case k: S7FreshKind
    of s7fkB: b: int
    else: a: HashSet[seq[int]]
    case j: S7FreshKind
    of s7fkA: c: int
    of s7fkB: d: int

proc s7FreshResult(a: bool): S7FreshResult = discard a

proc s7UncertainLive(a, b: bool) =
  ## The closure body's only arm is spurious-tainted (a fresh symbol), so it
  ## is dropped from the ground axioms (`ceClosureBodyUncertain`): the call's
  ## result is free on that arm.
  let f = proc(p, q: bool): bool = s7FreshResult(p).k == s7fkB and q
  if f(a, b):
    symexTarget("s7_uncertain_live")

proc s7CloRaise(a: int) =
  ## A raise inside a closure body (DivByZeroDefect at a == 0) must reach the
  ## caller exactly as a named callee's does.
  let f = proc(x: int): int = 10 div x
  let y = f(a)
  if y == 12345:
    symexTarget("s7_clo_raise")

proc s7CloAlwaysRaise(a: int) =
  ## Every body path raises: no value-bearing exit. Reality never reaches
  ## the label.
  let f = proc(x: int): int =
    raise newException(ValueError, "no")
  let y = f(a)
  if y == 5:
    symexTarget("s7_clo_always_raise")

type S7Box = ref object
  v: int

proc s7CloHeap(p: S7Box) =
  ## Two applications of one closure with a heap write between them: the
  ## results differ in reality (`p.v` then `p.v + 1`).
  if p != nil and p.v < 1000 and p.v > -1000:
    let f = proc(x: int): int = p.v + x
    let a = f(0)
    p.v = p.v + 1
    let b = f(0)
    if a != b:
      symexTarget("s7_clo_heap")

proc s7Isolation(a, b: int) =
  ## The argument's division deposits its raise predicate BEFORE the
  ## closure body is descended; the body's own lowering must not wipe it.
  let f = proc(x: int): int = (if x > 0: 1 else: 2)
  let y = f(10 div b)
  if y == 12345:
    symexTarget("s7_isolation")

# ---- parseInt gate (a cross-path solver sink) ---------------------------------

proc s7ParseNeg(s: string) =
  ## `parseInt("-x")` raises ValueError in Nim.
  if s.len == 2 and s[0] == '-' and s[1] == 'x':
    discard parseInt(s)

proc s7ParseCross(s: string; b: bool) =
  ## The parseInt on the `b` arm must not constrain the other arm's `s`.
  if b:
    discard parseInt(s)
  else:
    if s.len == 2 and s[0] == '-' and s[1] == 'x':
      symexTarget("s7_parse_cross")

# ---- guards ------------------------------------------------------------------

proc s7CleanLive(a: int) =
  let f = proc(x: int): int = (if x > 0: 1 else: 2)
  if f(a) == 2:
    symexTarget("s7_clean_live")

proc s7CleanDead(a: int) =
  let f = proc(x: int): int = (if x > 0: 1 else: 2)
  if f(a) == 3:
    symexTarget("s7_clean_dead")

proc s7CleanTwice(a: int) =
  ## Two occurrences with EQUAL arguments must still agree (each occurrence's
  ## result is fully defined by its own ground axioms).
  let f = proc(x: int): int = (if x > 0: 1 else: 2)
  if f(a) != f(a):
    symexTarget("s7_clean_twice")

proc s7DivTen(x: int): int = 10 div x

proc s7NamedRaise(a: int) =
  ## Control for s7CloRaise: the same division through a named callee.
  let y = s7DivTen(a)
  if y == 12345:
    symexTarget("s7_named_raise")

# =============================================================================
# (a) classes
# =============================================================================

suite "RFC-0005 S7 (a) -- the closure/HOF kinds leave the ⊤ default":

  test "ceUnsupportedHof (closure never applied: raises and captures dropped) is dcSubstituted":
    check classOf(ceUnsupportedHof) == dcSubstituted

  test "ceClosureUnknownCallee (fixed-name stand-in, arguments never lowered) is dcSubstituted":
    check classOf(ceClosureUnknownCallee) == dcSubstituted

  test "ceClosureBodyUncertain (per-occurrence result free on the tainted arm) is dcFreshSymbol":
    check classOf(ceClosureBodyUncertain) == dcFreshSymbol

  test "ceClosureBodyDiverged (the caller continuation is made infeasible: a halt) is dcOmitted":
    check classOf(ceClosureBodyDiverged) == dcOmitted

  test "ceInlineBudgetExceeded stays dcSubstituted (S6a) and feExtractionFailed stay dcNoAnswer":
    check classOf(ceInlineBudgetExceeded) == dcSubstituted
    check classOf(feExtractionFailed) == dcNoAnswer

# =============================================================================
# (b) flips
# =============================================================================

suite "RFC-0005 S7 (b) -- value-substituting declines taint the path":

  test "RED (§5): a witness through __hofFilterUnsupported is a spurious candidate, never a clean hit":
    let r = runSymex(progOf(s7Filter), tLabel("s7_filter"), axiomOnly)
    checkpoint(show(r))
    check r.errors.hasKind(ceUnsupportedHof)
    check r.status != sxSat
    check r.spuriousCandidate

  test "a witness through __hofMapUnsupported is a spurious candidate":
    let r = runSymex(progOf(s7MapCapture), tLabel("s7_map_capture"), axiomOnly)
    checkpoint(show(r))
    check r.errors.hasKind(ceUnsupportedHof)
    check r.status != sxSat
    check r.spuriousCandidate

  test "the mapArray path records its decline and taints (was a clean false sxSat)":
    let r = runSymex(progOf(s7MapArray), tLabel("s7_map_array"), axiomOnly)
    checkpoint(show(r))
    check r.errors.hasKind(ceUnsupportedHof)
    check r.status != sxSat
    check r.spuriousCandidate

  test "an over-budget closure application taints the path (ceInlineBudgetExceeded)":
    let r = runSymex(progOf(s7InlineLive), tLabel("s7_inline_live"), inlineOne)
    checkpoint(show(r))
    check r.errors.hasKind(ceInlineBudgetExceeded)
    check r.status != sxSat
    check r.spuriousCandidate

  test "a dropped tainted closure arm taints the calling path (ceClosureBodyUncertain + descent join)":
    let r = runSymex(progOf(s7UncertainLive), tLabel("s7_uncertain_live"))
    checkpoint(show(r))
    check r.errors.hasKind(ceClosureBodyUncertain)
    check r.status != sxSat
    check r.spuriousCandidate

suite "RFC-0005 S7 (b) -- closure descent and cross-path sinks":

  test "a raise inside a closure body reaches the caller (was a false sxUnsat)":
    let r = runSymex(progOf(s7CloRaise), anyRaise)
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    check pinFind(s7CloRaise, anyRaise).status == r.status
    check r.status == sxRaised
    if r.status == sxRaised: check r.raisedTypeId == "DivByZeroDefect"

  test "a closure whose every path raises never reaches the label (was a false sxSat)":
    let r = runSymex(progOf(s7CloAlwaysRaise), tLabel("s7_clo_always_raise"))
    checkpoint(show(r))
    check r.status != sxSat
    check r.candidates.len == 0

  test "two applications of one closure are not correlated through a shared result term (was a false sxUnsat)":
    let r = runSymex(progOf(s7CloHeap), tLabel("s7_clo_heap"))
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    let p309 = pinFind(s7CloHeap, tLabel("s7_clo_heap"))
    check p309.status == r.status
    check p309.status == sxSat
    check r.candidates.len == 0

  test "a raise predicate deposited before a closure call survives the descent (was a false sxUnsat)":
    let r = runSymex(progOf(s7Isolation), tRaisedExn("DivByZeroDefect"))
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    check pinFind(s7Isolation, tRaisedExn("DivByZeroDefect")).status == r.status
    check r.status == sxRaised
    if r.status == sxRaised: check r.raisedTypeId == "DivByZeroDefect"

  test "parseInt(\"-x\") raises (the digits gate no longer prunes it globally)":
    let r = runSymex(progOf(s7ParseNeg), anyRaise)
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    check pinFind(s7ParseNeg, anyRaise).status == r.status
    check r.status == sxRaised
    if r.status == sxRaised: check r.raisedTypeId == "ValueError"

  test "a parseInt on one arm does not constrain a sibling arm (was a false sxUnsat)":
    let r = runSymex(progOf(s7ParseCross), tLabel("s7_parse_cross"))
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    let p336 = pinFind(s7ParseCross, tLabel("s7_parse_cross"))
    check p336.status == r.status
    check p336.status == sxSat
    check r.candidates.len == 0

# =============================================================================
# (c) guards
# =============================================================================

suite "RFC-0005 S7 (c) -- clean closures stay exact":

  test "a clean closure's reachable label is a clean sxSat":
    let r = runSymex(progOf(s7CleanLive), tLabel("s7_clean_live"))
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    let p351 = pinFind(s7CleanLive, tLabel("s7_clean_live"))
    check p351.status == r.status
    check p351.status == sxSat
    check r.candidates.len == 0

  test "a clean closure's dead label is sxUnsat":
    let r = runSymex(progOf(s7CleanDead), tLabel("s7_clean_dead"))
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    check pinFind(s7CleanDead, tLabel("s7_clean_dead")).status == r.status
    check r.status == sxUnsat

  test "two occurrences with equal arguments agree: the label is sxUnsat":
    let r = runSymex(progOf(s7CleanTwice), tLabel("s7_clean_twice"))
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    check pinFind(s7CleanTwice, tLabel("s7_clean_twice")).status == r.status
    check r.status == sxUnsat

  test "control: the named-callee twin of s7CloRaise is sxRaised":
    let r = runSymex(progOf(s7NamedRaise), anyRaise)
    checkpoint(show(r))
    # RFC-0016 K9d-12: the same SUT and target through the public entry,
    # pinned natively, agree with the raw verdict
    check pinFind(s7NamedRaise, anyRaise).status == r.status
    check r.status == sxRaised

# =============================================================================
# (d) the S9 safety precondition
# =============================================================================

suite "RFC-0005 S7 (d) -- S9 precondition: without the vetoes, no S7 SUT is a clean sxSat":
  ## `rfc0005RawStatus` is the status `decideVerdict` decided over the run's
  ## own pools (before replay). Through S8 that observable was the verdict
  ## WITHOUT the two blanket vetoes; S9 deleted them on the strength of this
  ## suite, and the run's own status is now the same thing.

  test "filter decline (__hofFilterUnsupported)":
    let r = runSymex(progOf(s7Filter), tLabel("s7_filter"), axiomOnly)
    checkpoint(show(r) & " raw=" & $rfc0005RawStatus)
    check r.status == sxUnknown
    check r.errors.named(ceUnsupportedHof)
    check rfc0005RawStatus != sxSat

  test "capturing map decline (__hofMapUnsupported)":
    let r = runSymex(progOf(s7MapCapture), tLabel("s7_map_capture"), axiomOnly)
    checkpoint(show(r) & " raw=" & $rfc0005RawStatus)
    check rfc0005RawStatus != sxSat

  test "mapArray decline":
    let r = runSymex(progOf(s7MapArray), tLabel("s7_map_array"), axiomOnly)
    checkpoint(show(r) & " raw=" & $rfc0005RawStatus)
    check rfc0005RawStatus != sxSat

  test "inline-budget decline (ceInlineBudgetExceeded)":
    let r = runSymex(progOf(s7InlineLive), tLabel("s7_inline_live"), inlineOne)
    checkpoint(show(r) & " raw=" & $rfc0005RawStatus)
    check rfc0005RawStatus != sxSat

  test "dropped tainted arm (ceClosureBodyUncertain)":
    let r = runSymex(progOf(s7UncertainLive), tLabel("s7_uncertain_live"))
    checkpoint(show(r) & " raw=" & $rfc0005RawStatus)
    check rfc0005RawStatus != sxSat

  test "diverged body (ceClosureBodyDiverged)":
    let r = runSymex(progOf(s7CloAlwaysRaise), tLabel("s7_clo_always_raise"))
    checkpoint(show(r) & " raw=" & $rfc0005RawStatus)
    check rfc0005RawStatus != sxSat

  test "control: a clean closure's reachable label IS a clean sxSat (the observable is live)":
    let r = runSymex(progOf(s7CleanLive), tLabel("s7_clean_live"))
    checkpoint(show(r) & " raw=" & $rfc0005RawStatus)
    check rfc0005RawStatus == sxSat

# =============================================================================
# (e) structural
# =============================================================================

const smtDir = currentSourcePath.parentDir() / ".." / "src" / "nelli" / "smt"

proc runtimeFiles(): seq[string] =
  ## The runtime family (RFC-0016 INT-34 B6a: `degrade` and `closureDegrade`,
  ## the closure sink's two writers, moved to `walk_ctx.nim`, outside the
  ## `runtime*.nim` glob).
  for (_, path) in runtimeFamilySources(): result.add path

proc routineName(line: string): string =
  for kw in ["proc ", "template ", "func ", "iterator ", "macro ", "method "]:
    if line.startsWith(kw):
      var i = kw.len
      var name = ""
      while i < line.len and (line[i].isAlphaNumeric or line[i] == '_'):
        name.add line[i]
        inc i
      return name
  ""

proc codeLines(path: string): seq[tuple[routine, line: string]] =
  ## Non-comment lines of `path`, tagged with their enclosing top-level
  ## routine.
  var routine = "<top-level>"
  for raw in readFile(path).splitLines():
    let r = routineName(raw)
    if r.len > 0: routine = r
    let t = raw.strip()
    if t.len == 0 or isCommentLine(t): continue
    result.add (routine, t)

proc routineBody(path, name: string): seq[string] =
  for (r, t) in codeLines(path):
    if r == name: result.add t

suite "RFC-0005 S7 (e) -- structural: sinks, funnel, drain map":

  test "the solver-sink drain list in trySolve is exactly the audited set (§2.4, pinned against the code)":
    ## §2.4 tabled seven sinks; the code has fewer. Two rows name ONE pool
    ## (the "closure ground axioms" row and `currentClosureCallAxioms`), and
    ## S7 deleted the parseInt digits-gate pool. What trySolve asserts is the
    ## path's own `pc` / `defectSurvivorPc` plus two global pools:
    ##   currentClosureCallAxioms -- minted only from `taint == {}` body arms;
    ##       each mentions only its own occurrence's fresh result (definitional)
    ##   stripDecompConds         -- definitional over per-occurrence fresh
    ##       strings (unique decomposition): admits every channel.
    ##   cardConds                -- RFC-0005 S8f `containerCardConds`: each
    ##       table's/set's size >= its distinct present key terms, true of
    ##       every real table for any term values (prunes no real input).
    ## The call cache (admits `taint == {}` only) and the fresh `Path` roots
    ## are sinks outside trySolve, pinned below.
    ##
    ## RFC-0005 S8k moved the list into `pathRoots`, which `trySolve` and the
    ## loop-iteration feasibility check (`loopArmInfeasible`) both assert, so
    ## the audit reads `pathRoots` and pins that neither caller drains
    ## anything of its own.
    ##
    ## RFC-0005 S8n split the run-wide pools into `globalRoots`, which
    ## `pathRoots` adds after the path's own facts (and the concolic scratch
    ## solves assert too); the audit reads both, in that order.
    ##
    ## RFC-0005 S8ag adds one, last: `indexSplitRoots`, the axioms (and chain
    ## facts) of each one-character `str.indexof` split the query reaches --
    ## definitional over the split's own fresh constants. `globalRoots` takes
    ## the rest of the query to find them, and `loopArmInfeasible`'s arm
    ## joins it through `pathRoots`' `extra`.
    ##
    ## RFC-0005 S8as added `globalEntryFacts`: the type facts of a global's
    ## entry value, a fresh `__glEntry_<name>` symbol per run (`entryValueOf`).
    ## Each mentions only its own symbol and holds for every value of the
    ## type, so it is definitional and prunes no real input.
    ## RFC-0005 S8bj adds `regexRecDefConds`, after `stripDecompConds`: each
    ## is `r == regexReplaceRec(s, ..)` for one replace occurrence's own
    ## fresh value `r` -- definitional, admits every channel. `checkCapped`
    ## first tries the query without them (a weaker query: its UNSAT holds).
    ##
    ## RFC-0005 S8bt adds `regexRecFactConds`, after `regexRecDefConds`: the
    ## facts of those values (`regex_parser.replaceLemmas`), each over one
    ## occurrence's own `r` and fresh Ints, true of every receiver.
    ##
    ## RFC-0016 INT-82 adds `refProvenanceRoots`, last: for each `Ref` term
    ## the query reaches, that an allocation of the run is no object of the
    ## entry state. True of every real execution (the entry state predates
    ## the walk), so it prunes no real input.
    ##
    ## RFC-0016 HRV-09f adds `hofFilterRoots`, last: each symbolic
    ## `filter`'s definitional lemmas of its count and kept index, at the
    ## terms the query names. Each is true of the recursive definitions at
    ## every argument, so it prunes no real input.
    ##
    ## RFC-0016 HRV-73d adds `hexLenRoots`, last: `len(t) == 2 * len(s)`
    ## for each `t = toHex(s)` fold the query reaches, true of the fold's
    ## definition at every `s`, so it prunes no real input.
    ##
    ## RFC-0016 INT-34 B5: the four routines moved, whole, to `walk_solve.nim`.
    let solveSrc = smtDir / "walk_solve.nim"
    var drained: seq[string]
    for routine in ["pathRoots", "globalRoots"]:
      for t in routineBody(solveSrc, routine):
        if t.startsWith("for c in ") and t.endsWith(":"):
          drained.add t["for c in ".len ..< t.len - 1]
    check drained == @["path.pc", "path.defectSurvivorPc",
                       "currentClosureCallAxioms", "globalEntryFacts",
                       "stripDecompConds", "regexRecDefConds",
                       "regexRecFactConds", "cardConds",
                       "indexSplitRoots(currentContext(), reach)",
                       "refProvenanceRoots(currentContext(), reach)",
                       "hofFilterRoots(currentContext(), reach)",
                       "hexLenRoots(currentContext(), reach)"]
    check "roots.add globalRoots(roots)" in
      routineBody(solveSrc, "pathRoots")
    for caller in ["trySolve", "loopArmInfeasible"]:
      var callsRoots = false
      for t in routineBody(solveSrc, caller):
        check not (t.startsWith("for c in ") and t.endsWith(":"))
        if "pathRoots(path" in t: callsRoots = true
      check callsRoots

  test "the parseInt digits-gate pool is gone from the source":
    for f in runtimeFiles():
      for (r, t) in codeLines(f):
        check "parseIntGate" notin t

  test "the call cache admits only a clean callee path":
    var gated = false
    # RFC-0005 S8ax: the statement dispatcher is `walkStmt`; `walk` is the
    # capture-cell sync wrapper around it. RFC-0005 batch 6: its `isCall`
    # arm is `walkCallArm`, which `walkStmt` calls.
    check "walkCallArm(stmt, paths, w)" in
      routineBody(smtDir / "runtime.nim", "walkStmt").join("\n")
    for t in routineBody(smtDir / "runtime.nim", "walkCallArm"):
      if "cp.taint != {}" in t: gated = true  # RFC-0005 S8ax: every exit
    check gated

  test "the closure descent root is clean and the only fresh Path root in applyClosureGround":
    let body = routineBody(smtDir / "runtime.nim", "applyClosureGround")
    var roots = 0
    for t in body:
      if "Path(pc:" in t: inc roots
    check roots == 1
    check body.anyIt("taint: {}," in it)

  test "closure / HOF declines record ONLY through closureDegrade (the closure sink never bypasses the path)":
    var sinkWrites, syncCalls: seq[string]
    var degradeSites = 0
    var dsClosureSites: seq[string]
    for f in runtimeFiles():
      for (r, t) in codeLines(f):
        if "currentClosureCallErrors.add" in t: sinkWrites.add r
        if "syncClosureCallError(" in t and not t.startsWith("proc "):
          syncCalls.add r
        if t.startsWith("closureDegrade("): inc degradeSites
        if "dsClosure)" in t: dsClosureSites.add r
    check sinkWrites == @["degrade", "closureDegrade"]
    check syncCalls == @["closureDegrade"]
    check dsClosureSites == @["rfc0005S1CarrierProbe"]
    ## unresolved callee x2, raw-wrap fallback, no-walk and over-budget
    ## guards, uncertain arm, zero-default havoc, HOF filter / capturing map /
    ## mapArray / fold; RFC-0005 S9 adds the two by-reference capture sites
    ## (applied out of frame, body writes a capture). RFC-0005 S8bh adds the
    ## six declines of a closure call's `var`/`addr` effects (an actual the
    ## body reaches outside its formals, as a capture or otherwise; an
    ## escaping `addr` pointer; more than two actuals on one location; no
    ## specialised body for an aliased pair; a var actual naming no
    ## variable). RFC-0005 S8bs adds the decline of a capture whose address
    ## is taken (a cell the body may also reach through the pointer);
    ## RFC-0005 S8bu replaces it with the decline of an actual the closure
    ## descent cannot bind to such a cell (`bindVarLocs`). RFC-0016 INT-65
    ## splits the unresolved-callee site: a call through the nil proc value
    ## declines `ceUnsupportedHof` on its own site (natively a SIGSEGV).
    ## RFC-0016 HRV-09 adds `applyClosureGuarded`'s by-reference write site;
    ## HRV-09b its heap-epoch havoc site (not guardable per element).
    ## RFC-0016 HRV-79c adds the closure-returning closure whose value exits
    ## return different closures (`ceUnsupportedHof`). RFC-0016 HRV-79e
    ## makes that value a guarded choice and adds its two sites: a call
    ## through a choice before the receiving statement forked on it, and
    ## `applyClosureGround` met by one (both `ceUnsupportedHof`).
    ## RFC-0016 HRV-09g removes the moved-epoch site of `applyClosureGuarded` (guarded per element now): 26 -> 25.
    ## RFC-0016 HRV-09i adds the havocked symbolic `map` site in `lowerHofSymbolic` (`feOpaqueEffectHavoc`: the
    ## havoc is lifted per index and a hit through it is replayed): 25 -> 26.
    check degradeSites == 26

  test "every closure-sink site's kind is a classified S7 kind, never a ⊤ default":
    for f in runtimeFiles():
      for (r, t) in codeLines(f):
        if t.startsWith("closureDegrade("):
          checkpoint(t)
          let k = t["closureDegrade(".len ..< t.find(',')]
          check k in ["ceClosureUnknownCallee", "feUnsupportedOp",
                      "ceInlineBudgetExceeded", "ceClosureBodyUncertain",
                      "feUnsupportedOpHavoc", "ceUnsupportedHof",
                      "ceCaptureByRefUnmodelled",   # RFC-0005 S9
                      "feOpaqueEffectHavoc"]   # RFC-0016 HRV-09i (dcFreshSymbol, replayed)

  test "the closure result is a fresh constant per occurrence, not the funcSym application":
    let body = routineBody(smtDir / "runtime.nim", "applyClosureGround")
    check body.anyIt("Z3_mk_fresh_const(ctx.raw, \"__closureRet\"," in it)
    check not body.anyIt("Z3_mk_app(" in it)

  test "the closure frame's escaped raises are captured before popFrame":
    let body = routineBody(smtDir / "runtime.nim", "applyClosureGround")
    var capIdx, popIdx = -1
    for i, t in body:
      if t == "let escapedRaises = w.frame.exits.escaped.contents": capIdx = i
      if t == "popFrame(w)": popIdx = i
    check capIdx >= 0 and popIdx == capIdx + 1

  test "every error sink runSymexImpl drains feeds a run-coordinate operand (no sink escapes both channels)":
    ## The path channel is the funnels' token; the run channel is derived
    ## here. Every drained sink lands in `exnWarnings` or `closureErrs`, and
    ## `runTaint` is derived from those plus the parse-time errors (RFC-0005
    ## S9: reach-joined, `parseErrs`). The one
    ## sink outside it is `extractionErrors`: recorded on the SAT branch
    ## after the verdict (witness extraction) -- S10's replay gate owns it.
    let body = routineBody(smtDir / "runtime.nim", "runSymexImpl")
    var targets: seq[string]
    for t in body:
      for helper in ["drainSinkUnion(", "drainDedupedByMsg("]:
        if t.startsWith(helper):
          targets.add t[helper.len ..< t.find(',')]
    check targets.len >= 9
    for x in targets: check x in ["exnWarnings", "closureErrs"]
    # The run drain (`drainRunTaint`, shared with the concolic flip entry)
    # is handed all three sinks.
    let rt = body.filterIt(it.startsWith("drainRunTaint(w, "))
    check rt.len == 1
    check rt == @["drainRunTaint(w, [exnWarnings, parseErrs, closureErrs])"]
    check body.anyIt("let parseErrs = reachJoinParseErrors(prog.parseErrors, exnWarnings)" in it)

suite "RFC-0005 S7 -- walker version pin":

  test "walker version floor >= 146 (S7 closure / HOF path taint, cross-path sinks)":
    check parseInt(symexWalkerVersion) >= 146
