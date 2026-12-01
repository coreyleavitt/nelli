## RFC-0005 (soundness channels) slice S4 -- classify the `allocDegrade`
## funnel (§5 row S4, §3.1's substitution rule, §3.2's split discipline).
## The FIRST verdict-changing slice: walker 141 -> 142.
##
## What the site-by-site audit found (every row is pinned in suite (a)):
## the funnel's NAME does not decide the class. Of the kinds `allocDegrade`
## (with its `degradeAlloc` pairing helper and `runtime_heap.nim`'s
## `heapArmDegrade` wrapper) records, most arms FORCE a value or DROP
## behaviour rather than havoc:
##   - `allocateSym`'s Table/HashSet placeholders assert `size == 0`;
##   - its `itUninterp` placeholders (`heUnsupportedOwnership`,
##     `feUnsupportedParamType`, `feUnsupportedWitnessType`) are a 2-valued
##     `svBool` keyed on the allocation's OWN name -- a sort lie, shared by
##     repeat allocations;
##   - `rawAnyAstOf`'s compound-leaf filler is a concrete BV64 `0` that heap
##     stores and closure args consume as a value (`dcSubstituted`);
##   - `walkHeapArm`'s decline arms (`heUnresolvedRef`'s non-ref-SymVal
##     reads/writes, `heRefVariantUnsupported`'s multi-variant field
##     read/write -- retired by RFC-0005 S8l) bind a placeholder WITHOUT the
##     NilAccessDefect fork, or drop the write outright;
##   - `feUnsupportedOp` / `feUnsupportedExprKind` / `weInternalWalkerFault`
##     span several classes or are never an approximation at all.
## Exactly ONE arm substitutes a fresh unconstrained symbol:
## `liftHeapValue`'s unsupported-pointee read (a `string`/`seq`/... field
## through a `ref`, AFTER the nil fork). It shared `heUnresolvedRef` with
## four substituting heap sites and a run-aborting boundary arm, so §3.2's
## split discipline applies: tail-append ONE sibling for the minority
## funnel -- `heUnsupportedPointeeRead`, `dcFreshSymbol` -- and keep
## `heUnresolvedRef` (⊤) for the rest.
##
## §2.1's introduction invariant ("a dcFreshSymbol site's symbol carries no
## constraints at introduction") was VIOLATED by that very site before this
## slice: it named every occurrence `__liftHeapValueUnsupported`, so two
## reads of two different cells were ONE Z3 constant. Under ⊤ that was
## harmless; the moment the class became `dcFreshSymbol` it proved
## `a.s != b.s` unreachable -- a false `sxUnsat`, observed RED here before
## the site moved onto `degradeAlloc` + `freshDegradeName` (suite (c)).
##
## Flip audit (§4.3): the flipped pins are rewritten through
## `checkUnsatOverTaintOnly` (exported from `types.nim` by this slice) in the
## slice that flipped them -- S0's pin 1 and S3's family-2b F1.
import std/[unittest, strutils, os, tables]
import nelli/symex
import nelli/smt/types
import nelli/smt/runtime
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
    if e.severity == sevError: result.add e.kind

# ---- SUTs (module scope so the macro resolves them via getImpl) -------------

type
  S4Str = object
    ## RFC-0005 S8at: an object with a `seq[(int, int)]` part, which no
    ## heap cell holds (a seq of tuples is backed nowhere, a stated
    ## decline). The by-value case object this was (S8ar) is a cell
    ## value since S8at. RFC-0005 S8bc: a seq of tuples is backed now, so
    ## the part was a `seq[seq[int]]`. RFC-0016 S8cp-r: walker 400 backs a
    ## seq of seqs, so the part is a `seq[Table[int, int]]` (the shared
    ## unbacked carrier).
    x: string
    ys: seq[CountTable[int]]  # RFC-0016 S8cp-r: a seq of tables, the shared unbacked carrier (a seq of seqs is backed since walker 400)
  S4Node = ref object
    ## RFC-0005 S8ap: `s` was a `string`, which the logical heap now models
    ## (a string field read is the heap select itself). A `distinct string`
    ## is still a pointee kind `liftHeapValue` havocs, so this suite stays
    ## on the `heUnsupportedPointeeRead` fresh-symbol site with the same
    ## string-valued reasoning (the reads convert with `string(...)`).
    s: S4Str

  S4KindA = enum s4KindA1, s4KindA2
  S4KindB = enum s4KindB1, s4KindB2
  S4MultiObj = object
    case kindA: S4KindA
    of s4KindA1: a1: int
    of s4KindA2: a2: int
    case kindB: S4KindB
    of s4KindB1: b1: int
    of s4KindB2: b2: int

## The exhibit shape (S0 pin 1's twin): a string field read through a `ref`
## is the only degrade; the target is a value-independent contradiction over
## a clean `int`.
var s4Sink: string
  ## RFC-0016 INT-86/INT-92: a read whose value nothing uses is not loaded
  ## (`discard p.s`, or `let s = p.s` only discarded, walks nothing), so the
  ## read stores a part of the value here to stay a live dereference.

proc s4DeadFreshSymbol(p: S4Node, n: int) =
  if p != nil:
    s4Sink = p.s.x
  if n == 5 and n == 6:
    symexTarget("s4_dead_fresh_symbol")

## The degraded value itself feeds the (unreachable) target: the fresh symbol
## ranges over EVERY string, and still no string equals both literals. Bound
## ONCE (`let v = p.s`): each deref is its OWN fresh symbol (the introduction
## invariant, suite (c)), so `p.s == "abc" and p.s == "xyz"` -- two reads --
## is satisfiable in the model (two independent symbols) and correctly stays a
## spurious candidate (sxUnknown), not an UNSAT: over-approximation may cost
## precision, never soundness.
proc s4DeadThroughValue(p: S4Node) =
  if p != nil:
    let v = p.s.x
    if v == "abc" and v == "xyz":
      symexTarget("s4_dead_through_value")

## The two-read spelling of the same contradiction: a spurious candidate.
proc s4TwoReadsSpurious(p: S4Node) =
  if p != nil:
    if p.s.x == "abc" and p.s.x == "xyz":
      symexTarget("s4_two_reads_spurious")

## Reachable ONLY through the degraded read: a candidate, never a clean win.
proc s4LiveThroughValue(p: S4Node) =
  if p != nil:
    if p.s.x == "hello":
      symexTarget("s4_live_through_value")

## §2.1's introduction invariant: two DIFFERENT cells are independent in
## reality, so `a.s != b.s` is reachable. A shared placeholder name made the
## two reads one Z3 constant and proved this unreachable (false sxUnsat).
proc s4TwoCells(a, b: S4Node) =
  if a != nil and b != nil:
    if a.s.x != b.s.x:
      symexTarget("s4_two_cells")

## Same invariant, repeat hits of the site across loop iterations.
proc s4TwoCellsLoop(a, b: S4Node) =
  if a != nil and b != nil:
    var first = ""
    var differ = false
    for i in 0 .. 1:
      let cur = if i == 0: a.s.x else: b.s.x
      if i == 0: first = cur
      elif cur != first: differ = true
    if differ:
      symexTarget("s4_two_cells_loop")

## Must-NOT-promote: the `heRefVariantUnsupported` heap arm (reaches
## `allocDegrade` through `heapArmDegrade`) skipped the nil-deref fork, so it
## stayed ⊤ and an unreachable target through it stayed sxUnknown. RFC-0005
## S8l retired that arm (the multi-variant field is modelled); see the test.
proc s4MultiVariantDead(p: ref S4MultiObj, n: int) =
  if p != nil:
    discard p.a1
  if n == 5 and n == 6:
    symexTarget("s4_multivariant_dead")

# =============================================================================
# Oracles -- the same facts executed for real (house rule)
# =============================================================================

suite "RFC-0005 S4 -- oracles":

  test "oracle: n == 5 and n == 6 is a genuine contradiction":
    for n in [0, 5, 6, -1]:
      check not (n == 5 and n == 6)

  test "oracle: no string equals both \"abc\" and \"xyz\"":
    for s in ["abc", "xyz", "", "hello"]:
      check not (s == "abc" and s == "xyz")

  test "oracle: two distinct cells CAN hold different strings (the two-cells target is reachable)":
    let a = S4Node(s: S4Str(x: "x"))
    let b = S4Node(s: S4Str(x: "y"))
    check a.s.x != b.s.x

# =============================================================================
# (a) the classification rows S4 wrote (types.nim `classOf`, rows marked S4)
# =============================================================================

suite "RFC-0005 S4 (a) -- the allocDegrade funnel's classOf rows":

  test "heUnsupportedPointeeRead is dcFreshSymbol: {scSpurious} on the path AND the run":
    check classOf(heUnsupportedPointeeRead) == dcFreshSymbol
    check channels(heUnsupportedPointeeRead).path == {scSpurious}
    check channels(heUnsupportedPointeeRead).run == {scSpurious}

  test "seUnsupportedCompoundSortLeaf is dcSubstituted (a concrete BV64 0 filler consumed as a value)":
    check classOf(seUnsupportedCompoundSortLeaf) == dcSubstituted

  test "every other kind the funnel records is audited ⊤ -- never promoted by S4":
    # RFC-0005 S8m: `heRefVariantUnsupported` retired (no producer since S8l).
    for k in [heUnresolvedRef, heUnsupportedOwnership,
              seUnsupportedTableKeyType, seUnsupportedTableValType,
              seUnsupportedSetCharInterop, feUnsupportedParamType,
              feUnsupportedWitnessType, feUnsupportedExprKind,
              weInternalWalkerFault]:
      checkpoint($k)
      check classOf(k) == dcNoAnswer
      check scIncomplete in runTaint(classOf(k))
    # RFC-0005 S6b classified `feUnsupportedOp` (still ⊤ on both coordinates:
    # dcSubstituted) and moved this funnel's one fresh-symbol emission (the
    # uninterpreted-ref merge) to `feUnsupportedOpHavoc`.
    check classOf(feUnsupportedOp) == dcSubstituted
    check scIncomplete in runTaint(classOf(feUnsupportedOp))
    check classOf(feUnsupportedOpHavoc) == dcFreshSymbol

  test "the split is a TAIL append (ordinal stability, §3.2)":
    ## RFC-0005 S5 tail-appended `seRuneDecodeSymbolic` after this kind; the
    ## pin is the ordinal adjacency, not `.high`, so later splits keep it.
    check ord(heUnsupportedPointeeRead) == ord(beSolverUndef) + 1
    check ord(seRuneDecodeSymbolic) == ord(heUnsupportedPointeeRead) + 1

# =============================================================================
# (b) the flip: an over-taint-only run that proves the target unreachable
# =============================================================================

suite "RFC-0005 S4 (b) -- over-taint-only UNSAT (§0.3's recovered capability)":

  test "the exhibit shape flips sxUnknown -> sxUnsat, over-taint-only by checkUnsatOverTaintOnly":
    let r = pinFind(s4DeadFreshSymbol, tLabel("s4_dead_fresh_symbol"))
    checkpoint($kindNames(r.errors))
    checkUnsatOverTaintOnly(r)
    check sevErrorKinds(r.errors) == @[heUnsupportedPointeeRead]

  test "a contradiction THROUGH the fresh value is still sxUnsat (the symbol is free, not pinned)":
    let r = pinFind(s4DeadThroughValue, tLabel("s4_dead_through_value"))
    checkpoint($kindNames(r.errors))
    checkUnsatOverTaintOnly(r)
    check sevErrorKinds(r.errors) == @[heUnsupportedPointeeRead]

  test "two reads of one cell are two fresh symbols: the contradiction is a spurious candidate -> sxUnknown, never sxUnsat":
    let r = pinFind(s4TwoReadsSpurious, tLabel("s4_two_reads_spurious"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnknown
    check r.errors.hasKind(heUnsupportedPointeeRead)

  test "a target reachable ONLY through the fresh value is a candidate: sxUnknown, never sxSat or sxUnsat (§2.3 rule 4)":
    let r = pinFind(s4LiveThroughValue, tLabel("s4_live_through_value"))
    checkpoint($kindNames(r.errors))
    check r.status == sxUnknown
    check r.errors.hasKind(heUnsupportedPointeeRead)

# =============================================================================
# (c) §2.1's introduction invariant for heUnsupportedPointeeRead
# =============================================================================

suite "RFC-0005 S4 (c) -- introduction invariant: the fresh symbol carries no constraint":

  test "two cells' reads are independent symbols -- never sxUnsat (RED before freshDegradeName)":
    let r = pinFind(s4TwoCells, tLabel("s4_two_cells"))
    checkpoint($kindNames(r.errors))
    check r.status != sxUnsat
    check r.status == sxUnknown           ## a candidate (rule 4) until S10's replay
    check r.errors.hasKind(heUnsupportedPointeeRead)

  test "repeat hits of the site across loop iterations are independent -- never sxUnsat":
    let r = pinFind(s4TwoCellsLoop, tLabel("s4_two_cells_loop"))
    checkpoint($kindNames(r.errors))
    check r.status != sxUnsat

  test "structural: the site allocates through degradeAlloc (freshDegradeName), never a fixed name":
    ## The sites live in `heap_model.nim` since D3c-6; the scan reads the
    ## whole runtime family (tests/audit_scan_utils.nim) so the next move of
    ## them does not break it.
    var familySrc = ""
    for (label, path) in runtimeFamilySources():
      familySrc.add readFile(path)
      familySrc.add "\n"
    var emitting: seq[string]
    for raw in familySrc.splitLines():
      let t = raw.strip()
      if t.len == 0 or isCommentLine(t): continue
      if "heUnsupportedPointeeRead" in t: emitting.add t
    checkpoint($emitting)
    # RFC-0005 S8ar: two read sites (`liftHeapValue`'s distinct-over-composite
    # arm and its `else` arm), each a `degradeAlloc` with a fresh name, and
    # `heapCellStore`'s stand-in store, which allocates no symbol of the type
    # (its cell gets a `Z3_mk_fresh_const` of the stand-in sort).
    check emitting.len == 3
    var reads, stores = 0
    for t in emitting:
      if t.startsWith("degradeAlloc("): inc reads
      elif t.startsWith("allocDegrade("): inc stores
    check reads == 2
    check stores == 1
    check "__liftHeapValueUnsupported\", freshLiftPc" notin familySrc

  test "IR level: the tainted path carries exactly {scSpurious}; unreachable is sxUnsat":
    # RFC-0005 S8ap: a `ref string` pointee is modelled now (the read is the
    # heap select); a `ref` to a distinct string still havocs here.
    # RFC-0005 S8ar: a distinct over a scalar base is a cell value now.
    # RFC-0005 S8at: so is a by-value case object (S8ar's part here) and a
    # distinct over a composite base. A tuple holding a seq of tuples still
    # havocs (its stand-in cell, `heapStandInTy`): no Z3 array backs a
    # tuple element.
    # RFC-0005 S8bc: a seq of tuples is backed (leaf-split) now; a seq of
    # seqs is the stand-in. RFC-0016 S8cp-r: walker 400 backs a seq of
    # seqs too; a seq of tables (the shared unbacked carrier) is the
    # stand-in. RFC-0016 HRV-85d backs a seq of ordered tables, so the
    # carrier is a seq of count tables, the shared unbacked carrier.
    let partTy = tSeq(tTable(tInt(), tInt(), tfCount))
    let dTy = tTuple(@[tInt(), partTy], @["n", "c"], objectName = "S4IrBox")
    let pRef = tRef(dTy)
    let params = @[IRParam(name: "p", ty: pRef)]
    # Guarded `p != nil` so `nilDerefFork` short-circuits (a NilAccessDefect
    # sxRaised would otherwise win the label target's precedence).
    let body = mkBlock(@[mkIf(@[mkBranch(
      mkBinop(bNe, mkVar("p"), mkNil(pRef)),
      mkBlock(@[mkDeref("v", mkVar("p"), dTy), mkTargetLabel("hit")]))])])
    let prog = SymexProgram(params: params, body: body)
    let hit = runSymex(prog, SymexTarget(kind: stkLabel, label: "hit"))
    checkpoint($kindNames(hit.errors))
    check hit.status == sxUnknown
    check hit.candidates.len == 1
    check hit.candidates[0].pathTaint == {scSpurious}
    check hit.errors.hasKind(heUnsupportedPointeeRead)
    let nowhere = runSymex(prog, SymexTarget(kind: stkLabel, label: "nowhere"))
    checkpoint($kindNames(nowhere.errors))
    check nowhere.status == sxUnsat
    check nowhere.candidates.len == 0

# =============================================================================
# (d) must-NOT-promote: the funnel's ⊤ siblings keep blocking sxUnsat
# =============================================================================

suite "RFC-0005 S4 (d) -- the funnel's substituting arms stay ⊤":

  test "a multi-variant field read through a ref is modelled since RFC-0005 S8l (was heRefVariantUnsupported, sxUnknown)":
    # RFC-0005 S8l (walker 159) re-pin: the substituting arm this pinned is
    # gone (`p.a1` through an inline `ref` multi-variant is modelled per
    # axis), so the SUT's own FieldDefect -- `a1` read while `kindA` is
    # `s4KindA2`, which real Nim raises -- is the verdict, and it carries no
    # taint.
    let r = pinFind(s4MultiVariantDead, tLabel("s4_multivariant_dead"))
    checkpoint($kindNames(r.errors))
    check r.status == sxRaised
    check "FieldDefect" in r.raisedTypeId
    check not r.errors.hasKind(weInternalWalkerFault)   # S8m: heRefVariantUnsupported retired

  test "checkUnsatOverTaintOnly rejects an sxUnknown result":
    let r = SymexResult[int](status: sxUnknown,
      errors: @[SymexErrorInfo(kind: heUnsupportedPointeeRead,
                               severity: sevError, msg: "m")])
    expect AssertionDefect:
      checkUnsatOverTaintOnly(r)

  test "checkUnsatOverTaintOnly rejects an sxUnsat carrying an under-approximating kind":
    let r = SymexResult[int](status: sxUnsat,
      errors: @[SymexErrorInfo(kind: heUnresolvedRef, severity: sevError,
                               msg: "m")])
    expect AssertionDefect:
      checkUnsatOverTaintOnly(r)

  test "checkUnsatOverTaintOnly ignores warnings/hints (the §2.2 severity rule)":
    let r = SymexResult[int](status: sxUnsat,
      errors: @[SymexErrorInfo(kind: beBudgetExhausted, severity: sevWarning,
                               msg: "m")])
    checkUnsatOverTaintOnly(r)

suite "RFC-0005 S4 -- walker version pin":

  test "walker version floor >= 142 (S4 classifies the allocDegrade funnel)":
    check parseInt(symexWalkerVersion) >= 142
