## RFC-chapulin-hardening TOT-1 — table-driven §0-invariant regression corpus
## (§Totality harness & integration exit).
##
## §0's totality invariant ("the walker/macro layer never crashes, never
## macro-`error()`s at compile time, and never reports a false `sxSat`/
## `sxRaised` with empty `errors`; any unmodeled construct degrades to a
## CLASSIFIED `sxUnknown`") is otherwise only *asserted* in the RFC prose, not
## *built* into CI — a one-time grep audit at slice-close time catches no
## future regression. This file is the permanent backstop: a FIXED,
## hand-authored table of constructs that are CURRENTLY genuinely unmodeled
## (verified empirically, 2026-07-25, both backends), each covering one of
## the three open §0 surfaces named by the RFC:
##
##   1. Parser catch-all         (CR-2a, `dsl_parser.nim` `parseExpr`)
##   2. Type/witness classifier  (CR-2b `dsl_typebridge.nim` param types;
##      catch-all                 CR-2c `symex.nim` `emitTyAndReader` witness
##                                 shapes — reuses CR-2b's degrade pipeline)
##   3. Internal-fault /          (SND-1 statement taint, SND-1b closure-body
##      uncertain-taint            taint, CR-1c last-resort walker catch)
##
## Every corpus item is asserted NEVER to be a false `sxSat`/`sxUnsat` (the
## §0 soundness half) and, wherever the engine exposes a classified degrade
## KIND, that the classification is actually present (not a silent
## empty-`errors` `sxUnknown`) — mirroring the strong-form assertions in the
## individual CR-2a/b/c, SND-1/1b, and CR-1c slice tests this file mines its
## repros from. This is intentionally NOT independent test authorship: each
## item is a proven-still-degrading construct lifted from a landed slice
## test, so a regression in the underlying fix trips THIS file too (the DoD:
## "a deliberately-reintroduced regression makes it fail").
##
## ## Historical RFC repros EXCLUDED as now-modeled (verified empirically)
##
## The RFC's own repro list (`docs/rfc/0001-chapulin-hardening.md` L672-675) names
## several constructs that no longer degrade — they were the RED repros for
## fixes that have since LANDED and now return REAL verdicts, so locking a
## `sxUnknown` assertion on them would be testing the WRONG thing (and would
## silently stop being a backstop for anything):
##   * bitwise-on-`svInt` (was CR-1a's repro) — now correctly modeled.
##   * tail-return-of-local (was CR-1b's repro) — now correctly modeled.
##   * `&=` on a string LHS (was SND-1's original repro) — Phase 16 M4 models
##     it as `iekStrConcat` (`s := s & x`); see `tsymex_snd1_uncertain_taint.nim`
##     SUT 1 (`concatMutate`), which flipped RED->real-`sxSat` at M4. Reused
##     `/=` (float div-assign) here instead — M4 does not touch it, so it is
##     still a genuine bare Class-B `mkUnsupported` drop.
##   * an `if`-EXPRESSION nested as a sub-expression (an earlier CR-2a repro)
##     — RFC M5 (walker v51) added an `nnkIfExpr` arm to `parseExpr`; both
##     `if`-expr shapes now resolve to real verdicts (see
##     `tsymex_CR2a_expr_catchall.nim` SUTs 1-2). Reused `cast[int32](x)`
##     nested as an operand here instead — `parseExpr` still has no `nnkCast`
##     arm outside the R11 pointer-materialisation guard.
##   * `symexAssume`/`symexAssert` edge shapes — SND-2 (landed) models these
##     directly; they are not a §0 catch-all surface at all.
##   * plain tuple/obj/slice edge shapes — CR-2c's renderable-nested
##     regression guards (`tsymex_CR2c_witnessreader_catchall.nim` CR-2c-10..12)
##     prove these resolve normally; only NON-renderable nested leaves
##     (e.g. `seq[Widget]` nested in a tuple) still degrade, which this file's
##     Item 6 covers instead.
##   * B2 same-width signedness reinterpret (`uint32(x)` from `int32`) — was
##     Round-6 B2's own repro for "no reinterpret primitive modeled";
##     9019d90 (fix-slice item 7a) corrected the scope (a pure signed-tag
##     flip on an already-signedness-agnostic BV bit pattern is sound, not
##     unrepresentable). Unlike the other exclusions above, this one is NOT
##     simply dropped — see the dedicated "B2 same-width reinterpret" suite
##     immediately below the corpus table, which pins the sxSat witness AND
##     an UNSAT soundness companion.
##
## No production code / no `symexWalkerVersion` bump — TOT-1 is a
## test-only regression corpus (RFC DoD, Size M).

import std/[unittest, strutils, tables, sets]
import nelli/symex
from ./s8cu_helpers import pinFind
import nelli/smt/canonicalize
import nelli/smt/runtime

# =============================================================================
# SUTs — one per corpus item, grouped by the §0 surface it backstops.
# =============================================================================

# ---- Surface 1: parser catch-all (CR-2a) -----------------------------------

# `cast[int32](x)` nested as an operand of `+`. `parseExpr` has no `nnkCast`
# arm outside the R11 pointer-materialisation guard (which only matches
# `cast[ptr T]`/`addr`, and only at let-rhs classification) — this still
# lands on the catch-all today. A leaked dummy of 0 would make `y == 1`
# trivially satisfiable for every `x`; SND-1's taint must block that.
proc corpusCastSubExpr(x: int64) =
  let y = cast[int32](x) + 1
  if y == 1:
    symexTarget("cast_subexpr")

# Round-6 A0: `low(T)`/`high(T)` on a non-int-family type (`bool`, here) is
# out of A0's fold scope (only `intTyNames` folds to a literal) — must
# decline cleanly to a classified `sxUnknown`, never fall through to the
# pre-A0 walker fault the fold itself fixes for the int-family case.
proc corpusLowHighNonIntFamily(flag: bool, y: int) =
  if flag == low(bool) and y == 42:
    symexTarget("low_high_non_int_family")

# Round-6 A1 (ADR-0029): a multi-`case`-object (`itMultiVariant`)
# constructor stays a classified decline after A1 SPLITS the former
# combined `of itVariant, itMultiVariant:` P2b arm. RFC-0005 S8p constructs
# one whose every discriminator is a literal naming an explicit arm
# (`iekMultiVariantLit`). RFC-0016 HRV-07b (cbba3a18, walker 607) forks a
# SYMBOLIC discriminator per tag (`mvSymbolicCtor`), so the former row
# (`corpusMultiVariantConstr`, two flat `case` parts) is exact and pinned
# with its refuting twin in the A1 suite below the corpus. The row now
# carries the shape HRV-07b keeps declined (HRV-07c item 3): a symbolic
# discriminator on an object one of whose `case` parts nests another
# `case`. Must decline cleanly, never crash and never fall through to the
# single-case `itVariant` construction path.
type
  Tot1AxisA = enum tot1aX, tot1aY
  Tot1AxisB = enum tot1bP, tot1bQ
  Tot1MultiVariant = object
    case axis1: Tot1AxisA
    of tot1aX: a1: int
    of tot1aY: a2: int
    case axis2: Tot1AxisB
    of tot1bP: b1: int
    of tot1bQ: b2: int
  Tot1NestedMultiVariant = object
    case axis1: Tot1AxisA
    of tot1aX: a1: int
    of tot1aY: a2: int
    case axis2: Tot1AxisB
    of tot1bP:
      case inner: Tot1AxisA
      of tot1aX: c1: int
      of tot1aY: c2: int
    of tot1bQ: b2: int

proc corpusMultiVariantConstr(k: Tot1AxisA, x: int) =
  let t = Tot1MultiVariant(axis1: k, axis2: tot1bP, b1: x)
  if t.b1 == 42:
    symexTarget("multivariant_constr")

proc corpusMultiVariantConstrDead(k: Tot1AxisA, x: int) =
  ## HRV-07b: the refuting twin. Natively `t.b1 == x` and `t.axis1 == k`.
  let t = Tot1MultiVariant(axis1: k, axis2: tot1bP, b1: x)
  if t.b1 == 42 and (x != 42 or t.axis1 != k):
    symexTarget("multivariant_constr_dead")

proc corpusNestedMultiVariantConstr(k: Tot1AxisA, x: int) =
  ## RFC-0016 HRV-07c: exact (one value, `mvMergedCtor`); pinned below the
  ## corpus with its refuting twin.
  let t = Tot1NestedMultiVariant(axis1: k, axis2: tot1bQ, b2: x)
  if t.b2 == 42:
    symexTarget("nested_multivariant_constr")

proc corpusNestedMultiVariantConstrDead(k: Tot1AxisA, x: int) =
  let t = Tot1NestedMultiVariant(axis1: k, axis2: tot1bQ, b2: x)
  if t.b2 == 42 and (x != 42 or t.axis1 != k):
    symexTarget("nested_multivariant_constr_dead")

# RFC-0016 HRV-07c moved the A1 row here: a SINGLE-case constructor with a
# symbolic discriminator that names an arm field (Nim admits it under a
# `case` that proves the branch). HRV-07d forks it per tag of the narrowed
# set and HRV-07e builds it as one literal past `maxVariantConstructorForks`,
# exact (pinned in `tsymex_0016_hrv07d_ctor`, `tsymex_0016_hrv07e_routines`).
# The row now rides the parser-catch-all decline of that constructor family
# that remains: a symbolic discriminator of a range type whose `else` arm
# covers values no enum domain enumerates (`feUnsupportedExprKind`).
type
  Tot1Range = range[0 .. 20]
  Tot1RangeElse = object
    case kind: Tot1Range
    of 0: z0: int
    else: zr: int

proc corpusArmFieldSymDiscConstr(k: Tot1Range, x: int) =
  let t = Tot1RangeElse(kind: k)
  if t.kind == 5 and x == 42:
    symexTarget("armfield_symdisc_constr")

# Round-6 A3 (ADR-0029): a symbolic-discriminant variant CONSTRUCTION whose
# feasible tag set exceeds `maxVariantConstructorForks` (default 8) — here a
# 10-tag enum constructed at TOP LEVEL, with no enclosing `case` branch to
# narrow it — must decline cleanly to a classified `sxUnknown`
# (`beBudgetExhausted`, the SAME kind `maxLoopUnwind`/`maxFrontierSize`
# exhaustion uses — SND-4 "mirror, don't reinvent"), never an unbounded
# fork explosion and never a crash.
type
  Tot1WideTag = enum
    tot1w0, tot1w1, tot1w2, tot1w3, tot1w4,
    tot1w5, tot1w6, tot1w7, tot1w8, tot1w9
  Tot1WideVariant = object
    tag: int
    case kind: Tot1WideTag
    of tot1w0: f0: int
    of tot1w1: f1: int
    of tot1w2: f2: int
    of tot1w3: f3: int
    of tot1w4: f4: int
    of tot1w5: f5: int
    of tot1w6: f6: int
    of tot1w7: f7: int
    of tot1w8: f8: int
    of tot1w9: f9: int

proc corpusVariantConstructBudgetExceeded(b: byte, x: int) =
  ## RFC-0016 HRV-07c: exact (one value past the fork budget); pinned below
  ## the corpus. The A3 row moved to `corpusVariantFieldAllocsExceeded`.
  let op = if b == 1'u8: tot1w0 else: tot1w1
  let v = Tot1WideVariant(kind: op, tag: x)
  if v.tag == 42:
    symexTarget("variant_construct_budget_exceeded")

# RFC-0016 HRV-07c: the A3 row's walk-time budget carrier. Eight tags (within
# the fork budget, so forked per tag) of two fields each: 8 forks x 16 leaf
# allocations = 128 > `maxVariantConstructorFieldAllocs` (64).
type
  Tot1FieldTag = enum
    tot1f0, tot1f1, tot1f2, tot1f3, tot1f4, tot1f5, tot1f6, tot1f7
  Tot1FieldsVariant = object
    tag: int
    case kind: Tot1FieldTag
    of tot1f0: g00, g01: int
    of tot1f1: g10, g11: int
    of tot1f2: g20, g21: int
    of tot1f3: g30, g31: int
    of tot1f4: g40, g41: int
    of tot1f5: g50, g51: int
    of tot1f6: g60, g61: int
    of tot1f7: g70, g71: int

proc corpusVariantFieldAllocsExceeded(b: byte, x: int) =
  let op = if b == 1'u8: tot1f0 else: tot1f1
  let v = Tot1FieldsVariant(kind: op, tag: x)
  if v.tag == 42:
    symexTarget("variant_field_allocs_exceeded")

# Round-6 B2 recorded a NARROWING int conversion (`uint8(x)` truncating an
# `int32`) as a classified decline (no truncate primitive). RFC-0005 S8j
# models it: Nim truncates into an unsigned target and never raises (probed:
# `uint8(300) == 44`), so this is a capability row below, not a §0 row.
proc corpusNarrowIntConv(x: int32) =
  let b = uint8(x)
  if b == 42'u8:
    symexTarget("narrow_int_conv")

# Round-6 B2 recorded a SAME-WIDTH signedness REINTERPRET (`uint32(x)` from
# an `int32`) as a classified decline ("no reinterpret primitive modeled").
# 9019d90 (fix-slice item 7a, A1 adjudication) corrected the scope: every
# fixed-width Nim int already allocates as an svBV* whose raw Z3 bit pattern
# is signedness-agnostic, so a same-width reinterpret is a pure signed-tag
# flip on the SAME bits — sound for every input, not merely a decline. This
# CAPABILITY GAIN moves the cell out of the §0 corpus below (asserting
# `sxUnknown` here would now be testing the WRONG thing, mirroring this
# file's own "EXCLUDED as now-modeled" precedent) and into the dedicated
# suite just below the corpus, which pins the new honest behavior: a real
# `sxSat` witness, plus an UNSAT soundness companion proving the tag flip
# never spuriously equates a value it shouldn't.
proc corpusReinterpretIntConv(x: int32) =
  let u = uint32(x)
  if u == 42'u32:
    symexTarget("reinterpret_int_conv")

# Soundness companion (item 7a): the reinterpret is a BIT-PATTERN-preserving
# tag flip, so `u == 42'u32` should hold for EXACTLY `x == 42`, never for any
# other `x` — this target must stay UNSAT.
proc corpusReinterpretIntConvSoundness(x: int32) =
  let u = uint32(x)
  if x != 42 and u == 42'u32:
    symexTarget("reinterpret_int_conv_soundness")

# ---- Surface 2: type/witness classifier catch-all (CR-2b / CR-2c) ---------

# `c_longdouble` is not in `classifyType`'s supported scalar set (a `cstring`
# was this row's parameter until RFC-0016 INT-87 held one by value). Params
# are allocated before the body is walked, so this degrades the WHOLE RUN to
# sxUnknown even though `y == 42` is trivially reachable.
proc corpusLongDoubleParam(s: c_longdouble, y: int) =
  if y == 42:
    symexTarget("longdouble_param")

type
  Widget = object
    a: int
    b: Table[string, ref int]
      # RFC-0005 S8bc: a seq of a plain object is renderable since S8bc.
      # RFC-0005 S8bl: so is a seq element holding a ref; one holding a
      # ref inside a Table is not (`treeRefPartInContainer`).

# `seq[Widget]` — a non-scalar/non-ref seq element — hits
# `emitTyAndReader`'s `itSeq` catch-all (CR-2c).
proc corpusSeqObjectWitness(ws: seq[Widget], y: int) =
  if y == 42:
    symexTarget("seq_object_witness")

# `HashSet[string]` — element type is not `itInt(64, signed)` — hits
# `emitTyAndReader`'s `itSet` catch-all (CR-2c).
proc corpusHashSetStringWitness(s: HashSet[string], y: int) =
  if y == 42:
    symexTarget("hashset_string_witness")

# Nested-aggregate shape: a tuple whose field is an unrenderable
# `seq[Widget]` — proves the CR-2c recursive predicate still degrades a
# NESTED unrenderable leaf, not just a bare top-level seq/Table/HashSet
# param (the "completeness gap" CR-2c itself closed).
proc corpusNestedTupleWitness(x: tuple[a: seq[Widget], n: int], y: int) =
  if y == 42:
    symexTarget("nested_tuple_witness")

# ---- Surface 3: internal-fault / uncertain-taint (SND-1 / SND-1b / CR-1c) -

# A statement the walk drops without a classified parse-time record must
# taint the path: SND-1's `isUnsupported` taint-and-continue demotes the
# downstream target to sxUnknown, never letting the walk falsely "solve"
# past the dropped write. RFC-0016 S8cp-r: a nested seq element's
# `q[0][0] *= 2.0` was this exhibit until walker 400 stored through the inner
# seq. A discriminator written through a ref under
# `{.cast(uncheckedAssign).}` was the exhibit after it, until RFC-0016
# PRC-53b (895cbbdc, walker 597) modelled that write as the
# `fieldChecks: off` store of the tag: `corpusDivAssignTaint` is exact now
# and pinned with its refuting twin in the SND-1 suite below the corpus.
# The row's vehicle is the one `tsymex_snd1_uncertain_taint.nim` moved to:
# a write through the destructured `var` view of a tuple component
# (`for (a, b) in mitems(st)`, `feUnsupportedStmtKind`, a marker with no
# parse-time record). The stale walk would read the element as `acc` and
# accept acc == 10.0; natively the loop wrote 3.0, so the target is
# unreachable and a sxSat here is false.
type
  Tot1Disc = object
    case k: bool
    of true: a: float
    of false: b: float
  Tot1DiscRef = ref Tot1Disc

proc corpusDivAssignTaint(acc: var float) =
  let q = Tot1DiscRef(k: true, a: acc)
  {.cast(uncheckedAssign).}:
    q.k = false
  if acc == 10.0:
    symexTarget("div_assign_taint")

proc corpusDivAssignTaintDead(acc: var float) =
  ## PRC-53b: the refuting twin; the unchecked write left `q.k` false.
  let q = Tot1DiscRef(k: true, a: acc)
  {.cast(uncheckedAssign).}:
    q.k = false
  if acc == 10.0 and q.k:
    symexTarget("div_assign_taint_dead")

proc corpusDroppedViewWrite(acc: float) =
  var st = @[(acc, 2.0)]
  for (a, b) in mitems(st):
    a = 3.0
  if st[0][0] == 10.0:
    symexTarget("dropped_view_write")

# A closure body that drops a mutation via an unchecked ref discriminator
# write (the SND-1 row's vehicle until PRC-53b; inside a closure body the
# path is still uncertain, which this row pins).
# `applyClosureGround` must skip axiomatizing an uncertain sub-path (SND-1b)
# rather than assert a possibly-wrong ground fact for the rest of the run.
proc corpusClosureBodyTaint(t: var float) =
  let f = proc(s: float): int =
    let r = Tot1DiscRef(k: true, a: s)
    {.cast(uncheckedAssign).}:
      r.k = false
    if s == 10.0:
      return 1
    return 0
  if f(t) == 1:
    symexTarget("closure_body_taint")

# A closure body whose internal call has no base case, so every call bails
# on `maxCallDepth` — the closure's own returned sub-path is uncertain too.
proc corpusAlwaysRecurse(n: int): int =
  return corpusAlwaysRecurse(n) + 1

proc corpusClosureDepthBail(x: int) =
  let f = proc(n: int): int = corpusAlwaysRecurse(n)
  if f(x) == 999999:
    symexTarget("closure_depth_bail")

# Synthetic injected native fault (CR-1c's last-resort `runSymex` catch).
# The `symexTestInjectWalkerFault` define (companion `.nim.cfg`) raises a
# plain `ValueError` — deliberately indistinguishable in TYPE from a real
# internal-invariant bug — the moment dispatch reaches this sentinel label.
proc corpusInternalFaultInjector() =
  symexTarget("__inject_walker_fault__")

# ---- Surface 5: per-field scoped decline / read-taint (Round-6 Bug #2) ----

# Round-6 Bug #2 (`docs/rfc/0001-chapulin-hardening.handoff.md`'s FORK
# RESOLUTION bullet; see `tests/tsymex_r6_bug2_scopeddecline.nim` for the
# full pin set). A declared object/variant field whose type is structurally
# unsupported for allocation backing (`options: seq[(string,string)]` — the
# element kind `itTuple` is not in `allocateSeqDataRaw`'s backed set)
# classifies to a KIND-MARKED placeholder instead of eagerly poisoning the
# whole type. A DIRECT READ of that field (not merely allocating the
# containing object) is the one surface that still degrades — this is the
# `dsl_parser.nim` `nnkDotExpr` field-read arm's own classified decline
# (`seNestedSeqUnsupported`), a genuinely new reachable site distinct from
# CR-2a/CR-2b/CR-2c/SND-1/CR-1c's surfaces (it fires on the READ, not on
# allocation or parse-time expression-kind dispatch).
type
  Tot1PKind = enum tot1pRrq, tot1pData
  Tot1Packet = object
    tag: int
    case kind: Tot1PKind
    of tot1pRrq: options: seq[CountTable[int]]  # RFC-0016 S8cp-r: a seq of tables, the shared unbacked carrier (a seq of seqs is backed since walker 400)
    of tot1pData: blockNum: int

proc corpusUnsupportedFieldRead(p: Tot1Packet) =
  if p.kind == tot1pRrq:
    let opts = p.options
    discard opts
    symexTarget("unsupported_field_read")

# R1 (post-0.4.0 remediation slice, placeholder read-totality chokepoint,
# walker v89): the DECLARED-FIELD read above (`corpusUnsupportedFieldRead`)
# was already intercepted at PARSE TIME (`dsl_parser.nim`'s `nnkDotExpr`
# field-read arm) since v85 — but a BARE call-return placeholder (no
# declared field, no static field-access site for the parser to intercept)
## had NO runtime guard on its `.len` read until this slice: `iekSeqLen`'s
## `of svSeq:` arm returned the placeholder's HARD-FORCED-`==0` length
## directly, letting a `.len`-gated query get silently PROVEN false instead
## of honestly declining (Critical soundness bug S1). This is a genuinely
## NEW reachable decline surface distinct from the field-read row above (it
## fires from `iekSeqLen`'s own chokepoint, not the parser's field-access
## interception) — R1 landed `placeholderReadDeclineMsg`/
## `declinePlaceholderInLower` (`runtime.nim`, just above `freshRetSym`) as
## the shared chokepoint every `svSeq`-consuming `lower()` arm now calls.
proc corpusMakeUnsupportedPairs(n: int): seq[CountTable[int]] =  # RFC-0016 S8cp-r: a seq of tables, the shared unbacked carrier (a seq of seqs is backed since walker 400)
  discard

proc corpusBareLenRead(n: int) =
  let ps = corpusMakeUnsupportedPairs(n)
  if ps.len > 0:
    symexTarget("bare_len_read")

# Round-6 A6-rider: a callee whose body reaches the end via IMPLICIT
# fallthrough (no explicit `return`) after a CONDITIONAL, multi-statement
# `result = expr` assignment, where the returned VALUE is a composite kind
# outside the scalar-wired set `isReturn`'s explicit-return arm already
# supports (`svTuple`/`svVariant` and every scalar; a `seq` is bound since RFC-0005 S8p, an `array` since S8s, and the `Table` here since S8u, which moved this row out of the corpus).
# Pre-fix this degraded to an UNSOUND unconstrained `retSym` (the BLOCKER
# #12 root cause, see `tests/tsymex_r6_a6r_callwitness.nim`); post-fix, a
# composite kind the walker doesn't yet have a `retBindEq` arm for degrades
# cleanly to a classified `sxUnknown` (mirroring `isReturn`'s own existing
# composite-return degrade net verbatim, `feUnsupportedOp`), never a false
# `sxSat` and never a crash.
proc corpusCompositeFallthroughReturn(t: Table[string, int];
                                      x: int): Table[string, int] =
  ## RFC-0005 S8p binds a `seq` result, S8s an `array` one and S8u a
  ## `Table` one, so this callee's result is now bound (see the A6-rider
  ## suite at the end of the file).
  if x < 0:
    raise newException(ValueError, "negative")
  result = t

proc corpusCompositeImplicitFallthrough(t: Table[string, int]; x: int) =
  let s = corpusCompositeFallthroughReturn(t, x)
  if s.len == t.len:
    symexTarget("composite_implicit_fallthrough")

proc corpusCompositeImplicitFallthroughDead(t: Table[string, int]; x: int) =
  ## RFC-0005 S8u. Real Nim: `s.len == t.len` on every input that returns.
  let s = corpusCompositeFallthroughReturn(t, x)
  if s.len != t.len:
    symexTarget("composite_implicit_fallthrough_dead")

# ---------------------------------------------------------------------------
# The table. `symexFind` requires a literal `typed` proc per call (macro-time
# constraint — this cannot itself be data-driven), so each row's VERDICT is
# computed once above via its own `symexFind` call; what IS genuinely
# table-driven is the §0 invariant check applied uniformly, in a loop, across
# every row below (mirrors the `for backend in [...]: test ...` idiom already
# used elsewhere in this suite, e.g. `tfuzzcbuild.nim`).
# ---------------------------------------------------------------------------

type
  CorpusItem = object
    label:        string   ## short id
    surface:      string   ## which §0 surface this backstops
    backstops:    string   ## which RFC fix landing this guards against reverting
    status:       SymexStatusKind
    errors:       seq[SymexErrorInfo]
    expectedKind: SymexErrorKind  ## only meaningful when hasKindCheck
    replayConfirms: bool          ## RFC-0005 S10: a dcFreshSymbol-only row
                                   ## whose target reality reaches -- the
                                   ## candidate is replayed and confirmed,
                                   ## so the row reports sxSat (with the
                                   ## pre-replay verdict still sxUnknown)
    rawStatus: SymexStatusKind     ## `rfc0005RawStatus` right after the
                                   ## row's own run (replayConfirms rows)
    hasKindCheck: bool            ## Class-A sites carry a classified kind;
                                   ## SND-1's bare Class-B drop does not (by
                                   ## design — see tsymex_snd1_uncertain_taint.nim)

proc hasKind(errs: seq[SymexErrorInfo], k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k and e.severity == sevError:
      return true
  false

let
  rCast          = pinFind(corpusCastSubExpr,          tLabel("cast_subexpr"))
  rLowHighNonInt = pinFind(corpusLowHighNonIntFamily,  tLabel("low_high_non_int_family"))
  rMultiVariant  = pinFind(corpusMultiVariantConstr,   tLabel("multivariant_constr"))
  rNestedMultiVariant = pinFind(corpusArmFieldSymDiscConstr,
                                   tLabel("armfield_symdisc_constr"))
  rVariantConstructBudget = pinFind(corpusVariantFieldAllocsExceeded,
                                       tLabel("variant_field_allocs_exceeded"))
  rNarrowIntConv      = pinFind(corpusNarrowIntConv,      tLabel("narrow_int_conv"))
  rReinterpretIntConv = pinFind(corpusReinterpretIntConv, tLabel("reinterpret_int_conv"))
  rReinterpretIntConvSoundness = pinFind(corpusReinterpretIntConvSoundness,
                                            tLabel("reinterpret_int_conv_soundness"))
  rLongDouble    = pinFind(corpusLongDoubleParam,      tLabel("longdouble_param"))
  rSeqObject     = pinFind(corpusSeqObjectWitness,     tLabel("seq_object_witness"))
  rHashSetString = pinFind(corpusHashSetStringWitness, tLabel("hashset_string_witness"))
  rNestedTuple   = pinFind(corpusNestedTupleWitness,   tLabel("nested_tuple_witness"))
  rDivAssign     = pinFind(corpusDivAssignTaint,       tLabel("div_assign_taint"))
  rDroppedView   = pinFind(corpusDroppedViewWrite,     tLabel("dropped_view_write"))
  rClosureBody   = pinFind(corpusClosureBodyTaint,     tLabel("closure_body_taint"))
  rClosureDepth  = pinFind(corpusClosureDepthBail,     tLabel("closure_depth_bail"))
  rInternalFault = pinFind(corpusInternalFaultInjector, tLabel("__inject_walker_fault__"))
  rUnsupportedFieldRead = pinFind(corpusUnsupportedFieldRead, tLabel("unsupported_field_read"))
  rBareLenRead   = pinFind(corpusBareLenRead,          tLabel("bare_len_read"))
  rCompositeFallthrough = pinFind(corpusCompositeImplicitFallthrough,
                                     tLabel("composite_implicit_fallthrough"))
  uCompositeFallthrough = rfc0005RawStatus   ## captured before the next run

let corpus = @[
  CorpusItem(label: "CR-2a: cast[int32](x) as sub-expr",
             surface: "1. parser catch-all",
             backstops: "CR-2a (parseExpr expr-kind catch-all)",
             status: rCast.status, errors: rCast.errors,
             expectedKind: feUnsupportedExprKind, hasKindCheck: true),

  CorpusItem(label: "A0: low(bool) — non-int-family low/high",
             surface: "1. parser catch-all",
             backstops: "Round-6 A0 (low/high int-magic parse-time fold — " &
                        "non-int-family decline)",
             status: rLowHighNonInt.status, errors: rLowHighNonInt.errors,
             expectedKind: feUnsupportedExprKind, hasKindCheck: true),

  CorpusItem(label: "A1: symbolic-disc single-case constructor over a range discriminator's else arm",
             surface: "1. parser catch-all",
             backstops: "Round-6 A1/A3 (ADR-0029 — a symbolic-discriminator " &
                        "itVariant construction over a range " &
                        "discriminator's else arm stays a classified " &
                        "decline; one naming an arm field under a " &
                        "narrowing case, and the nested-axis multi-case " &
                        "carrier, are exact since RFC-0016 " &
                        "HRV-07e/HRV-07d/HRV-07c)",
             status: rNestedMultiVariant.status, errors: rNestedMultiVariant.errors,
             expectedKind: feUnsupportedExprKind, hasKindCheck: true),

  CorpusItem(label: "A3: symbolic-disc variant construction past maxVariantConstructorFieldAllocs",
             surface: "4. walk-time resource-budget decline",
             backstops: "Round-6 A3 / N9 (ADR-0029 — isVariantConstructSym's " &
                        "maxVariantConstructorFieldAllocs structural budget; " &
                        "past maxVariantConstructorForks is exact since " &
                        "RFC-0016 HRV-07c, " &
                        "reusing the beBudgetExhausted kind the " &
                        "maxLoopUnwind/maxFrontierSize precedents use)",
             status: rVariantConstructBudget.status, errors: rVariantConstructBudget.errors,
             # RFC-0005 S6a: split off as `beBudgetExhaustedUnmodelled`.
             expectedKind: beBudgetExhaustedUnmodelled, hasKindCheck: true),

  CorpusItem(label: "CR-2b: c_longdouble SUT param",
             surface: "2. type-classifier catch-all",
             backstops: "CR-2b (classifyType param-type catch-all)",
             status: rLongDouble.status, errors: rLongDouble.errors,
             expectedKind: feUnsupportedParamType, hasKindCheck: true),

  CorpusItem(label: "CR-2c: seq[Widget] witness",
             surface: "2. witness-reader catch-all",
             backstops: "CR-2c (emitTyAndReader itSeq catch-all)",
             status: rSeqObject.status, errors: rSeqObject.errors,
             expectedKind: feUnsupportedWitnessType, hasKindCheck: true),

  CorpusItem(label: "CR-2c: HashSet[string] witness",
             surface: "2. witness-reader catch-all",
             backstops: "CR-2c (emitTyAndReader itSet catch-all)",
             status: rHashSetString.status, errors: rHashSetString.errors,
             expectedKind: feUnsupportedWitnessType, hasKindCheck: true),

  CorpusItem(label: "CR-2c: tuple nesting an unrenderable seq[Widget] field",
             surface: "2. witness-reader catch-all (nested-aggregate)",
             backstops: "CR-2c (recursive unrenderable-leaf predicate)",
             status: rNestedTuple.status, errors: rNestedTuple.errors,
             expectedKind: feUnsupportedWitnessType, hasKindCheck: true),

  CorpusItem(label: "SND-1: a write through a destructured mitems view dropped-mutation taint",
             surface: "3. internal-fault / uncertain-taint",
             backstops: "SND-1 (isUnsupported taints Path.uncertain)",
             status: rDroppedView.status, errors: rDroppedView.errors,
             expectedKind: feUnsupportedOp, hasKindCheck: false),

  CorpusItem(label: "SND-1b: closure body drops an unchecked ref discriminator write",
             surface: "3. internal-fault / uncertain-taint",
             backstops: "SND-1b (applyClosureGround skips uncertain sub-paths)",
             status: rClosureBody.status, errors: rClosureBody.errors,
             expectedKind: ceClosureBodyUncertain, hasKindCheck: true),

  CorpusItem(label: "SND-1b: closure body's internal call bails on maxCallDepth",
             surface: "3. internal-fault / uncertain-taint",
             backstops: "SND-1b (applyClosureGround skips uncertain sub-paths)",
             status: rClosureDepth.status, errors: rClosureDepth.errors,
             expectedKind: ceClosureBodyUncertain, hasKindCheck: true),

  CorpusItem(label: "CR-1c: injected unanticipated internal walker fault",
             surface: "3. internal-fault / uncertain-taint",
             backstops: "CR-1c (narrow last-resort runSymex catch)",
             status: rInternalFault.status, errors: rInternalFault.errors,
             expectedKind: weInternalWalkerFault, hasKindCheck: true),

  CorpusItem(label: "Bug #2: direct READ of a scoped-decline placeholder field",
             surface: "5. per-field scoped decline (read-taint)",
             backstops: "Round-6 Bug #2 (dsl_parser.nim nnkDotExpr field-read " &
                        "arm's classified decline — mere ALLOCATION of the " &
                        "containing object/variant no longer poisons the " &
                        "run; only a direct read of the placeholder field " &
                        "itself degrades)",
             status: rUnsupportedFieldRead.status, errors: rUnsupportedFieldRead.errors,
             expectedKind: seNestedSeqUnsupported, hasKindCheck: true),

  CorpusItem(label: "R1: `.len` READ of a BARE call-return placeholder (no declared field)",
             surface: "5. per-field scoped decline (read-taint)",
             backstops: "R1 (placeholder read-totality chokepoint, walker v89 -- " &
                        "`iekSeqLen`'s `svSeq` arm now declines instead of " &
                        "returning the forced-`==0` length directly; a " &
                        "genuinely NEW reachable decline surface distinct " &
                        "from the field-read row above, since a bare value " &
                        "has no static field-access site for the parser to " &
                        "intercept)",
             status: rBareLenRead.status, errors: rBareLenRead.errors,
             expectedKind: seNestedSeqUnsupported, hasKindCheck: true),

]

# =============================================================================
# B2 same-width signedness reinterpret — CAPABILITY GAIN (9019d90), NOT a §0
# corpus row. Kept in this file (rather than only in
# tsymex_phase15_A1_bitwise.nim, which independently pins the same fix via
# its own cell 6 chronos-faithful repro) because this is the cell's
# HISTORICAL HOME — a silent regression back to the pre-9019d90 decline would
# otherwise only be caught elsewhere, defeating the "a regression in the
# underlying fix trips THIS file too" contract this file's header states.
# =============================================================================

suite "symex TOT-1 — B2 same-width reinterpret: sxSat capability + soundness companion":

  test "B2/9019d90: uint32(x) from int32 now resolves a REAL sxSat witness (x == 42), never the pre-fix decline":
    # k9d-witness: status copied from the pinFind result bound in the corpus table above, natively replayed there
    check rReinterpretIntConv.status == sxSat
    check rReinterpretIntConv.status != sxUnknown  ## the pre-9019d90 behavior
    check int32(rReinterpretIntConv.witness[0]) == 42'i32

  test "B2/RFC-0005 S8j: uint8(x) from int32 truncates to a REAL sxSat witness (low byte 42), never the pre-S8j decline":
    ## Formerly the §0 row "B2: narrowing int conversion" (a classified
    ## decline); re-pinned as a capability when S8j modelled the truncation.
    # k9d-witness: status copied from the pinFind result bound in the corpus table above, natively replayed there
    check rNarrowIntConv.status == sxSat
    if rNarrowIntConv.status == sxSat:
      check (int32(rNarrowIntConv.witness[0]) and 0xFF'i32) == 42'i32

  test "B2/9019d90 SOUNDNESS: the tag-flip reinterpret never equates u == 42'u32 for any x other than 42":
    check rReinterpretIntConvSoundness.status == sxUnsat
    check rReinterpretIntConvSoundness.status != sxSat  ## would be a false witness

# =============================================================================
# Former §0 rows a later slice made exact. Each keeps its sxSat (replayed
# natively by `pinFind`) and gains a refuting sxUnsat twin; the corpus row
# moved to a shape that still declines.
# =============================================================================

suite "symex TOT-1 — former rows now exact (A1, SND-1)":

  test "A1/RFC-0016 HRV-07b: a symbolic-discriminator multi-case constructor is sxSat (b1 == 42), never the pre-HRV-07b decline":
    # k9d-witness: status copied from the pinFind result bound in the corpus table above, natively replayed there
    check rMultiVariant.status == sxSat
    if rMultiVariant.status == sxSat:
      check rMultiVariant.witness[1] == 42

  test "A1/RFC-0016 HRV-07b SOUNDNESS: its refuting twin is sxUnsat":
    let r = pinFind(corpusMultiVariantConstrDead,
                    tLabel("multivariant_constr_dead"))
    checkpoint($r.status & " " & $r.errors)
    check r.status == sxUnsat

  test "A1/RFC-0016 HRV-07c: a nested-axis multi-case constructor with a symbolic discriminator is sxSat (b2 == 42)":
    let r = pinFind(corpusNestedMultiVariantConstr,
                    tLabel("nested_multivariant_constr"))
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[1] == 42

  test "A1/RFC-0016 HRV-07c SOUNDNESS: its refuting twin is sxUnsat":
    let r = pinFind(corpusNestedMultiVariantConstrDead,
                    tLabel("nested_multivariant_constr_dead"))
    checkpoint($r.status & " " & $r.errors)
    check r.status == sxUnsat

  test "A3/RFC-0016 HRV-07c: a 10-tag construction past the fork budget is sxSat (tag == 42)":
    let r = pinFind(corpusVariantConstructBudgetExceeded,
                    tLabel("variant_construct_budget_exceeded"))
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[1] == 42

  test "SND-1/RFC-0016 PRC-53b: an unchecked ref discriminator write is modelled, sxSat (acc == 10.0)":
    # k9d-witness: status copied from the pinFind result bound in the corpus table above, natively replayed there
    check rDivAssign.status == sxSat
    if rDivAssign.status == sxSat:
      check rDivAssign.witness[0] == 10.0

  test "SND-1/RFC-0016 PRC-53b SOUNDNESS: the written tag reads false, the refuting twin is sxUnsat":
    let r = pinFind(corpusDivAssignTaintDead, tLabel("div_assign_taint_dead"))
    checkpoint($r.status & " " & $r.errors)
    check r.status == sxUnsat

# =============================================================================
# The §0 invariant, applied uniformly across every corpus row.
# =============================================================================

suite "symex TOT-1 — §0-totality regression corpus":

  test "corpus is non-empty (sanity — a silently-empty table would vacuously pass)":
    check corpus.len >= 8

  for item in corpus:
    test "§0 [" & item.surface & "] " & item.label & " -> classified sxUnknown, never crash/false-sat":
      ## The core §0 assertion (see `item.backstops` for which fix this
      ## backstops): reaching this check at all already proves no native
      ## crash and no macro-error() compile abort occurred (both would have
      ## prevented this test binary from existing). The three explicit
      ## status checks below then rule out every remaining false-verdict
      ## shape §0 forbids.
      if item.replayConfirms:
        ## RFC-0005 S10: a witness the REAL fn confirmed -- not a false one.
        # k9d-witness: item.status is copied from a pinFind result bound in the corpus table, natively replayed there
        check item.status == sxSat
        check item.rawStatus == sxUnknown
      else:
        check item.status == sxUnknown
        check item.status != sxSat    ## never a false witness
      check item.status != sxUnsat  ## never a false "unreachable" claim
      if item.hasKindCheck:
        check hasKind(item.errors, item.expectedKind)

  test "walker version floor >= 46 (every surface exercised here landed by CR-2c/v46)":
    ## Floor-idiom pin (RFC §Version-pin discipline): this incidental
    ## feature-test pin uses the tolerant `>=` floor — only the canonical
    ## tsymex_phase15_CR2_cachekey.nim keeps the brittle `==` conscious-bump
    ## gate. All three §0 surfaces this corpus exercises (CR-2a/b/c, SND-1,
    ## SND-1b, CR-1c) landed at or before walker v46.
    check parseInt(symexWalkerVersion) >= 46

suite "symex TOT-1 — A6-rider: an assigned composite result on an implicit fallthrough":
  ## Was a §0 corpus row (a replay-confirmed `feUnsupportedOpHavoc`
  ## candidate). RFC-0005 S8u binds a `Table` result (`retBindEq`), the last
  ## composite kind a callee could return through this site, so the row left
  ## the corpus: the run is exact now. The A6-rider property it backstopped
  ## -- `retSym` is never left unconstrained after an assigned result --
  ## is what this checks: `s.len == t.len` for every x >= 0 (real Nim), and
  ## `s.len != t.len` on no input.
  test "a Table result assigned before an implicit fallthrough is bound (RFC-0005 S8u)":
    # k9d-witness: status copied from the pinFind result bound in the corpus table above, natively replayed there
    check rCompositeFallthrough.status == sxSat
    check uCompositeFallthrough == sxSat
    check rCompositeFallthrough.errors.len == 0

  test "its dead twin is sxUnsat, never a free retSym's sxSat (RFC-0005 S8u)":
    let r = pinFind(corpusCompositeImplicitFallthroughDead,
                      tLabel("composite_implicit_fallthrough_dead"))
    checkpoint($r.status & " " & $r.errors)
    check r.status == sxUnsat
    check r.errors.len == 0
