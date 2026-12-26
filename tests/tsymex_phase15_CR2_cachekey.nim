## Phase 15 code-review CR-2: stale-cache soundness fix.
##
## CR-2 identified that four verdict-affecting SymexSettings fields were absent
## from `canonicalize(SymexSettings)`, letting two runs with different values
## hash to the SAME cache key and serve a stale verdict.
##
## This test file is the TDD RED→GREEN harness for CR-2:
##
##   Part 1: the four omitted fields now produce DISTINCT canonical strings.
##   Part 2: `maxSplitParts` still produces the SAME canonical string (deliberate
##           exclusion — unwired today, belongs in the key when wired, CR-18).
##
## Written as individual sub-tests so CI can pinpoint which setting was missed
## if a regression is introduced later.

import std/[unittest, strutils, options]
import nelli/smt/canonicalize
import nelli/smt/types
import nelli/smt/buildprofile

from z3 import z3FullVersion

suite "Phase 15 CR-2 — four missing settings now in cache key":

  test "CR-2 sub-test 1: defectExclusions changes canonical form":
    ## Changing which defect families are excluded changes whether a raise
    ## becomes sxRaised vs suppressed (runtime.nim typeIdToDefectKind +
    ## defectExclusions membership test). Two settings differing ONLY in
    ## defectExclusions must hash differently.
    var s0 = defaultSymexSettings()
    var s1 = s0
    s0.defectExclusions = {dkOutOfMemoryDefect, dkStackOverflowDefect}
    s1.defectExclusions = {dkOutOfMemoryDefect}   # one fewer exclusion
    check canonicalize(s0) != canonicalize(s1)

  test "CR-2 sub-test 2: maxClosureInlineCount changes canonical form":
    ## Changing maxClosureInlineCount changes whether a closure descent
    ## triggers ceInlineBudgetExceeded → sxUnknown vs proceeds to sxSat.
    ## Two settings differing ONLY in maxClosureInlineCount must hash differently.
    var s0 = defaultSymexSettings()
    var s1 = s0
    s1.budget.maxClosureInlineCount = s0.budget.maxClosureInlineCount + 1
    check canonicalize(s0) != canonicalize(s1)

  ## CR-2 sub-test 3 (`maxBytesEncodingLen` in the key) was removed in
  ## RFC-0005 S8c with the field: the name-matched `bytes(s)` model it capped
  ## is deleted, so the setting and its `;mbel=` key segment are gone.

  test "CR-2 sub-test 4: maxFreshnessAssertions changes canonical form":
    ## Changing maxFreshnessAssertions changes how many `newRef != prior`
    ## distinctness constraints are emitted. When the cap is hit, dropped
    ## inequalities allow Z3 to alias refs it otherwise could not → false-SAT
    ## direction. Two settings differing ONLY in maxFreshnessAssertions must hash
    ## differently.
    var s0 = defaultSymexSettings()
    var s1 = s0
    s1.budget.maxFreshnessAssertions = s0.budget.maxFreshnessAssertions + 1
    check canonicalize(s0) != canonicalize(s1)

  test "CR-2/CR-18: maxSplitParts NOW INCLUDED in canonical form (wired)":
    ## CR-11/CR-18 wired maxSplitParts into the concrete-inline split paths.
    ## A cap change now gates whether a large-literal split yields sxSat or
    ## sxUnknown; the two settings must produce DISTINCT canonical forms.
    ## (Previously excluded as unwired per the original CR-2 audit comment;
    ## that comment has been updated to reflect the new wired status.)
    var s0 = defaultSymexSettings()
    var s1 = s0
    s1.budget.maxSplitParts = s0.budget.maxSplitParts + 1
    check canonicalize(s0) != canonicalize(s1)

suite "Phase 15 CR-2 — version bumps":

  test "CR-2 sub-test 5: symexWalkerVersion matches the current pin":
    ## Round-6 B4 (2026-08-15) bumps the walker version 81→82:
    ## `tryRecognizeAccumulatingScan`/`tryMatchAccumulatingScanIdiomShape`
    ## (`dsl_parser.nim`), the accumulating-string sibling of Q1/B0's and
    ## B3's scan-lift recognizers, for the `readCString` family idiom
    ## (`while i < s.len: (if s[i] == lit: return <expr>); acc.add(char(s[i]));
    ## inc i`), plus `readSeqUInt8`'s string-backed-param witness-reader fix
    ## (`runtime.nim`). See `symexWalkerVersion`'s own doc comment
    ## (`canonicalize.nim`) for the full writeup.
    ##
    ## (Prior: Round-6 B3 (2026-08-15) bumped the walker version 80→81:
    ## `tryRecognizeScanPairIdiom`/`tryMatchScanPairIdiomShape`
    ## (`dsl_parser.nim`), the int-result sibling of Q1/B0's scan-lift
    ## recognizer, for the early-return-on-match scan idiom
    ## (`while i < s.len: (if s[i] == lit: return <expr>); inc i`). See
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ##
    ## (Prior: Round-6 B2 rider (2026-08-15) bumped the walker version
    ## 79→80: the
    ## `byte` alias (`normalizeIntTyName`/`isIntFamilyName`, `dsl_parser.nim`)
    ## is now recognized by the width-conversion arm — the RFC's own primary
    ## consumer shape, `uint16(b) shl 8` with `b: byte`, previously fell
    ## through to the untouched pre-B2 identity pass-through. See
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ##
    ## (Prior: Round-6 B2 (2026-08-15) bumped the walker version 78→79:
    ## int-family WIDTH-CONVERSION modeling (`iekConvIntWidth`, widening
    ## only — `uint16(b)` call syntax / `b.uint16` method syntax).)
    ##
    ## RFC-parser-normalization A2b (2026-08-13) bumps the walker version
    ## 72→73: classify-first restructure of the bAnd/bOr block — the
    ## boolean-vs-bitwise decision (`classifyType(n).ty.kind != itBool`, with
    ## an untyped-node carve-out mirroring `parseAtomicOperand`'s own) now
    ## precedes both operand parses, so the BITWISE and/or family (Nim gives
    ## it no short-circuit semantics — the RHS always evaluates) atomizes
    ## both operands through the SAME `parseAtomicOperand` chokepoint A2a
    ## gave the general infix family, depositing unconditionally in the
    ## outer preamble. The boolean short-circuit path (D1c's fast/guarded
    ## split) is untouched verbatim — constraint 1 is now enforced by branch
    ## exclusivity rather than by never reaching this block. CACHE-KEY bump,
    ## not a verdict bump, for the same positional-slot-renumbering reason as
    ## "72": every program with a compound BITWISE and/or operand gets a new
    ## canonical form (and cache key), even where the verdict is unchanged;
    ## boolean-only programs' keys do not move. See `symexWalkerVersion`'s
    ## own doc comment (`canonicalize.nim`) for the full writeup.
    ##
    ## (Prior: RFC-parser-normalization A2a (2026-08-13) bumped the walker
    ## version 71→72: introduces the `parseAtomicOperand` chokepoint (D2) and
    ## routes the clean general infix family (comparisons, arithmetic,
    ## shl/shr, xor), the borrow/rune-compare/nil-compare/pred-succ/
    ## string-concat bypass sites, and the `not`/unary-minus prefix arms
    ## through it (never the boolean bAnd/bOr path — constraint 1, A2b's
    ## scope, at the time — and never inside a while-guard condition parse —
    ## constraint 4, `ctx.inGuardCond`). This was also a CACHE-KEY bump, not
    ## a verdict bump, for the same positional-slot-renumbering reason.)
    ##
    ## (Prior: RFC-parser-normalization N0 (2026-08-13) bumped the walker
    ## version 70→71: completes the #147 `nnkFuncDef` acceptance widening at
    ## three sites `799b0bc` missed — `borrowInfoFor` (`dsl_parser.nim:855`,
    ## bare `impl.kind != nnkProcDef`), C3 proc-as-value
    ## (`dsl_parser.nim:1048`/`:1050`, bare `symKind(n) == nskProc` — `func`
    ## symbols are the distinct `nskFunc` kind, so the `impl.kind` gate
    ## below it was unreachable for `func` until this one widened), and G8
    ## string-op disambiguation (`dsl_parser.nim:2083`, positive-match
    ## `calleeSym.getImpl.kind == nnkProcDef`). The C3 and G8 fixes turn a
    ## classified `sxUnknown` (`weInternalWalkerFault` / `seUnsupportedStringOp`
    ## respectively) into a real verdict for previously-degraded `func`
    ## programs — a verdict-surface change, so the cache key rotates. The
    ## `borrowInfoFor` widen is separately verdict/witness-inert (pinned by
    ## `tsymex_phase15_N0_kindgate_widen.nim`'s characterization test) but
    ## rode the same slice's bump.)
    ##
    ## (Prior: Cluster H Step B (ADR-0022) bumps the walker version 54→55:
    ## `refPointeeTypeId` (`runtime_heap.nim`) now prefers the pointee's
    ## `nominalId` (Cluster H Step A) over the structural `$pointeeTy`
    ## rendering for a named-object pointee, changing the `Ref_<...>` Z3 sort
    ## names minted for inline `ref`/`ptr` heap pointees. Sort names are
    ## internal — never surfaced in a witness/verdict — so this is a pure
    ## cache-key rotation: verdicts and witnesses are byte-identical for
    ## every existing SUT, only the DB slot changes. `renderAsChoicesVersion`
    ## stays "5" (no witness-shape change).
    ## (Prior: P2b (RFC-chapulin-hardening Cluster 4 — Parser expression coverage,
    ## ADR-0021) bumps the walker version 53→54: `ref object` construction as
    ## an EXPRESSION (`let p = Node(val: x, next: nil)`, `Node = ref object`).
    ## `classifyType` UNWRAPS a NAMED `ref object` alias to the SAME `itTuple`
    ## shape a plain value object produces, so P2a's `nnkObjConstr` arm
    ## ALREADY, silently, took this path for ref-object constructors too —
    ## every ref/ptr-typed field simply degraded (`sxUnknown`) because a bare
    ## `nnkNilLit` field value had no general `parseExpr` arm and an omitted
    ## ref-typed field had no `zeroValueForType` encoding. The RFC's original
    ## sketch (synthesise an `isNew` + `mkFieldDerefWrite` heap-allocation
    ## preamble) was EMPIRICALLY REJECTED: `let p = new(Node)` for a NAMED
    ## ref-object alias crashes TODAY at walk time (`field 'refPointeeTy' is
    ## not accessible for type 'IRType' using 'kind = itTuple'`) because Phase
    ## 16 D1a VALUE-MODELS every BARE symbol of a named ref-object-alias type
    ## regardless of how it was bound — a heap-based `svRef` would be
    ## invisible to every later bare `p.field` read (see ADR-0021). P2b
    ## instead hardens the EXISTING value-tuple construction arm: a `nil`
    ## field value or an omitted ref-typed field now lowers via `mkNil`
    ## (Nim's REAL ref/ptr zero — sound, not a degrade); a present ref-typed
    ## field whose value does not resolve to a genuine ref/ptr address
    ## (recursive construction from an existing bare-symbol node — no address
    ## to store, D1a) degrades THAT FIELD ONLY and fills with a
    ## type-compatible `mkNil` (never a shape-mismatched value); a VARIANT
    ## object constructor (`itVariant`/`itMultiVariant`) is GUARDED and
    ## degraded via a reference to a fresh, deliberately-UNBOUND synthetic var
    ## (a later `env[name]` lookup raises a safely-caught `KeyError`, never
    ## `isVariantField`'s uncatchable `doAssert false` Defect) — this
    ## retroactively hardens a P2a gap that hard-crashed macro expansion on
    ## ANY variant-object constructor (ref or value) reaching this arm. A pure
    ## VERDICT change (`sxUnknown` → real `sxSat`/`sxUnsat`) for SUTs
    ## constructing a ref object as an expression, hence the walker bump.
    ## `renderAsChoicesVersion` stays "5" for the SAME reason P1/P2a didn't
    ## bump: the witness surface is built only from top-level SUT PARAMETERS
    ## — a constructed ref object is an internal `let`/return value that never
    ## reaches `renderAsChoices` in a new shape.
    ## (Prior: P2a (RFC-chapulin-hardening Cluster 4 — Parser expression coverage)
    ## bumped the walker version 52→53: `parseExpr` (`dsl_parser.nim`) gains
    ## an `nnkObjConstr` arm — a value-object (non-ref) constructor
    ## `Point(x: a, y: b)` used as an EXPRESSION (e.g. `let p = Point(x: a,
    ## y: b)`, an object `return`) was previously recognised ONLY inside
    ## `nnkRaiseStmt`'s `newException(T, msg)` shape; any OTHER value-object
    ## construction fell through to CR-2a's catch-all, tainting the whole
    ## run to a classified `sxUnknown` (SND-1). Since a value object's
    ## `IRType` is `itTuple`-shaped (same as P1's tuple, just with
    ## `objectName` populated), P2a REUSES P1's `iekTupleLit`/`mkTupleLit`/
    ## `lowerTupleLit` wholesale rather than minting a new IR kind — every
    ## existing `iekTupleLit` dispatch site transfers for free. Object-
    ## constructor fields may be reordered or omitted (unlike a tuple); the
    ## new arm walks the TYPE's declared field order and synthesises Nim's
    ## genuine zero-init value for an omitted field (sound, via CR-2a's
    ## `zeroValueForType`) or degrades that one field via the same
    ## `feUnsupportedExprKind`/SND-1 taint idiom if its type has no clean
    ## zero-value encoding. A pure VERDICT change (`sxUnknown` → real
    ## `sxSat`/`sxUnsat`) for SUTs constructing a value object as an
    ## expression, hence the walker bump. `renderAsChoicesVersion` stays "5"
    ## for the SAME reason P1's didn't bump: the witness surface is built
    ## only from top-level SUT PARAMETERS (whose object/tuple reflection
    ## branch already existed) — a constructed value object is an internal
    ## `let`/return value that never reaches `renderAsChoices` in a new
    ## shape.
    ## (Prior: P1 (RFC-chapulin-hardening Cluster 4 — Parser expression coverage)
    ## bumped the walker version 51→52: `parseExpr` (`dsl_parser.nim`) gains a
    ## general N-ary `nnkTupleConstr` arm — a tuple constructor `(a, b, c)` /
    ## named `(x: a, y: b)` used as an EXPRESSION (e.g. `let t = (a, b)`, a
    ## tuple `return`) previously fell through to CR-2a's catch-all (only the
    ## narrow `yield (e1,e2)` A3-S2a special-case handled `nnkTupleConstr`
    ## before), degrading the whole run to a classified `sxUnknown` (SND-1
    ## taint). The new arm builds an `iekTupleLit` IR node lowering to
    ## `svTuple`, reusing the ALREADY-EXISTING itTuple/svTuple witness/runtime
    ## machinery (built for variant/object values) — a pure VERDICT change
    ## (`sxUnknown` → real `sxSat`/`sxUnsat`) for SUTs constructing a tuple as
    ## an expression, hence the walker bump. `renderAsChoicesVersion` does
    ## NOT bump: `renderAsChoices*[T]` (`symex.nim`) is built ONLY from the
    ## SUT's top-level parameter list (`emitTyAndReader`/`witnessTup`), never
    ## from an internal `let`-bound or returned value, and its `elif T is
    ## tuple:` branch (generic `fields(w)` reflection) already existed
    ## untouched before this slice — no new witness shape is ever serialised
    ## by P1.
    ## (Prior: M5 (RFC-chapulin-hardening Cluster 3 — Model/stdlib gaps) bumps the
    ## walker version 50→51: `parseExpr` (`dsl_parser.nim`) gains an
    ## `nnkIfExpr` arm — an if-EXPRESSION used as a SUB-EXPRESSION (nested as
    ## an operand, or as the direct RHS of a `let`) previously fell through to
    ## CR-2a's catch-all and degraded to a classified `sxUnknown`. It is now
    ## modeled via synthetic let+read A-normalisation: a fresh temp is bound
    ## to the chosen arm's value (`mkLet` inside each arm, safe per-path since
    ## the walker's `isIf` forks BEFORE running arm bodies), the if is emitted
    ## as a statement into the preamble, and a read of the temp replaces the
    ## if-expression. This ALSO makes `min`/`max` on `int` resolve to a real
    ## verdict with no separate modeling: `system.min`/`max`'s `int` overloads
    ## carry a `{.magic.}` pragma but ALSO a real `if x <= y: x else: y`-
    ## shaped body, and `parseCalleeImpl`'s existing single-`result = expr`
    ## rewrite calls `parseExpr` directly on that `nnkIfExpr` — ordinary
    ## proc-inlining routes it through the new arm. A pure verdict change
    ## (`sxUnknown` → real `sxSat`/`sxUnsat`) for SUTs containing an if-expr
    ## sub-expression or int `min`/`max` — cache key must rotate.
    ## `renderAsChoicesVersion` stays "5" (no new witness shape: the
    ## if-expression's unified arm type is always a plain int/bool/float/
    ## string scalar already rendered today).
    ## (Prior: M4 (RFC-chapulin-hardening Cluster 3 — Model/stdlib gaps) bumped the
    ## walker version 49→50: `s &= x` (augmented-assign) and `s.add(x)`
    ## (string-receiver, string arg) are now modeled as the in-place
    ## concat-assign `s := s & x`, reusing the EXISTING `iekStrConcat` IR (the
    ## same ctor the binary `s & x` expression arm already built) — a
    ## type-classify branch (string LHS/receiver → `mkStrOp`), NOT an addition
    ## to `binopForInfix` (still has no `"&"` case, by design). `&=` on a
    ## string LHS was SND-1's Class-B silent-no-op case (bare
    ## `mkUnsupported`, no `binopForInfix` `"&"` case) — it degraded to
    ## `sxUnknown` post-SND-1 (was a false `sxSat` pre-SND-1); `.add` on a
    ## string receiver degraded to `sxUnknown` cleanly (S11). Both now resolve
    ## to a real `sxSat`/`sxUnsat` — a verdict-surface change, so the cache
    ## key must rotate. `renderAsChoicesVersion` stays "5" (still a plain
    ## string witness). A char-arg `.add('c')` and a non-string `&=` still
    ## degrade cleanly (unchanged, out of scope — no char→1-char-string IR).
    ## (Prior: M3 (RFC-chapulin-hardening Cluster 3 — Model/stdlib gaps) bumped the
    ## walker version 48→49: `s.rfind(sub)` (std/strutils) is now modeled via
    ## nim-z3's native `lastIndexOf` (`Z3_mk_seq_last_index`) — a near-clone of
    ## the `iekStrFind`/`indexOf` arm (S4), returning the LAST occurrence's
    ## byte offset (or -1 when absent), same convention as `find`. New IR kind
    ## `iekStrRfind` / stdlib-model kind `smkStrRfind`. Previously `rfind` had
    ## no dedicated match in `dsl_parser.nim` and fell through to the generic
    ## string-receiver `iekStrUnsupported` catch-all → classified `sxUnknown`.
    ## Now it resolves to a real `sxSat`/`sxUnsat` verdict — a verdict-surface
    ## change, so the cache key must rotate. A native Z3 Sequence-theory
    ## primitive, not a bounded-scan encoding — no hang risk. `renderAsChoices-
    ## Version` stays "5" (same int witness shape `find` already produces).
    ## (Prior: M2 (RFC-chapulin-hardening Cluster 3 — Model/stdlib gaps) bumped the
    ## walker version 47→48: `parseBiggestInt(s)` (std/strutils) is now routed
    ## to the SAME `iekStrToInt` IR as `parseInt(s)` (identical on this 64-bit
    ## platform, where `BiggestInt` is `int64`). Previously `parseBiggestInt`
    ## had no dedicated match in `dsl_parser.nim` and fell through to the
    ## generic string-receiver `iekStrUnsupported` catch-all → classified
    ## `sxUnknown`. Now it resolves to a real `sxSat`/`sxUnsat`/`sxRaised`
    ## verdict — a verdict-surface change, so the cache key must rotate.
    ## `renderAsChoicesVersion` stays "5" (same int/string witness shape).
    ## (Prior: M1 (RFC-chapulin-hardening Cluster 3 — Model/stdlib gaps) bumped the
    ## walker version 46→47: `emitTyAndReader`'s `itSeq` arm (`symex.nim`)
    ## gains reader cases for fixed-width-int seq elements (`byte`/
    ## `uint8..uint64`/`int8..int32` — `int64` was already handled), and
    ## `isRenderableSeqElemTy` (`smt/types.nim`) is widened in lockstep from
    ## int64-only to any `itInt` width in `{8,16,32,64}`. A `seq[byte]`/
    ## `seq[uintN]`/`seq[intN]` SUT parameter (top-level or nested) that
    ## previously demoted the whole run to `sxUnknown` (CR-2c) now resolves
    ## to a real `sxSat`/`sxUnsat` — a verdict-surface change, so the cache
    ## key must rotate.
    ## (Prior: CR-2c (RFC-chapulin-hardening Cluster 2 — Crash-totality) bumped the
    ## walker version 45→46: `emitTyAndReader` (`symex.nim`) — the POST-
    ## SOLVE witness-reader codegen macro, a THIRD structurally-distinct
    ## macro-`error()` surface separate from CR-2a (SUT-body parse) and
    ## CR-2b (param-type classify) — no longer `error()`s at macro-
    ## expansion on a `seq[...]`/`Table[...]`/`HashSet[...]` witness shape
    ## outside its fixed renderable fragment. `classifyType`'s `seq`/
    ## `Table`/`HashSet` arms (`dsl_typebridge.nim`) now apply the SAME
    ## renderability predicate `emitTyAndReader` itself consults
    ## (`isRenderableSeqElemTy`/`isRenderableTableTy`/`isRenderableSetElemTy`,
    ## `smt/types.nim` — one shared helper per container kind) and route an
    ## unrenderable shape to an `itUninterp("__unsupported_witness:" & s)`
    ## placeholder instead of a real `itSeq`/`itTable`/`itSet` — mirroring
    ## CR-2b's `__unsupported:` idiom under a distinct marker.
    ## `allocateSym` raises the generic `SymexClassifiedDegradeError`
    ## carrier (CR-1c) with the new `feUnsupportedWitnessType` kind
    ## (distinct from CR-2b's `feUnsupportedParamType` — a different macro,
    ## different call site) at parameter-allocation time — before the body
    ## is walked and before witness codegen is ever reached — forcing a
    ## WHOLE-RUN classified `sxUnknown`. No new exception type; this
    ## maximally reuses CR-2b's live degrade pipeline. SUTs that previously
    ## failed to COMPILE (e.g. `seq[SomeObject]`, `Table[string, string]`,
    ## `HashSet[string]` witness shapes) now compile and resolve to a
    ## classified `sxUnknown`, so the cache key must rotate. (The RFC's
    ## CR-2c entry notes "otherwise none" for the version bump — superseded
    ## by the CR-2a/CR-2b precedent: converting a macro-`error()` compile-
    ## abort into a classified `sxUnknown` is always a verdict-surface
    ## change, and bumping is always cache-safe.)
    ## (Prior: CR-2b 44→45: `classifyType`'s resolved-type-name text-match
    ## catch-all (`dsl_typebridge.nim`) no longer `error()`s at
    ## macro-expansion on an unsupported PARAMETER type (which aborted
    ## compilation before any proc body was even walkable — a different
    ## mechanism from CR-2a's expression-position catch-all, since
    ## `classifyType` takes no `ctx`/`preamble` to taint and there is no
    ## sound dummy `IRType`). It now classifies to an
    ## `itUninterp("__unsupported:" & s)` placeholder; `allocateSym` raises
    ## the generic `SymexClassifiedDegradeError` carrier (CR-1c) with the new
    ## `feUnsupportedParamType` kind at parameter-allocation time — before
    ## the body is walked — forcing a WHOLE-RUN classified `sxUnknown`. SUTs
    ## that previously failed to COMPILE now compile and resolve to a
    ## classified `sxUnknown`, so the cache key must rotate.
    ## CR-2a 43→44: `parseExpr`'s expression-position catch-all no
    ## longer `error()`s at macro-expansion on an unsupported NimNode `kind`
    ## (which aborted compilation outright — strictly worse than `sxUnknown`,
    ## the SUT couldn't be analysed at all). It now registers a classified
    ## `sevError` (`feUnsupportedExprKind`), emits `mkUnsupported` into the
    ## preamble, and returns a type-correct dummy (`classifyType(n).ty`),
    ## reusing the A7-S3 `runeLen(symbolic)` degrade idiom.
    ## CR-1c 42→43: a final `except CatchableError` catch-all on the
    ## existing `runSymex` try now converts a genuinely UNANTICIPATED native
    ## exception (one escaping the walker unmatched by any specific arm) into
    ## a classified `sxUnknown` carrying the distinct `weInternalWalkerFault`
    ## kind, instead of crashing the process. CR-1b 41→42: a value-returning
    ## callee whose body binds a local `let` and implicitly returns an
    ## expression over it now parses the leading `let` into the `preamble`
    ## A-normalisation channel instead of silently dropping it, fixing a
    ## native `KeyError` crash at `iekVar` lowering. CR-1a 40→41: bitwise
    ## `and`/`or`/`xor` on a Z3-Int-sorted operand (`.len`/`.find`/`.indexOf`/
    ## `parseInt`) is now bridged to BV via `int2bv` and correctly modeled,
    ## instead of native-crashing. SND-2 39→40: `isAssume` is now a DISTINCT
    ## IR kind instead of lowering to `mkAssert`. `canonicalize` renders it
    ## with a new, distinct cache-key tag (`St<Am:...>`, vs `isAssert`'s
    ## `St<At:...>`) — any SUT containing `symexAssume` now hashes
    ## differently, so the cache key rotated. Prior still: SND-1b 38→39,
    ## SND-1 37→38, A7-S3 36→37, A7-S2 35→36, A7-S1 34→35, A9 33→34,
    ## A8 32→33.)
    ##
    ## RFC-chapulin-hardening SND-3 (ADR-0023) 57→58: a lowering-time
    ## `raise` reachable inside a loop guard (char/string-ordering compare,
    ## non-int64-set membership) is silently lost on the C backend's
    ## goto-exception model, producing a false `sxUnsat` (c==sxUnsat vs
    ## cpp==sxUnknown). Fixed by degrading in-band (fresh unconstrained bool
    ## + SND-1 per-path `uncertain` taint) instead of raising — both
    ## backends now agree (`sxUnknown`). See `symexWalkerVersion`'s own doc
    ## comment (`canonicalize.nim`) for the full writeup.
    ##
    ## (Prior: Cluster H H_containers (ADR-0022) 56→57: containers OF a named
    ## ref-object now construct/index to REAL verdicts (`seq[Node]` literal
    ## construction, `array[N, Node]` indexing) instead of raising a native
    ## exception classified to `sxUnknown`. `tuple[a: Node]` needed no code
    ## change. `Table[K, Node]`/`HashSet[Node]` stay degraded (confirmed out
    ## of scope). See `symexWalkerVersion`'s own doc comment
    ## (`canonicalize.nim`) for the full writeup.
    ##
    ## Cluster H Step C (ADR-0022, the atomic H1) 55→56: a bare named
    ## `ref object`/`ptr object` alias now classifies `itRef`/`itPtr` (true
    ## heap identity) instead of value-modelling — a broad verdict-surface
    ## change (aliasing/identity now yield real verdicts; ref-object
    ## construction now emits real heap ops; the `isNew` zero-write closes a
    ## false-SAT hole). See `symexWalkerVersion`'s own doc comment
    ## (`canonicalize.nim`) for the full writeup.)
    ## RFC-chapulin-hardening R1 (CRITICAL soundness fix) 60→61: five
    ## statement arms (`isWhile`, `isIndex` seq/array, `isVariantReassignSymbolic`,
    ## `isReturn`) lowered an expression without draining the scalar-raise-fork
    ## sinks (`strIndexOobConds`/`parseIntRaiseConds`/`divByZeroConds`/
    ## `overflowConds`) afterward, silently dropping any raise predicate that
    ## expression deposited — a target reachable only past a real defect was
    ## falsely `sxSat`. Fixed by draining + threading survivors at each site,
    ## mirroring `isLet`/`isAssign`/`isIf`. See `symexWalkerVersion`'s own doc
    ## comment (`canonicalize.nim`) for the full writeup.
    ## RFC-chapulin-hardening R2 (CRITICAL soundness fix) + R6 (MEDIUM
    ## hardening) 61→62: the Q1 scan-idiom recognizer's `boundNode` had no
    ## loop-invariance check (only a type check), so a counter-dependent
    ## bound (`while i < (n - i) and s[i] != 'z': inc i`) was mis-lifted
    ## against the loop-ENTRY value of `bound` — a false verdict/witness. Now
    ## rejected via `refersToSym`. Every "same variable as `i`" check
    ## (guard index, body increment, and the new bound check) now compares
    ## true symbol identity (`sameSym`) instead of `.strVal`. See
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ## RFC-chapulin-hardening R14 (CRITICAL soundness fix) 62→63: the old
    ## `mkGuardedWhile` do-while rotation re-ran a short-circuit while-guard's
    ## hoisted preamble as a TRAILING body statement, which `continue` skipped
    ## (`walkBlock` stops on a zero-path statement) — the guard temp went
    ## stale, producing a false verdict. Replaced by `mkShortCircuitWhile`,
    ## which desugars `while (A and B): body` to `while A: <B's preamble>; if
    ## not B: break; body` at the loop level — continue-safe by construction.
    ## See `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ##
    ## NOTE: this pin was last updated at v63; versions 64→70 (chapulin
    ## round-6 hardening: SND-3, Cluster H H_containers/H_witness, Q1 scan-
    ## lift, round-6 sello fixes, the B0 scan-lift-bound hotfix — see
    ## `symexWalkerVersion`'s own doc comment in `canonicalize.nim` for that
    ## history) bumped without this file's `==` pin following along, because
    ## this test file was not wired into `nelli.nimble`'s `test` task at the
    ## time and so was never run as part of routine CI/regression sweeps.
    ## N0 (2026-08-13) was the first slice to update this pin since that gap
    ## was noticed, bringing it current to 70→71; A2a (2026-08-13) carried
    ## the same discipline forward, 71→72; A2b (2026-08-13) carries it
    ## forward again, 72→73; round-6 A0 carries it forward again, 73→74;
    ## round-6 A1 carries it forward again, 74→75; round-6 A2 carries it
    ## forward again, 75→76; round-6 A3 carries it forward again, 76→77;
    ## round-6 B1 carries it forward again, 77→78; round-6 B2 carries it
    ## forward again, 78→79; the round-6 B2 rider carries it forward again,
    ## 79→80; round-6 B3 carries it forward again, 80→81; round-6 B4 carries
    ## it forward again, 81→82; round-6 B5 carries it forward again, 82→83
    ## (chained scan composition -- retires catalog finding #6); round-6 B6
    ## carries it forward again, 83→84 (option-region star-segment
    ## membership for the `readOptions` pair-loop); round-6 Bug #2 (scoped
    ## decline with read-taint) carries it forward again, 84→85; round-6
    ## A6-rider (implicit-result-fallthrough call-boundary soundness fix —
    ## a callee reaching an IMPLICIT `return` after a conditional, multi-
    ## statement `result = expr` assignment left its `retSym` totally
    ## unconstrained at the call site, a genuine false-`sxSat` generator, not
    ## merely a witness-extraction cosmetic issue; see `symexWalkerVersion`'s
    ## own doc comment for the full writeup) carries it forward again, 85→86.
    ## RFC-parser-normalization round-1 review finding
    ## C1 closed the registration gap itself: this file is now wired into the
    ## `test` task, so future walker-version bumps that skip this pin will be
    ## caught by routine CI/regression sweeps going forward.
    ## Round-6 B7-rider carries it forward again, 86→87: the scan-recognizer
    ## family's receiver gate widened to string-backed `seq[byte]` receivers
    ## (see `symexWalkerVersion`'s own doc comment for the full writeup) —
    ## a `seq[byte]` receiver through Q1/B0/B3/B4/B6's closed forms now moves
    ## from an unrecognized k-unroll to a real verdict.
    ## Round-6 B7r2 carries it forward again, 87→88: a literal-seeded
    ## scan/pair-loop counter (`collectIntOffsetLiteralLocals`) and a
    ## call-boundary `seq[(string,string)]`-returning helper (generalized
    ## Bug-#2 placeholder) both move from a classified crash/whole-run
    ## poison to a real capability — see `symexWalkerVersion`'s own doc
    ## comment for the full writeup.
    ## R1 (placeholder read-totality chokepoint) carries it forward again,
    ## 88→89: `iekSeqLen`'s and `iekSeqSlice`'s `svSeq` arms (plus
    ## `iekSeqAdd`'s mutation arm) had NO placeholder check, letting a
    ## `.len`/for-loop-bound read or a slice's OOB bound compute a false
    ## `sxUnsat`/`sxRaised` verdict off the placeholder's forced-`==0` decoy
    ## length, and letting `.add` unwind to a whole-run-poisoning crash — see
    ## `symexWalkerVersion`'s own doc comment for the full writeup.
    ## R2 (zero-default result binding, S3) carries it forward again, 89→90:
    ## v86 only bound `retSym` when a fallthrough path had ASSIGNED `result`
    ## somewhere along the way (`cp.env.hasKey("result")`); a path that never
    ## touched `result` at all (legal Nim — `result` holds the type's zero
    ## value) reached the caller with `retSym` still totally free, the exact
    ## false-`sxSat` shape v86 was built to kill, reintroduced for the
    ## never-assigned case — see `symexWalkerVersion`'s own doc comment for
    ## the full writeup.
    ## R3 (svInt overflow honesty, S2) carries it forward again, 90→91:
    ## `overflowCond` forked `OverflowDefect` for signed BV operands only —
    ## a `svInt`-represented promoted counter never forked, a false-`sxUnsat`
    ## hole for defect-reachability searches touching it — see
    ## `symexWalkerVersion`'s own doc comment for the full writeup.
    ## R4 (collector scoping + guard hardening, W1/N8/N2/W2/W3) carries it
    ## forward again, 91→92: `ctx.stringBackedParams`/
    ## `ctx.intOffsetLiteralLocals` were name-keyed and unscoped across
    ## proc boundaries, letting an unrelated same-named callee param or
    ## same-proc colliding local inherit a classification that was never
    ## its own — see `symexWalkerVersion`'s own doc comment for the full
    ## writeup.
    ## R5 (B6 pair-loop counter advance, S4) carries it forward again,
    ## 92→93: `tryRecognizePairLoopIdiom`'s member-branch closed form left
    ## the loop counter unadvanced (an empty block), and no single
    ## closed-form binding for its exit value is faithful across every
    ## witness satisfying region membership — the recognizer now declines
    ## the closed form outright whenever the counter is read after the
    ## loop, falling back to the pre-existing per-iteration-correct
    ## k-unroll — see `symexWalkerVersion`'s own doc comment for the full
    ## writeup. N9 (variant-constructor field-allocation budget) carries it
    ## forward again, 93→94 (see `symexWalkerVersion`'s own doc comment).
    ## N21 (pair-loop member-branch region-grammar correction, CRITICAL
    ## soundness) carries it forward again, 94→95: the B6 region grammar
    ## the member branch's empty block was certified against was bare
    ## segment-star with no parity tie to the real loop's two-segments-per-
    ## iteration consumption, wrongly certifying an odd-segment,
    ## non-empty-final-segment region a member even though the real SUT
    ## raises reading the incomplete final pair's value — a genuine
    ## false-SAT / false-decline pair. Strengthened to the loop's actual
    ## clean-termination language (`PAIR* ("\0" anybyte*)?`) — see
    ## `symexWalkerVersion`'s own doc comment for the full writeup.
    ## N16 (closure/lambda zero-default result binding, MEDIUM soundness)
    ## carries it forward again, 95->96: `applyClosureGround`'s fallThrough
    ## loop (`runtime.nim`) had no `else` twin binding a never-assigned
    ## `result` path's `funcApp` to `defaultZero(cb.retTy, ...)` -- the
    ## SAME shape R2 (89->90, below) fixed for the `isCall` arm, never
    ## applied to the shared closure-call implementation despite a prior
    ## commit's comment falsely claiming it already handled this shape. See
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ## N27 (HOF-over-placeholder-seq guard, HIGH soundness) carries it
    ## forward again, 96->97: `lowerHofCall` now declines through the R1
    ## chokepoint before any placeholder-sensitive read -- see
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ## N28 (collector root/receiver acceptance by symbol identity, MEDIUM
    ## soundness) carries it forward again, 97->98: `markSymOrRootParam`
    ## now tests true symbol identity (`containsSym`/`sameSym`) instead of
    ## printed-name equality -- see `symexWalkerVersion`'s own doc comment
    ## (`canonicalize.nim`) for the full writeup.
    ## D2 (round-6 review remediation, confirmed Medium resource-budget
    ## undercount) carries it forward again, 98->99: `isVariantConstructSym`'s
    ## `maxVariantConstructorFieldAllocs` check now costs each arm field via
    ## the new recursive `allocCostOf` helper (`smt/types.nim`) instead of a
    ## flat field COUNT -- a composite arm-field type (array/tuple/nested
    ## variant) now contributes its true leaf-allocation cost, so a shape
    ## that previously passed the flat count may now classify
    ## `beBudgetExhausted` -- see `symexWalkerVersion`'s own doc comment
    ## (`canonicalize.nim`) for the full writeup.
    ## N31 (two-hop literal-seeded scan counter inside a block:, HIGH
    ## soundness) carries it forward again, 99->100: `iekStrSubstr`'s CR-17
    ## slice-bound decline now degrades in-band instead of raising -- see
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ## N36 (round-6 fix round 4, raw-raise-in-lower CLASS closure, HIGH
    ## soundness) carries it forward again, 100->101: every classified raise
    ## `lowerStrArm` can raise now converts in-band at a single chokepoint
    ## (not just `iekStrSubstr`'s one CR-17 site), plus `isVariantReassign`'s
    ## `defaultZero` call and `isIndex`'s two raw declines -- see
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup.
    ## N37 (round-6 fix round 4, raw-raise-in-lower CLASS residue closure,
    ## HIGH soundness) carries it forward again, 101->102: `iekSeqSlice`'s
    ## two raw declines and `isRaise`'s bare-reraise decline now degrade
    ## in-band instead of raising (both empirically confirmed to produce a
    ## false `sxUnsat` under block nesting pre-fix); `lowerHofCall`'s inline
    ## map/filter plus a third, previously-unenumerated `lowerSeqLit` caller
    ## now guard `allocateSeqDataRaw` with `isBackedSeqElemTy` instead of
    ## calling it unguarded -- see `symexWalkerVersion`'s own doc comment
    ## (`canonicalize.nim`) for the full writeup.
    ## N39 (round-6 fix round 5, closing a mis-scoped safety certification in
    ## the raw-raise CLASS) carries it forward again, 102->103:
    ## `isVariantConstructSym`/`lowerVariantLit` now guard their per-arm-
    ## field `allocateSym` calls with a new `unallocatableFieldIssue`
    ## predicate instead of calling it unguarded -- `isVariantConstructSym`'s
    ## half is a confirmed false `sxUnsat`-under-block-nesting -> honest
    ## `sxUnknown` verdict flip; `lowerVariantLit`'s half is a
    ## certification-accuracy hardening fix (mechanism argument, no isolable
    ## flip observed) -- see `symexWalkerVersion`'s own doc comment
    ## (`canonicalize.nim`) for the full writeup.
    ## N40 (round-6 fix round 6, allocateSym totality) carries it forward
    ## again, 103->104: `allocateSym` no longer raises for classifiable
    ## input at any call site -- the raw-raise-in-lower CLASS's last five
    ## sites now degrade in-band via a new `allocDegrade` chokepoint; a
    ## `unallocatableFieldIssue` false negative (non-string-key Table) is
    ## also closed; the pre-walk param-entry boundary keeps its whole-run
    ## raise semantics by design -- see `symexWalkerVersion`'s own doc
    ## comment (`canonicalize.nim`) for the full writeup.
    ## N42 (round-6 fix round 7, deref-read taint) carries it forward again,
    ## 104->105: the heap-deref READ arm (`isDeref`, `runtime_heap.nim`) now
    ## drains any `allocateSym` degrade from its heap-array materialisation
    ## into the reading path's own SND-1 taint (previously only a global
    ## `w.sawUnknown` sync, insufficient under ADR-0012 D2's sxSat-wins
    ## precedence for a path whose OWN allocation degraded); `liftHeapValue`
    ## gains an `itUninterp` arm (was an uncaught crash, masking the gap) so
    ## the fix is actually reachable instead of pre-empted by that crash --
    ## see `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for
    ## the full writeup.
    ## Round-6 lows slice (fix round 8): N11/N17/N25 collector/veto
    ## symbol-identity fixes are verdict-affecting (a missed sxUnknown
    ## degrade can now close as a genuine proof); N23/N3 are hardening only.
    ## 105->106.
    ## Round-6 lows slice (fix round 9): N34/N38, a shared block lone-
    ## statement mis-parse fix in `parseStmtInner` -- verdict-affecting (a
    ## single-statement `block:` body now gets its genuine sxSat/sxUnsat
    ## verdict instead of a spurious unclassified sxUnknown). 106->107.
    ## Round-6 lows slice (fix round 10): N15/N30/N41 close three
    ## weInternalWalkerFault-masked crashes (field-placeholder indexing,
    ## closure string-return sort wrapping, compound-value sort derivation)
    ## with their correct classified decline kinds; N12 is message-rendering
    ## only -- see `symexWalkerVersion`'s own doc comment (`canonicalize.nim`)
    ## for the full writeup. 107->108.
    ## Round-6 N47 re-test round: two `iekSeqAdd` value declines converted
    ## from raw raise to N36's in-band degrade idiom, closing a C-backend
    ## goto-exception hazard N36's own audit tool missed -- see
    ## `symexWalkerVersion`'s own doc comment (`canonicalize.nim`) for the
    ## full writeup. 108->109.
    ## Round-6 N48 re-test round (same v109 -- no further bump):
    ## allocateSym's itTable value-type doAssert escape from the N40
    ## totality chokepoint fixed to route through allocDegrade -- see
    ## `symexWalkerVersion`'s own doc comment for the full writeup.
    ## Round-6 diagnosis follow-up to N47: `iekSeqAdd`'s degraded-receiver
    ## placeholder now carries its ORIGINAL decline reason/kind
    ## (`tUnsupportedFieldSeq`'s new `kind` param, mirrored onto the runtime
    ## `SymVal`), so a downstream benign read (`.len`/`[]`) of the SAME
    ## receiver reports that decline instead of fabricating a misclassified
    ## `seNestedSeqUnsupported` -- see `symexWalkerVersion`'s own doc comment
    ## for the full writeup. 109->110.
    ## N46 (round-6 re-review): the raw-raise-in-lower CLASS audit widened to
    ## also scan bare `raise newException(...)` (not just `raise (ref
    ## Symex*)`) across all three walk-reachable files; 15 confirmed LIVE
    ## sites converted to the in-band degrade idiom -- see
    ## `symexWalkerVersion`'s own doc comment for the full per-site writeup.
    ## 110->111.
    ## N46-followup (round-6 re-review): `eqBV`/`neBV`/`cmpBV`/`svLeafEq`/
    ## `iteSV`'s `svSeq` arms now guard-before on `isUnsupportedFieldPlaceholder`,
    ## routing through the classified R1 chokepoint instead of the generic
    ## non-placeholder catch-all -- see `symexWalkerVersion`'s own doc comment
    ## for the full root-cause writeup (R1-eq regressed sxUnknown->sxRaised at
    ## v111 via an unrelated, previously-masked OverflowDefect, not a
    ## soundness hole in the degrade itself). 111->112.
    ## N46-followup-2 (round-6 re-review, heap-raise totality slice): all 13
    ## `runtime_heap.nim` LEDGERED-LIVE sites adjudicated -- 7 converted to
    ## the in-band degrade idiom (verdict-affecting: a WHOLE-RUN abort that
    ## could mask a sibling path's `sxSat` is now a per-path/per-statement
    ## degrade), 6 reclassified `verified-unreachable` -- see
    ## `symexWalkerVersion`'s own doc comment for the full per-site writeup.
    ## 112->113.
    ## Round-6 re-review (items 1-2): `iteSV`'s composite-merge arms
    ## (verdict-affecting -- closes a soundness gap that depended on
    ## caller-shape coincidence, not construction) and `defaultZero`'s
    ## `itSeq` placeholder arm (latent field-mirror gap) -- see
    ## `symexWalkerVersion`'s own doc comment for the full writeup.
    ## 113->114.
    ## Round-6 re-review closing slice: `iteSV`'s `svSeq` genuine-merge arm
    ## (item 1 re-opened -- the v114 entry above claimed it was already
    ## closed) and `tyOf`'s `svVariant`/`svMultiVariant` plain-field
    ## threading (item 2) -- both verdict-affecting; see
    ## `symexWalkerVersion`'s own doc comment for the full writeup.
    ## 114->115.
    ## A1 adjudication (round-2 seed slice): S3 `.high` on a string was
    ## dead code behind A0's low/high-on-type gate (a VALUE argument fell
    ## into A0's non-int-family decline instead of reaching the S3 arm) --
    ## carved out; S10b's `parseFloat` degrade placeholder was svString
    ## unconditionally, crashing (`weInternalWalkerFault`) instead of
    ## classified-declining once compared against a float literal -- now
    ## keyed on `e.strOp` to hand `parseFloat` a float-typed placeholder;
    ## A1 cell 6's `uint(cap - 1)` same-width reinterpret was a B2 decline
    ## mis-scoped as "no primitive modeled" -- `iekConvIntReinterpret` now
    ## retags the SAME Z3 BV bits instead of declining (verdict-affecting:
    ## a genuinely-provable `sxUnsat` cell was reporting `sxUnknown`).
    ## 115->116.
    ## N46-followup-3 (round-6 raise-class-audit category-d closure): closes
    ## the LAST 6 category-d entries `tsymex_r6_n36_raise_class_audit.nim`'s
    ## N46 slice left as an honest backlog -- `rawAnyAstOf`'s composite-kind
    ## `else` CONFIRMED live (container probe: a bare `distinct seq[int]`
    ## PARAMETER crashed the whole run) and converted to the existing
    ## `svTable`/`svSet` `allocDegrade` arm; `coerceIntLit`'s three
    ## non-numeric arms RECLASSIFIED category-c (typed-macro invariant --
    ## Nim's own sem pass excludes a non-numeric proto for an int literal
    ## before this DSL ever sees the AST); `lower`'s `iekField` final `else`
    ## and `storeSeqElem`'s val-kind mismatch CONVERTED defense-in-depth
    ## (unreproduced, matching N46-followup-2's own precedent for its four
    ## unreproduced `refSV.kind`-mismatch sites) -- see `symexWalkerVersion`'s
    ## own doc comment for the full per-site writeup. 116->117.
    ## N46-followup-4 (round-6 raise-class-audit follow-on: ref-to-multi-
    ## variant witness-rendering fix): `extractFromSymVal`'s svRef/svPtr
    ## "no observed pointee" arm fell through to `else: discard` for
    ## `itMultiVariant`, writing no witness leaf at all, while the reader
    ## always tries to render the full pointee unconditionally -- an
    ## unhandled KeyError ("key not found: p.kindA") crashed witness
    ## rendering for a SAT result on a `ref`-to-multi-variant param, even
    ## with zero heap-deref/field-access in the SUT body. Fixed by mirroring
    ## the itTuple arm's default-only treatment -- see `symexWalkerVersion`'s
    ## own doc comment for the full writeup. 117->118.
    ## Bucket-1 re-review fix-slice: four verdict-affecting fixes bumped
    ## together -- item 1 (Critical, `isStringHigh`'s unguarded `n[1]` touch
    ## on a zero-arg `high`-named user proc, a parse-time crash) + item 6
    ## (`low(s)` string-receiver constant-0 carve-out), item 2 (High,
    ## `lowerConvIntReinterpret`'s missing `svInt` arm), item 5 (Medium,
    ## `degradeStrArm`'s `iekStrUnsupported` placeholder now typed from
    ## `IRExpr.strRetTy` instead of an `e.strOp` name lookup), and item 7a
    ## (capability gain: the totality corpus's stale same-width-reinterpret
    ## decline cell updated to the real `sxSat` verdict 9019d90 already
    ## enabled) -- see `symexWalkerVersion`'s own doc comment for the full
    ## per-item writeup. 118->119.
    ## Bucket-2 opening fix-slice (N29, HOF/seq sort-mismatch class):
    ## `lowerSeqLit`'s empty-literal placeholder now allocates a REAL
    ## backed-sort array for a BACKED `elemTy` instead of the generic
    ## Bool-sorted placeholder -- see `symexWalkerVersion`'s own doc
    ## comment for the full root-cause writeup. Verdict-affecting (fixes a
    ## false `sxUnknown` on any `.add`-built seq). 119->120.
    ## N14 modeling slice (RFC-chapulin-hardening bucket-2): real Z3
    ## encodings for seq element assign (`xs[i] = v`), `.pop()`, and
    ## `.del(i)`; parse-time crash fix for `in`/`.contains()` on a seq
    ## (now an honest classified decline instead of a macro-expansion
    ## abort) -- see `symexWalkerVersion`'s own doc comment for the full
    ## per-op writeup. 120->121.
    ## N49 fix (RFC-chapulin-hardening bucket-2, N7 design round): a dotted-
    ## field lvalue mutation (`obj.seqField.add(x)`, plain OR variant-arm
    ## object fields) used to crash at compile time; now an honest parse-
    ## time classified decline (`isKnownMutatingReceiverCall`) -- see
    ## `symexWalkerVersion`'s own doc comment for the full root-cause
    ## writeup. 121->122.
    ## N46 audit determinism fix (RFC-chapulin-hardening bucket-2):
    ## `mergeClosureExitHeap`'s per-type-key ITE merge (`runtime.nim`) now
    ## sorts `ePath.heaps`'s keys before building `Z3_mk_ite` terms instead
    ## of iterating the unordered `Table[string, Z3AnyAst]` directly -- see
    ## `symexWalkerVersion`'s own doc comment for the full writeup. 122->123.
    ## RFC-0005 s1: `case`/`if` in EXPRESSION position now A-normalises into
    ## the existing statement lowering instead of declining
    ## `feUnsupportedExprKind` — a verdict-class change (whole-query
    ## sxUnknown -> real verdicts), so the walker bumps. 123->124.
    ## RFC-0010 B4 (config-discipline audit): `maxClosureInlineCount` and
    ## `maxBytesEncodingLen` now guard their enforcement sites with
    ## `cap > 0 and`, so an explicit `ResourceBudget(<field>: 0)` behaves as
    ## unlimited instead of exhausting on the very first use — a verdict-class
    ## change (a SUT whose target lived behind exactly one of these two
    ## guards previously degraded to `sxUnknown`; it now reports the real
    ## verdict), so the walker bumps. `maxLoopUnwind`'s two k-unroll sites are
    ## deliberately UNCHANGED (see `ResourceBudget`'s own doc comment,
    ## `smt/types.nim`, for the hang-safety reason 0 cannot mean unlimited
    ## there). 124->125.
    ## Issue #161 slice 1 (the floor): a `promoteSound` param is now
    ## allocated `svInt` WITH its static Nim `ziWidth`/`ziSigned`, so
    ## `lowerArith` keeps pushing `overflowCondInt` for it -- promotion
    ## changes the ENCODING, never the defect semantics. A reachable
    ## `OverflowDefect` on arithmetic derived from a promoted param answered
    ## `sxUnsat` at 125 (a false negative) and answers `sxRaised` at 126.
    ## 125->126.
    ## Issue #161 slice 2 (the prune): `lowerArith` now tries to DISCHARGE
    ## the overflow obligation statically -- composing the operands'
    ## intervals and testing the result against `intBounds(width)` -- before
    ## emitting the fork, and the run reports a new observable,
    ## `SymexResult.obligations`. Verdicts are unchanged where the solver
    ## terminated, but a budget-exhausted run that answered `sxUnknown` at
    ## 126 can answer `sxUnsat`/`sxSat` at 127. 126->127.
    ## Issue #161 slice 3 (unchecked arithmetic): with `acOverflow` absent
    ## from `SymexSettings.arithChecks`, `isExact` (BV, wraps by
    ## construction) and `isOptimised` (unbounded Z3Int, does not wrap) used
    ## to disagree -- `if a*b < 0` over `range[0'i64..4e9]` answered
    ## `sxUnsat` under `isOptimised` at 127 and answers `sxSat` at 128,
    ## matching what `isExact` said all along. 127->128.
    ## Issue #162 (range base type): `classifyType` returned
    ## `tInt(64, signed = true)` for every `range[lo..hi]`, discarding the
    ## base type the bounds are written in, so `range[0'i32..100_000'i32]`
    ## was checked against a 64-bit overflow window instead of int32's.
    ## `a * b` over that type answered `sxUnsat` under BOTH integer modes at
    ## 128 and answers `sxRaised` at 129. 128->129.
    ## Issue #162, second defect (range bounds on non-param positions):
    ## `ClassifiedType.range` was plumbed only into `IRParam`, so a
    ## range-typed object FIELD carried its bounds nowhere -- the model
    ## could pick an out-of-range value and witness construction raised
    ## `RangeDefect` out of the CALLER'S OWN process. The bounds now live on
    ## `IRType` so fields, nested fields, array/seq elements all inherit the
    ## constraint through `allocateSym`'s existing recursion. `if b.lo > 100`
    ## over a field declared `range[0..100]` answered `sxSat` at 129 and
    ## answers `sxUnsat` at 130; this is also a CANONICAL FORM change
    ## (`canonicalize(IRType)`'s `itInt` arm now encodes the bounds), so two
    ## programs differing only in a field's declared range no longer share a
    ## cache entry. 129->130.
    ## Issue #163: the `#137` opaque-call arm now pushes a classified
    ## `feOpaqueCallUnmodelled` naming the callee instead of setting
    ## `w.sawUnknown` bare and letting the Invariant-7 backstop report
    ## `weInternalWalkerFault`. Not a verdict change — an `r.errors` change,
    ## and `r.errors` is cached, so a v130 entry would replay the old
    ## misdiagnosis. 130->131.
    ## Issue #163 slice 4: an opaque call the parser proves inert
    ## (statement position, every argument plainly value-typed --
    ## `isInertOpaqueCall`, dsl_parser.nim) no longer taints the walk --
    ## `stmt.opaqueInert` makes the `#137` arm a no-op. A VERDICT change (a
    ## target reachable only past an `echo` now reports its real verdict
    ## instead of `sxUnknown`), and `canonicalize`'s `isCall` arm now encodes
    ## `;inert=` so a v131 entry never replays the old conservative answer.
    ## 131->132.
    ## Issue #163 wiring-audit remediation: ONE bump covering five verdict
    ## changes (W2 seq elements, W4 ref-object fields, W3 char-range alias,
    ## W7 enum domain, W6 variant-disc else arm) -- see
    ## `symexWalkerVersion`'s own doc comment for why one and not five.
    ## 132->133.
    ## W9 (overflow obligation keyed on the left operand only) landed after
    ## 133 and changes verdicts, so it takes its own number. 133->134.
    ## RFC-0005 S1c (the verdict rule: tainted paths solved into a
    ## candidate pool, tainted raises routed, ordered procedure). 140->141.
    ## RFC-0005 S4 (the `allocDegrade` funnel classified: the fresh-symbol
    ## heap pointee read is `dcFreshSymbol`, so an over-taint-only run can
    ## now prove `sxUnsat`). 141->142.
    ## RFC-0005 S5 (the `degradeStrArm` funnel classified: bytes/replaceAll/
    ## regex-replace/split/join declines are `dcFreshSymbol` once they lower
    ## their operands first; rune decode split off as `seRuneDecodeSymbolic`).
    ## 142->143.
    ## RFC-0005 S6a (the budget family classified: `beBudgetExhausted` split
    ## into the k-unroll survivor (dcFabricated), `beBudgetExhaustedPrune`
    ## (dcOmitted) and `beBudgetExhaustedUnmodelled` (dcSubstituted)).
    ## 143->144.
    ## RFC-0005 S6b (`feUnsupportedOp` split into the fresh-symbol
    ## `feUnsupportedOpHavoc` and the boundary `feUnsupportedOpAborted`;
    ## halts dcOmitted; `heNewFieldZeroUnsupported` dcFreshSymbol;
    ## `eeUnknownExnType` taints). 144->145.
    ## RFC-0005 S7 (closure / HOF declines taint the path via
    ## `closureDegrade`; per-occurrence closure result; closure raises routed;
    ## exit coverage; the parseInt digits-gate pool deleted). 145->146.
    ## RFC-0005 S10 (§2.3 rule 3: candidates replayed against the real fn by
    ## both entry macros; `parseInt`'s raise split into a clean exact half
    ## and an `seParseIntLaxSyntax`-tainted lax half). 146->147.
    ## RFC-0005 S8 (`DeclineScope` on every decline; the i3 annotation
    ## channel retires `feTransparent*` from the veto; `isUnsafeCast` records
    ## its reach; concept violations never register). 147->148.
    ## RFC-0005 S8b (bodiless importc callees take the opaque arm; parseInt
    ## follows rawParseInt -- `+` sign, int range, `_` continues tainted;
    ## `exnTypeTable` follows Nim's tree, `ArithmeticDefect` et al.). 148->149.
    ## RFC-0005 S8c (builtin models apply only when the resolved callee is
    ## the stdlib symbol; a user overload is walked as a user call; user
    ## converters walk; the DSL markers match by declaring module; the
    ## name-only `replaceAll`/`bytes`/`inc(ptr)` models removed, `replace` is
    ## all-occurrence). 149->150.
    ## RFC-0005 S8d (type heads resolved by symbol: a user type named like a
    ## stdlib/builtin type -- `seq`/`Table`/`HashSet`/`Natural`/`int8`/
    ## `bool`/`Rune` -- is not modelled as it). 150->151.
    ## RFC-0005 S9 (both blanket vetoes deleted; an unreached parse-time
    ## decline is a `sevHint`; an unplaced one blocks both directions; walk
    ## dedup keys on message and anchor; a closure reads a captured `var` by
    ## reference, `ceCaptureByRefUnmodelled` where it cannot). 151->152.
    ## RFC-0005 S8e (names keyed by symbol: a shadowing local gets its own
    ## env slot, `name__scN`; generic callees keep node types through
    ## monomorphization; witnesses name types by symbol). 152->153.
    ## RFC-0005 S8f (a table's / set's size is tied to its present key terms
    ## at every check; table/set/seq witnesses render `len` entries). 153->154.
    ## RFC-0005 S8g (float -> int never raises: exact in range, a
    ## `feConvFloatToIntUndefined`-tainted fresh value outside; unary-minus
    ## overflow; `split(s, "")`; `new(int)` zero-init; slice / `del` defect
    ## classes; the `else:` arm of a symbolic discriminator reassignment).
    ## 154->155.
    ## RFC-0005 S8h (ref witnesses from the model's input heap: nil, aliasing,
    ## recursive cells and cycles, refs in by-value fields). 155->156.
    ## RFC-0005 S8i (div/mod of low(T) by -1, truncating mod, uint64 -> float,
    ## int -> range conversions, declined-construction reassignment, the
    ## concolic if-walker's raise drain). 156->157.
    ## RFC-0005 S8j (the SUT's own `return` lowered and drained, an inline
    ## `ref <case object>` field's sort, narrowing int conversions, one range
    ## check per store). 157->158.
    ## RFC-0005 S8l (finally on a return exit, `defer:`, named ref variants,
    ## the heap discriminator write's branch check, an inline ref to a
    ## multi-variant). 158->159.
    ## RFC-0005 S8m (finally on break/continue, labelled blocks, sort-checked
    ## Z3 construction, ref locals and casts, nil ref locals, a closure's
    ## bare return). 159->160.
    ## RFC-0005 S8k (the `maxSeqLen` query cap, loop-iteration feasibility
    ## pruning, no replay through a nil dereference). 160->161.
    ## RFC-0005 S8n (concolic closure conditions decided, a callee's unwritten
    ## `result` read as zero, the variant zero value, variant closure
    ## results). 161->162.
    ## RFC-0005 S8o (byte tests matched by decl kind, byte-vs-byte and
    ## byte-vs-input character forms, constant index folding, a bounded
    ## concolic pc check). 162->163.
    ## RFC-0005 S8p (distinct / multi-variant result binding, the
    ## multi-variant zero value, the SUT's unwritten `result`, value field
    ## writes, char `add`, structured closure results). 163->164.
    ## RFC-0005 S8q (a B3 scan-pair offset param allocated as a stamped
    ## Int, a conjunctive symexAssume split per conjunct). 164->165.
    ## RFC-0005 S8s (`seq[uint8]` literal elements, else-arm discriminator
    ## domains and zero values, array results, variant field and positional
    ## tuple writes). 165->167 (166 is S8r's).
    ## RFC-0005 S8t (and/or chains lowered with nested guards, Q1/B0,
    ## pair-loop and B4 offsets and `isExact` offsets allocated as stamped
    ## Ints). 167->168.
    ## RFC-0005 S8u (else-covered constructors, local tables and sets,
    ## `new(x)`, ref / table / set results, bool axes, distinct / ref /
    ## container zero values, array element writes). 168->169.
    ## RFC-0005 S8w (alternating and/or chains joined, Case 2/3 guards with
    ## continue rotated, turned-down B4 offsets stamped and wrapping).
    ## 169->171 (170 was reserved for S8v).
    ## RFC-0005 S8aa (unchecked zero divisors trap, the short-circuit join
    ## over store shapes and multi-path operands, B6 negative starts, Int
    ## same-width reinterprets). 171->172.
    ## RFC-0005 S8v (step 1c carries the sequence functions' ranges).
    ## 172->173.
    ## RFC-0005 S8ae (step 1c's facts link contains / prefixof / suffixof /
    ## indexof / last_indexof / slices, and range at / substr / to_code /
    ## to_int / sequence equalities). 173->174.
    ## RFC-0005 S8ad (a borrowed result of a distinct type no parameter
    ## carries allocates its sort; linear bounds on Int quotients).
    ## 174->175.
    ## RFC-0005 S8y (implied byte-domain constraints dropped; a tainted hit
    ## as deep as an exhausted one declined unsolved). 175->176.
    ## RFC-0005 S8z (array low bounds, aliases and symbolic-index writes,
    ## range discriminators, enum zero values, closure results, narrow
    ## table values and set elements). 176->177.
    ## RFC-0005 S8ac (var-parameter write-back, inner finally under an
    ## outer except, masked shift counts, the linear unchecked div wrap,
    ## the join over allocation and table / set / distinct / variant
    ## state). 177->178.
    ## RFC-0005 S8aj (local arrays, objects and seqs are zero-initialised;
    ## an Int and a bitvector merge through reconcileInt; the next window
    ## of the Int div/mod pair). 178->179.
    ## RFC-0005 S8ao (`add` on a dotted seq field is modelled through the
    ## field path; `itUninterp`'s zero decline is proven, not widened).
    ## 179->181.
    ## RFC-0005 S8ai (step 1c's links follow equality classes; replace_all
    ## / in_re / from_int / nonzero-start indexof / word-equation facts;
    ## last_indexof queries take step 1c). 181->182.
    ## RFC-0005 S8ag (a one-character `str.indexof` lowers to a fresh Int
    ## with split axioms; a tainted SAT after half the budget bounds later
    ## hits as a budget-out does). Provisional 183.
    ## RFC-0005 S8am (seq element compound-assignment; seq element
    ## assignment checks the index bound before the RHS; low/high on an
    ## array value; array[bool, T]; char/byte/uint8 Table values and
    ## HashSet elements are reachable witness parameters). Provisional 183.
    ## RFC-0005 S8an (nested routines with captures; globals threaded
    ## through calls; `addr x` as a `ptr` cell for a call; overloads and
    ## same-named nested routines keyed apart). Provisional 183.
    ## RFC-0005 S8ap (compound-sort fields of a ref object are leaf-split
    ## heap cells; dotted-field del/insert/incl/excl/[]=/[i]= and dotted
    ## string add; an itUninterp var declines with its own kind).
    ## Provisional 183.
    ## RFC-0005 S8aq (step 1c no longer needs step 1 to reach UNSAT; the
    ## dropped "L is at least every found index" link, reformulated as a
    ## ground fact; str.replace_all reachable under this project's own
    ## opt-in -d:z3WithSeqReplaceAll). Provisional 187.
    ## RFC-0005 S11 (the cache value carries the Soundness; the
    ## Invariant-7 backstop fires on an untainting sxUnknown).
    ## Provisional 188.
    ## RFC-0005 batch 1 lands S8ag, S8am, S8an, S8ap, S8aq and S11 as one
    ## walker number. 182->190.
    ## RFC-0005 S8ar (tree-valued heap cells; every backed Table key and
    ## value type; insert; seq[string]; dotted chains rooted at a ref
    ## field; heap-step depth budget). Provisional 191.
    ## RFC-0005 S8at (S8ar's remainder: case-object and tuple heap cells,
    ## array-of-seq merges, distinct-over-composite, in-place element and
    ## Table-value mutation, KeyError, float keys, container Table values).
    ## Provisional 193.
    ## RFC-0005 S8as (if-arm pruning in a recursion; opaque-call write
    ## summaries; a global's entry value; closure write-back; more
    ## `addr` forms; a path-based alias check; an Int-sorted `int`
    ## heap). Provisional 192.
    ## RFC-0005 S8au (copy-in/copy-out through a global or capture
    ## declines; var ptr modelled; every find / rfind needle splits;
    ## consecutive chain facts; the c-notin-t form per Z3 version).
    ## Provisional 194.
    ## RFC-0005 S8av (the cache value carries gaps() on a verdict-cache hit,
    ## closing S11's own "cache hit returns empty gaps" remainder).
    ## Provisional 195.
    ## RFC-0005 S8az (S8av's own remainder: the :sat witness and
    ## :raised:<type> cache slots also carry gaps() on a hit now).
    ## Provisional 199.
    ## RFC-0005 S8aw (regex replace lowered by the walker for a literal, a
    ## one-byte class and a class under `+`; the last_indexof/indexof join
    ## emitted). Provisional 196.
    ## RFC-0005 S8ay (the std/re entry points' own formulas over a
    ## PCRE-faithful reader; re vs rex in the IR; a rejected pattern raises
    ## RegexError). Provisional 198.
    ## RFC-0005 batch 2 lands S8ar, S8at, S8as, S8au, S8av, S8az, S8aw and
    ## S8ay as one walker number. 190->202.
    ## RFC-0005 S8ax (S8as's remainder: a fact-keyed call cache, adaptive
    ## arm checks and call depth, per-cell Int heaps, opaque summaries,
    ## closure environments, evaluation order, address cells, alias
    ## precision). Provisional 197.
    ## RFC-0005 S8ba (temporaries bound, seq[distinct], len <= high(int),
    ## by-reference heap actuals, split axioms built once). Provisional
    ## 200.
    ## RFC-0005 S8bd (bit-vector offset links, seq[distinct] witnesses,
    ## the heap budget bounds a chain, by-reference elements, call results
    ## and generic callees). Provisional 204.
    ## RFC-0005 S8bf (two var / addr heap actuals that may be one cell
    ## through different refs are passed by reference). Provisional 206.
    ## RFC-0005 batch 3 lands S8ax, S8ba, S8bd and S8bf as one walker
    ## number (205-208 are held by slices still running). 202->209.
    ## RFC-0005 S8bb (raises drain in evaluation order; findBounds binds a
    ## compound operand; PCRE leftmost-first selection, captures, replace
    ## over the priority automaton). Provisional 201 (S8ba holds 200).
    ## RFC-0005 S8bc (S8at's remainder: getOrDefault, borrow routines,
    ## leaf-split seq elements, array-element insert, newSeq, Table
    ## iteration, mgetOrPut, inlined-iterator parameter conversions,
    ## seq[char] / seq[enum] witnesses). 193->203 (provisional; batch 2
    ## takes 202).
    ## RFC-0005 S8be (S8ax's remainder: opaque implicit Defects and raise
    ## subtypes, a bounded replay, `{.global.}`, int32 widening, Int-sorted
    ## call returns, tuples of closures, a capture-keyed call cache, element
    ## and case-object address cells). Provisional 205.
    ## RFC-0005 S8bh (var / addr effects of a call through a proc value;
    ## ptr parameters may address a ref object's field; ref conversions
    ## keep identity). Provisional 208.
    ## RFC-0005 batch 4: S8bb, S8bc, S8be and S8bh stacked on batch 3.
    ## 209->217.
    ## RFC-0005 S8bm (step 1 in a context of its own; a slice element's
    ## byte test in character form). Provisional 214. 209->214.
    ## RFC-0005 S8bk (a by-address argument's address is taken at the
    ## call, after every later argument). 209->212 (210, 211 held).
    ## RFC-0005 S8bg (S8bd's remainder: by-reference through a
    ## representation-preserving conversion, a scoped cast decline instead
    ## of a crash, the distinct-chain-aware bijectivity hint). Provisional
    ## 218 (210-217 held by slices still running). 209->218.
    ## RFC-0005 S8bi (closure/HOF/borrow/regex/newSeq nodes as raise sites;
    ## closure exit facts in evaluation order; newSeq and set literals
    ## modelled; fueled replace recursions). Provisional 210 (batch 3 holds
    ## 209, S8bh 208).
    ## RFC-0005 batch 5: S8bm, S8bk, S8bg, S8bi and S8bj stacked on batch 4
    ## (one newSeq lowering; late addresses through a proc value). 217->223.
    ## RFC-0005 S8bj (the backtracking verbs, PCRE's start-of-match scan
    ## and CRLF start skip, the limit start options, UTF mode, `(?m)` and
    ## `(?X)`; replace over the agenda's step table; the libpcre engine in
    ## the cache key). Provisional 211.
    ## RFC-0005 S8bs (a var, addr or by-pointer actual whose variable has
    ## an address cell is bound to that cell; by-value seqs share element
    ## cells). 217->222.
    ## RFC-0005 S8bn (S8bh's remainder: ptr witnesses and targets, proc
    ## fields and methods, `of` / `nil`, hierarchies, parameter tags).
    ## Provisional 215.
    ## RFC-0005 S8bl (S8bc's remainder: var-parameter system magics, the
    ## unbacked-element add, type aliases, mpairs / mvalues, Table length
    ## change, seq-element ref parts and long nested seqs in witnesses).
    ## 203->213 (provisional).
    ## RFC-0005 S8bq (S8bi's remainder: huge newSeq lengths declined, set
    ## values, `re"..."` literals, newSeqUninit read taint, set literals
    ## with non-constant elements). Provisional 220.
    ## RFC-0005 S8bw (S8bn's remainder: typed global reads, in-band
    ## receiver declines, aggregate globals, pointers into case objects and
    ## aggregate containers). Provisional 227.
    ## RFC-0005 batch 6: S8bs, S8bn, S8bl, S8bq and S8bw stacked on batch
    ## 5, and an unbound global receiver read as its entry value. 223->230.
    ## RFC-0005 S8bp (every checkCapped search and the per-thread kind
    ## probes in contexts of their own; a regex membership and a negated
    ## one on one string decided as one). Provisional 219. 214->219.
    ## RFC-0005 S8bu (the signed bv2int bridge's inverse facts and a finite
    ## default queryRLimit). 222->225.
    ## RFC-0005 S8br (S8bk's remainder: a call in a by-address actual's
    ## index is evaluated once, where the argument stands; a check no
    ## snapshot carries declines only when a later argument may write what
    ## the lvalue reads). Provisional 229 (224-228 held). 223->229.
    ## RFC-0005 batch 7: S8bp, S8bu and S8br stacked on batch 6, and a
    ## `var openArray` view a later argument writes declined. 230->237.
    ## RFC-0005 S8bx (S8bl's remainder: the raise lost inside in-walk
    ## witness extraction, witness-render drift, mpairs aliasing, a key
    ## change while iterating a Table, string setLen over a symbolic
    ## string). 213->228 (provisional).
    ## RFC-0005 S8bt (an unverified libpcre declines every regex call; the
    ## rest of S8bj's remainder). Provisional 224.
    ## RFC-0005 batch 8: S8bx and S8bt stacked on batch 7, one location for
    ## an `mpairs` view, a table write seen through it, a raise in an
    ## own-context solve a fault. 237->241.
    ## RFC-0005 S8ce (S8bx's remainder: nim-z3's lifecycle hooks swallowed an
    ## in-flight raise on the C backend, fixed in nim-z3; S8bx's raise hook
    ## removed). 228->238 (provisional).
    ## RFC-0005 S8ca (a call declines in-band when the native stack left
    ## is under one more level's need). 225->233.
    ## RFC-0005 S8by (no (1b)/(1c) after a facts-first SAT; concolic
    ## scratch solves in contexts of their own; a membership below the top
    ## level merged). Provisional 231. 219->231.
    ## RFC-0005 S8cc (a callee's global counts as written only where it
    ## may be; an index call with no symbol is bound once). 237->238.
    ## RFC-0005 batch 9: S8ce, S8ca, S8by and S8cc stacked on batch 8; a
    ## proc-value call's aliasing shapes decline where S8ca's sort lifted
    ## their decline. 241->245.
    ## RFC-0005 S8cn: step 1e, an `mpairs` view and its Table, a seq's element
    ## with its seq, a `let` proc value. 245->251 (provisional, with batch 9 merged).
    ## RFC-0005 S8cq: by-value sharing and a call in a twice-lowered location. 251->252.
    ## RFC-0005 S8cf (PCRE's limits read; the rest of S8bt's remainder).
    ## Provisional 242.
    ## RFC-0005 S8cb (S8bo onto batch 7, and S8bo's remainder). Provisional
    ## 243 (S8bz holds 241, S8cf 242). 237->243.
    ## RFC-0005 S8cd: proc-value results, global entry cells (a false sxUnsat),
    ## case-object globals, set order (false verdicts both ways), receivers,
    ## a leaf pinned to a literal. 245->249.
    ## RFC-0005 S8cl (a bodiless magic is modelled or declines, `unsafeNew`
    ## and `newString` allocate, `setLen` reads after its length). 245->248.
    ## RFC-0005 batch 10: S8cf, S8cb, S8cd, S8cl and S8cr stacked. 245->252.
    ## RFC-0005 S8cs: the stores the walk does not see decline a read.
    ## Provisional 260.
    ## RFC-0005 S8ct (no replay runs in the host process; batch 10 merged).
    ## Provisional 261 (S8cs and S8cu held 260).
    ## RFC-0005 S8cu (a routine compiled with other checks declines by
    ## name). Provisional 260.
    ## RFC-0005 S8bv (S8bq's remainder: set iteration, enum subranges, card,
    ## newSeqUninit). Provisional 253.
    ## RFC-0005 S8bz (S8bw's remainder, on S8cb and batch 9). Provisional 249.
    ## RFC-0005 S8cp item 2 (`{.cast(uncheckedAssign).}` keeps a
    ## discriminator write unchecked; item 1 superseded by S8ct).
    ## Provisional 253.
    ## RFC-0005 S8cq, argument order: a call's argument where the C backend
    ## reads it (`nimArgTemps`). Provisional 263.
    ## RFC-0005 batch 11: S8cs, S8ct, S8cu, S8bv, S8bz, S8cp and S8cq (with
    ## S8cn) stacked on batch 10. 252->264.
    ## RFC-0005 W1 (0.9.1): the user exception hierarchy keys the program,
    ## the `:raised` sentinel carries its witness, and a `:notes` record
    ## carries hints and diagnostics. 264->265.
    ## RFC-0005 W3 (0.9.1 wiring): `items`/`pairs` over a seq model the
    ## iterator's length assert; an inert opaque callee's float checks are
    ## forked; a statement-position opaque call reads its arguments where
    ## the C backend does. 264->267.
    ## RFC-0005 0.9.1 wiring slice W2 (WA-2, WA-7, WA-8, WA-9): a lossy clean
    ## winner is replayed and trusted only on a confirmation, and a confirmed
    ## replay that ended its child after the target marks its witness unsafe.
    ## Provisional 266. Merged with W1 and W3 as 268.
    ## RFC-0005 code review round 1 (R1-01, R1-02, R1-03, R1-04, R1-07,
    ## R1-13): 268->269.
    ## RFC-0005 code review round 2 (SD1, SD2): 269->270.
    ## RFC-0005 code review round 3 (T1, E4): 270->271.
    ## RFC-0005 code review round 4 (exit channels as a module): 271->272.
    ## RFC-0016 W1-a: 272->273.
    ## RFC-0016 W1-c2: 273->274.
    ## RFC-0016 W1-b: 274->275.
    ## RFC-0016 W1-g: 275->276.
    ## RFC-0016 W1-e: 276->277.
    ## RFC-0016 W1-f: 277->278.
    ## RFC-0016 W1-d1a: 278->279.
    ## RFC-0016 W1-d1b: 279->280.
    ## RFC-0016 W1-d3: 280->281.
    ## RFC-0016 W1-d2: 281->282.
    ## RFC-0016 W1-d2c: 282->283.
    ## RFC-0016 W1-m: 283->284.
    ## RFC-0016 WA-A: 284->285.
    ## RFC-0016 WA-B: 285->286.
    ## RFC-0016 CR-A: 286->287.
    ## RFC-0016 K5a: 287->288.
    ## RFC-0016 K5a-2: 288->289.
    ## RFC-0016 K7b: 289->290.
    ## RFC-0016 K3a: 290->291.
    ## RFC-0016 K2b: 291->292.
    ## RFC-0016 K10a-target: 292->293.
    ## RFC-0016 K3c: 293->294.
    ## RFC-0016 K4a-dispatch: 294->295.
    ## RFC-0016 PRC-01: 295->296.
    ## RFC-0016 K4c: 296->297.
    ## RFC-0016 K2c: 297->298 (and K7's `walkRLimit` halt, same number).
    ## RFC-0016 K6 (K6a-c): 298->299.
    ## RFC-0016 K10a-axis: 299->300.
    ## RFC-0016 K10b: 300->301.
    ## RFC-0016 K10d: 301->302 (`SymexSettings.arithChecks` removed; the
    ## canonical settings string loses its key).
    ## RFC-0016 ADM-IR: 302->303 (a declined float row is declined at parse
    ## time, by a marker, not by the walker's abort).
    ## RFC-0016 K10b precision: 303->304 (the tail walk's pins complete an
    ## unmentioned ref `nil`).
    ## RFC-0016 K7 (walker-side charge): 304->305.
    ## RFC-0016 K10b pins (set parameter pinned): 305->306.
    ## RFC-0016 K10b containment (pins and tail walk leave no degrade): 306->307.
    ## RFC-0016 int5 (modelPins over the path's own heaps): 307->308.
    ## RFC-0016 PRC-07 (range half): 308->309.
    ## RFC-0016 PRC-02 (a re-exec replay carries proc values, routine globals
    ## and hooks; a method declines naming its overrides): 309->310.
    ## RFC-0016 PRC-07 float half (a routine with `nanChecks`/`infChecks` on
    ## is walked as compiled, its float `+ - * /` forking the float checks):
    ## 310->311.
    ## RFC-0016 W3-z R1 (`tUndefined` hits the `{.noinit.}` read): 311->312.
    ## RFC-0016 W3-z R2 (a replay candidate's tail is walked): 312->313.
    ## RFC-0016 W3-z P1 (opaque scan polarity): 313->314.
    ## RFC-0016 W3-z R3 (the main walk reads the opaque scan): 314->315.
    ## RFC-0016 W3-z R5 (a diagnostic raise carries its soundness in the notes
    ## record): 315->316.
    ## RFC-0016 W3-z R4 (concolic float -> int conversion is a defined fact):
    ## 316->317.
    ## RFC-0016 W3-z R6 (the winner's tail walk forks an open branch):
    ## 317->318.
    ## RFC-0016 W3-z P8/P9 (`isMainModule` folds from the using module;
    ## `offsetof` in expression position folds to its literal): 318->319.
    ## RFC-0016 P10 (isInf/isFinite/isNormal leave the by-name lowering):
    ## 319->320.
    ## RFC-0016 W3-z P2 (closure iterator check scope): 320->321.
    ## RFC-0016 W3-z P3 (stdlib axis on iterators and proc values): 321->322.
    ## RFC-0016 W3-z P4 (field place of the pragma axis): 322->323.
    ## RFC-0016 W3-z P5 (an and/or operand reading a noinit local is guarded):
    ## 323->324.
    ## RFC-0016 W3-z K2F-2 (type pragma walk shapes): 324->325.
    ## RFC-0016 K2F-1 (the "may" analyses answer "may" for what they did not
    ## read; a writing magic in a `lent` loop body declines): 325->326.
    ## RFC-0016 K2F-4 (sentinel polarity: an inline iterator's array or set
    ## constructor argument is re-read at each use): 326->327.
    ## RFC-0016 K2F-5 (a `var`/`lent` call result passed to a by-value formal
    ## is the location the call returns, not a fresh value): 327->328.
    ## RFC-0016 K2F-3 (the footprint and effect scanners over-approximate what
    ## they did not read; a call through a proc value in an opaque body writes
    ## any variable): 328->329.
    ## RFC-0016 W3-z P7 (float-check gate reads inline iterator bodies):
    ## 329->330.
    ## RFC-0016 W3-z P11 (inline iterator inside an inline iterator): 330->331.
    ## RFC-0016 W3-z P13 (break/continue in an inline-iterator for-body):
    ## 331->332.
    ## RFC-0016 W3-z P6 (declined nil placeholder degrades in a composite
    ## slot): 332->333.
    ## RFC-0016 W3-z P6b (a nil case-expression arm binds its temp): 333->334.
    ## RFC-0016 W3-z P14 (Conv of a nil literal builds the target's nil; a
    ## block expression lowers as a scoped statement-list expression):
    ## 334->335.
    ## RFC-0016 W3-z P16 (cast of zero/nil to a ptr is the target's nil):
    ## 335->336.
    ## RFC-0016 W3-z P3b (declined rows for countup, countdown): 336->337.
    ## RFC-0016 W3-z P15 (countup/countdown modelled natively): 337->338.
    ## RFC-0016 W3-z P17 (a `..` bound read once; unsigned counters): 338->339.
    ## RFC-0016 W3-z P18 (signed narrow counters): 339->340.
    ## RFC-0016 W3-z int2 fixups (exportc field inert, ...): 340->341.
    ## RFC-0016 W3-z int2 fixups (a string-backed seq[byte] param is
    ## pinned): 341->342.
    ## RFC-0016 W3-z R9 (the tail walk's own budget): 342->343.
    ## RFC-0016 W3-z R7 (a replay names a proc-valued variable's routine):
    ## 343->344.
    ## RFC-0016 W3-z R8 (a closure global's start value read at run time; a
    ## proc-valued variable's callee ordered): 344->345.
    ## RFC-0016 W3-z R10 (a start-value closure with an environment named
    ## by the replay settle): 345->346 (343->344 on its own branch).
    ## RFC-0016 W3-z R11 (a start-value closure whose environment holds
    ## strings or seqs keeps the routes and crosses the wire): 346->347
    ## (344->345 on its branch).
    ## RFC-0016 W3-z R12 (a start-value closure of a foreign or library type,
    ## or nested twice, keeps the routes; values of one type cross): 347->348
    ## (345->346 on its branch).
    ## RFC-0016 W3-z R8 follow-up (`heldWalk`'s held-set snapshot is a `var`,
    ## not a `let` the VM aliases): 348->349.
    ## RFC-0016 W3-z int4r (the tail budget is the run's, shared by its tail
    ## walks; closure sorts held until the decl holds them): 349->350.
    ## RFC-0016 W3-z int4s (the S8cn lent-loop decline is a seq's or an
    ## array's, never a builtin set's): 350->351.
    ## RFC-0016 W3-z int4x (a tail-walk branch's first scratch check carries
    ## the `pc` slice that defines its free symbols): 351->352.
    ## RFC-0016 W3-z int6 (a tail-walk branch both of whose asks are UNSAT is
    ## on a path the pins contradict, and is not followed): 352->353.
    ## RFC-0016 W3-z int7 (a run walks the tail once per distinct pins; replay
    ## candidates with the same pins share one walk): 353->354.
    ## RFC-0016 0.10.0 review H2+H3 (the tail walk reads a token's ub kinds;
    ## `modelPins` pins no havoc epoch): 354->355.
    ## RFC-0016 CR3 (H7 `setLenUninit` is a may-write magic; H4 a `for`
    ## bound is read as Nim's inliner binds it): 354->356.
    ## RFC-0016 CR-4 (a routine `{.noinit.}` result starts unwritten; the
    ## routine pragmas with no reader decline): 354->357 (the slice's
    ## reserved version).
    ## RFC-0016 0.10.0 review H1 (closures sharing one environment share it
    ## on the re-exec replay wire): 354->358, the slice's reserved number.
    ## RFC-0016 0.10.0 review F1 (the opaque scan asks the definedness table:
    ## a signed zero divisor is undefined under `-fwrapv`): 358->359.
    ## RFC-0016 0.10.0 review int8 (the bound walk fails closed at a node
    ## kind it does not list): 359->360.
    ## RFC-0016 review D1 S3 (the opaque scan classes an operand by its
    ## width): 359->361 (360 is the int8 integration's).
    ## RFC-0016 review D1-F2 (every routine body stamps its regime): 361->362.
    ## RFC-0016 review R2-1 (lambda alias bodies are stamped): 362->363.
    ## RFC-0016 review R3-1 (a labelled block is reconciled again): 363->364.
    ## RFC-0016 review R4-1 (a labelled block reconciles its exits only): 364->365.
    ## RFC-0016 review R5-1/R5-2 (reconciled only where effects are
    ## produced: leaves, a compound's own guards, a `return`'s value): 365->366.
    ## RFC-0016 review R7-1 (a bare `return` of a closure call reconciles the
    ## cells it wrote before it parks): 366->367.
    ## RFC-0016 review R7-4 (the follow `while` asks under its guard's
    ## facts): 367->368.
    ## RFC-0016 review R8-1 (a closure-call `case` scrutinee, or a membership
    ## key under a loop guard, is applied once): 368->369.
    ## RFC-0016 K7c (a flip past a follow `while` cut is not offered; a cut
    ## run's flip carries the collect errors): 369->370.
    ## RFC-0016 W4 H1b (HRV-32, a variant constructor under a `case`
    ## expression narrows to the branch's tags): 370->371.
    ## RFC-0016 K9c follow-up (an unbacked-element seq access decides or
    ## declines classified; a declined named object's pointer is one sort):
    ## 371->373 (372 is CRH-07's).
    ## RFC-0016 K9c-g (the rest of the unbacked-element class, decided at
    ## `seqElemAt` and `seqStoreArrs`): 373->374.
    ## RFC-0016 S8cg (a `var openArray` view a later argument writes is read
    ## at the call; 372-374 are held by other branches): 371->375.
    ## RFC-0016 W4 S8ch (PRC-30, a module-level variable's address is its
    ## own cell in every frame; an address cell's pointer is its own cell):
    ## 371->376 (372..375 reserved by in-flight branches).
    ## RFC-0016 W4 perf (a tail walk's branch asks carry only the pools they
    ## reach; 372-376 reserved): 371->377.
    ## RFC-0016 W4 perf (only a replay-confirmed candidate's tail is
    ## walked): 377->378.
    ## RFC-0016 W4 perf (a pinned regex call's value is folded into the
    ## branch asks; 379-380 reserved): 378->381.
    ## RFC-0016 F1 hotfix (`searchDfa` reads `vok` after its state loop;
    ## 382-400 reserved): 381->401.
    ## RFC-0016 F2 hotfix (a SKIP:NAME without its MARK under
    ## LIMIT_RECURSION declines; 402-411 reserved): 401->412.
    ## RFC-0016 S8ci (a query's own context makes its terms in Z3's
    ## translation order): 374->379.
    ## RFC-0016 S8ci follow-up (an own-context search's second half runs
    ## without Z3's cheap equality search): 379->384.
    ## RFC-0016 S8ci uneven split (Z3's defaults get seven eighths of the
    ## bound, not half): 384->389 (385-388 reserved).
    ## RFC-0016 CRH-07 (a `count` value is defined in `regexRecDefConds`;
    ## `checkExact` owns its substituted terms): 369->372 (370 and 371 are
    ## the integration head's).
    ## RFC-0016 W4 S8cp-r (PRC-34: record `==` over atom fields, a type
    ## section in a routine body; 382-390 reserved): 381->391.
    ## RFC-0016 W4 S8cp-r (PRC-34: whole-seq `==` over an atom element):
    ## 391->392.
    ## RFC-0016 W4 S8cp-r (PRC-34: quantifier-free whole-seq `==`; a record
    ## with a non-atom field walks system's `==` instance; 393 reserved):
    ## 392->394.
    ## RFC-0016 W4 S8cp-r (PRC-34: whole-seq `==` with no length bound over
    ## masked data arrays; 395-398 reserved): 394->399.
    ## RFC-0016 W4 S8cp-r (PRC-34 / PRC-23: a store through a seq of
    ## seqs; a seq of seqs parameter's witness reader): 399->400.
    ## RFC-0016 W4 rv0005-lows (a replay's child that never took its
    ## witness, or a resource limit stopped, is no crash; a value nested
    ## past the wire's depth declines; 382-403 reserved): 381->404.
    ## RFC-0016 W4 rv0005-lows part 2 (a replay-settled claim of a program
    ## whose foreign body or proc-variable target the key cannot see is not
    ## stored; 405 reserved): 404->406.
    ## RFC-0016 W4 rv0005-lows part 3 (the key carries the toolchain's
    ## `lib/` and binary digest, `|tc=`; a concolic flip solves with the
    ## walker's run-wide facts): 406->407.
    ## RFC-0016 W4 rv0005-lows part 3 (INT-32: a replay killed at its bound
    ## is stored, one ended from outside is not, a refused lossy winner is
    ## `rsRefused`, malformed gaps miss, the strongest raise per type is
    ## kept; 407 reserved): 406->408.
    ## RFC-0016 W4 rv0005-lows part 5 (INT-36: a statement's stray taint
    ## reaches the findings it filed; 409-412 reserved): 408->413.
    ## RFC-0016 W4 rv0005-lows part 6 (INT-34: a key starts with the walker
    ## version that wrote it, not `sx2:`; 414-415 reserved): 413->416.

  test "CR-2 sub-test 5a: the key starts with the walker version":
    ## RFC-0016 INT-34. `w<walker>:` and a 64-digit SHA-256, so a key names
    ## the walker that wrote it; the fixed `sx2:` of walkers before 416 is
    ## gone, and a change of walker changes the prefix as well as the digest.
    let prog = SymexProgram(body: mkBlock(@[]))
    proc key(w: string): string =
      symexCacheKey(prog, tAssertionViolation(), defaultSymexSettings(),
        z3Version = "z", nimVersion = "n", walkerVersion = w,
        renderingVersion = "r", buildSeg = "b")
    let k = key(symexWalkerVersion)
    check k.startsWith("w" & symexWalkerVersion & ":")
    check k.len == ("w" & symexWalkerVersion & ":").len + 64
    check not k.startsWith("sx")
    check walkerVersionOfKey(k) == some(symexWalkerVersion)
    check walkerVersionOfKey(key("415")) == some("415")
    check k[^64 .. ^1] != key("415")[^64 .. ^1]
    ## RFC-0016 INT-58 / INT-60 (an undecided undefined side is asked again
    ## under `queryRLimit`; `len` of an array folds; 382-416 reserved):
    ## 381->417.
    ## RFC-0016 INT-64 (`for a, b in items(c)` over tuples unpacks each
    ## element, so `toTable` is walked; 418-421 reserved): 417->422.
    ## RFC-0016 INT-66 / INT-67 / INT-70 (a user-declared binary magic is
    ## the system operator; a borrowed `.` is the base field read; a template
    ## body's type section no longer stops the route scan): 422->423.
    ## RFC-0016 INT-65 (a `pointer` is an address with a nil; a proc value
    ## is a routine or nil; 424-433 reserved): 423->434.
    ## RFC-0016 INT-76 (a `c_longdouble` value declines and halts the
    ## path): 434->435.
    ## RFC-0016 INT-59 / INT-61 / INT-62 (a float interval refutes a query;
    ## a string length's structural bound; 418-420 reserved): 417->421.
    ## RFC-0016 INT-71 (the route scan reads a declaration's type slot as
    ## its names' type; 422-424 reserved): 421->425.
    ## RFC-0016 INT-57 (an integer's rendering is decided without strings;
    ## the solver stall backstop; 426-427 reserved): 425->428.
    ## RFC-0016 INT-57 / INT-74 (a byte and a slice of a rendering are
    ## decided without strings; 429-430 reserved): 428->431.
    ## RFC-0016 PRC-35 (stdlib precision models; 402-413 reserved):
    ## 401->414.
    ## RFC-0016 PRC-35 (`repr` of a string, `=dup` through a user hook;
    ## 415 reserved): 414->416.
    ## RFC-0016 PRC-44 (`=dup` at a sink position its source is surely read
    ## after; 417 reserved): 416->418.
    ## RFC-0016 PRC-45 (`=dup` at the sink positions PRC-44 left declining;
    ## 419 is S8co's): 418->420.
    ## RFC-0016 PRC-46 (`=dup` over a seq, a generic `sink` parameter, the
    ## cursor inference through loops, `try`, `defer`, nested routines;
    ## 421-423 are taken): 420->424.
    ## RFC-0016 PRC-47 (`=dup` over a seq of unknown length, a global-writing
    ## hook, another module, a `sink` tuple or array alias, `except E as e`,
    ## iterators and templates; 425-426 are taken): 424->427.
    ## RFC-0016 PRC-48 (`=dup` in an inline iterator's loop body, each
    ## inlined copy classified on its own; 428 is taken): 427->429.
    ## RFC-0016 PRC-49 (the `=dup` shapes PRC-48 left declining: a cursor
    ## loop variable, a sink in a yielded expression, `try`, `openArray`):
    ## 429->430.
    ## RFC-0016 PRC-50 (an owning loop variable, an alias of a loop
    ## variable, a magic call in the cursor inference): 430->432.
    ## RFC-0016 INT-75 / PRC-51 (a `for` destructuring its variable; the
    ## `=dup` shapes PRC-50 left declining): 432->433.
    ## RFC-0016 INT-78 (an `int` part of a seq's tuple or object element
    ## held as a bit-vector; 434-436 are taken): 433->437.
    ## RFC-0016 INT-79 (a seq literal as a `for` operand is bound to a
    ## temporary, not a walker fault): 437->438.
    ## RFC-0016 INT-80 (seq `&` and `add` of an `openArray` modelled as a
    ## concatenation): 438->439.
    ## RFC-0016 INT-80 (`sequtils.concat` a left fold of the concatenation;
    ## 440 is taken): 439->441.
    ## RFC-0016 S8co (PRC-33: auto-possession next to a property or an
    ## XCLASS, `count` lowerings, `replace`'s facts, the 8.37 JIT's folds,
    ## the SKIP:NAME count across attempts, and the attempt automata's
    ## worlds and re-run depths; 413-418 reserved): 412->419.
    ## RFC-0016 INT-72 (a free Rune is any int32; 413-425 reserved):
    ## 412->426.
    ## RFC-0016 INT-77 (a float range is the closed IEEE interval; 427-435
    ## reserved): 426->436.
    ## RFC-0016 INT-82 (an allocation is apart from the entry state; 437-439
    ## reserved; provisional): 436->440.
    ## RFC-0016 INT-83 (a `pointer` is an address of its own sort; 441-442
    ## reserved; provisional): 440->443.
    ## RFC-0016 INT-84 (a holey enum input ranges over its declared values;
    ## provisional): 443->444.
    ## RFC-0016 INT-85 (a zeroed slot of a type without 0 holds 0;
    ## provisional): 444->445.
    ## RFC-0016 INT-85 float (a zeroed float-range slot holds 0.0;
    ## provisional): 445->446.
    ## RFC-0016 INT-86 (a discarded read the C compiler drops is no
    ## dereference; 445-446 reserved; provisional): 444->447.
    ## RFC-0016 INT-89 (a discarded view computes an address, an index check
    ## runs without the read; 448 reserved; provisional): 447->449.
    ## RFC-0016 INT-89 remnants (a view handed on without the address
    ## wrapper, a discarded `lent`; provisional): 449->450.
    ## RFC-0016 INT-92 (a nil read a call leaves dead is the optimiser's; 451
    ## reserved; provisional): 450->452.
    ## RFC-0016 INT-92 remaining shapes (a dead value through a local, a
    ## forwarded call, a formal, a field; provisional): 452->453.
    ## RFC-0016 INT-87 (a `cstring` is held by value; 445-447 reserved;
    ## provisional): 444->448.
    ## RFC-0016 INT-90 (two typed views of one address agree byte-wise;
    ## 449-450 reserved; provisional): 448->451.
    ## RFC-0016 INT-90b (a padded view object and a view wider than its
    ## owner; 452-453 reserved; provisional): 451->454.
    ## RFC-0016 int6 + INT-93 (a local's address is an object of its own;
    ## INT-80's seq & T element fix): 454->455.
    ## RFC-0016 INT-90d (a view's fact and splice at the program's own
    ## alias; a splice's bit-vector recorded): 455->456.
    ## RFC-0016 K9e (a scan counter's step past its range raises what the
    ## step raises: `OverflowDefect` for `inc`; a range store is checked by
    ## its conversion alone, `;aty=` dropped): 456->457.
    ## RFC-0016 int6 R2-08 (a heap write drains its allocations' taint onto
    ## its own path): 457->458.
    ## RFC-0016 int6 integration (the two above merged): 458->459.
    ## RFC-0016 K2 c_longdouble sentinel (an element, slot, dereference or
    ## cast of the type declines like its other sites): 459->460.
    ## RFC-0016 int6 (a store into a float range is checked, NaN is a value
    ## of one; an if/case/block/conversion/field container of c_longdouble
    ## declines; 461-462 reserved by sibling branches): 460->463.
    ## RFC-0016 int6 check scopes (a check option belongs to the region it
    ## was compiled under, both directions; every routine body is scoped;
    ## 464 reserved by a sibling branch): 463->465.
    ## RFC-0016 int6-o (overflowChecks belongs to its region too: a routine
    ## pushed off in a checked build is walked unchecked, `@asPushedOff:`;
    ## system's integer `*=` is the build's; 466 reserved): 465->467.
    ## RFC-0016 int6-w (a routine whose module text on disk disagrees with
    ## the position the compiler parsed declines `feCheckOption`): 467->468.
    ## RFC-0016 int6-f (a wrong-branch variant field access under a
    ## pushed-off `fieldChecks` is walked as the off build walks it; a
    ## program with such a region carries the union image): 468->469.
    ## RFC-0016 int6 D1 (a command-syntax call is a call in expression
    ## position): 468->470.
    ## RFC-0016 int6 D1b (the walk budget charges each query's own-context
    ## solver): 470->471.
    ## RFC-0016 int6 D1d (a pruning check a kept model satisfies is not
    ## searched): 471->472.
    ## RFC-0016 int6 l1 (a routine a template or macro body spells is placed
    ## where the body is expanded, not declined as moved): 472->475 (473 and
    ## 474 were held for wip/int6-a, which integration renumbered to 476-477).
    ## RFC-0016 int6-a (a stdlib routine under its module's push of range,
    ## bound, field, object or overflow checks is walked under that scope
    ## instead of declining `feCheckOption`): 475->476.
    ## RFC-0016 int6-a2 (a check pragma under `when defined(x)` is decided at
    ## the entry's call site): 476->477. RFC-0016 int6-a5 (also 477): a
    ## check push and pop inside a routine body is modelled as a region of
    ## its own (scope and arithmetic), where it declined `feCheckOption`.
    ## RFC-0016 int6-a6 (also 477): a push leaked through the import that
    ## first compiles a module is that module's position state, the compile
    ## order replayed.
    ## RFC-0016 int6-m6 (a module-level call whose callee is defined only as
    ## a proc, func, method, converter or iterator imports nothing: the
    ## compile order is replayed past it): 477->478.
    ## RFC-0016 int6-m6 (a stdlib routine whose body pushes check options is
    ## unreadable to the opaque defect scan, as a user one is): 478->479.
    ## RFC-0016 int6-r2 (an integer converted into a float range is
    ## converted to the range's base before the check): 479->480.
    ## RFC-0016 int6-t (the opaque defect scan finds a check push in the typed
    ## body, so a template's or a macro's push counts; the stdlib's audited
    ## loop-counter step is read through): 480->481.
    ## RFC-0016 int6-u (a routine declared inside a template's or a macro's
    ## check push is placed under it, the host found in the typed body;
    ## `sequtils`' own audited loop-counter step is read through): 481->482.
    ## RFC-0016 int6-w2 (the opaque effect summary skips a type slot and
    ## declines on an untyped expression, so an opaque `toSeq(s.items)`
    ## builds; the audited loop-counter step admits `result`, so
    ## `sequtils.count` is read through; a stdlib routine inside a pushing
    ## stdlib body is placed under the push; the module-level call rule reads
    ## a module-level pragma block's definitions): 482->483.
    ## RFC-0016 int6-x2 (`sequtils`' templates' own loop-counter step is read
    ## through, matched by the counter symbol's declaration): 483->484.
    ## RFC-0016 int6-f2 (`findIt`'s counter step is read through only where
    ## its loop calls a stdlib `items` bounded below `high(int)`): 484->485.
    ## RFC-0016 CR4-H1 (a module-level routine inside a template's or macro's
    ## call block takes that expansion's push): 485->486.
    ## RFC-0016 CR4-M2 (a NaN float leaf of a cross-sort cell makes the
    ## witness lossy): 486->487.
    ## RFC-0016 CI seq-eq (an unbounded seq `==` masks its data arrays by
    ## a map over an array-free mask lambda, which Z3 4.13.4 decides):
    ## 487->488.
    ## RFC-0016 CR4-H1 round 3 (scope index, transitive import and include,
    ## depth-bounded fail-closed): 488->489.
    ## RFC-0016 INT-FI (a sink position's `=dup` of a seq of plain values is
    ## the value copy, not an unrolled element loop): 489->490.
    ## RFC-0016 W4 perf (an infeasible `IndexDefect` raise side is dropped by
    ## the bounded pre-check): 490->491.
    ## RFC-0016 W4 CR (a routine a template produces is judged by the
    ## callee's expansion, not declined unplaced): 491->492.
    ## RFC-0016 code review round 3 (late-bound callees, nested templates,
    ## value identifiers, depth-keyed cap verdicts): 492->493.
    ## RFC-0016 code review round 5 (the structural, fail-closed module-level
    ## expansion rule: scopes, closures, open modules): 493->494.
    ## RFC-0016 code review round 6 (every definition in a module's text is
    ## its scope's; nested and untrusted call blocks are judged): 494->495.
    ## RFC-0016 code review round 7 (a trusted block is peeled at any
    ## depth below a module-level statement): 495->496.
    ## RFC-0016 code review round 8 (a lambda takes its host's placement; a
    ## template's product is placed by its name's position): 496->497.
    ## RFC-0016 code review round 9 (a trusted block inside a template's body
    ## is its own position; a module's openness is positional): 497->498.
    ## RFC-0016 code review round 10 (a nested entry shares its top-level
    ## holder's ordinal): 498->499. RFC-0016 W4 perf (499->500): a
    ## witness renders a nested seq within `preferredNestedSeqLen` where the
    ## path allows it. RFC-0016 W4 getCheckOptions (500->501): a routine's
    ## check options are the compiler's where the toolchain has
    ## `macros.getCheckOptions`. RFC-0016 W4 SND-13 fallback (501->502): the
    ## scan declines a routine after a module-level statement whose
    ## expansion it does not read, with no written `{.pop.}` between.
    ## RFC-0016 W4 review (502->503): the order rule's openers by shape
    ## (compound statements, unbalanced templates of another module, no
    ## written pop clearing, products placed by their name's position), and
    ## `assertsMaybeOff` true on the compiler path where the scan is
    ## incomplete. RFC-0016 W4 review (503->504): a template's stack effect
    ## composed across its helpers in source order; an include's statements
    ## ordered on their own. RFC-0016 W4 review, round 10 (504->505): a
    ## template's `when` judged per branch; a special-word pragma key, a
    ## bracketed `a {.all.}` import and a trusted block's callee no longer
    ## open the scan's order. RFC-0016 W4 round 11 (505->506): an import's
    ## `{.all.}` names its module in every form (unbracketed, aliased), through
    ## one path reader. RFC-0016 W4 round 11 review (506->507): a step in a
    ## call's argument or a default has no one count in the composed stack
    ## effect; the pragma words skipped are wordrecg's less the codegen
    ## keywords, compared normalised. RFC-0016 W4 round 12 review (507->508):
    ## a trusted block's callee extracted as the trust reads it; a pragma
    ## key's call shapes are the compiler's. RFC-0016 REPLAY-3 (508->509):
    ## a replay ended by memory exhaustion under `-d:useMalloc` and one whose
    ## host set a Ctrl-C hook are run-dependent. RFC-0016 WF-1 (509->510):
    ## a variant-field read off a declined constructor binds its receiver.
    ## RFC-0016 CRH-03 (510->511): the live-path charge in `walkBlock`; a
    ## doubling walk ends as `ckWalkWork`, not a memory kill.
    ## RFC-0016 HANG-1 (511->512): a sequence search is charged
    ## `seqSearchUnitWeight` times its Z3 units. RFC-0016 K10d (512->513):
    ## 26 members leave `SymexErrorKind`, so a `UbKind`'s `ord` moves.
    ## RFC-0016 PRC-STR-a
    ## (513->514): `==` on an array or a non-atom seq walks system's instance.
    ## RFC-0016 PRC-STR-a2 (514->517): a seq `==` whose operands may share a
    ## payload over a non-reflexive element declines.
    ## RFC-0016 FW-MIX (517->518): mixed float32/float64 arithmetic widens.
    ## RFC-0016 PRAGMA-1
    ## (518->519): local and `bycopy` pragmas that change no value are
    ## admitted. RFC-0016 PRC-DEF (519->522): a formal typed only by its
    ## default is read from its symbol.
    ## RFC-0016 PRC-CTR (522->524): `low`/`high` of a seq, `&` with a char,
    ## `intToStr`.
    ## RFC-0016 ALIAS-VAR (524->525): `seqAliasRisk` reads
    ## inherited, variant and `when` fields.
    ## RFC-0016 NEGZERO (525->526): a returned float zero keeps
    ## its sign (`retBindEq` is SMT `=`).
    ## RFC-0016 PRC-GENVAR (526->527): a `var T` formal binds `T` at the
    ## pointee; a stdlib concept matches a range type by its base.
    ## RFC-0016 GECV (527->528): `geConceptViolation` is deleted; the
    ## backstop is `weInternalWalkerFault`.
    ## RFC-0016 REC-OBJ (528->529): a nested `case` object declines by name;
    ## `==` on a generic record instance walks as on a plain object.
    ## RFC-0016 PRC-ITER (529->530): a `return` in a closure iterator a
    ## `for` calls leaves the expansion.
    ## RFC-0016 PRC-NESTVAR (530->531): a `case` part inside a branch of
    ## another is an axis with a parent guard (`VariantAxis.parentTags`).
    ## RFC-0016 PRC-STDROWS (531->532): `case` range labels, a string slice
    ## assignment, stdlib `when nimvm`, the stdlib rows of W-36b.
    ## RFC-0016 PRC-STRLIB (532->533): string-library calls (W-41).
    ## RFC-0016 PRC-GEN (533->534): `std/options.Option` of a value type.
    ## RFC-0016 PRC-HEAPA part 1 (534->535): a typed raw-heap allocation.
    ## RFC-0016 PRC-LIBM1 (535->536): the `math` composition routines (PRC-41).
    ## RFC-0016 PRC-STR-b (536->537): `$` of a collection walks system's
    ## `$`; `addQuoted` of a string or char and `addInt` are modelled.
    ## RFC-0016 PRC-HEAPA-1b (537->538): a freed cell with another name
    ## declines.
    ## RFC-0016 PRC-HEAPA part 2 (538->539): procCall, GC_ref, new(p, finalizer) (PRC-19..21).
    ## RFC-0016 PRC-VIEWS part 1 (539->540): named proc types, a view of a ref's field.
    ## RFC-0016 PRC-CALL part 1 (540->541): a call in the index of an `inc`,
    ## `dec` or `swap` actual runs once (PRC-28).
    ## RFC-0016 PRC-CALL part 2 (541->542): a `var`-returning call as a `var`
    ## actual or a receiver names its location (PRC-36).
    ## RFC-0016 W5 PBF (542->543): a declined `var`-formal magic call records
    ## its row's `feUnsupportedOp`, not the foreign-import opaque call.
    ## RFC-0016 PRC-VIEWS part 2 (543->544): a `HashSet[string]` is modelled
    ## (PRC-12).
    ## RFC-0016 PRC-CALL part 3 (544->545): an unchecked discriminator write
    ## carries the variant's byte image on c (PRC-37).
    ## RFC-0016 PRC-HEAPB (545->546): a Table value of ref type, `of` on a
    ## value object.
    ## RFC-0016 PRC-CALL part 4 (546->547): a call through a named proc type
    ## variable, (PRC-13b).
    ## RFC-0016 PRC-HEAPC (547->548): the run-type tag of a value object
    ## (`of` a descendant, W-45b).
    ## RFC-0016 PRC-CALL part 5 (548->549): a Table slot as a user routine's
    ## `var` actual, copied in and written back (PRC-52).
    ## RFC-0016 PRC-ITER-b (549->550): a closure iterator's `finally` skipped
    ## when the for-body leaves the loop (W-40c).
    ## RFC-0016 PRC-STRLIB-b (550->551): `a .. b` as an `HSlice` value
    ## (`toSeq(a .. b)`), `splitWhitespace` of a literal receiver (W-41b).
    ## RFC-0016 PRC-STRVIEW (551->552): a char of a string beside the string
    ## (`f(s[i], s)`, W-42).
    ## RFC-0016 SND-STRLIT (552->553): a `var char` into a string that may be
    ## a literal's read-only memory declines (native SIGSEGV).
    ## RFC-0016 PRC-NESTVAR-b (553->554): a write of a nested case part's
    ## discriminator, and a nested axis through a ref (W-71c).
    ## RFC-0016 PRC-CALL part 6 (554->555): a routine returning a global
    ## `var T`, through a call or a `let` proc value (PRC-52b).
    ## RFC-0016 SND-STRLIT-B (555->556): the same, from every carrier of the
    ## string (an array's element, a tuple's field, `addr s[i]`).
    ## RFC-0016 SND-STRLIT-C (556->557): the owned strings of a seq of strings
    ## and of a tuple field, and the transitive read-only callee.
    ## RFC-0016 SND-STRLIT-D (557->558): per element ownership of a seq of
    ## strings and of a string behind a ref.
    ## RFC-0016 SND-STRLIT-E (558->559): a string two refs deep, of an object
    ## or tuple in a seq, at a closure call, behind a computed index.
    ## RFC-0016 SND-STRLIT-F (559->560): an element of an `array[N, string]`.
    ## RFC-0016 SND-STRLIT-G (560->561): an array of arrays of strings behind
    ## a ref, an array field of up to 1024 strings in a seq element.
    ## RFC-0016 SND-18 (561->562): a closure iterator's `except` around a
    ## `yield` does not receive a for-body's raise.
    ## RFC-0016 PRC-STRLIB-c (562->563): `split` of a symbolic receiver unrolled
    ## to 6 parts, `binarySearch` over a `seq[string]`.
    ## RFC-0016 PRC-STRLIB-d (563->564): `fmt` with a literal format specifier
    ## of an integer or a string.
    ## RFC-0016 SND-STRLIT-H (564->565): an owned string of a seq element
    ## keeps its ownership across a literal store to a sibling string.
    ## RFC-0016 PRC-52c (565->566): a call through a proc value returning
    ## `var T`: a split by routine, a closure's captured local.
    ## RFC-0016 PRC-NESTVAR-c (566->567): an unchecked write of a parent
    ## discriminator of a nested `case` part; a nested axis through a ref
    ## under `fieldChecks:off`.
    ## RFC-0016 PRC-52d (567->568): a split by lambda, a captured local
    ## handed by address to a callee that runs no closure, a written proc
    ## type declined on cpp.
    ## RFC-0016 PRC-STRLIB-e (568->569): `split` by a set, `splitWhitespace`
    ## with a `maxsplit`, a bool or an enum with a specifier, an 8/16-bit integer
    ## render from digit variables.
    ## RFC-0016 PRC-52e (569->570): a call through a proc-typed parameter
    ## returning `var T` is specialised to the top-level routine passed.
    ## RFC-0016 PRC-NESTVAR-f (570->571): the byte image of a nested `case`
    ## layout; a multi-variant out-of-arm read of constructed, parameter or
    ## zeroed bytes. The canonical form of a type moves only with
    ## `mvNoCopyMem` (a suffix when set).
    ## RFC-0016 PRC-05 (571->572): a by-value actual the callee reaches by
    ## name and only reads.
    ## RFC-0016 PRC-NESTVAR-f (572->573): the axis write of a multi-variant
    ## with an image moves the bytes and derives the new arm and the nested
    ## axes from them. No key bytes change.
    ## RFC-0016 PRC-05c (573->574): a by-value global seq the callee writes
    ## elements of by name is specialised (`#galias:` key). No key bytes change.
    ## RFC-0016 PRC-NESTVAR-f (574->575): the out-of-arm write of a value,
    ## the nested discriminator read outside its branch and a bool nested
    ## discriminator, through the image. No key bytes change.
    ## RFC-0016 PRC-NESTVAR-f (575->576): the cell image of a ref to a nested
    ## `case`, and the zero-filled multi-literal (a `Z` suffix on its key).
    ## RFC-0016 PRC-STRLIB-f (576->577): a concatenation of renderings against
    ## a literal decided by part, `fmt` in radix 2/8/16, a string precision.
    ## RFC-0016 PRC-05g (577->578): an element of a global seq passed as a
    ## `var` actual, the name read by the callee, is a `slot` entry. The call's
    ## `cVarLocs` gains a `gvar` mode; no key bytes change.
    ## RFC-0016 PRC-NESTVAR-f (578->579): the out-of-arm field store and the
    ## branch-changing discriminator write through a ref to a nested `case`,
    ## through the cell's byte image. No key bytes change.
    ## RFC-0016 W-40b (579->580): a closure iterator held in a `let`, a
    ## replayed state. No key bytes change.
    ## RFC-0016 PRC-15b (580->581): the entry value of a `ref`/`ptr` global, an
    ## address as a parameter's. No key bytes change.
    ## RFC-0016 PRC-42b (581->582): CountTable and OrderedTable as flavored
    ## `itTable`, `Option` of a pointer type as `(val: T)`. A flavored
    ## table's type key gains `:count` / `:ordered`; a plain one is unchanged.
    ## RFC-0016 PRC-53 (582->583): a bool or checked `range` field of the new
    ## arm of an unchecked discriminator write, read from the old bytes where
    ## they are a value of it. No key bytes change.
    ## RFC-0016 PRC-05k (583->584): `clear` and `pop` of a Table, no view.
    ## No key bytes change.
    ## RFC-0016 W-36c (584->585): a seq slice assignment, and `cmp` on strings
    ## read against `1` and `-1` for its sign. No key bytes change.
    ## RFC-0016 PRC-NESTVAR-f (585->586): an `else` arm in the byte image of a
    ## multi-variant. No key bytes change.
    ## RFC-0016 SND-12 (586->587): a `#galias` callee whose by-value seq
    ## formal is held past the global's element write (`let c = s`) is not
    ## specialised; the call declines again. No key bytes change.
    ## RFC-0016 PRC-52f (587->588): a proc-typed formal returning `var T`
    ## whose actual is a capture-free lambda is specialised to it (`#procarg:`
    ## key); a local proc value passed for it splits the statement by the
    ## routine it holds. No key bytes change.
    ## RFC-0016 PRC-NESTVAR-f round trip (588->589): the byte image of an
    ## `int` field converted from a bit-vector is that bit-vector
    ## (`convertedBits`). No key bytes change.
    ## RFC-0016 W-71f item 8 (589->590): a free Int-heap cell read into the
    ## byte image is its own bit-vector (`freeCellBits`). No key bytes change.
    ## RFC-0016 PRC-42c (590->591): a `Deque` is the seq of its elements
    ## front to back (`Ty<Sq:..:deque>`); a plain seq's key is unchanged.
    ## RFC-0005 S8cl (591->592): `newStringUninit` is a fresh string of its
    ## length, its path tainted; `isSetLen` keys `;uninit`.
    ## RFC-0016 CRH-10 (592->593): a query with a nonlinear bit-vector product
    ## is asked first over the integers (`bvIntForm`). No key bytes change.
    ## RFC-0016 CRH-11 (593->594): a call in an assignment target's index is
    ## bound once, before the value. No key bytes change.
    ## RFC-0016 W-36d (594->595): `let c = cmp(a, b)` over strings read only
    ## for its sign is -1, 0 or 1; the `mergeAlt` frame is not charged.
    ## RFC-0016 PRC-15c (595->596): the witness sets the entry value of a
    ## `ref`/`ptr` global (replay and native judge). No key bytes change.
    ## RFC-0016 PRC-53b (596->597): an unchecked discriminator write of a hooked
    ## variant zeroes the new arm, one through a ref or ptr variant is exact
    ## (c), and cpp tracks the active member. No key bytes change.
    ## RFC-0016 PRC-15d (597->598): a `ref`/`ptr` `let` global initialised by
    ## `nil` holds nil. Its key bytes change (`gl=` carries the nil), no
    ## other program's do.
    ## RFC-0016 PRC-53c (598->599): an object of two `case` parts has a
    ## byte layout, one union per part. No key bytes change.
    ## RFC-0016 W-40d (599->600): a closure iterator passed to a proc that
    ## calls it, and an alias of one, share the one state (`__gl:` cells).
    ## RFC-0016 PRC-15e (600->601): a `let` ref/ptr global bound to an
    ## allocation is never nil. Key bytes change (`gl=` carries `!nn`) only
    ## for a program with one.
    ## RFC-0016 PRC-42d (601->602): a Deque's `contains`, `$`, `toDeque` of
    ## an array literal and `shrink` of literal counts (the seq flavour), and
    ## a top-level `OrderedTable` parameter's witness. No key
    ## bytes change.
    ## RFC-0016 PRC-42e (602->603): a top-level `CountTable` parameter (a
    ## key is present only at a non-zero count), a Deque's `$` of string
    ## elements, `toDeque` of a seq variable. No key bytes change.
    ## RFC-0016 HRV-81b (603->604): `find`/`rfind` of a literal `set[char]`
    ## (`lowerFindSet`), declined before. No key bytes change.
    ## RFC-0016 HRV-07 (604->605): an if-expression arm that raises is a
    ## statement (a composite result through it binds), a `bool` symbolic
    ## discriminator constructs, and the else-covered ordinals join a symbolic
    ## discriminator's tag set (a false `sxUnsat` before). No key bytes change.
    ## RFC-0016 PRC-15f (605->606): a parameter that is a `let` allocation
    ## global's own cell is handed the global's pointer by the replay. No
    ## key bytes change.
    ## RFC-0016 HRV-07b (606->607): a symbolic index into a literal `let`
    ## array or seq of top-level routines (`fs[i](n)`) is an `if` over the
    ## literal indices whose out-of-range arm raises `IndexDefect`; a
    ## multi-case object constructor with a symbolic discriminator forks per
    ## tag across the cartesian product of its `case` parts, within
    ## `maxVariantConstructorForks`. No key bytes change.
    ## RFC-0016 PRC-05a, PRC-05d (607->608): a `lent` loop that writes its
    ## container binds the element's location; `pairs` over an element that
    ## holds memory is a copy. No key bytes change.
    ## RFC-0016 PRC-15g (608->609): a field a cell holds at the witness cell
    ## of a `let` allocation global is the global's own pointer at replay
    ## (`gC.next == gC`). No key bytes change.
    ## RFC-0016 PRC-42f (609->610): CountTable `==`, `$`, `merge`,
    ## `toCountTable`, `largest`/`smallest` of a unique extreme, a table in an
    ## object field, a Deque parameter. No key bytes change.
    ## RFC-0016 PRC-53d (610->611): the unchecked discriminator write of a
    ## multi-variant on cpp carries the member written (`active`). No key
    ## bytes change.
    ## RFC-0016 PRC-05q (611->612): a `lent` loop variable read only before
    ## the first write to its container is the element as the iteration began.
    ## No key bytes change.
    ## RFC-0016 HRV-21 (612->613): `raise e` of a never-rewritten `var` local
    ## or of the enclosing handler's own binding is exact. No key bytes change.
    ## RFC-0016 PRC-05a regression (613->614): `for x in d` over a Deque is
    ## not a lent view. No key bytes change.
    ## RFC-0016 HRV-73 (614->615): `toOct(x, len)` lowers (`iekRadixFmt`, base
    ## 8); a signed operand read past its width declines. No key bytes change.
    ## RFC-0016 HRV-64 (615->616): an augmented assignment through a ref, a
    ## ptr or a seq element is exact; `{.bycopy.}` on a type is read. No key
    ## bytes change.
    ## RFC-0016 HRV-86 (616->617): `inc`/`dec` of an enum, `char` or ranged
    ## field or seq element is bounds-checked (`OverflowDefect`). No key bytes
    ## change.
    ## RFC-0016 PRC-42g (617->618): `for x in mitems(d)` over a Deque is
    ## walked as the seq's `mitems` is. No key bytes change.
    ## RFC-0016 HRV-79b (618->619): a by-reference capture whose value
    ## reaches heap cells is written back. No key bytes change.
    ## RFC-0016 HRV-09 (619->620): `map` and `filter` over a seq of symbolic
    ## length unroll under `seqInlineThreshold`; `foldl` over a parameter seq
    ## is no longer declined. No key bytes change.
    ## RFC-0016 PRC-42h (620->621, renumbered from 637 at landing): a local OrderedTable's insertion order is
    ## modelled; a `for` over it is exact. No key bytes change.
    ## RFC-0016 HRV-24 (621->622, renumbered from 641 at landing): an unprovable node bans the int params it
    ## depends on under unchecked arithmetic; a string length has an interval.
    ## No key bytes change.
    ## RFC-0016 HRV-13 (622->623, renumbered from 642 at landing): a literal-foldable `newException` message is
    ## carried (HRV-12); a `symexTarget` inside a declined statement is
    ## auto-discovered (HRV-22). Key bytes change only for a hidden target.
    ## RFC-0016 W-40e (623->624, renumbered from 643 at landing): a closure iterator value in a field of a
    ## local object, with arguments, or bound inside a callee that cannot
    ## recurse is exact. Key bytes change only for a program holding one.
    ## RFC-0016 INT-06 (624->625, renumbered from 646 at landing): an array access
    ## whose path confines an index its type leaves wide is exact over the
    ## positions the path proves, not declined.
    ## RFC-0016 PRC-53e (625->626, renumbered from 640 at landing): the unchecked discriminator write on cpp
    ## for an `else` part, a nested part and a hooked multi-variant; a packed
    ## object of one `case` part admitted. No key bytes change.
    ## RFC-0016 PRC-41 part 2 (626->627, renumbered from 644 at landing): float64 `mod` is exact by a bit-level
    ## restoring division (`fmodBits`, both widths); `frexp(x, exponent)` writes
    ## its `var` actual. No key bytes change.
    ## RFC-0016 AUD-05 (627->628, renumbered from 647 at landing): step 1c's equality classes close under
    ## word cancellation. No key bytes change.
    ## RFC-0016 INT-27 (628->629, renumbered from 651 at landing): under `--panics:on` replay runs, and a
    ## Defect is classified at its raise in the child. No key bytes change.
    ## RFC-0016 INT-05 (629->630, renumbered from 650 at landing): an alias of an object type, and a chain of
    ## them, classifies as the object. No key bytes change.
    ## RFC-0016 HRV-24b (630->631, renumbered from 653 at landing): the wrap scan carries local, parse and
    ## length intervals and traces non-int params, elements and calls. No key bytes change.
    ## RFC-0016 W-41g (631->632, renumbered from 654 at landing): `fmt`'s string alignment and precision read the rune count and
    ## the rune offset exactly past a byte above 0x7f. No key bytes change.
    ## RFC-0016 W-41h (632->633, renumbered from 656 at landing): an uncapped string query runs under `seqQueryRLimit`, and a string
    ## pinned to a literal is read as it where `catLitCmp` reads the comparison. No key bytes change.
    ## RFC-0016 W-36e (633->634, renumbered from 657 at landing): a string `cmp` read as a value is exact where the shorter string is a
    ## prefix; a sort comparator's string `cmp` is its sign; a slice-assignment bound param is an Int. No key bytes change.
    ## RFC-0016 HRV-09b (634->635, renumbered from 658 at landing): a heap-reaching `map`/`filter` closure is unrolled with its exit heap guarded per element;
    ## a concrete length past `seqInlineThreshold` is the budget deposit. No key bytes change.
    ## RFC-0016 HRV-81c (635->636, renumbered from 659 at landing): `for c in s` over a string is the index loop with the length assert; a `varargs[T]` formal is a
    ## `seq[T]` and a call's argument array its actual; `seByteIterUnsupported` leaves the enum.
    ## RFC-0016 HRV-79c (636->637, renumbered from 660 at landing): a closure built by a closure shares its builder's env cells, a closure-returning closure's value is the
    ## closure its body built, and a callee's `var` formal over a capture's env cell is kept in that cell. No key bytes change.
    ## RFC-0016 HRV-81d (637->638, renumbered from 661 at landing): a `HashSet[float]` / `HashSet[float32]` is backed in the float key cell, a NaN `incl` adding an entry no
    ## lookup finds. No key bytes change.
    ## RFC-0016 PRC-52g (638->639, renumbered from 662 at landing): a capturing lambda passed for a `var`-returning proc formal specialises the callee, which reaches the captures by the caller's names.
    ## RFC-0016 INT-27b (639->640, renumbered from 663 at landing): a panics replay child also classifies a Defect from `onUnhandledException`'s report, so a SUT that
    ## displaces `unhandledExceptionHook` can be `rsConfirmed`. No key bytes change.
    ## RFC-0016 HRV-13b (640->641, renumbered from 645 at landing): a raised message the walk does not hold is a
    ## free string (`feExnMsgUnheld`), not `""`; `e.msg` of a handler's `as e`
    ## is the in-flight message. Key bytes unchanged.
    ## RFC-0016 HRV-79d (641->642, renumbered from 665 at landing): `x op= g()` runs a closure operand before reading the receiver; a nested routine's closure shares the caller's env cell. Key bytes change only where an `op=` operand is a closure call (one more `let`).
    ## RFC-0016 HRV-09c (642->643, renumbered from 664 at landing): a pure `map`/`filter` closure body over a seq of any length is one descent at a free index, a lambda (`map`) or a
    ## recursive count (`filter`); a captured closure value contributes no funcSym domain sort. No key bytes change.
    ## RFC-0016 HRV-09d (643->644, renumbered from 668 at landing): a closure descent restores the caller-path threadvars; a raising `map`/`filter` body is exact past the bound
    ## (a first raising index, a recursive `none`). No key bytes change.
    ## RFC-0016 HRV-79e (644->645, renumbered from 666 at landing): a closure callee keeps a `var` actual held in a capture's env cell in that cell; exits building different
    ## closures return a guarded choice the receiving statement forks on. Key bytes change only where a closure call's `var` actual is a `var`-returning call.
    ## RFC-0016 HRV-81e (645->646, renumbered from 667 at landing): a `HashSet` of a tuple or object of scalar leaves whose `==`/`hash` a caller-scope probe shows are the stdlib's is backed, keyed by its leaves'
    ## concatenated cells. Key bytes change only for such a record element's type (`:stdeq`).
    ## RFC-0016 HRV-73b (646->647, renumbered from 669 at landing): a radix format reads the native 64-bit operand (sign extended), any literal `len` and a symbolic one lower; the strOp
    ## gains the operand's signedness and width, so the key bytes of every radix call change.
    ## RFC-0016 HRV-85b (647->648, renumbered from 671 at landing): a `seq[Table[K, V]]` is held leaf-split (`isTreeSeqElemTy`); key bytes change for such a seq type.
    ## RFC-0016 HRV-09e (648->649, renumbered from 670 at landing): a `map`/`filter` body calling a named proc past the bound is exact (the callee's result equation eliminated); a `filter`'s kept count carries definitional lemmas; an opaque call at a certain index does not decline. Key bytes change only for such a `map`/`filter`.
    ## RFC-0016 W-41h (649->650, renumbered from 672 at landing): `fmt` of a float with type `f`/`F` is lowered (`$fscaled`); key bytes change only for a `fmt` of a float with a specifier.
    ## RFC-0016 HRV-79f (650->651, renumbered from 674 at landing): `neverCaptured` locals are not met by a proc value's reach (`l:` touch tag); tuple exits holding different closures are a guarded choice per slot. Key bytes change for a closure call with such an actual and for a closure-returning closure with tuple exits.
    ## RFC-0016 HRV-85b-fix (651->652, renumbered from 673 at landing): a `seq[Table[K, V]]` has a witness reader; key bytes change for such a seq type.
    ## RFC-0016 INT-144 (652->653, renumbered from 675 at landing): the `$` of an 8- or 16-bit value, or of an extension of one, is a term of that value (radix-10 `bitRadixDigits`, `narrowRenderKind`); key bytes change for every such `$`.
    ## RFC-0016 HRV-85c (653->654, renumbered from 676 at landing): a `seq[HashSet[T]]` is held leaf-split and has a witness reader; key bytes change for such a seq type.
    ## RFC-0016 HRV-79g (654->655, renumbered from 677 at landing): a closure callee's `var` formal and its own capture share one env cell; a proc-typed call actual of a closure call is bound to a temporary. Key bytes change for closure calls of those shapes.
    ## RFC-0016 W-41i (655->656, renumbered from 679 at landing): `fmt` of a float with type `e` / `E`, `g` / `G` or a bare width is exact in a magnitude window (`fmtSciRound`); key bytes change only for a `fmt` of a float with such a specifier.
    ## RFC-0016 HRV-81f (656->657, renumbered from 680 at landing): a `HashSet` of a borrowed-`==`/`hash` scalar distinct or of a nested record is backed; key bytes change for such a set.
    ## RFC-0016 HRV-79h (657->658, renumbered from 681 at landing): a closure's write to an env cell reaches the calling frame's names of the cell; a store of a captured local wins over its right-hand side's cell write; a proc-typed call actual beside a `var` formal is bound to a temporary. Key bytes change for closure calls of those shapes.
    ## RFC-0016 HRV-07c (658->659, renumbered from 683 at landing): a variant constructor past the fork budget, or a multi-case one over a nested part, with a symbolic discriminator is one value; key bytes change for a multi-case constructor with a symbolic discriminator.
    ## RFC-0016 HRV-73c (659->660, renumbered from 682 at landing): an other-width symbolic radix len lowers; the symbolic-len pad is a pure `substr` of a 256-byte run (a symbolic len above 272 declines); key bytes change for those radix calls.
    ## RFC-0016 HRV-09f (660->661, renumbered from 685 at landing): a `map` past `seqInlineThreshold` to a string, tuple, object or seq takes the symbolic model (no IR change; walker semantics only).
    ## RFC-0016 HRV-85d (661->662, renumbered from 684 at landing): a `seq[OrderedTable]` is held leaf-split with its insertion order (two order leaves per element); key bytes change for such a seq type.
    ## RFC-0016 HRV-07d (662->663, renumbered from 690 at landing): a symbolic-discriminator constructor naming an arm field under a narrowing `case` forks per tag into the literal constructor; no key bytes change for a shape that built before.
    ## RFC-0016 HRV-79i (663->664, renumbered from 692 at landing): an element store beside a closure's element write stores into the seq the call left; a length change declines by name.
    ## RFC-0016 W-36f (664->665, renumbered from 686 at landing): `formatFloat`/`formatBiggestFloat` lowered on the float text, the precision cap 16, a NaN's text a fresh `nan`/`-nan` choice, `isSorted` walked; key bytes change for fmt of a float and those calls.
    ## RFC-0016 static audit gates A (665->666, renumbered from 693 at landing): a `func` callee of a read-only `var char`/`ptr char` analysis and an iterator body in the value-tag reachability walk are no longer skipped (routine-kind gates routed through `namesRoutineDef`/`userRoutineDefKinds`); key bytes change for those programs.
    ## RFC-0016 HRV-86b (666->667, renumbered from 687 at landing): a bool step, a range-over-char succ / pred, an unsigned-range inc / dec and a literal ranged store are exact; key bytes change for those shapes.
    ## RFC-0016 W-19d (667->668, renumbered from 694 at landing): a program-wide assertions-off module makes a shared iterator instance's length assert unknown (decline, no key bytes).
    ## RFC-0016 HRV-79j (668->669, renumbered from 695 at landing): an element store beside a closure that shrinks or replaces the captured seq is exact (shrink in place, replacement no longer than the entry); growth declines by name; no key bytes change.
    ## RFC-0016 W-40f (669->670, renumbered from 696 at landing): a closure iterator value with a resumable body (locals as cells, each call resumes at the last yield; arguments rebound per call; impure bodies exact); key bytes change for every closure iterator value call.
    ## RFC-0016 integration audit fixes (670->671): HRV-07d's nested-use scan takes `nestedRoutineScanBoundary` (a nested template or macro naming a procedure array declines).
    ## RFC-0016 SND-19 (671->672, renumbered from 691 at landing): the sign bit of a NaN (`signbit`, the sign `copySign` reads) is a fresh choice; walker semantics only.
    ## RFC-0016 W-40g (672->673, renumbered from 698 at landing): the route proof routes a closure iterator type; impure closure iterator values are exact.
    ## RFC-0016 PRC-42h rest (673->674, renumbered from 700 at landing): `$` and `==` of an OrderedTable are the ordered key walk; walker semantics only.
    ## RFC-0016 W-41j (674->675, renumbered from 699 at landing): `fmt` of a float of type `f` is exact at every magnitude and a precision to 32.
    ## RFC-0016 W-36g (675->676, renumbered from 702 at landing): a sort comparator in a one-statement body is read by its sign; a slice bound that is a `let` over entry params is an Int. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-79k (676->677, renumbered from 701 at landing): an element store beside a closure that calls `delete` on the captured seq is exact.
    ## RFC-0016 HRV-81g (677->678, renumbered from 703 at landing): `toHashSet` of an array or a seq is the `incl` fold; a `distinct` set element over a non-scalar base is backed behind a base probe; walker semantics only.
    ## RFC-0016 HRV-79l (678->679, renumbered from 704 at landing): the element-store capture records are reset at every run start; a process death after a declined element store is a named `sxUnknown`. Verdicts change; no key bytes change.
    ## RFC-0016 W-36h (679->680, renumbered from 706 at landing): a slice bound that is a bit-vector (a `var` local, a field, a call result) is its signed Int view; `formatFloat` with a variable format or precision is the case split over its literal values. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-09g (680->681, renumbered from 707 at landing): a closure returning a `ref` and a `map` to a `ref` past the bound are exact (per-index allocation families); a free-length `map` with an opaque call is guarded per element; walker semantics only.
    ## RFC-0016 W-36i (681->682, renumbered from 708 at landing): `isSorted` and `sort`/`sorted` over a seq of scalars by `cmp` are modelled at any length (`lowerHofOrder`), not walked. Verdicts change; key bytes change for programs calling them.
    ## RFC-0016 PRC-NESTVAR-f (W-71f items 5, 7, 8; 682->683, renumbered from 705 at landing): an out-of-arm write over an active nested discriminator is exact; a move taints no path that reads no unwritten byte; a minted Int constant enters the image as a stamped bit-vector; an out-of-arm write keeps the image.
    ## RFC-0016 HRV-07e (683->684, renumbered from 710 at landing): an inline-lambda element of an array of routines is dispatched; an arm-field constructor narrowed past the fork budget is one literal over the symbolic discriminator. Verdicts change; key bytes change for a variant literal with a symbolic discriminator.
    ## RFC-0016 W-40h (684->685, renumbered from 709 at landing): a closure iterator value held by an object that is copied, passed or aliased shares its state; a dominating reassignment is a fresh state; a captured value reaches its binder's state; an iterator declared in its binding routine and a computed `for` bound resume. Verdicts change; key bytes change for a nested routine capturing an iterator value and a resumable body with a computed bound.
    ## RFC-0016 W-27b (685->686, renumbered from 711 at landing): a borrowed unsigned operator is the base's, unsigned at its width; a prefix `..b` and an `HSlice` value index are exact; a `char` or unsigned-literal discriminator has ordinal tags, an unranged one with `else:` its whole window, an unsigned promoted one wraps. Verdicts change; an unsigned borrow's key gains its width.
    ## RFC-0016 W-19e (686->687, renumbered from 712 at landing): a stdlib iterator's length assert (and a CountTable `[]=` / `largest` / `smallest` assert) is read off the instance the call names, not the program; an instance without it walks on to the old length. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-85e (687->688, renumbered from 716 at landing): an `OrderedTable` call result carries its exit's insertion order; a mutation of a seq element through a field is the read, the op and the field-chain write-back. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-73d (688->689, renumbered from 713 at landing): `toHex(s: string)` is modelled (a fold registered as the source's hex rendering), not declined. Verdicts change; key bytes change for programs calling it.
    ## RFC-0016 HRV-24c (689->690, renumbered from 717 at landing): the wrap scan's local intervals are flow-sensitive (widening, narrowing, branch refinement); closures and nested-routine calls are traced through the heap; a by-value call argument keeps its interval. Promotion counts change; no key bytes change.
    ## RFC-0016 HRV-21b (690->691, renumbered from 715 at landing): a rewritten `var` local raises its last write's type (a per-path tag); a handler's binding is raised by value from its slot, from a nested handler or a `finally` too. Verdicts change; key bytes change for a raised handler binding.
    ## RFC-0016 W-27c (691->692, renumbered from 718 at landing): an `HSlice` value with a `BackwardsIndex` bound is built and resolved at its index against the receiver; every slice bound is resolved by its type; `succ` / `pred` of a `BackwardsIndex` steps its `int`. Verdicts change; no key bytes change.
    ## RFC-0016 W-41k (692->693, renumbered from 714 at landing): `fmt` of a float with type `e`/`g` (and `formatFloat` at `ffScientific`/`ffDefault`) is exact at every finite magnitude and a precision 0 to 32 (a 128-bit `N`; from 2^63 a restoring division of `m << e`, below 2^-100 `m * 5^j` at 896 bits). Verdicts change; key bytes change for every `e`/`g` format of a float.
    ## RFC-0016 HRV-81h (693->694, renumbered from 720 at landing): a `HashSet` of a seq element the program builds is backed (`seqSetKey`); verdicts change, no key bytes change.
    ## RFC-0016 HRV-09h (694->695, renumbered from 721 at landing): a `{scSpurious}`-only closure exit binds the call's value (an opaque call's havoc no longer drops the body's value arms). Verdicts change; no key bytes change.
    ## RFC-0016 HRV-79l (695->696, renumbered from 723 at landing): a shift (`delete`) of a captured seq then a store into it or an in-place shrink, beside an element store, is the entry buffer shrunk; verdicts change, no key bytes change.
    ## RFC-0016 W-36j (696->697, renumbered from 722 at landing): isSorted over floats and isSorted/sort/sorted by an int mod/div key comparator are modelled at any length. Verdicts change; key bytes change for those calls.
    ## RFC-0016 HRV-07f (697->698, renumbered from 724 at landing): a void call through an inline-lambda element, a `var` seq of routines resized by `setLen`/`newSeq` (nil id 0, a nil call declines on its path), a dispatch past the routine bounds declines by the budget name. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-64b (698->699, renumbered from 725 at landing): a range-typed augmented target through a ref, a ptr, a value field or a seq element steps or converts as the simple variable's range arm; `cstring(s)` of a by-value string formal is its bytes up to the first NUL. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-85f (699->700, renumbered from 727 at landing): an `OrderedTable` closure result and a several-exit cache hit carry their order; a positional tuple element is mutated in place. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-24d (700->701, renumbered from 728 at landing): a local whose address reaches a routine that only stores through its `ptr` formal keeps an interval in the wrap scan; a declined statement, an unsafe cast and an unregistered nested callee no longer ban every int param. More params promote; no key bytes change.
    ## RFC-0016 HRV-86c (701->702, renumbered from 726 at landing): `replace` without `-d:z3WithSeqReplaceAll` is a recursive definition of strutils' loop (it declined `seZ3VersionMissing`); verdicts change, no key bytes change.
    ## RFC-0016 HRV-21c (702->703, renumbered from 729 at landing): a rewritten exception local is followed through a `let` address alias, a pointer or integer cast read and a `var` argument its routine only reads; a `symexFind` inside the searched routine declines at the call (it did not compile); on C++ each exit of an `except` arm nested in another declines (a native crash), and the outer binding is held again. Verdicts change; key bytes change for a nested arm on C++ and for a raise of a rewritten local those shapes now track.
    ## RFC-0016 HRV-21d (703->704, renumbered from 730 at landing): a statement naming an exception object whole or casting its address away ends its path declined by name (a whole-object write copies the type header natively, a false `sxUnsat` before); a `var` argument its callee copies is exact. Verdicts change; key bytes change for a routine holding such a statement.
    ## RFC-0016 HRV-73e (704->705, renumbered from 733 at landing): a symbolic radix `len` in a `while` guard lowers (and raises `RangeDefect` below 1) in that guard operand's own preamble instead of declining `<name>_dynamic_len`; `nre`'s `contains` and `isSome`/`isNone` of `find`/`match` read as std/re's, a path that can reach a PCRE limit declining. Verdicts change; key bytes change for those shapes.
    ## RFC-0016 W-36k (705->706, renumbered from 731 at landing): `isSorted`/`sort`/`sorted` of a seq of `string` by `cmp` are modelled at any length; the adjacent-loop model holds no pair lemma at its skolem. Verdicts change; key bytes change for those calls.
    ## RFC-0016 W-40i (706->707, renumbered from 735 at landing): an object holding a closure iterator passed to a `var` formal; a `yield` under a `for` over a seq, a string or an array resumes. Verdicts change; no key bytes change.
    ## RFC-0016 W-19f (707->708, renumbered from 734 at landing): a Deque iterator and CountTable `[]=`/`smallest` without their stdlib `assert` follow Nim's body; a configured `--import:` module is replayed first. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-81i (708->709, renumbered from 736 at landing): a ref set element with an address-only `hash` is held at its heap address; a record set is a `Table` container value. Verdicts change; key bytes change only for a ref set element (`:addrhash`).
    ## RFC-0016 W-41l (709->710, renumbered from 737 at landing): a suffix of a float text (`endsWith` over its parts) and the length and a suffix of `f`'s integer text from 2^53 decide. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-09i (710->711, renumbered from 738 at landing): a `map` whose body's opaque call havocs the heap, over a free length or past the bound, is the symbolic model with the havoc lifted per index. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-07g (711->712, renumbered from 740 at landing): a call through a nil proc value of a seq of routines is the nil-dereference crash (`mkCrash`, `crashRaise`), not a decline; a `var` seq of routines iterated by a body that only calls the element is exact (`procSeqForIR`). Verdicts change; key bytes change for a call through a nilable seq of routines and for such a loop.
    ## RFC-0016 HRV-64c (712->713, renumbered from 741 at landing): `s[^k]` on a seq or a string is read, stored and `op=`-updated at `len - int(k)` (it declined), and a `let` array to a routine whose only address of the formal is its `lent` result is passed as a `var` array is. Verdicts change; key bytes change for those shapes.
    ## RFC-0016 HRV-85g (713->714, renumbered from 742 at landing): a tuple element reached through a ref, ptr or `var` step, mutated with an argument that calls a routine, is read after the arguments through the chain as it then stands (Nim computes the address after them); it walked the stdlib body. Verdicts change; no key bytes change.
    ## RFC-0016 HRV-21e (714->715, renumbered from 739 at landing): the exception record and the nested-search route scan.
    ## RFC-0016 W-71g (715->716, renumbered from 744 at landing): a nested enum discriminator holding a byte no tag has is that byte (exact); an enum `case` with no `else` declines at its fall-through in an image program; a `{.cast(...).}` pragma block no longer fails the exception-header scan. Verdicts change; key bytes change for such a `case`.
    ## RFC-0016 HRV-24e (716->717, renumbered from 743 at landing): the wrap scan follows an address-taken local's cell through a copy, a comparison, a returned pointer formal and an unrebound `var` formal. Promotions change; no key bytes change.
    ## RFC-0016 HRV-73f (717->718, renumbered from 746 at landing): nre's `start`/`endpos`, its moved option verbs and a `RegexMatch` value (`matchBounds`, `match`) are modelled; a UTF-mode nre pattern declines on an invalid subject; `maxRadixLen` 4112 -> 16400. Verdicts change for those calls.
    ## RFC-0016 HRV-79n (718->719, renumbered from 745 at landing): a closure's shifted-seq write-back is a defined term, not a lambda equation. Verdicts change; no key bytes change.
    ## RFC-0016 W-36l (719->720, renumbered from 747 at landing): a string comparator calling the `memcmp` `cmp` (bare or a lambda) is the order model, not the walked sort. Verdicts change; key bytes change for programs calling them.
    ## RFC-0016 W-19g (720->721, renumbered from 749 at landing): an OrderedTable `for` ends after its last entry, whatever the body did there (exact; it declined).
    ## RFC-0016 HRV-07h (721->722, renumbered from 750 at landing): a `var` seq of routines copied, compared with `==` and written while iterated is exact (`procSeqScan`, `procSeqEqIR`, `procSeqForIR`'s length assert), and `==` of two different routines answers by their frame keys (`routineIdentityExact`, the `identity/routine` row: exact unequal only where each stack trace prologue names it and the two differ in name or file, else `feUnsupportedOp`), in `procSeqEqIR` and `closureEq` alike; a module-level routine value is sited by its name and declaration, not its body hash alone (two routines of one body shared a site). Verdicts change; key bytes change for those shapes, every lambda (`;frame=`) and every parser-written dispatch `==` (`@sd;`).
    ## RFC-0016 W-19h (722->723, renumbered from 751 at landing): a Table's slot count tags its presence array (`initTable(n)`, `clear`); a wholesale assignment of another count in a `for` declines (it was a false sxSat). Key bytes change for such a construction.
    ## RFC-0016 W-19i (723->724, renumbered from 752 at landing): a Table `for` changed at an earlier entry follows the walk `tables.nim` takes, simulated at parse time for a local table of literal integer keys (`tableWalkSim`). Key bytes change for such a loop.
    ## RFC-0016 W-19i (724->725, renumbered from 754 at landing): CountTable `largest` of an empty table without the assert reads a per-table storage ghost (`ctStoreDecl`). Key bytes change for a program with a tracked local CountTable.
    ## RFC-0016 HRV-24f (725->726, renumbered from 756 at landing): an address-taken local keeps its interval when its pointer is captured by a lambda or a nested routine, or handed to a `var` formal the callee rebinds (promotions only; no key bytes change).
    ## RFC-0016 W-36m (726->727, renumbered from 753 at landing): `sort`/`sorted` of a float is the rank model off the NaN path; on it the walked body where the length is one value, a decline by name elsewhere. Verdicts change; key bytes change for programs calling them.
    ## RFC-0016 W-36n (727->728, renumbered from 755 at landing): `sort`/`sorted`/`isSorted` of a tuple of `int`/`bool`/`string`/float fields by `cmp` is the rank model (lexicographic over the fields' `cmp`; a float field splits on "no NaN"); a tuple's own `<`/`<=` is the lexicographic field comparison; a string field's order step is `str.<=` both ways (`orderChain`); a variable `decimalSep` is the float text's point piece (`fmtPointPiece`). Verdicts change; key bytes change for programs calling them.
    ## RFC-0016 HRV-07i (728->729, renumbered from 759 at landing): a `let` copy of a seq of routines unwritten while it is read is the source's id seq; `==(a, b)` of two proc values lowers as the infix `==`. Key bytes change for a program with a call-form proc value `==`.
    ## RFC-0016 HRV-07i (729->730, renumbered from 760 at landing): a call through the loop variable of a `for` over a seq of routines after an element store reads the slot again; a seq of routines passed to a routine specialises the callee to the routine set (`#procseq:` key part). Key bytes change for such a loop and call.
    ## RFC-0016 HRV-24g (730->731, renumbered from 761 at landing): a local whose address is kept in a `ptr` global every reader of which is walked (`IRGlobal.readClosed`) keeps an interval joining every store through the global (`summarizePtrGlobals`); a hidden read, copy, argument or address still declines. Verdicts change; key bytes change for programs with a read-closed global (`!rc`).
    ## RFC-0016 HRV-24g (731->732, renumbered from 762 at landing): a pointer kept in a field of a fresh local heap cell (`Box(p: addr n)`) or a `var` object literal that never escapes keeps the cell's interval: every store through the field joins it (`settleHeld`); the box or field passed, captured, stored, copied out, returned, rebound, rewritten or its address taken still declines. Verdicts change; key bytes unchanged.
    ## RFC-0016 HRV-07i (732->733, renumbered from 763 at landing): a module-level routine taken as a value carries its code offset in the running binary in its frame key (`nativeRoutineKey`); `==` of two such routines is exact unequal where the offsets differ, with stack traces off too. Verdicts change; key bytes change for every module-level routine value.
    ## RFC-0016 HRV-07i (733->734, renumbered from 764 at landing): an array of routines holding a local closure, named inside a nested closure, is dispatched there; a seq of routines passed to an `openArray` formal or a generic callee is the caller's id seq. Verdicts change; no key bytes change for a shape walked before.
    ## RFC-0016 W-41n (734->735, renumbered from 758 at landing): the length of a registered rendering is read before the substring arm in `strLenOpt`, so a radix rendering (`bitRadixDigits`, a `str.substr` of its digit concatenation) has its digit-count length (`renderLen`) and `fmt"{x:x}".len == 17` is decided at bit-vector level; it was a `str.len` searched by the sequence solver, `beSolverUndef` under `seqQueryRLimit` since W-41h (201e6243). Verdicts change; no key bytes change.
    ## RFC-0016 HRV-07i (735->736, renumbered from 766 at landing): a read-closed module-level `var` seq of routines is an id seq over its walked writes' routines (item 9, slice A), and one it refuses declines at its first use by one name (`seNestedSeqUnsupported`); passed on to a routine the walk reads whole, a `let` one too, or assigned a local's ids, it specialises the callee over its set (item 9, slice B); key bytes change for programs with such a global (`!ids`) or call (`#procseq:`).
    ## RFC-0016 SND-19b (736->737, renumbered from 767 at landing): a NaN's sign is followed through `abs` (cleared), unary `-` (flipped) and an `ite` (a merge, and `copySign`, lowered `ite(sign(y), -abs(x), abs(x))`) to a leaf by declaration kind (`fpSignBit`, `runtime_floats.nim`); only a leaf that can be a NaN is a choice (SND-19), so the default NaN of `0.0 / 0.0` keeps its free sign. Verdicts change: `signbit(abs(0.0 / 0.0))`, `signbit(copySign(0.0 / 0.0, 1.0))`, `not signbit(-abs(0.0 / 0.0))` were `sxUnknown` and are `sxUnsat` (native c and cpp, default and `-d:release`: C `fabs`, `copysign`, `-(x)`). Key bytes do not change.
    ## RFC-0016 PRC-05b (737->738, renumbered from 768 at landing): `let c = s` over memory written while `c` is read is a copy at the `let` under orc and arc where cursor inference never borrows (a global source, a routine's `var` written only by its own name); a formal, a dereference, a reached `var` and other memory managers stay declined. Verdicts change; key bytes do not.
    ## RFC-0016 PRC-05c-b (738->739, renumbered from 769 at landing): a by-value array, or an object the code generator passes by address (`cgPassedByAddress`, replicating `ccgIntroducedPtr`: larger than three floats or not final), whose actual is a module-level `var` the callee writes by name is specialised with the formal spelled as the global (`#galias:`), as a seq's elements are; a small final object stays a copy. Verdicts change from sxUnknown to decided; key bytes change for such a call (`#galias:`).
    check parseInt(symexWalkerVersion) >= 739
    ## RFC-0016 PRC-05f (739->740, renumbered from 770 at landing): a statement calling through a local proc value with a `var` formal is split by the routines it is assigned or a call returns (`splitProcViewStmt`, `returnedRoutines`), and a proc-typed formal with a `var` formal is specialised to the routine passed (`#procarg:`), so a `var`, parameter or returned proc value handed an `mpairs` view and its Table decides. Verdicts change; key bytes change only for a callee so specialised.
    check parseInt(symexWalkerVersion) >= 740
    ## RFC-0016 PRC-05h (740->741, renumbered from 771 at landing): two `var` actuals that may be one location (`f(x, x)`, `f(s[i], s[0], s)`) call the callee's specialisation to one location where they are one, forked on a computed index's equality. Verdicts change; no key bytes change.
    ## RFC-0016 PRC-05e (741->742, renumbered from 773 at landing): a `let` over a by-value formal whose location a pointer or ref actual reaches and writes as seq payload elements is read through that location (`ptrAliasBinds`, a `#palias:` specialisation); a by-value object of scalars beside an `addr` of its variable is a copy (`plainCopiedObject`).
    check parseInt(symexWalkerVersion) >= 741
    check parseInt(symexWalkerVersion) >= 742
    ## RFC-0016 PRC-05j (742->743, renumbered from 774 at landing): a `var` local bound from a container formal is a copy, so a callee holding the Table in one under a live `mpairs` view decides; a `let` over a formal stays declined. New `IRStmt.isLet.lIsVarCopy` field: key bytes change for every `var` local (`St<Lv:`).
    ## RFC-0016 INT-tri1 (743->744, renumbered from 777 at landing): a `varargs` or `openArray` formal packed from the call's own elements shares each element's memory, so a callee writing it by name declines (`byValueActual`); was a wrong exact verdict. No key bytes change.
    check parseInt(symexWalkerVersion) >= 743
    check parseInt(symexWalkerVersion) >= 744
    ## RFC-0016 PRC-05i (744->745, renumbered from 776 at landing): a call receiving an `mpairs` view's Table while a pointer to the view is held keeps the pointer's cell and the slot equal in the callee (`viewPtrPrefix`); a key added there declines. Key bytes change only for a call so marked (`viewName`).
    check parseInt(symexWalkerVersion) >= 745
    ## RFC-0016 PRC-05h-b (745->746, renumbered from 772 at landing): `var` actuals that may be one location in more than one way in one call (`f(x, x, y, y)`, `g3(a, a, a)`, `f(s[i], s[j], s[k], s)`) call the callee's specialisation to each set partition of them the index constraints allow; a generic callee's pair too. Verdicts change; no key bytes change.
    check parseInt(symexWalkerVersion) >= 746
    ## RFC-0016 PRC-05e-b (746->747, renumbered from 775 at landing): a callee calling a user routine whose writes are bounded away from the location, handing the pointer or ref on to an element write, or writing a non-local the location provably is not, is specialised as PRC-05e's (`ptrAliasBinds`). Verdicts change; no key bytes change.
    check parseInt(symexWalkerVersion) >= 747
    ## RFC-0016 PRC-05e-c (747->748, renumbered from 778 at landing): a by-value formal bound to the caller's cell where it is passed by address, a by-value seq read through a proc formal bound to a known closure literal (a local `let` holding one lambda that captures the seq and writes only its elements), and one seq passed to a `var` and a by-value formal are decided; a call through a proc value the scan cannot resolve declines. Verdicts change.
    check parseInt(symexWalkerVersion) >= 748
    ## RFC-0016 PRC-41b (748->749, renumbered from 781 at landing): a query holding a float `mod` circuit and no sequence term runs on the bit-level tactic pipeline (`fmodPipeline`); and a query holding a registered family's term (`fmod`) is first asked abstracted, the term a fresh constant under the family's lemmas, a SAT confirmed with the free constants fixed (`familyAbstractionCheck`). Verdicts change; no key bytes change.
    check parseInt(symexWalkerVersion) >= 749
    ## RFC-0016 INT-06b (749->750, renumbered from 784 at landing): an array access whose index the path confines to a window of at most `termWalkMaxDepth` positions is exact wherever the window sits (`provenIndexWindow` bisects for its bounds); a wider or unconfined one is exact for an element of scalars (a flat read, `flatArraySelect`; a per-position write), else declines by name. Verdicts change; no key bytes change.
    check parseInt(symexWalkerVersion) >= 750
    ## RFC-0016 PRC-05e-d (750->751, renumbered from 790 at landing): a by-address formal handed on unchanged to a routine that passes its formal as the actual's location is that location too, transitively. Verdicts change; key bytes change for a routine whose formal is so handed on (now a `var` parameter in the IR).
    check parseInt(symexWalkerVersion) >= 751
    ## RFC-0016 INT-06d (751->752, renumbered from 793 at landing): an array of object variants at a symbolic index is exact, narrow and wide (`iteSV` merges a variant's discriminator, fields, image and active member). Verdicts change; no key bytes change.
    check parseInt(symexWalkerVersion) >= 752
    ## RFC-0016 PRC-05g-b/c/d (752->753, renumbered from 800 at landing): an element of a module-level variable passed as `var` past the scalar seq element, a char of an owned module-level string or of a global's string element, and a char formal's store written back into that element, are decided; a pointer dereference or a method in the effect summary fails closed. Verdicts change; no key bytes change.
    check parseInt(symexWalkerVersion) >= 753
    ## RFC-0016 PRC-05l (753->754, renumbered from 805 at landing): a by-value actual that is a slot of a Table the call hands over by address (`f(t["a"], t, "a")`) is a copy when its type is copied (`typeCopiedByValue`) and the slot itself otherwise (`cViewAliases.byAddr`, kept equal to the Table at the key in the callee). Verdicts change; key bytes change only for a call carrying a by-address view (`:byaddr`).
    check parseInt(symexWalkerVersion) >= 754
    ## RFC-0016 PRC-05m (754->755, renumbered from 810 at landing): a Table's slot count is modelled (`svTable.tabCap`, fails closed), and a callee holding a Table slot by address forks after a statement that changed the Table: where a rehash may have moved the slot, a later read or write of the formal declines by name; elsewhere it is exact. Verdicts change; key bytes change for a zero value with a computed size (`:size:`).
    check parseInt(symexWalkerVersion) >= 755
    ## RFC-0016 INT-96 (755->756, renumbered from 816 at landing): the symbolic `filter`/`map`/`sort`/`isSorted` recursive definitions carry the RFC-0005 S8bi fuel (a last argument, out only where the base case holds already). No verdict changes; the emitted Z3 terms change, no key bytes change.
    check parseInt(symexWalkerVersion) >= 756
    ## RFC-0016 PRC-05n (756->757, renumbered from 815 at landing): an `mpairs` view held past a removal from a Table of two or more entries takes the slot as any present entry or none, a free choice replay-gated under `feTableIterOrder` (`Ex<THd:`); a Table left with no entry is exact. Verdicts change; key bytes change for a view's loop.
    check parseInt(symexWalkerVersion) >= 757
    ## RFC-0016 PRC-05n-b (757->758, renumbered from 820 at landing): an `mpairs` loop whose body branches on a condition the Table simulation does not decide (one on a parameter) splits the simulated trace per outcome; the loop records the outcome taken (a path code) and the view's reload selects the trace's points by it. Verdicts change (`feTableIterOrder` free choices become `sxUnsat` / `sxSat`); key bytes change for such a loop.
    check parseInt(symexWalkerVersion) >= 758
    ## RFC-0016 PRC-05l-b (758->759, renumbered from 830 at landing): a by-value Table slot view handed on to a further callee, and an `mpairs` view passed by value, follow how Nim passes the formal (`IRStmt.cFormalPass`): the same slot by address, a copy otherwise. Verdicts change (declines become exact); key bytes change for a call carrying `cFormalPass`.
    check parseInt(symexWalkerVersion) >= 759
    ## RFC-0016 INT-100 (759->760, renumbered from 825 at landing): an `if` arm holding a Table key enumeration (`isTabKeys`, `armEnumeratesKeys`) is always checked for feasibility before it is walked, as a declining arm is: its key terms join the run-global key registry (`containerCard.tabKeys`) every later query carries (byte facts and the quadratic `distinctPresentCount` cardinality fact). PRC-05n's slot-held arm (a fresh enumeration per reload) was walked unchecked on dead paths, so `sWriteAfterDel`'s registry grew from 7 key terms to 81, its queries went `unknown`, nothing was pruned, and each of three labels ran to the walk work cap (`tsymex_rfc0005_s8cn_views_b` killed at 900 s). Verdicts change (`sxUnknown` at the work cap becomes the exact `sxSat` / `sxUnsat`); key bytes unchanged.
    check parseInt(symexWalkerVersion) >= 760
    ## RFC-0016 PRC-05n-c (760->761, renumbered from 840 at landing): an undecided `if` inside a routine a simulated `mpairs` body calls splits the trace, its outcomes recorded at the call; key bytes change only for such a loop.
    check parseInt(symexWalkerVersion) >= 761
    ## RFC-0016 PRC-05n-d (761->762, renumbered from 850 at landing): a reload inside an `if` arm of a simulated `mpairs` body reads at the arm statement's own positions (`SimArm.sub`, marked by `parseArm`); key bytes change only for a loop with an arm that changes the Table.
    check parseInt(symexWalkerVersion) >= 762
    ## RFC-0016 INT-102 (762->763, renumbered from 855 at landing): a global of the marker runtime (`symexHitSink`, reached through a label) is no closure a Table slot's callee reaches; the PRC-52 slot call is exact. Verdicts change; key bytes unchanged.
    check parseInt(symexWalkerVersion) >= 763
    ## RFC-0016 INT-104 (763->764, renumbered from 870 at landing): a label in a lambda's body no longer makes the S8bh reach (`lambdaOuter`) everything. The label reaches the marker runtime's globals (`symexCapture`, and `symexHitSink`, whose proc type read as `*`); `lambdaEffects` skips a global declared in `markers.nim` (`declaredInMarkers`), as INT-102 did for the PRC-52 slot check. Verdicts change (a global handed by `var`, or a shared by-value actual, to a lambda holding a label: `ceCaptureByRefUnmodelled` -> exact); `;outer=` key bytes change for such lambdas.
    check parseInt(symexWalkerVersion) >= 764
    ## RFC-0016 INT-103 (764->765, renumbered from 865 at landing): the Table-key `==` parameter scan (`tabParamUserEq`) reads through a type alias (of a seq, an array or the Table itself) and a generic object instance's fields; a trusted `sxSat` there becomes the `feUnsupportedOp` decline. Key bytes unchanged.
    check parseInt(symexWalkerVersion) >= 765
    ## RFC-0016 PRC-53f (765->766, renumbered from 835 at landing): the member last written of a multi-variant (cpp, `VariantAxisSym.active`) goes with the value where PRC-53d declined it (`divergedActive`, `feUncheckedDiscBytes`): a `ref` cell keeps it per axis (`multiActiveStore` / `multiActiveLoad`, each axis view's own `__@act.<disc>` / `__@acton.<disc>` heaps, `activeHeapKeys`; the views shared one pair before, so one axis's unchecked write through a ref fixed the member every axis read back), and a callee's result carries its exit's (`orderedLike`). The whole store `r[] = o` of a multi-variant is no longer `seUnsupportedCompoundSortLeaf` (a constructor's untyped literal of a narrower field is held at its width, `conformIntParts`) and carries the byte image (c) and the members (cpp); the whole read loads them. A multi-variant stored as leaves alone (a seq element, a tuple part) still declines, now at the leaf store (`svLeafAsts`, `svLeafTerms`), not at every `svPartsOf`. Verdicts change (declines become exact or `ubInactiveVariantField`). No key bytes change.
    check parseInt(symexWalkerVersion) >= 766
    ## RFC-0016 PRC-05r (766->767, renumbered from 860 at landing): a `lent` loop whose body writes only elements of the seq, by a callee reaching it by name (`calleeStoresElementsOnly`), through a pointer (`lentview/elem-store`, the read-only table on `rrLentView`) or to a `var` formal only the body reaches (`formalOnlyAlias`), is PRC-05a's read-again view; `pairs` over a global a callee stores elements of binds Nim's copy.
    check parseInt(symexWalkerVersion) >= 767
    ## RFC-0016 INT-106 (765->866, a placeholder number): a generic alias instance of a Table, a seq or a two-parameter alias is the type it names: exact where it was `feUnsupportedParamType`, and the key `==` scan declines a program `==`. Key bytes unchanged.
    check parseInt(symexWalkerVersion) >= 768
    ## RFC-0016 PRC-05t (768->870, a placeholder number): `inc`, `dec` and `swap` on an element of a seq reached through a `ref` or `ptr` to it are the element's read and store through the plain assignment's arm: exact where each declined. Verdicts change; key bytes do not.
    ## RFC-0016 PRC-05s (769->875, a placeholder number): `pairs` over a module-level seq whose element holds no counted reference is exact past a callee's resize, reassignment or `setLen` of it (the variable is Nim's copy; no cursor from a global); before, `feUnsupportedOp` "memory".
    ## RFC-0016 PRC-39 (770->879, a placeholder number): a local `{.cursor.}` over a plain `seq` or `ref` variable is the source's alias (rewritten to the source's name before the walk): a write to the source reads through the cursor, a write through it shows in the source; a source moved while it lives, and every other shape, keeps a named `feLocalPragma` decline. Verdicts change; key bytes do not.
    check parseInt(symexWalkerVersion) >= 771
    check parseInt(symexWalkerVersion) >= 769
    ## RFC-0016 PRC-05u (769->874, a placeholder number): `inc`, `dec` and `swap` on a character of a string reached through a `ref` or `ptr` to it are the character's read and store through the plain assignment's arm: exact where each declined. Verdicts change; key bytes do not.
    check parseInt(symexWalkerVersion) >= 772
    ## RFC-0016 INT-112 (874->878, a placeholder number): `inc` and `dec` of a character of a string (a local, a `var` parameter, a global, or through a `ref` or `ptr`) are stepped only on a string the walk knows owns its memory; one that may be a literal's shared read-only bytes declines by name (the native SIGSEGV), as a `var char` actual does. A local `inc`, `dec` and `swap` of a string's character are modelled. Verdicts change; key bytes do not.
    check parseInt(symexWalkerVersion) >= 773
    ## RFC-0016 PRC-38 (769->877, a placeholder number): a generic exception type is identified by its full instantiation, its ancestry read from its declared base: `except G[int]`, `except B` and `except CatchableError` decide where they declined. Verdicts change; key bytes change for a handler or raise naming a generic exception instantiation.
    check parseInt(symexWalkerVersion) >= 774
    ## RFC-0016 INT-123 (770->884, a placeholder number): a walked `sort`/`sorted` at a length that is not one value on the path declines by name at the call, before the walk (`symLenSortArm`). Verdicts change for a length bounded by assumptions only; key bytes change for programs calling them.
    check parseInt(symexWalkerVersion) >= 775
    ## RFC-0016 INT-124b (773->885, a placeholder number): a term over numerals only is built as its value (`smt/groundfold`: `binBV`, `divBV`/`modBV`, `cmpBV`, Int `+ - *`, `iteSV` on a literal condition, `svIntToBV` of a numeral), so query and cache-key bytes change; no verdict does.
    check parseInt(symexWalkerVersion) >= 776
    ## RFC-0016 INT-125 (774->887, a placeholder number): a `lent` loop takes PRC-05a's element-location view only where the by-value walk would decline it; a body that writes nothing keeps its local variable, whose `=dup` sink sites the route proof counts. Verdicts change; key bytes change for such a loop.
    check parseInt(symexWalkerVersion) >= 777
    ## RFC-0016 INT-117 (774->886, a placeholder number): `inc`, `dec` and `swap` of a character of a string in a field or a seq element are stepped on an owned string and declined by name on a literal's or an unknown one. Verdicts change; key bytes do not.
    check parseInt(symexWalkerVersion) >= 778
    ## RFC-0016 INT-126 (778->888, a placeholder number): `s[i] = c` over a string of unknown length takes the char as a one-char string spliced at `i` (`strSetAtValue`, the form PRC-05g-d uses) when the char term reads an array (`select`) or holds a lambda, not the `seq.mapi` lambda over `s`. A char read out of a seq's string (`q[k][0] = q[k][0]`, then `inc(q[k][0])` at a symbolic element index `k`) made the lambda's body read the seq's data array, and once the string was stored back into that array Z3 refused the query ("Formulas should not contain unbound variables", `beSolverUndef`). Verdicts change: those shapes `sxUnknown` -> exact, a seq of objects' string field at a symbolic element index too; a char term that reads no array keeps the `seq.mapi` form. Key bytes do not change.
    check parseInt(symexWalkerVersion) >= 779
    ## RFC-0016 INT-128 (778->890, a placeholder number): a `var char` actual of a string's element is written back by a callee that steps it (`inc c`), and a literal-backed string's write declines by name. Verdicts change; key bytes do not.
    check parseInt(symexWalkerVersion) >= 780
    ## RFC-0016 INT-129 (780->891, a placeholder number): `setLen` of a string literal to a numeral length past it (`newString(2)`) is the ground string, the literal then NUL bytes, not a fresh leaf bound by two facts; a concat of two literals is one literal. Query bytes change; verdicts do not.
    check parseInt(symexWalkerVersion) >= 781
    ## RFC-0016 INT-116 (781->892, a placeholder number): a write into a string still on a literal's read-only bytes is the native crash (`sxRaised(NilAccessDefect)`), where it declined. Verdicts change; key bytes change for such a call.
    check parseInt(symexWalkerVersion) >= 782
    ## RFC-0016 INT-118 (782->893, a placeholder number): whose memory a string behind a `ref` / `ptr` holds is kept in the path's heaps, so it follows the heap through a callee's write. Verdicts change (declines become exact or a crash); key bytes change for a path that holds an ownership record.
    check parseInt(symexWalkerVersion) >= 783
    ## RFC-0016 INT-135 (783->894, a placeholder number): a string's ownership behind a `ref` is known only for the cells a modelled store recorded (a third `known` array beside the bits), so a cell no store wrote is unknown, not a free bit. Verdicts change (a false crash becomes a decline); key bytes change for a path that holds an ownership record.
    check parseInt(symexWalkerVersion) >= 784
    ## RFC-0016 PRC-54 (784->895, a placeholder number): a `{.cursor.}` over a string is exact: the rest of its scope is walked once with the cursor as a copy where the source is known literal-backed and once with it spelled as the source where known owned, and a path that proves neither halts. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with a string cursor.
    check parseInt(symexWalkerVersion) >= 785
    ## RFC-0016 INT-136 (785->786): a crash the witness path reaches after the label target (the tail walk under the witness pins) marks the claim `witnessUnsafe`, so it is not `hostRunnable`. Verdicts keep their label; the soundness flag changes.
    check parseInt(symexWalkerVersion) >= 786
    ## RFC-0016 PRC-55a (785->897, a placeholder number): a `{.cursor.}` over an object, tuple or array of scalars is a plain copy. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
    check parseInt(symexWalkerVersion) >= 787
    ## RFC-0016 PRC-57a (787->898, a placeholder number): a source moved after a `{.cursor.}`'s last use is no dangle. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
    check parseInt(symexWalkerVersion) >= 788
    ## RFC-0016 PRC-58 (898->899, a placeholder number): a `{.cursor.}` passed as an element-only `var` actual, copied, or in a scope with an unrelated nested routine is exact. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
    check parseInt(symexWalkerVersion) >= 789
    ## RFC-0016 PRC-59 (899->900, a placeholder number): a write through a cursor of a module-level or `let` seq and a cursor of an unreassigned module-level ref are exact; the callee summaries read a body with its cursors spelled. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
    check parseInt(symexWalkerVersion) >= 790
    ## RFC-0016 HRV-21f (899->901, a placeholder number): `raise e` of a local a callee or a nested routine wrote reads the run-type tags the cell holds. Verdicts change (`eeUnknownExnType` -> exact); key bytes change for a raise of such a local.
    check parseInt(symexWalkerVersion) >= 791
    ## RFC-0016 PRC-56 (790->902, a placeholder number): a `{.cursor.}` over a call result or constructor (a plain local), a seq or ref field path of a value-rooted local, an element with a stable index (the bind kept as a discarded read) and a by-value formal is exact. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
    check parseInt(symexWalkerVersion) >= 792
    ## RFC-0016 PRC-57b and PRC-59b (792->793): a late callee move of a cursor source is exact; a store through a `const`-seq cursor is the native crash.
    check parseInt(symexWalkerVersion) >= 793
    ## RFC-0016 HRV-85h (791->903, a placeholder number): an `OrderedTable` in a heap-held tuple is a cell value, and a `var` formal over a global its callee names is that global. Verdicts change (`heUnsupportedPointeeRead` / `feUnsupportedOp` -> exact); key bytes change for such a type or call.
    check parseInt(symexWalkerVersion) >= 794
    ## RFC-0016 PRC-56b (794->795): a `{.cursor.}` in a trailing-expression body, over an array element, a side-effect-free index expression of locals, or a by-value formal across a call to a routine naming no module-level variable is exact. Verdicts change (`feLocalPragma` -> exact); key bytes change for a body with such a cursor.
    check parseInt(symexWalkerVersion) >= 795
    ## RFC-0016 PRC-55d (795->906, a placeholder): a `{.cursor.}` over a type with a lifecycle hook, or holding one, is exact: a bitwise bind that runs no `=copy` and no `=destroy`. Verdicts change (`feLocalPragma` -> exact); key bytes change for such a cursor.
    check parseInt(symexWalkerVersion) >= 796
    ## RFC-0016 PRC-55b (796->907, a placeholder): a `{.cursor.}` over an aggregate holding managed memory is exact per leaf. Verdicts change (`feLocalPragma` -> exact); key bytes change for such a cursor.
    check parseInt(symexWalkerVersion) >= 931
    ## RFC-0016 HRV-13e item 2 (931->942, a placeholder number): a pure value-level `if` expression is one `ite` in the concolic follow walk (`mergeValueIf`), not a recorded decision. Verdicts change in the concolic assist only; key bytes change for a body with such an `if`.
    ## RFC-0016 HRV-13e item 2 (942->943, a placeholder number): the value join covers an `elif` chain and an ordinal `case` expression (nested `ite`s in the concolic follow walk); key bytes change for such a chain (`St<Iv:`).
    ## RFC-0016 HRV-13h (943->944, a placeholder number): the concolic replay asks a branch the pins leave open again under the path's `pc`; no key bytes change.
    ## RFC-0016 HRV-13h (944->945, a placeholder number): a closure body's exit arm hoists the definitions of the call results the descent minted out of its guard (`flushArms`); key bytes change for a closure whose body calls a value-returning routine.
    ## RFC-0016 HRV-13h (945->949, a placeholder number): a summarized callee's Table result slot count is a definition the closure exit arm hoists; key bytes change for a closure whose body calls such a routine.
    ## RFC-0016 HRV-114n (949->950, a placeholder number): a drawn Table or HashSet with float keys is bound from its draws (`-0.0` and `0.0` one key); key bytes unchanged.
    ## RFC-0016 HRV-114o' (950->951, a placeholder number): a concolic collect records a decision's prefix with the caller's pc at a closure call and the path's defect survivors; key bytes unchanged.
    ## RFC-0016 HRV-114o'''' (951->952, a placeholder number): a concolic collect records a decision inside a closure descent with the calling path's defect survivors at the call; key bytes unchanged.
    ## RFC-0016 HRV-114z (952->953, a placeholder number): a `float32s` param or key binds from its float64 draw rounded to float32; key bytes unchanged.
    ## RFC-0016 HRV-114ab6 (953->954, a placeholder number): a closure body's allocation non-nil facts are hoisted to the ground closure-call axioms; key bytes unchanged.
    ## RFC-0016 HRV-114ab5 (954->955, a placeholder number): the concolic collect walk seeds its live sinks from the pre-walk caches; key bytes unchanged.
    ## RFC-0016 HRV-114ab5' (955->956, a placeholder number): a derived nested ref field binds as a fresh live cell; a ref actual in a frame-owned slot is walked; key bytes unchanged.
    ## RFC-0016 HRV-114ab9 (956->957, a placeholder number): `just(nil)` of a ref type is a nil layout leaf; a nil-capable ref field binds its recorded arm exactly; key bytes unchanged.
    ## RFC-0016 HRV-114ab9a (957->958): a ref field's placeholder pointee resolves to the parser's full shape for its nominal type; key bytes unchanged.
    ## RFC-0016 HRV-114ab9b (958->959): a ref-valued oneOf is flippable, each arm bound exactly (nil, or a fresh live cell); key bytes unchanged.
    ## RFC-0016 slice 114ab7 (959->960): a holey or valued enum field of a derived object is a table leaf, index to declared ordinal; key bytes unchanged.
    ## RFC-0016 slice 114ab8 (960->961): an IR if-arm carries its {.cover.} edge slot; an intended claim is confirmed by the aimed arm's native edge; key bytes unchanged.
    ## RFC-0016 slice 114ab8' (961->962): case arms and if/case-expression arms carry their {.cover.} edge slot; key bytes unchanged.
    ## RFC-0016 slice 114ab10 (962->963): a distinct field of a derived object carries its base's concolic layout, and an Option field binds through its none/some `oneOf` arms; key bytes unchanged.
    ## RFC-0016 slice 114ab'' (963->964): a derived case object binds through its per-tag `oneOf` arms (`clVariantArm`); key bytes unchanged.
    ## RFC-0016 slice 114ac' (964->965): a table `for` whose body cannot write the table emits no length-assert or removal check; key bytes unchanged.
    ## RFC-0016 slice 114ac''' (965->966): a table `for` is a counted loop the concrete follow unwinds to its exit while the pins decide it, and a flip's relaxation keeps its exit fact; key bytes unchanged.
    ## RFC-0016 slice 114ac^5 (966->967): the concrete follow's havoc for an unbound module-level global has the global's declared type; key bytes unchanged.
    ## RFC-0016 slice 114ac'' (967->968): OrderedSet walked as an insertion-ordered element->true table; new `:ordset` key bytes only for OrderedSet-typed programs.
    ## RFC-0016 slice 114dq (968->969): emitIRType threads isChar, itArray.lo and seqDeque; char / array[lo..hi] / Deque parameters gain their key marks at runtime.
    ## RFC-0016 slice 114ab10' (969->970): an Option field over a float, string or ref payload binds through its none/some arms (a ref Option has no `has`); key bytes unchanged.
    ## RFC-0016 slice 114ab10' (970->971): a fresh float or string Option payload binds under its strategy's recorded domain; key bytes unchanged.
    ## RFC-0016 slice 114mt (971->972): a deref read of the value its address's last store wrote asserts no input-cell facts; key bytes unchanged.
    ## RFC-0016 slice 114mt (972->973): a zero times an integer-sourced float lowers to a signed zero; key bytes unchanged.
    ## RFC-0016 slice 114mt' (973->974): the variant reads of a stored ref cell assert no input-cell facts; key bytes unchanged.
    ## RFC-0016 slice 114mt'' (974->975): an uncapped string / seq query is asked theory-free first; key bytes unchanged.
    ## RFC-0016 HRV-13e item 2 (975->976): the value-level `if` join is the concolic follow walk's only; the tail walk follows the witness's arm; key bytes unchanged.
    ## RFC-0016 K9d-wit1 (976->980): a `ptr` to a container or an `UncheckedArray` renders a real pointee in its witness; key bytes unchanged.
    ## RFC-0016 K9d-gN5a (977->978): a read of the entry value of a module-level `ref`/`ptr` global the witness carries (`entryGlobals`; `IRGlobal.carried`) is not ambient: the replay child sets it, so the hit stays trusted. Verdicts change; the key names a carried global (`!ca`).
    ## RFC-0016 K9d-gN5b (978->979): the carried globals widen to every by-value `var` the witness renders faithfully (`entryValueCarriable`); a read of one is not ambient. Verdicts change; the key names a carried global (`!ca`).
    ## RFC-0016 K9d-gN8 (979->981): a routine's `{.global.}` is carried only when its owner is a top-level proc/func; a nested owner's stays ambient. Verdicts and key bytes change for those.
    ## RFC-0016 K9d integration (980 + 981 -> 982): the wit1 and gN lanes merged and renumbered; no semantics beyond the two.
    ## RFC-0016 K9d-gN9 (982->984, 983 is held by another lane): a variant global whose every field is carriable is carried by the witness; verdicts change, key bytes change for a program with a carried variant global.
    check parseInt(symexWalkerVersion) >= 984
    check parseInt(symexWalkerVersion) >= 797
    # RFC-0016 PRC-55f (797->985: the lane renumbered past the K9d integration): an aggregate cursor
    # over a field path, a built value or a by-value formal is exact.
    check parseInt(symexWalkerVersion) >= 985
    # RFC-0016 K9d-gN10 (985->986): a by-value module-level `let` is carried by the witness (written through its address); verdicts change, key bytes change for a program with a carried let global.
    check parseInt(symexWalkerVersion) >= 986
    # RFC-0016 HRV-85g (986->987): a table store observes nothing of the table it stores into, so an unwritten global's table written but never read is no read of its entry value (not ambient); verdicts change, key bytes change for a tuple-element store (`:copy`).
    check parseInt(symexWalkerVersion) >= 987
    # RFC-0016 HRV-85e-b (987->988): a witness inserts a table's keys in the order the model iterated it under the free order (`tabFreeOrders`), so a parameter OrderedTable replays; verdicts change, no key bytes change.
    check parseInt(symexWalkerVersion) >= 988
    # RFC-0016 HRV-85g, the remainder (988->989): a mutation that observes nothing of its receiver (a Table `del`, a seq `add`, a set's `incl`/`excl`, a string `add` of a tuple element) is no read of an unwritten global's entry value (not ambient); verdicts change, key bytes change for an `openArray` add (`:app`) and such a tuple-element mutation (`:copy`).
    check parseInt(symexWalkerVersion) >= 989
    # RFC-0016 HRV-85g, the table-global remainder (989->990): an unwritten Table or OrderedTable global's entry value is the free table a parameter of its type gets (`feGlobalHavoc`, `rsAmbient`; an infeasible target a trusted `sxUnsat`), not a decline; a positional tuple element is named `gv[0]`; verdicts change, no key bytes change.
    check parseInt(symexWalkerVersion) >= 990
    # RFC-0016 HRV-85g, a builtin bit set (990->991): a bit-set global is typed and its entry value modelled (bare, a field, a tuple element); its incl/excl is no read of it. Verdicts change (sxUnknown -> sxSat/sxUnsat); key bytes change for a program reading a bit-set global.
    check parseInt(symexWalkerVersion) >= 991
    # RFC-0016 HRV-85g, a bit-set part (991->992): a bit-set part of a global holding a ref beside it is phHavoc; its read settles rsAmbient (feGlobalHavoc) where it declined feGlobalReadUnmodelled. Verdicts change (sxUnknown -> sxSat/sxUnsat).
    check parseInt(symexWalkerVersion) >= 992
    # RFC-0016 PRC-05u' (992->993): a character store at a symbolic index unrolls whenever the string's length is read off its structure (knownStrLen), not only when Z3_simplify folds it; a store into a string an earlier byte store built no longer takes seq.mapi. Verdicts change (sxUnknown -> sxSat/sxUnsat).
    check parseInt(symexWalkerVersion) >= 993
    # RFC-0016 INT-137 (993->994): a variant constructor's omitted field is zeroed from its declared type, so an omitted Table/HashSet field is the empty container, not a tuple of its raw layout. Verdicts change (sxUnknown -> sxSat/sxUnsat).
    check parseInt(symexWalkerVersion) >= 994
    # RFC-0016 PRC-60 (994->995): the merge walks `lenUntouched` and `tabNoDeletion` read an if-then-else by its Z3 declaration kind, not by the name "ite" (Z3 names it `if`), so a seq resized or a table entry deleted on one branch of a merge declines a `ptr` of unknown origin. Verdicts change (exact -> sxUnknown).
    check parseInt(symexWalkerVersion) >= 995
    # RFC-0016 PRC-38b (995->996): `getCurrentException() of T` is decided over the in-flight raised type id. Verdicts change (sxUnknown -> sxSat/sxUnsat).
    check parseInt(symexWalkerVersion) >= 996
    # RFC-0016 PRC-38c (996->997): `e of T` over an `except ... as e` binding is decided over the record the arm caught, as `getCurrentException() of T` is. Verdicts change (sxUnknown -> sxSat/sxUnsat).
    check parseInt(symexWalkerVersion) >= 997
    # RFC-0016 PRC-38d (997->998): `f of T` over a `let f = e` copy of an `except ... as e` binding is decided over the record the arm caught. Verdicts change (sxUnknown -> sxSat/sxUnsat).
    check parseInt(symexWalkerVersion) >= 998
    # RFC-0016 PRC-38e (998->999): a copy of an `except ... as e` binding (a never-written `var`, a copy of a copy) is the binding for `of`, `raise` and `.msg`.
    check parseInt(symexWalkerVersion) >= 999
    # RFC-0016 PRC-38f (999->1000): an escaping `as e` binding (a reassigned var copy, a call argument) is a heap object tagged from the arm's record.
    check parseInt(symexWalkerVersion) >= 1000
    # RFC-0016 PRC-38g (1000->1001): an escaping `as e` arm's raise of `e` and read of `e.msg` go through the cell.
    # RFC-0016 PRC-38h (1001->1002): a cast of a record-held `as e` declines by name.
    check parseInt(symexWalkerVersion) >= 1001
    # RFC-0016 PRC-38h (1002->1003): a raise carries its object; `as e` binds it.
    # RFC-0016 PRC-38j (1003->1004): `addr` of a `ref` local keeps a cell.
    check parseInt(symexWalkerVersion) >= 1004
    # RFC-0016 WIN-I4 (1004->1005): a re-executed replay (Windows) hands the child a non-nil `ptr` to data by value, a read-only global it already holds is not written again, and a module's hook for one type opens only a footprint that names that type. A cached `:unk` that was one of those declines (`replay not marshallable`, or the crash of a write into read-only data) is stale.
    check parseInt(symexWalkerVersion) >= 1005
    # RFC-0016 WIN-I5 (1005->1006): a re-executed replay child re-points a by-value `ptr` at its own copy of the object it overlaps (same offset), so an aliased case confirms or refutes as a forked child does. A cached `:unk` that was a `replay not marshallable` decline of one is stale.
    check parseInt(symexWalkerVersion) >= 1006
    # RFC-0016 WIN-E (1006->1007): a re-executed replay child leaves a module-level `let` its own initialiser already made alone (a constant array or tuple is read-only data), so the ambient read confirms there as in a fork. Verdicts change (sxUnknown -> sxSat rsAmbient, re-exec builds).
    check parseInt(symexWalkerVersion) >= 1007
    # RFC-0016 WIN-F1 (1007->1008): a regex call on a literal subject past the safe length is read at its no-limit value (a fresh constant), not as a `str.in_re` over the literal, which Z3 4.13.4's simplifier did not finish. Verdicts do not change.
    check parseInt(symexWalkerVersion) >= 1008
    # RFC-0016 WIN-F1b (1008->1009): a many-attempt search over a literal past the safe length is a bare fresh constant under its limit site, not run and not a `str.in_re`.
    # RFC-0016 WIN-F1e (1010->1011): `bvIntForm` states each nonlinear product as an atom and the unconditional bounds of an unwrapped square, so a chain of `x * x + k` steps is decided on Z3 4.13.4.
    # RFC-0016 WIN-F1c (1009->1010): `bvIntForm` states the square lemmas (`x * x >= 0`, the root bound), so the add side of `x * x + k` is decided on Z3 4.13.4.
    check parseInt(symexWalkerVersion) >= 1011
    # RFC-0016 WIN-F2 (1011->1012): the sorted model drops `rank(find(j)) == j` (a consequence of `find`'s definition), so the string-order witnesses decide on Z3 4.13.4. Verdicts change (sxUnknown -> sxSat there).
    check parseInt(symexWalkerVersion) >= 1012
    # RFC-0016 WIN-F3b (1012->1013): a table key's byte-domain membership is dropped when the query holds the key to byte literals. Verdicts change (sxUnknown -> sxUnsat there).
    check parseInt(symexWalkerVersion) >= 1013
    # RFC-0016 WIN-F3b (1013->1014): fmod by a ground divisor takes the residue path above the divisor's trailing zeros. The same results, a different circuit.
    check parseInt(symexWalkerVersion) >= 1014
    # RFC-0016 WIN-F3b (1014->1015): the byte image drops the identity of a whole cell and an int2bv leaf reads back as its Int term. The same values, a different query.
    check parseInt(symexWalkerVersion) >= 1015
    # RFC-0016 WIN-F3a (1016->1017): a refuted candidate through a `{.symexOpaque.}` call is re-solved under the replay child's samples of the call. Verdicts change (sxUnknown -> sxSat/sxRaised).
    check parseInt(symexWalkerVersion) >= 1017
    # RFC-0016 WIN-F3e (1017->1018): a bodiless C `{.symexOpaque.}` callee is observed in the replay child. Verdicts change (sxUnknown -> sxSat/sxRaised).
    check parseInt(symexWalkerVersion) >= 1018
    # RFC-0016 WIN-F3f (1018->1019): a bodiless `importcpp` or `dynlib` `{.symexOpaque.}` callee is observed too. Verdicts change (sxUnknown -> sxSat).
    check parseInt(symexWalkerVersion) >= 1019
    ## RFC-0016 WIN-F6 (1019->1020): the follow walk of a `while` exits on the
    ## guard after the unwind bound.
    ## RFC-0016 WIN-F6 (1020->1021): a guard or signbit leaf over a non-ground
    ## fmod circuit is simplified with the circuit read as a fresh constant.
    check parseInt(symexWalkerVersion) >= 1021
    # RFC-0016 WIN-F3b (1015->1016): a float or integer width is the `fmtPad:` text, whose fill count a comparison with a literal reads off the slice the body equals. The same values, a different query.
    check parseInt(symexWalkerVersion) >= 1016
    # RFC-0016 INT-43 s5 (1021->1022): the replay child scrubs its own stack before the call; replay verdicts on unwritten reads change (sxUnknown -> sxSat).
    check parseInt(symexWalkerVersion) >= 1022
    # RFC-0016 W-71h (1022->1023; a `case` over an enum with no arm for the byte is an indeterminate read only where the scrutinee is no tag): a bool nested discriminator holding a byte other than 0 and 1 is exact on the write; a read of it forks to `ubIndeterminateRead` on a bad byte (`VariantAxisSym.badByte`); the `$` of an object whose nested enum discriminator holds no tag's byte is the same indeterminate read.
    check parseInt(symexWalkerVersion) >= 1023
    # RFC-0016 PRC-41b, the binade refinement (1023->1024): a refuted abstraction point is refined to its binade pair, where fmod is a d-step circuit, and the exact query asked there before the point is blocked; x > 1e20 and x mod 7.0 == 1.0 is decided in the hook's first round. Verdicts change (sxUnknown -> trusted sxSat).
    check parseInt(symexWalkerVersion) >= 1024
    # RFC-0016 INT-43 (1024->1025): every own-context solver is built from an explicit tactic with no memory or wall-clock stage (`nelli/smt/pipeline`), so a solve's units no longer follow the process's Z3 memory. Verdicts and unit counts change; key bytes do not.
    check parseInt(symexWalkerVersion) >= 1025
    # RFC-0016 INT-43 NIA (1025->1026): the own-context solver's tactic holds only the arm its probes select (`nelliSelectArm`), so an untaken arm cannot move the taken one. Unit counts change; key bytes do not.
    check parseInt(symexWalkerVersion) >= 1026
    # RFC-0016 WIN-F1d (1026->1027): an unanchored search over a literal past the safe length is read in one pass (`linearEntry`); `simplifyBounded` unchanged; a ground guard the simplifier returned unchanged is decided by solver checks under an rlimit, not read as open; no key bytes change.
    check parseInt(symexWalkerVersion) >= 1027
    # RFC-0016 WIN-F1f (1027->1028): a SAT model stands where every over-safe regex limit site's evaluation condition (`evalCond`, the path's branch conditions) is false: the call is not run on the witness. No key bytes change.
    check parseInt(symexWalkerVersion) >= 1028
    # RFC-0016 HRV-79o (1028->1029): a string seq shifted beside an element store is exact; a shifting call hoisted out of an operator operand of the stored value declines instead of raising; a seq carries a buffer capacity, so a store past the new length of a replaced seq is exact inside it.
    check parseInt(symexWalkerVersion) >= 1029
    ## RFC-0016 HRV-79o S2c: 1029 -> 1030 (a parameter copy regrown by a
    ## closure under an element store is exact; see the doc comment).
    check parseInt(symexWalkerVersion) >= 1030
    ## RFC-0016 HRV-79o S4: 1030 -> 1031 (a seq assignment in a lambda body
    ## takes the compiler's move analysis where its rule is plain: a cursor
    ## copied back keeps the buffer, the last read of an owning local sinks).
    check parseInt(symexWalkerVersion) >= 1031
    ## RFC-0016 HRV-79p (1031->1032: an owning local read after `dst = t` is
    ## `=copy`, a redefinition first `=sink`; a closure regrow past the entry
    ## length lands in the buffer the call left).
    check parseInt(symexWalkerVersion) >= 1032
    ## RFC-0016 INT-138 (1032->1033: the rest of a naQfnia search past the
    ## S8ci first share is a truncated Luby restart over fresh own contexts).
    check parseInt(symexWalkerVersion) >= 1033
    ## RFC-0016 WIN-F6 (1033->1034: a call's int result binds an Int by
    ## `int2bv`'s inverse, `intBridgeEq`).
    check parseInt(symexWalkerVersion) >= 1034
    check symexWalkerVersion == "1034"

  test "CR-2 sub-test 5b: walkRLimit changes canonical form":
    ## RFC-0016 K7. A walk's total solver-work budget decides whether it ends
    ## in a verdict or in the `ckWalkWork` halt, so two settings differing
    ## ONLY in `walkRLimit` must hash differently.
    var s0 = defaultSymexSettings()
    var s1 = s0
    s1.budget.walkRLimit = s0.budget.walkRLimit + 1
    check canonicalize(s0) != canonicalize(s1)

  test "CR-2 sub-test 5c: tailWalkCappedChecks changes canonical form":
    ## RFC-0016 W3-z R9. The tail walk's budget decides whether a label
    ## `sxSat` is trusted or fails closed (`ubTailUnverified`), so two
    ## settings differing ONLY in `tailWalkCappedChecks` must hash differently.
    var s0 = defaultSymexSettings()
    var s1 = s0
    s1.budget.tailWalkCappedChecks = s0.budget.tailWalkCappedChecks + 1
    check canonicalize(s0) != canonicalize(s1)

  test "CR-2 sub-test 6: renderAsChoicesVersion matches the current pin":
    ## CR-4 changes how int32(f) materialises as svBV32 internally; however,
    ## renderAsChoices operates on the extracted Nim witness value (int32 →
    ## SomeSignedInt → integerChoice path), which is identical before and after.
    ## The renderAsChoices FORMAT is genuinely unaffected by CR-4.
    ## However, the consolidated version bump document (Part 2 of CR-2 task)
    ## instructs a bump to "4" as part of the CR-1/CR-3/CR-4/CR-5/CR-6
    ## consolidated model-change cache rotation.
    ## M1 (RFC-chapulin-hardening Cluster 3) bumps again, "4" → "5": a
    ## `seq[byte]`/`seq[uintN]`/`seq[intN]` witness is a genuinely NEW
    ## serialised witness shape (previously unreachable — these element
    ## types demoted the whole param to `sxUnknown` before any witness was
    ## ever rendered), so the render-format version rotates in lockstep with
    ## the walker bump (46→47) per the CR-2/CR-2c precedent.
    ## Cluster H Step C bumps again, "5" → "6": a bare named-ref-object PARAM
    ## is now `svRef` (was `svTuple`), making it eligible for
    ## `buildHeapSnapshot`/alias-group witness rendering — a genuinely new
    ## witness SHAPE for a parameter class that never produced a
    ## `heapSnapshot` entry before.
    ## Cluster H H_containers does NOT bump ("6" stays): `seq[Node]` literal
    ## construction / `array[N, Node]` indexing move to real verdicts, but
    ## the per-element `seq[Node]` witness stays the PRE-EXISTING R3
    ## length-only stub (unchanged), and `array`/`tuple` of a ref were
    ## already witness-renderable structurally — no new rendered shape.
    ## Cluster H H_witness bumps again, "6" → "7": `buildHeapSnapshot`/
    ## `pointeeRendering` now descend recursively into ref-typed object
    ## fields and container elements (bounded by the heap-depth budget,
    ## cycle-safe), replacing the flat `"<object>"` placeholder with a real
    ## structural rendering and populating `pointsTo`/`aliasRef` for the
    ## whole reachable graph — a genuinely new witness SHAPE. This is a
    ## post-solve rendering change only (no verdict changes), so
    ## `symexWalkerVersion` stays 57 (see sub-test 5 above).
    ## Round-6 B4 bumps again, "7" → "8": `readSeqUInt8`'s string-backed-
    ## param fix (`runtime.nim`) — a `seq[byte]` param B1 marked
    ## `isStringBacked` models as `svString`, so its solved value landed in
    ## `RawWitness.strVals` while the generated reader glue (picked off the
    ## DECLARED `seq[byte]` type) called `readSeqUInt8`, which only read
    ## `seqLens`/`uintVals` — silently degrading every such param's witness
    ## to an empty seq regardless of the solved model. `readSeqUInt8` now
    ## reads `strVals` first when present. A genuinely NEW/CHANGED witness
    ## CONTENT for the affected param class reaching `renderAsChoices` via
    ## the same generated-reader path "5" (M1) established — bump in
    ## lockstep with the walker bump (81→82) per that precedent.
    ## Round-6 B4-rider bumps again, "8" → "9": `extractLeaf`'s `svString`
    ## arm switches from nim-z3's `evalStr` (`Z3_get_lstring`-backed, proved
    ## to mis-render any byte it treats as needing SMT-LIB escaping — an
    ## embedded NUL came back as the 5-char literal text `\u{0}` instead of
    ## 1 real byte) to `evalStrBytes`, built on the separate already-bound
    ## `getStringLength`/`getStringContents` API. A genuinely NEW/CHANGED
    ## witness CONTENT for every string witness containing such a byte —
    ## bump per the "8" precedent; verdicts are unchanged so
    ## `symexWalkerVersion` does not bump.
    ## Round-6 A6-rider bumps again, "9" → "10": UNLIKE the "8"/"9" riders,
    ## this bump is lockstep with a `symexWalkerVersion` bump (85→86) — the
    ## fix (`runtime.nim`'s `isCall` arm now binds a call's implicit-result
    ## fallthrough to `retSym` via `retBindEq`, mirroring the closure-call
    ## path's existing idiom) corrects a genuine SOUNDNESS gap, not just
    ## rendering: a previously-unconstrained `retSym` let some targets prove
    ## a false `sxSat` with a witness disconnected from the solver's actual
    ## (nonexistent) justification. Bumped here per the established lockstep
    ## precedent so a stale "9"-keyed cache entry is never replayed as if it
    ## still reflects the corrected extraction path.
    ## Round-6 B7-rider bumps again, "10" → "11": LEG 2's char-widening fix
    ## (`normalizeIntTyName` now maps `char` to `"uint8"`, same as `byte` —
    ## see `symexWalkerVersion`'s own doc comment for the full root-cause
    ## writeup) is lockstep with the walker bump (86→87) for the same
    ## reason "10" was: not extraction-only, a genuine under-constrained-
    ## property parse-time gap, so a stale "10"-keyed witness must not be
    ## replayed as if it still reflects the corrected (properly-widened)
    ## constraint.
    ## Round-6 N37 does NOT bump the render version ("11" stays): the fix
    ## changes WHICH classified error a query reports and whether a query
    ## reaches `sxUnknown` vs a false `sxUnsat` -- a verdict-surface change,
    ## not a witness-CONTENT/serialization-shape change (no new rendered
    ## field, no previously-mis-rendered byte). `symexWalkerVersion` alone
    ## carries the cache-invalidation signal here, per the "6"/"CR2c" no-op
    ## precedent above.
    ## Bucket-2 opening fix-slice (N29) does NOT bump the render version
    ## ("11" stays): the fix changes which BACKING ARRAY an empty-literal
    ## seq gets internally (and therefore whether a subsequent query proves
    ## `sxSat`/`sxUnsat` vs `sxUnknown`) -- a verdict-surface change, not a
    ## new witness-serialization shape (plain int/bool witnesses render
    ## exactly as before). Same "N37" no-op precedent immediately above.
    ## RFC-0010 B4 does NOT bump the render version ("11" stays): the fix
    ## changes whether two budget guards (`maxClosureInlineCount`,
    ## `maxBytesEncodingLen`) fire at all for an explicit 0 -- which paths
    ## reach a witness -- not what an already-SAT
    ## witness looks like. No new `iek*`/`sv*` kind, no new rendered field,
    ## no changed witness content for any previously-reachable shape. Same
    ## "N37"/Bucket-2 no-op precedent immediately above.
    ## Issue #161 (all three slices) does NOT bump the render version ("11"
    ## stays): the overflow-obligation floor/prune/unchecked-mode fixes are
    ## verdict-surface changes -- which paths reach a witness -- plus a new
    ## `SymexResult.obligations` observable that lives OUTSIDE the rendered
    ## witness entirely, not a new witness-serialization SHAPE. A plain int
    ## witness renders exactly as before. Same "N37"/Bucket-2 no-op
    ## precedent above.
    ## Issue #162 (both defects) does NOT bump the render version ("11"
    ## stays): range-subtype base-width and field-bounds tightening change
    ## which values the solver is even allowed to pick and which path a
    ## target is reached through -- a verdict-surface and canonical-form
    ## change (`symexWalkerVersion` and `canonicalize(IRType)` both moved) --
    ## not what an already-decided int witness looks like once rendered. No
    ## new `iek*`/`sv*` witness kind, no new rendered field. Same no-op
    ## precedent above.
    ## Issue #163 (all slices) does NOT bump the render version ("11"
    ## stays): opacity-vs-transparency of `recordEdge`/`logCmp` and the
    ## opaque-call classification/inertness fixes change whether a target is
    ## reached at all and how a degrade is classified in `r.errors`, never
    ## the FORMAT of an already-rendered witness. Same no-op precedent
    ## above.
    ## RFC-0005 S8am bumps, "11" → "12": a `char` parameter (or `char`
    ## Table value / HashSet element) renders a Nim `char` literal instead
    ## of `uint8` (`primTyAndReader` picks `IRType.isChar`'s `("char",
    ## "readChar")`), and a non-zero-based array (`array[1..3, int]`)
    ## renders its declared index range instead of always `array[0..N-1,
    ## T]` (`IRType.lo`) -- both genuinely NEW/CHANGED witness CONTENT
    ## (the Nim TYPE of an already-rendered value) for a previously-
    ## reachable shape, same "8"/"9" precedent; verdicts are unchanged so
    ## `symexWalkerVersion` does not bump for these two. (This slice's
    ## OTHER five fixes -- see `symexWalkerVersion`'s own "183" bullet --
    ## are verdict-surface changes and do not bump the render version,
    ## same "N37"/Bucket-2 no-op precedent above.)
    check renderAsChoicesVersion == "12"


# ---- RFC-0016 K5a-2: one golden build segment per run leg ----------------------
#
# The cache key's build and host half is `buildSegment`. A golden is a literal,
# chosen by what the leg IS (`when defined(cpp)` / `defined(windows)` /
# `defined(vcc)` and the Z3 the process linked), never computed by the segment
# function, so a change of the segment's text or of a build read fails here
# instead of silently renaming every key.
#
# Linux c, Linux cpp and Linux c under Z3 4.13.4 were read off a run of each,
# as was Linux c on the PCRE 8.37 JIT image (`pcre-8.37-jit`, the native oracle
# the regex work gates on): it differs from Linux c only in the host's pcre
# identity, which selects it.
# The mingw and MSVC goldens are DERIVED from the fields, not run: os is
# windows, the backend is c, the host libpcre is Nim's pcre64.dll, 8.37 on the
# JIT (`verifiedLibs`), and Z3 is 4.13.4 (`rowOf`). The Windows CI legs
# (symex-mingw, and symex-msvc once it exists) confirm them; a mismatch there
# means the derivation, not the code, is wrong.

const
  checksAll = "assertions,boundChecks,fieldChecks,objChecks,overflowChecks," &
              "rangeChecks"
  linuxTail = ";opt=unknown;fwrapv=0;ptrBits=64;cpu=amd64;os=linux;" &
              "endian=little;caseObjects=strict;danger=0;release=0;" &
              "threads=1;stackTrace=1;lineTrace=1"
  winTail = ";opt=unknown;fwrapv=0;ptrBits=64;cpu=amd64;os=windows;" &
            "endian=little;caseObjects=strict;danger=0;release=0;" &
            "threads=1;stackTrace=1;lineTrace=1"
  goldenLinuxC = "bs1<build:checks=" & checksAll &
    ";panics=0;mm=orc;exceptions=goto;backend=c" & linuxTail &
    "|host:pcre=peInterp;pcreVersion=\"8.45\";pcreJit=0;z3=5.1;" &
    "z3Full=\"5.1.0.0\">"
  goldenLinuxCpp = "bs1<build:checks=" & checksAll &
    ";panics=0;mm=orc;exceptions=cpp;backend=cpp" & linuxTail &
    "|host:pcre=peInterp;pcreVersion=\"8.45\";pcreJit=0;z3=5.1;" &
    "z3Full=\"5.1.0.0\">"
  goldenLinuxCJit = "bs1<build:checks=" & checksAll &
    ";panics=0;mm=orc;exceptions=goto;backend=c" & linuxTail &
    "|host:pcre=peJit837;pcreVersion=\"8.37\";pcreJit=1;z3=5.1;" &
    "z3Full=\"5.1.0.0\">"
  goldenZ3v4 = "bs1<build:checks=" & checksAll &
    ";panics=0;mm=orc;exceptions=goto;backend=c" & linuxTail &
    "|host:pcre=peInterp;pcreVersion=\"8.45\";pcreJit=0;z3=4.13.4;" &
    "z3Full=\"4.13.4.0\">"
  goldenMingw = "bs1<build:checks=" & checksAll &       # derived
    ";panics=0;mm=orc;exceptions=goto;backend=c" & winTail &
    "|host:pcre=peJit837;pcreVersion=\"8.37\";pcreJit=1;z3=4.13.4;" &
    "z3Full=\"4.13.4.0\">"
  goldenMsvc = goldenMingw                                # derived: see below

suite "RFC-0016 K5a-2 — one golden build segment per leg":

  test "the six legs' goldens are distinct but for the compiler":
    # mingw and MSVC differ in the C compiler family, which is provenance and
    # not keyed: their segments agree, their rows (below) do not.
    check goldenLinuxC != goldenLinuxCpp
    check goldenLinuxC != goldenZ3v4
    check goldenLinuxC != goldenMingw
    check goldenLinuxCpp != goldenMingw
    check goldenZ3v4 != goldenMingw
    check goldenLinuxCJit != goldenLinuxC
    check goldenLinuxCJit != goldenMingw
    check goldenMsvc == goldenMingw

  test "this leg's segment is its golden":
    let host = readHost(z3FullVersion())
    let seg = buildSegment(buildSemantics, host)
    let z3v4 = z3FullVersion().startsWith("4.13.4")
    checkpoint seg
    when defined(windows):
      check seg == goldenMingw    # also the MSVC leg's: derived, see above
    elif defined(cpp):
      if not z3v4: check seg == goldenLinuxCpp
    else:
      check seg == (if z3v4: goldenZ3v4
                    elif host.pcre == peJit837: goldenLinuxCJit
                    else: goldenLinuxC)

  test "this leg's row is the one the cells claim":
    let row = rowOf(buildSemantics, readHost(z3FullVersion()), buildProvenance)
    when defined(windows):
      check row.isSome and
            row.get == (when defined(vcc): brMsvc else: brMingw)
    elif defined(cpp):
      if not z3FullVersion().startsWith("4.13.4"):
        check row.isSome and row.get == brLinuxCpp
    else:
      check row.isSome and
            row.get == (if z3FullVersion().startsWith("4.13.4"): brZ3v4_13_4
                        else: brLinuxC)
