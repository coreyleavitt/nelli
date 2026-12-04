## Round-6 lows slice (fix round 10, walker v108) -- four Low-severity
## decline-quality findings from the round-6 review ledger.
##
## N15: a field-sourced placeholder consumed through INDEXING (or the
## call-form slice) surfaced a DIFFERENT classified kind than the same
## placeholder consumed through `.len`. Root cause: both `nnkBracketExpr`'s
## `itSeq` arm and the call-form `` `[]`(data, idx) `` arm (`dsl_parser.nim`)
## unconditionally called `parseExpr(n[0])` on the receiver BEFORE dispatching
## on index-vs-slice -- for a field-sourced placeholder, that call already
## runs `declineUnsupportedFieldRead` and hands back its fake empty-seq
## stand-in, and the caller then built a REAL `isIndex`/`mkSeqSlice`
## walk-time node OVER that literal. `mkIndexStmt`'s walk-time lowering
## (`lowerLeafInExpr`, runtime.nim) asserts its container operand is one of
## `{iekVar, iekField, iekStrBytes}` -- an `iekSeqLit` receiver trips that
## assertion, surfacing `weInternalWalkerFault` instead of the
## `seNestedSeqUnsupported` kind every other placeholder-consuming form
## reports. Fixed by detecting the receiver's already-recorded decline (one
## new `ctx.parseErrors` entry, kind `seNestedSeqUnsupported`, appended by
## the `parseExpr(n[0])` call itself) and stopping before any
## container-consuming IR is built, returning a dummy of the WHOLE
## expression's own result type instead.
##
## N30: `symValFromRawAst` (runtime.nim) has no `itString` arm for a closure
## RETURN type -- a closure whose return type is `string` raised an untagged
## `ValueError` that escaped `applyClosureGround` uncaught, surfacing
## `weInternalWalkerFault` instead of a clean classified decline. Fixed by
## wrapping the `symValFromRawAst` call in a `try`/`except ValueError` that
## reports `feUnsupportedOp` (matching N16's own `applyClosureGround` decline
## style) and falls back to `defaultZero(cb.retTy, ...)`.
##
## N41 (SOUNDNESS CROSS-CONSTRAINT): `sortOfTuple`/`rawAnyAstOf` (runtime.nim)
## have no compound-sv-kind arms (`svTable`/`svSet`) -- a compound value has
## no single scalar Z3 leaf ast/sort, so BOTH the lambda-param/return family
## (`sortOfTuple`, reached from `runtime_closures.nim`'s `buildClosure`/
## `paramSorts`) AND the heap-deref family (`heapValueSort`,
## `runtime_heap.nim`) crashed UNCAUGHT to the top-level `runSymexImpl`
## catch-all -- a WHOLE-RUN `weInternalWalkerFault` masking the itTable/itSet
## family behind the walker's generic "the walker itself hit a bug" carrier
## (N40's own family 4/5 finding, `tsymex_r6_n40_alloc_totality.nim`, flagged
## this status-only: "sortOfTuple's own separate, pre-existing compound-kind
## gap masks the specific kind here"). Fixed by adding `svTable`/`svSet` arms
## to `rawAnyAstOf` that call `allocDegrade` (N40's own chokepoint, new kind
## `seUnsupportedCompoundSortLeaf`) instead of raising, falling back to a
## safe BV64-zero filler ast (content never trustworthy, only its sort needs
## to be well-formed for the caller's `Z3_get_sort`/`Z3_mk_array_sort`/
## `Z3_mk_func_decl` to complete). This UNMASKS the itTable/itSet family that
## used to crash before reaching any per-path taint mechanism at all -- the
## cross-constraint this finding calls out is that unmasking it WITHOUT the
## N42 deref-taint fix (walker v105, commit a3dba31: `isDeref`/
## `isDerefWrite` drain via `drainPendingLowerEffects` -> `forkPathTainted` ->
## per-path `uncertain`; `isTargetLabel` gates on `p.uncertain`) already
## landed would flip the table/set family from accidentally-sound (masked by
## a whole-run crash no path could survive) to UNSOUND (a tainted path
## reporting a false `sxSat`). N42 IS already landed, so this file's
## soundness suite proves the unmasking is safe: a table-family shape that
## previously crash-masked now yields a per-path-tainted `sxUnknown` with the
## specific classified kind, and an UNCONDITIONAL target reached immediately
## after touching the compound value -- which a naive/unsound engine would
## trivially report `sxSat` for -- NEVER does.
##
## N12: decline messages leak internal IR vocabulary ("itTuple",
## "seNestedSeqUnsupported") verbatim into user-facing decline text. See the
## suite below for the exact rendering-boundary fix.
##
## Verdict-affecting for N15/N30/N41 (a previously-crashing shape now reports
## its correct classified decline kind instead of the generic internal-fault
## one); N12 is message-rendering only. symexWalkerVersion 107->108.
from ./s8cu_helpers import named, pinFind
import std/[unittest, strutils, tables, sets]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/types
import nelli/smt/runtime
import nelli/smt/[symval]   ## R2-3: the leaves are no longer re-exported by the facade

# =============================================================================
# N15 -- field-sourced placeholder: index vs .len must report the SAME kind.
# =============================================================================

type
  N15Kind = enum n15rkA, n15rkB
  N15Rec = object
    case kind: N15Kind
    of n15rkA: a: int
    of n15rkB:
      count: int
      opts: seq[CountTable[int]]   ## unbacked elem (a table; RFC-0016 S8cp-r: a seq of seqs is backed since walker 400) -> placeholder

proc n15ReassignToB(v: var N15Rec) =
  ## RFC-0005 S8f (walker 154): a branch-changing discriminator assignment
  ## raises `FieldDefect` in Nim, so the reassignment runs only on the
  ## branch it keeps; these pins are about the placeholder, not the
  ## reassignment.
  if v.kind == n15rkB:
    v.kind = n15rkB

proc n15IndexOpts(v: var N15Rec) =
  n15ReassignToB(v)
  if v.kind == n15rkB:
    let x = v.opts[0]
    discard x
    symexTarget("n15_index_opts")

proc n15SliceOpts(v: var N15Rec) =
  n15ReassignToB(v)
  if v.kind == n15rkB:
    let x = v.opts[0 .. 0]
    discard x
    symexTarget("n15_slice_opts")

proc n15LenOpts(v: var N15Rec) =
  n15ReassignToB(v)
  if v.kind == n15rkB:
    let n = v.opts.len
    discard n
    symexTarget("n15_len_opts")

suite "symex round-6 N15 -- field-sourced placeholder: index/slice unified with .len":

  test "N15-1 RED->GREEN: indexing a field-sourced placeholder reports seNestedSeqUnsupported (not weInternalWalkerFault), sxUnknown":
    let r = symexFind(n15IndexOpts, tLabel("n15_index_opts"))
    check r.status == sxUnknown
    var sawFault = false
    var sawUnified = false
    for e in r.errors:
      if e.kind == weInternalWalkerFault: sawFault = true
      if e.kind == seNestedSeqUnsupported: sawUnified = true
    check not sawFault
    check sawUnified

  test "N15-2: slicing a field-sourced placeholder ALSO reports seNestedSeqUnsupported (not weInternalWalkerFault), sxUnknown":
    let r = symexFind(n15SliceOpts, tLabel("n15_slice_opts"))
    check r.status == sxUnknown
    var sawFault = false
    var sawUnified = false
    for e in r.errors:
      if e.kind == weInternalWalkerFault: sawFault = true
      if e.kind == seNestedSeqUnsupported: sawUnified = true
    check not sawFault
    check sawUnified

  test "N15-3: the .len route (already correct pre-fix) stays seNestedSeqUnsupported -- the unification baseline":
    let r = symexFind(n15LenOpts, tLabel("n15_len_opts"))
    check r.status == sxUnknown
    var sawUnified = false
    for e in r.errors:
      if e.kind == seNestedSeqUnsupported: sawUnified = true
    check sawUnified

# =============================================================================
# N30 -- closure with a `string` RETURN type: classified decline, not
# weInternalWalkerFault.
# =============================================================================

proc n30ClosureStringZeroSat(x: int) =
  let f = proc(y: int): string =
    if y > 0:
      result = "hit"
  let r = f(x)
  if x <= 0 and r == "":
    symexTarget("n30_closure_string_zero_sat")

proc n30ClosureArrayDeclines(t: Table[string, int]; x: int) =
  ## RFC-0005 S8p: a `string` return is now a structured closure result, and
  ## S8s an `array` one, so the classified-decline route is pinned on a
  ## return type it still takes (a `Table`: no single-leaf range sort, no
  ## `symValFromRawAst` wrap).
  let f = proc(y: int): Table[string, int] = t
  let r = f(x)
  if r.len == 4:
    symexTarget("n30_closure_array")

suite "symex round-6 N30 -- closure string-return type: classified decline (feUnsupportedOp), not weInternalWalkerFault":

  test "N30-1: a string closure result is MODELLED since RFC-0005 S8p (walker 164; was a classified decline)":
    ## Real Nim: x <= 0 leaves `result` at "", so the label is reached.
    let r = symexFind(n30ClosureStringZeroSat, tLabel("n30_closure_string_zero_sat"))
    check r.status == sxSat
    if r.status == sxSat:
      check r.witness[0] <= 0
    for e in r.errors:
      check e.kind != weInternalWalkerFault

  test "N30-2: a Table closure result is MODELLED since RFC-0005 S8cd (`closureRetStructured`; was a classified decline), never a fault":
    ## Real Nim: `f` returns `t`, so a `t` of 4 entries reaches the label.
    symexCaptureBegin()
    var t4: Table[string, int]
    for key in ["a", "b", "c", "d"]: t4[key] = 1
    n30ClosureArrayDeclines(t4, 0)
    check "n30_closure_array" in symexCaptureEnd()
    let r = symexFind(n30ClosureArrayDeclines, tLabel("n30_closure_array"))
    check r.status == sxSat
    for e in r.errors:
      check e.kind != weInternalWalkerFault

# =============================================================================
# N41 -- compound sv-kind (svTable/svSet) sort derivation: classified decline
# instead of a whole-run crash, PLUS the soundness cross-constraint proof.
# =============================================================================

type
  N41Case = object
    ## RFC-0005 S8ar: a by-value case object; a tuple holding one was a
    ## pointee kind with no leaf representation (S8ar's stated decline).
    ## RFC-0005 S8at: a case object is a heap cell value now; a seq of
    ## tuples (backed nowhere) is the part that keeps the tuple a stand-in.
    ys: seq[CountTable[int]]  # RFC-0016 S8cp-r: a seq of tables, the shared unbacked carrier (a seq of seqs is backed since walker 400)
  N41Heap = object
    t: Table[string, int]   ## a VALID Table shape -- the gap is independent
                             ## of key/value-type support (N40 already covers
                             ## the unsupported-shape case).
    tp: (int, N41Case)      ## RFC-0005 S8ar: was `(int, int)`, a cell
                             ## value since S8ar. RFC-0005 S8ap: a `Table[string, int]` field
                             ## is a leaf-split heap cell now (read and
                             ## written through the heap), so N41-2/N41-3
                             ## read this tuple field instead -- a pointee
                             ## kind with no single-leaf sort still.
    n: int

proc n41MkHeap(): ref N41Heap {.symexOpaque.} =
  discard

proc n41ClosureValidTableParamBlock(n: int) =
  for i in 0 ..< 1:
    block:
      let f = proc(t: Table[string, int]): int = n
      symexTarget("n41_closure_validtable_param_block")

proc n41ClosureProcParam(n: int) =
  ## RFC-0005 S8ca: a closure parameter of a proc type had no single-leaf
  ## sort. RFC-0016 HRV-79e (b28d55e0, walker 645; `paramSorts`): a
  ## proc-valued parameter contributes no domain sort, so the closure is
  ## built and the target, reached unconditionally, is sxSat (Nim reaches
  ## it for every `n`).
  for i in 0 ..< 1:
    block:
      let f = proc(g: proc(x: int): int {.nimcall.}): int = n
      symexTarget("n41_closure_proc_param")

proc n41Inc(x: int): int {.nimcall.} = x + 1

proc n41ClosureProcParamCall(n: int) =
  ## HRV-79e: the closure taking a proc value, applied. Natively `f(g) == n`.
  let f = proc(g: proc(x: int): int {.nimcall.}): int = n
  if f(n41Inc) == n and n == 5:
    symexTarget("n41_closure_proc_param_call")

proc n41ClosureProcParamDead(n: int) =
  ## The refuting twin: `f` returns `n` whatever proc it is given.
  let f = proc(g: proc(x: int): int {.nimcall.}): int = n
  if f(n41Inc) != n:
    symexTarget("n41_closure_proc_param_dead")

proc n41F0(x: int): int = x
proc n41F1(x: int): int = x + 1
proc n41F2(x: int): int = x + 2

proc n41ResizedProcSeq(i: int) =
  ## A closure naming an array that holds a local closure: it declined
  ## `seUnsupportedCompoundSortLeaf` (it would capture the array of proc
  ## values, which has no sort; RFC-0016 HRV-07g) until RFC-0016 HRV-07i (7)
  ## dispatched the call over the elements there (walker 764). The earlier
  ## carriers, a closure choice passed on in its own statement (HRV-79e e2)
  ## and a seq of routines resized by `add` (HRV-07c q3) or by `setLen`,
  ## became exact at RFC-0016 HRV-79h (walker 658), HRV-07e (walker 684) and
  ## HRV-07f.
  let c = i
  let g = proc (x: int): int = x + c
  let fs = [g, n41F1, n41F2]
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 3 and r() == 2: symexTarget("n41_resized_proc_seq")

proc n41ResizedProcSeqTwin(i: int) =
  ## The refuting twin: only `i == 1` reaches 2.
  let c = i
  let g = proc (x: int): int = x + c
  let fs = [g, n41F1, n41F2]
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 3 and r() == 2 and i != 1:
    symexTarget("n41_resized_proc_seq")

proc n41VarClosureArray(i: int) =
  ## The shape that still declines `seUnsupportedCompoundSortLeaf`: the
  ## array holds a `var` closure, which a later store does not change, so
  ## the dispatch cannot name it; the closure would capture the array of
  ## proc values, which has no sort.
  var g = proc (x: int): int = x + i
  let fs = [g, n41F1, n41F2]
  g = n41F0
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 3 and r() == 2: symexTarget("n41_var_closure_array")

var n41Sink: int
  ## RFC-0016 INT-86: `discard p.tp` is not loaded (walker 447 walks
  ## nothing for it), so the read stores a part of the value to stay live.

proc n41HeapReadBlock() =
  let p = n41MkHeap()
  if p != nil:
    n41Sink = p.tp[0]
    symexTarget("n41_heap_read_block")

suite "symex round-6 N41 -- compound-value sort derivation: classified decline, not a whole-run crash":

  test "N41-1 RED->GREEN: a VALID Table[string,int] closure PARAM is not a whole-run crash (RFC-0005 S8ca: modelled, sxSat)":
    # RFC-0005 S8ca: a table contributes the sort of each of its leaves
    # (`sortOfTuple`); the closure is built and the target, reached
    # unconditionally, is sxSat. It was `seUnsupportedCompoundSortLeaf`.
    let r = symexFind(n41ClosureValidTableParamBlock, tLabel("n41_closure_validtable_param_block"))
    checkpoint("status: " & $r.status)
    for e in r.errors: checkpoint($e.kind & ": " & e.msg)
    check r.status == sxSat
    for e in r.errors: check e.kind != weInternalWalkerFault

  test "N41-2 RED->GREEN: a heap-deref READ of a tuple field (a Table[string,int] one until RFC-0005 S8ap) is a classified decline (not weInternalWalkerFault) -- the family N40 flagged and masked":
    # RFC-0005 S8ar: a tuple with a part that is not a heap cell value has a
    # stand-in cell sort, so the sort derivation no longer reaches
    # `seUnsupportedCompoundSortLeaf`; the read is the stated, scoped
    # `heUnsupportedPointeeRead`.
    let r = symexFind(n41HeapReadBlock, tLabel("n41_heap_read_block"))
    checkpoint("status: " & $r.status)
    for e in r.errors: checkpoint($e.kind & ": " & e.msg)
    check r.status == sxUnknown
    var sawFault = false
    var sawClassified = false
    for e in r.errors:
      if e.kind == weInternalWalkerFault: sawFault = true
      if e.kind == heUnsupportedPointeeRead and
         "a part of it is not a heap cell value" in e.msg:
        sawClassified = true
    check not sawFault
    check sawClassified

  test "N41-6: the compound-sort-leaf message renders plain language, not a bare SymValKind identifier (N12 SymValKind follow-up, plainEnglishSymValKind)":
    # RFC-0005 S8ca: a closure's table parameter is modelled (N41-1), and
    # no walked shape is known to reach `seUnsupportedCompoundSortLeaf` any
    # more; the message's kind goes through `plainEnglishSymValKind`, pinned
    # here. RFC-0016 HRV-79e (walker 645) made the proc-typed parameter
    # exact too (N41-4), and HRV-79h (walker 658) made the closure choice
    # passed on in its own statement exact, so the plain-language check rides
    # a decline that remains: a closure naming an array of routines that
    # holds a `var` closure (HRV-07g; the seq resized by `add` or `setLen` is
    # exact since HRV-07e and HRV-07f, and an array holding a `let` closure
    # since HRV-07i (7), walker 764: sat with a refuting twin), which reaches
    # this very kind.
    check parseInt(symexWalkerVersion) >= 764
    check pinFind(n41ResizedProcSeq,
                  tLabel("n41_resized_proc_seq")).status == sxSat
    check pinFind(n41ResizedProcSeqTwin,
                  tLabel("n41_resized_proc_seq")).status == sxUnsat
    check plainEnglishSymValKind(svTable) == "table value"
    check plainEnglishSymValKind(svClosure) == "closure value"
    let r = pinFind(n41VarClosureArray, tLabel("n41_var_closure_array"))
    check r.status == sxUnknown
    check r.errors.named(seUnsupportedCompoundSortLeaf)
    for e in r.errors:
      checkpoint $e.kind & ": " & e.msg
      check "svClosure" notin e.msg
      check "svTable" notin e.msg

suite "symex round-6 N41 -- SOUNDNESS: unmasking the compound family never lets a tainted path report sxSat":

  test "N41-3 SOUNDNESS: heap-deref read of a compound field, target reached UNCONDITIONALLY right after the read, is NEVER sxSat (would be trivially sxSat under a naive/unsound engine -- must stay sxUnknown, per-path tainted via the N42 drain)":
    let r = symexFind(n41HeapReadBlock, tLabel("n41_heap_read_block"))
    check r.status != sxSat
    check r.status == sxUnknown
    check r.errors.named(feOpaqueCallUnmodelled)
    check r.errors.named(heUnsupportedPointeeRead)

  test "N41-4 SOUNDNESS: a closure with a proc-typed parameter, target reached UNCONDITIONALLY, is a natively replayed sxSat (RFC-0016 HRV-79e), and its refuting twin is sxUnsat":
    # RFC-0005 S8ca: the closure's table parameter is modelled (N41-1); a
    # proc-typed parameter was the shape that still declined
    # `ceUnsupportedHof`. RFC-0016 HRV-79e (b28d55e0, walker 645) gives a
    # proc-valued parameter no domain sort (`paramSorts`), so it is exact:
    # Nim reaches the target for every `n`, and `pinFind` replays it.
    let r = pinFind(n41ClosureProcParam, tLabel("n41_closure_proc_param"))
    for e in r.errors: checkpoint $e.kind & ": " & e.msg
    check r.status == sxSat
    check not r.errors.named(ceUnsupportedHof)
    let c = pinFind(n41ClosureProcParamCall, tLabel("n41_closure_proc_param_call"))
    check c.status == sxSat
    if c.status == sxSat: check c.witness[0] == 5
    let d = pinFind(n41ClosureProcParamDead, tLabel("n41_closure_proc_param_dead"))
    for e in d.errors: checkpoint $e.kind & ": " & e.msg
    check d.status == sxUnsat

suite "symex round-6 N41 -- companion: the N40 family this finding builds on stays green (no regression)":

  test "N41-5: an ordinary, fully-backed SAT SUT touching a compound value never over-degrades a SIBLING path -- companion sanity, mirrors N40-9/10's own style":
    proc n41PlainSat(x: int) =
      if x == 777:
        symexTarget("n41_plain_sat")
    let r = symexFind(n41PlainSat, tLabel("n41_plain_sat"))
    check r.status == sxSat

# =============================================================================
# N12 -- decline messages must not leak internal IR vocabulary to users.
# `SymexErrorInfo.msg` IS the user-facing string in this codebase (no
# further rendering boundary exists) -- these pins assert the plain-language
# text directly, not merely the structured `.kind` field.
# =============================================================================

type
  N12Kind = enum n12rkA, n12rkB
  N12Rec = object
    case kind: N12Kind
    of n12rkA: a: int
    of n12rkB:
      count: int
      opts: seq[CountTable[int]]   ## unbacked elem (a table; RFC-0016 S8cp-r: a seq of seqs is backed since walker 400) -> placeholder

proc n12ReassignToB(v: var N12Rec) =
  ## RFC-0005 S8f (walker 154): a branch-changing discriminator assignment
  ## raises `FieldDefect` in Nim, so the reassignment runs only on the
  ## branch it keeps; these pins are about the placeholder, not the
  ## reassignment.
  if v.kind == n12rkB:
    v.kind = n12rkB

proc n12LenOpts(v: var N12Rec) =
  n12ReassignToB(v)
  if v.kind == n12rkB:
    let n = v.opts.len
    discard n
    symexTarget("n12_len_opts")

proc n12ReadOpts(v: var N12Rec) =
  n12ReassignToB(v)
  if v.kind == n12rkB:
    let o = v.opts
    discard o
    symexTarget("n12_read_opts")

suite "symex round-6 N12 -- decline messages render plain language, not internal IR vocabulary":

  test "N12-1 RED->GREEN: the R1 placeholder-read chokepoint (.len) does not leak the bare IR kind identifier \"itTuple\" or the raw kind-name parenthetical \"(seNestedSeqUnsupported)\" into the message":
    let r = symexFind(n12LenOpts, tLabel("n12_len_opts"))
    check r.status == sxUnknown
    var sawKind = false
    for e in r.errors:
      if e.kind == seNestedSeqUnsupported:
        sawKind = true
        check "itTuple" notin e.msg
        check "(seNestedSeqUnsupported)" notin e.msg
        # RFC-0005 S8bc: the stand-in element is a seq now (a tuple element
        # is backed), so the plain-language spelling is "seq type".
        # RFC-0016 S8cp-r: a seq of seqs is backed since walker 400; the
        # stand-in element is a table, spelled "table type".
        check "itTable" notin e.msg
        check "table type" in e.msg   ## the plain-language replacement
    check sawKind

  test "N12-2 RED->GREEN: the declared-unsupported-FIELD chokepoint (a bare field read) does not leak \"itTuple\"/\"(seNestedSeqUnsupported)\" into the message either -- same funnel, same fix":
    let r = symexFind(n12ReadOpts, tLabel("n12_read_opts"))
    check r.status == sxUnknown
    var sawKind = false
    for e in r.errors:
      if e.kind == seNestedSeqUnsupported:
        sawKind = true
        check "itTuple" notin e.msg
        check "(seNestedSeqUnsupported)" notin e.msg
        check "itTable" notin e.msg   ## RFC-0016 S8cp-r: a table stand-in
        check "table type" in e.msg
    check sawKind

  test "N12-3: the structured .kind field is UNCHANGED by the message-text fix -- callers matching on .kind (not text) see no behavior change":
    let r = symexFind(n12LenOpts, tLabel("n12_len_opts"))
    check r.status == sxUnknown
    check r.errors.len > 0
    check r.errors[0].kind == seNestedSeqUnsupported

# =============================================================================
# Version pin
# =============================================================================

suite "symex round-6 lows (fix round 10) -- walker version pin":

  test "walker version floor >= 108 (N15/N30/N41 crash-to-classified-decline fixes, verdict-affecting; N12 message-rendering only)":
    check parseInt(symexWalkerVersion) >= 108
