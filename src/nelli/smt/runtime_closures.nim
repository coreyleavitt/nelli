# runtime_closures.nim -- Cluster C: closure construction and the `lower()`
# dispatch arm for `iekLambda` and `iekClosureCall`.
#
# A real module (RFC-0016 review D3c-5): it imports `./symval` and
# `./walk_state` and names no `runtime.nim` symbol. `runtime.nim` imports it
# before `lower`'s body and calls `lowerClosureArm` directly; the verbs it
# needs that `runtime.nim` defines later (`allocateSym`,
# `currentFrameId`, `registerCapCell`, `lowerClosureCall`) go through
# `lowerHooks`.
#   sortFingerprint, paramSorts, buildClosure -- construction helpers (only
#   used within this module).
#   `lowerClosureArm(env, e)` -- the dispatch arm.
#   `refreshByRefCaptures` -- re-reads the by-reference captures at a read.
#   `closureRetStructured` -- whether a closure's result is a fresh structured
#   value (read by `runtime.nim` too).
import std/tables
import std/strutils
import z3
import ./types
import ./symval
import ./walk_state
import ./heap_model   ## RFC-0016 review D3c-6: `sortOfTuple`, read directly

func holdsClosureTy(t: IRType): bool =
  ## RFC-0016 HRV-79c. A proc-valued type (`classifyType`'s `__closure`), or
  ## a tuple with one in some element (`lower_expr.retCarriesClosure`).
  if t == nil: return false
  if t.kind == itUninterp: return t.uninterpName == "__closure"
  if t.kind == itTuple:
    for f in t.fields:
      if holdsClosureTy(f): return true
  false

func closureRetStructured*(t: IRType): bool =
  ## RFC-0005 S8n. A closure return type whose per-occurrence result is a
  ## fresh structured value (`allocateSym`) rather than a fresh constant of
  ## the funcSym's range sort: a variant object, which has no single-leaf
  ## Z3 sort. `buildClosure` gives such a funcSym a placeholder range and
  ## `applyClosureGround` never reads it. RFC-0005 S8p widens it to every
  ## return type the funcSym range cannot carry or `symValFromRawAst` cannot
  ## wrap: a multi-variant, a tuple/object, a `string` and a `seq`. RFC-0005
  ## S8s adds an `array` (`retBindEq` binds it element-wise). RFC-0005 S8cd
  ## adds a `Table`, `HashSet` and `set` (`retBindEq`'s arms), so `f(k).len`
  ## over a proc value of each resolves as a seq result's does.
  ## RFC-0016 HRV-79o: a `distinct` result (`DistInt(5)`, the parser's
  ## identity on the base) is a fresh `svDistinct`, which `retBindEq` binds;
  ## `symValFromRawAst` has no arm for it, so a closure returning one
  ## degraded every call through it (a captured seq it grew was never
  ## written back).
  t != nil and t.kind in {itVariant, itMultiVariant, itTuple, itString, itSeq,
                          itArray, itTable, itSet, itBitSet, itDistinct}

proc sortFingerprint(sorts: openArray[RawZ3Sort]): string =
  ## A stable per-context fingerprint of a sort list (the `Z3_get_sort_id`s,
  ## joined). Used to key the closure funcSym memo so the SAME lambda site at
  ## two monomorphizations (distinct leaf/param sorts) gets distinct funcSyms
  ## (ADR-0009 D8). Sort ids are monotone+unique within a context.
  let ctx = requireCurrentContext()
  var parts: seq[string]
  for s in sorts: parts.add $sortId(ctx, s)
  parts.join(",")

proc paramSorts(params: seq[IRParam]; reps: var seq[SymVal]): seq[RawZ3Sort] =
  ## The Z3 sorts of a lambda's parameters. A throwaway representative SymVal is
  ## allocated per param to read its sort (G4 `baseRep` pattern — the init
  ## constraints are discarded; the decl only needs the sort).
  ##
  ## The sorts are raw: nothing counts a reference to them but the
  ## representative's own terms. A sort no other live term uses (the array
  ## sorts of a Table placeholder, say) is freed with the representative, so
  ## each one is appended to `reps`, which the caller keeps until the
  ## `Z3_mk_func_decl` built over the sorts holds them.
  ##
  ## RFC-0016 HRV-79e: a proc-valued parameter has no Z3 sort (a Nim-side
  ## record, as a captured closure value has none, HRV-09c), and the decl is
  ## applied to nothing (its range sort alone is read), so it contributes no
  ## domain sort. Allocating one declined `ceUnsupportedHof` at every
  ## closure that takes a closure, before the body was ever reached.
  for p in params:
    if holdsClosureTy(p.ty): continue
    var scratchPC: seq[Z3Bool]
    reps.add allocateSym(p.ty, "__closureParamSort." & p.name, scratchPC,
                                      false, @[])
    for s in sortOfTuple(reps[^1]): result.add s

proc buildClosure(env: Env, e: IRExpr): SymVal =
  ## Phase 15 C2a (ADR-0009 D1/D2/D4). Construct an `svClosure` from an
  ## `iekLambda`:
  ##   1. Snapshot the captured locals: look each `lambdaCaptures` name up in the
  ##      CURRENT env, collect the SymVals → an `svTuple` `envRecord` (the env
  ##      snapshot). NO body descent — the lambda body is NOT lowered here.
  ##   2. Get-or-create the per-site uninterpreted `funcSym`, memoized in the
  ##      `currentClosureSyms` threadvar keyed by `((siteHash, declOrder),
  ##      envSortId, paramsSortTupleId)`. Domain = flattened env leaf sorts ++
  ##      param sorts (the C1 PoC pattern, D2); range = `lambdaRetTy`'s sort.
  ##   3. Build `svClosure{closureSite, closureEnv, closureRawFD}`.
  ## (`lower` has no `WalkCtx`, so the memo lives on a threadvar — the G4
  ## `currentDistinctSorts` idiom.)
  let ctx = requireCurrentContext()
  # 1. Env snapshot: captured locals (in capture order) → svTuple.
  var capVals: seq[SymVal]
  var capNames: seq[string]
  for name in e.lambdaCaptures:
    if env.hasKey(name):
      capVals.add env[name]
      capNames.add name
    # A capture missing from the current env is dropped from the snapshot (it
    # was a body-local or a name the walker never bound symbolically); the
    # funcSym domain follows the snapshot, so this stays consistent.
  let envRecord = SymVal(kind: svTuple, fields: capVals, fieldNames: capNames)
  # Phase 15 C3: a no-capture lambda (a top-level proc-as-value, lambdaCaptures
  # == @[]) materializes a ZERO-field svTuple unitEnv — the snapshot must have
  # collected nothing. (Belt-and-braces: a capture present in lambdaCaptures but
  # absent from the env is dropped above, so the invariant is "empty captures ⇒
  # empty env", checked only on the no-capture path.)
  if e.lambdaCaptures.len == 0:
    doAssert envRecord.fields.len == 0,
      "buildClosure: no-capture lambda (unit-env, C3) must have a zero-field " &
      "env, got " & $envRecord.fields.len & " fields"
  # 2. Get-or-create the per-site funcSym.
  # RFC-0016 HRV-09c: a captured closure VALUE has no Z3 sort (a Nim-side
  # record, never a leaf), and the decl is applied to nothing since RFC-0005
  # S7 (its range sort alone is read), so such a capture contributes no
  # domain sort. Deriving one declined `seUnsupportedCompoundSortLeaf`
  # (`rawAnyAstOf`) and left `g(x) + 1` in a `map` body `sxUnknown`; the
  # body's call of `g` is a closure call like any other.
  proc closureFree(sv: SymVal): SymVal =
    if sv.kind != svTuple: return sv
    result = SymVal(kind: svTuple)
    for i, f in sv.fields:
      if f.kind == svClosure: continue
      result.fields.add closureFree(f)
      if i < sv.fieldNames.len: result.fieldNames.add sv.fieldNames[i]
  let envLeafSorts = sortOfTuple(closureFree(envRecord))
  # The representatives whose terms are all that hold the raw sorts below,
  # alive until the decl is made over them (`paramSorts`). A sort freed
  # before that was read again by `sortFingerprint` and handed to
  # `Z3_mk_func_decl`, which wrote its count into freed memory: the run's
  # context then faulted in `Z3_del_context` once a second walk (the
  # whole-run gate's tail walk) built the same closure again.
  var sortReps: seq[SymVal]
  let pSorts = paramSorts(e.lambdaParams, sortReps)
  let key: ClosureSymKey = (siteHash: e.lambdaSite.siteHash,
                            declOrder: e.lambdaSite.declOrder,
                            envSortId: sortFingerprint(envLeafSorts),
                            paramsSortTupleId: sortFingerprint(pSorts))
  var fd: RawZ3FuncDecl
  if currentClosureSyms.hasKey(key):
    fd = currentClosureSyms[key]
  else:
    # Domain = flattened env leaf sorts ++ param sorts (D2); range = retTy sort.
    var domain = envLeafSorts
    for s in pSorts: domain.add s
    var retPC: seq[Z3Bool]
    # RFC-0005 S8n: a variant-returning closure's per-occurrence result is a
    # fresh variant (S8p: or tuple, string, seq -- `closureRetStructured`)
    # `applyClosureGround` allocates itself (`closureResultFor`)
    # and never an application of this decl, so its range sort is never
    # read: a Bool placeholder keeps the decl well-formed. Deriving it
    # declined the call (`seUnsupportedCompoundSortLeaf`), since a variant
    # has no single-leaf sort.
    # RFC-0016 HRV-79c: a closure-returning closure's result is the
    # `svClosure` its body builds (`applyClosureGround`), never an
    # application of this decl, so its range is the same placeholder.
    let structuredRet = closureRetStructured(e.lambdaRetTy) or
                        holdsClosureTy(e.lambdaRetTy)
    let rangeSorts =
      if structuredRet: @[mkBoolSort(ctx).raw]
      else:
        sortReps.add allocateSym(e.lambdaRetTy, "__closureRet", retPC,
                                      false, @[])
        sortOfTuple(sortReps[^1])
    let rangeSort =
      if rangeSorts.len == 1:
        rangeSorts[0]
      else:
        # N29-followup (Bucket-2 opening fix-slice, walker v120): a
        # closure/lambda whose return type flattens to MORE than one Z3
        # leaf (e.g. `proc(x: int): (string, string) = ...`) has no single
        # Z3 range sort `Z3_mk_func_decl` can express -- ADR-0009 D4 is
        # single-leaf-scalar-return only, by design (`applyClosureGround`'s
        # own `symValFromRawAst` wrap is likewise scalar-only). Pre-fix
        # this was a raw `doAssert`, unreachable in practice ONLY because
        # N29 (a wholly unrelated seq-literal sort bug -- see
        # `symexWalkerVersion`'s own doc comment) crashed every inline-HOF
        # closure application first; fixing N29 exposed this genuine,
        # orthogonal gap as a raw internal-fault crash (caught by the
        # outermost catch-all as `weInternalWalkerFault`) instead of an
        # honest classified decline. Degrade IN-BAND here (this proc runs
        # inside `lower()`, no `Path`/`WalkCtx` in scope -- the established
        # ADR-0023 idiom every other `lower()`-reachable construct-gap uses)
        # and fall back to a scalar Bool range sort so the func_decl/
        # application stay structurally valid; `loweringDidDegrade` already
        # forces the whole path to `sxUnknown`, so the range's actual
        # content is never trusted downstream (same doctrine `allocateSym`'s
        # own totality work established -- "the fallback's content need
        # not be trustworthy, only type-correct enough that a downstream
        # consumer does not crash").
        queueDegrade(feUnsupportedOp,
          "closure/lambda return type kind " & $e.lambdaRetTy.kind &
               " flattens to " & $rangeSorts.len &
               " Z3 leaves — only a single-leaf scalar closure return " &
               "type is modeled (feUnsupportedOp)")
        mkBoolSort(ctx).raw
    let fname = "closure@" & $e.lambdaSite.siteHash & "/" &
                $e.lambdaSite.declOrder
    let fsym = ctx.checkErr Z3_mk_string_symbol(ctx.raw, fname.cstring)
    # `Z3_mk_func_decl` over the runtime-known sorts (G4 raw-FFI discipline:
    # domains are a HEAP seq; the decl is inc-ref'd for the run's lifetime). A
    # zero-arity domain (no captures, no params) passes a nil ptr.
    let domPtr = if domain.len > 0:
                   cast[ptr UncheckedArray[RawZ3Sort]](addr domain[0])
                 else: nil
    fd = ctx.checkErr Z3_mk_func_decl(ctx.raw, fsym, cuint(domain.len),
      domPtr, rangeSort)
    incRefFD(ctx, fd)
    currentClosureSyms[key] = fd
    # CR-9 Stage 4: also populate WalkerStatics when a walk is active so the
    # live WalkerStatics.closureSyms is the authoritative source, making the
    # post-walk mirror loop for closureSyms redundant.
    syncClosureSymEntry(key, fd)
  # 3. Stash the lambda body + signature so the CALL (C2b) can descend it —
  # `svClosure` carries the site key + env + funcSym, but NOT the body IR. The
  # site is the reach-back key (ADR-0009 D6: the body is descended at apply).
  let siteKey = (e.lambdaSite.siteHash, e.lambdaSite.declOrder)
  let cBody = ClosureBody(body: e.lambdaBody, params: e.lambdaParams,
                          captures: capNames, retTy: e.lambdaRetTy,
                          aliasPairs: e.lambdaAliasPairs,      ## RFC-0005 S8bh
                          aliasBodies: e.lambdaAliasBodies,
                          ptrLocal: e.lambdaPtrLocal,
                          outer: e.lambdaOuter)
  currentClosureBodies[siteKey] = cBody
  # CR-9 Stage 4: also populate WalkerStatics when a walk is active so
  # applyClosureGround can read from statics via the nil-guard.
  syncClosureBodyEntry(siteKey, cBody)
  # 4. Assemble the svClosure.
  var boxedEnv = new(SymVal)
  boxedEnv[] = envRecord
  # RFC-0005 S9: the by-reference captures (those the snapshot holds) and
  # the frame whose env names them.
  var mutCaps: seq[string]
  for name in e.lambdaMutCaptures:
    if name in capNames: mutCaps.add name
  # RFC-0005 S8ax: each lives in an env cell from here on, which a call of
  # the closure away from this frame reads and writes (`registerCapCell`).
  # RFC-0016 HRV-79c: the cell each one lives in (`closureCells`).
  var cells: seq[string]
  for name in mutCaps: cells.add lowerHooks.registerCapCell(name, env[name])
  SymVal(kind: svClosure,
         closureSite: e.lambdaSite,
         closureFrameKey: e.lambdaFrameKey,   ## RFC-0016 HRV-07h
         closureEnv: boxedEnv,
         closureRawFD: fd,
         closureMutCaptures: mutCaps,
         closureCells: cells,
         closureFrame: lowerHooks.currentFrameId())

proc refreshByRefCaptures*(v: SymVal; env: Env): SymVal =
  ## RFC-0005 S9. Nim captures a mutable local BY REFERENCE: a closure reads
  ## the variable as it stands at the CALL, not at construction. `buildClosure`
  ## snapshots every capture; this re-reads the by-reference ones from `env`
  ## -- the reading site's env -- whenever `v` is a closure read in the frame
  ## that built it (the only frame whose env binds the capture NAMES to the
  ## captured variables). Called wherever a closure value is read (`lower`'s
  ## `iekVar` arm, `lowerClosureCall`), so a closure passed on, stored or
  ## applied carries the values current at that read. In any other frame it
  ## returns `v` unchanged, and `applyClosureGround` declines the application
  ## (`ceCaptureByRefUnmodelled`). Non-closures pass through.
  if v.kind != svClosure or v.closureMutCaptures.len == 0 or
     v.closureFrame != lowerHooks.currentFrameId() or v.closureEnv == nil or
     v.closureEnv[].kind != svTuple:
    return v
  var rec = v.closureEnv[]
  for i, nm in rec.fieldNames:
    if nm in v.closureMutCaptures and env.hasKey(nm):
      rec.fields[i] = env[nm]
  var boxed = new(SymVal)
  boxed[] = rec
  result = v
  result.closureEnv = boxed

proc lowerClosureArm*(env: Env, e: IRExpr): SymVal =
  ## Stage 7 (CR-7) Cluster C extraction. Called from `lower`'s case arm for
  ## `iekLambda` and `iekClosureCall`. Both arms are already single-line
  ## dispatches to `buildClosure` / `lowerClosureCall` — extracting them here
  ## preserves the coupling pattern (the arm body IS the named-proc call).
  ## `proto` NOT used by either arm.
  ##
  ## Shared-symbol dependencies for Stage 8 include-ordering:
  ##   buildClosure, lowerClosureCall (forward-declared above).
  case e.kind
  of iekLambda:
    # Phase 15 C2a. Closure CONSTRUCTION: snapshot the captured locals from the
    # current env into an `svTuple` envRecord, get-or-create the per-site
    # uninterpreted funcSym (memoized in `currentClosureSyms`), and assemble the
    # `svClosure{closureSite, closureEnv, closureRawFD}`. NO body descent — the
    # lambda body is lowered only at APPLICATION (C2b, the ground per-call
    # axiom). Closure CALL (`iekClosureCall`) stays `ceNotImplemented` below.
    buildClosure(env, e)
  of iekClosureCall:
    # Phase 15 C2b. Closure APPLICATION. Resolve the callee variable to an
    # `svClosure`, descend the lambda body ONCE (reached via the site→body map),
    # collect its return sub-paths, and assert the GROUND per-call-site axiom
    # (ADR-0009 D6): one `implies(callerPC and pc_i, funcSym(env, args) == v_i)`
    # per sub-path, NEVER a `∀env,args` axiom (the G4 hang). The call RESULT is
    # the funcSym application the axioms constrain. The descent uses `walk` via
    # the `currentWalkCtxPtr` threadvar (`lower` has no `WalkCtx`); the body is
    # defined after `walk`, so this dispatches to the forward-declared
    # `lowerClosureCall`.
    lowerHooks.lowerClosureCall(env, e)
  else:
    raise newException(ValueError,  # [raise-audited: category-c: `lower` dispatches only iekLambda/iekClosureCall to lowerClosureArm (runtime.nim, the single call site), both handled above]
      "lowerClosureArm: unexpected e.kind=" & $e.kind &
      " (not iekLambda/iekClosureCall)")
