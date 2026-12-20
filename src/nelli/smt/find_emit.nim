## nelli/smt/find_emit -- the bodies of the `symexFind`, `concolicCollect` and
## `concolicFlip` entry macros.
##
## RFC-0016 D6: moved out of `symex.nim` unchanged. The macros (their
## documented signatures) stay in `symex.nim` and delegate here, each passing
## its own symbol so the methods-registration re-expansion still names it.

import std/[macros, sets, tables]
import ./dsl
import ./scan
import ../engine/types as engineTypes
import ./witness_emit
import ./run_replayed
import ./replay_emit   ## RFC-0016 K9d-gN5a: `entryGlobals` lives beside `paramsFidelity`

import ./entry_parse

proc symexFindImpl*(self: NimNode; fn: NimNode; target: SymexTarget; settings: SymexSettings): NimNode =
  ## RFC-0016 D6: the body of the `symexFind` macro (`symex.nim`); `self` is the macro's symbol.
  # RFC-parser-normalization N1: routes through `parseEntryImpl` like
  # `symexFindAllWitnesses` — `parsed` is consumed at macro time here
  # (`.params` below) via the same helper, not a different shape.
  # RFC-0010 review round 2: goes through `parseEntryImplWarned`
  # (below `warnIncoherentSettings`), which warns on an incoherent
  # `settings` and THEN calls `parseEntryImpl` — a single call site both
  # entries share.
  # RFC-0005 S8bn (item 6): register the methods `fn` calls, then again.
  # Review R1-11: the prelude and the parse are `entryParse`'s.
  let e = entryParse(fn, "symexFind", settings, newCall(self,
    fn, targetLit(target), newLit(settings)))
  if e.again != nil: return e.again
  var parsed = e.parsed  # a copy: a `let` of an object field aliases in the VM (S8x)
  let progExpr = e.prog

  # Build the tuple type and witness-construction tuple. We genSym a
  # local name for the RawWitness so the witness-constructor calls
  # share an identity-equal NimNode with the `let` that binds it.
  let witId = genSym(nskLet, "rawWit")
  let (tupleTy, witnessTup) = emitWitnessTuple(parsed.params, witId)

  # RFC-0016 PRC-15c. The `ref`/`ptr` globals the witness sets at entry: the
  # witness is the first `params.len` elements of the one tuple that also
  # holds them (one `RefWitness`, so a cell a global and a parameter share is
  # one object), and `entryApply` sets them for a native run of the witness.
  let egs = entryGlobals(fn)
  # RFC-0016 K9d-int1. Two names for the extended witness: `extBound` is the
  # `let` in the `sxSat` block the witness tuple is read from; `extId` is the
  # PARAMETER of the maker proc the `entryApply` closures are built in (see
  # `entryDecl` below), so the closures own a copy that lives as long as they
  # do. A closure built directly over the block's `let` is unsound: when the
  # macro expands at module top level (every `unittest` body does), that `let`
  # is a global the closure names directly (no environment is lifted for a
  # global), and the block's exit runs its destructor -- `apply` then reads a
  # freed string payload (a carried `string`, `seq`, or a variant arm holding
  # one), and `restore` copies into a destroyed `entryOld`.
  # Captured names are plain idents, not gensyms: a gensym'd symbol keeps the
  # owner it was made under, and lambda lifting then finds no environment for
  # it inside the maker ("environment misses"; INT-22 met the same).
  let extId = ident"nelliExtWit"
  let extBound = genSym(nskLet, "extWit")
  var witnessExpr = witnessTup
  var entryApplyExpr: NimNode = newCall(bindSym"noEntryApply")
  var extBind = newStmtList()
  var entryDecl = newStmtList()
  if egs.len > 0:
    var allParams = parsed.params
    for e in egs: allParams.add e.p
    let (_, extTup) = emitWitnessTuple(allParams, witId, egs.len)
    witnessExpr = newTree(nnkTupleConstr)
    for i in 0 ..< parsed.params.len:
      witnessExpr.add nnkBracketExpr.newTree(extBound, newLit(i))
    var olds = newStmtList()
    var sets = newStmtList()
    var restores = newStmtList()
    var aliases = newStmtList()   # RFC-0016 PRC-15f
    let aliasP = ident"aliasArgP"
    for i, e in egs:
      let g = e.g
      let pos = newLit(parsed.params.len + i)
      let old = ident("nelliEntryOld" & $i)   # K9d-int1: captured, not a genSym
      if e.fixed:
        # RFC-0016 PRC-15e: a `let` ref is never rebound; the witness cell's
        # fields are written through it and put back.
        olds.add newVarStmt(old, newCall(ident"default",
          newCall(ident"typeof", newTree(nnkBracketExpr, g))))
        sets.add quote do:
          `old` = `g`[]
          when typeof(`extId`[`pos`][1]) is typeof(`g`):
            if `extId`[`pos`][0] and not `extId`[`pos`][1].isNil:
              `g`[] = `extId`[`pos`][1][]
        restores.add quote do:
          `g`[] = `old`
        # RFC-0016 PRC-15f: the cell the witness holds at this position is
        # the one `g` is (see `emitWitnessSplat`'s `fixedEntry`).
        aliases.add quote do:
          when typeof(`extId`[`pos`][1]) is typeof(`g`):
            if `extId`[`pos`][0] and not `extId`[`pos`][1].isNil and
               `aliasP` == cast[pointer](`extId`[`pos`][1]): return cast[pointer](`g`)
      else:
        olds.add newVarStmt(old, newCall(ident"default",
          newCall(ident"typeof", g)))
        # RFC-0016 K9d-gN10: a by-value `let` is written through its address.
        let assignDirect = entryAssign(g, quote do: `extId`[`pos`][1])
        let assignConv = entryAssign(g, quote do: typeof(`g`)(`extId`[`pos`][1]))
        let assignOld = entryAssign(g, old)
        sets.add quote do:
          `old` = `g`
          when typeof(`extId`[`pos`][1]) is typeof(`g`):
            if `extId`[`pos`][0]: `assignDirect`
          elif compiles(typeof(`g`)(`extId`[`pos`][1])):
            # RFC-0016 K9d-gN5b: a by-value global the reader renders as its
            # carrier (an int-width or float-width difference).
            if `extId`[`pos`][0]: `assignConv`
        restores.add assignOld
    # RFC-0016 PRC-15g: after every fixed global holds its witness cell's
    # fields, a pointer to a witness cell of a fixed global, in a global's
    # cell or a parameter's, is that global's own pointer.
    var fixSets = newStmtList()
    for ei, e in egs:
      if not e.fixed: continue
      let g = e.g
      let pos = newLit(parsed.params.len + ei)
      var fixes = newStmtList()
      for e2 in egs:
        if not e2.fixed: continue
        let g2 = e2.g
        fixes.add quote do:
          cellFix(`g2`[], cast[pointer](`extId`[`pos`][1]), `g`)
      for i in 0 ..< parsed.params.len:
        let c = ident("nelliCellRoot" & $i)   # INT-22: not a genSym
        let pi = newLit(i)
        fixes.add quote do:
          block:
            var `c` = `extId`[`pi`]
            cellFix(`c`, cast[pointer](`extId`[`pos`][1]), `g`)
      fixSets.add quote do:
        when typeof(`extId`[`pos`][1]) is typeof(`g`):
          if `extId`[`pos`][0] and not `extId`[`pos`][1].isNil:
            `fixes`
    sets.add fixSets
    # K9d-int1: declared inside the maker, so plain idents (see `extId`).
    let applyId = ident"nelliEntryApplyP"
    let restoreId = ident"nelliEntryRestoreP"
    let aliasId = ident"nelliEntryAliasP"
    let entryApplyId = genSym(nskLet, "entryApply")
    entryApplyExpr = entryApplyId
    # RFC-0016 K9d-int1 (see `extId` above). The three closures are built
    # inside a proc that takes the extended witness BY VALUE: its parameter
    # and the `entryOld` locals are lifted into the closures' environment,
    # which the result's `entryApply` keeps alive wherever the result is
    # copied or moved to, and however late `apply` runs. The proc names no
    # local of the expansion site (the globals it sets are module-level or
    # routine-level storage), so it is sound at module top level too.
    let makerBody = quote do:
      `olds`
      let `applyId`: proc () {.closure.} = proc () = `sets`
      let `restoreId`: proc () {.closure.} = proc () = `restores`
      let `aliasId`: proc (p: pointer): pointer {.closure.} =
        proc (`aliasP`: pointer): pointer =
          `aliases`
          nil
      (apply: `applyId`, restore: `restoreId`, alias: `aliasId`)
    let maker = newProc(
      params = [bindSym"EntryApply",
                newIdentDefs(extId, newCall(ident"typeof", extBound))],
      body = makerBody, procType = nnkLambda)
    entryDecl = newLetStmt(entryApplyId, newCall(maker, extBound))
    # RFC-0016 K9d-gN8: a routine's `{.global.}` is defined where its routine's
    # body is generated; name the owner first (see `forceRoutineGlobalOwners`).
    var egNodes: seq[NimNode]
    for e in egs: egNodes.add e.g
    extBind = newStmtList(forceRoutineGlobalOwners(egNodes),
                          newLetStmt(extBound, extTup), entryDecl)
  # ADR-0012 D2: a SEPARATE gensym for the per-diagnostic RawWitness
  # binding inside the diagnostics loop. Using a distinct name avoids any
  # shadowing concern with the outer `witId` binding.
  let diagWitId = genSym(nskLet, "diagRawWit")
  let (_, diagWitnessTup) = emitWitnessTuple(parsed.params, diagWitId)
  # RFC-0016 K10a-target: the same reader for each `UndefinedFinding`.
  let undefWitId = genSym(nskLet, "undefRawWit")
  let (_, undefWitnessTup) = emitWitnessTuple(parsed.params, undefWitId)

  # `(int,)` is a syntactic 1-tuple; nnkTupleConstr with one child
  # renders correctly for both the type and the value.


  # RFC-0005 S10: the walker run AND the rule-3 replay settle of its
  # candidates, in one emitted expression (`emitRunSymexReplayed`) -- the
  # `case raw.status` below only ever sees a settled result.
  let progId = genSym(nskLet, "prog")
  let runReplayed = emitRunSymexReplayed(fn, parsed.params, progId,
                                         newLit(target), newLit(settings),
                                         settings.replay,
                                         irCollectProcValueSites(parsed.body,
                                                                 parsed.procs))

  result = quote do:
    block:
      let `progId` = `progExpr`
      let raw = `runReplayed`
      ## ADR-0012 D2: type each RawDiagnostic into DefectFinding[T] by
      ## rebinding diagWitId per entry and running the same witnessTup reader.
      let diagResult = block:
        var diagSeq: seq[DefectFinding[`tupleTy`]]
        for diagEntry in raw.diagnostics:
          let `diagWitId` = diagEntry.raisedWitness
          diagSeq.add DefectFinding[`tupleTy`](
            raisedTypeId: diagEntry.raisedTypeId,
            defectKind:   typeIdToDefectKind(diagEntry.raisedTypeId),
            isDefect:     diagEntry.isDefect,
            raisedMsg:    diagEntry.raisedMsg,
            witness:      `diagWitnessTup`,
            heapSnapshot: readHeapSnapshot(`diagWitId`),
            witnessUnsafe:    diagEntry.witnessUnsafe)
        diagSeq
      let undefResult = block:
        var undefSeq: seq[UndefinedFinding[`tupleTy`]]
        for undefEntry in raw.undefined:
          let `undefWitId` = undefEntry.witness
          undefSeq.add UndefinedFinding[`tupleTy`](
            kind: undefEntry.kind, site: undefEntry.site,
            witness: `undefWitnessTup`)
        undefSeq
      case raw.status
      of sxSat:
        let `witId` = raw.witness
        `extBind`
        SymexResult[`tupleTy`](status: sxSat, witness: `witnessExpr`,
                               entryApply: `entryApplyExpr`,
                               abstractions: raw.abstractions,
                               obligations: raw.obligations,
                               callStats: raw.callStats,
                               heapSnapshot: readHeapSnapshot(`witId`),
                               errors: raw.errors,
                               annotationViolations: raw.annotationViolations,
                               soundness: raw.soundness,   ## RFC-0005 S11
                               bounds: raw.bounds,         ## RFC-0005 S11
                               diagnostics: diagResult,
                               undefined: undefResult)
      of sxUnsat:
        SymexResult[`tupleTy`](status: sxUnsat,
                               abstractions: raw.abstractions,
                               obligations: raw.obligations,
                               callStats: raw.callStats,
                               errors: raw.errors,
                               annotationViolations: raw.annotationViolations,
                               soundness: raw.soundness,   ## RFC-0005 S11
                               bounds: raw.bounds,         ## RFC-0005 S11
                               diagnostics: diagResult,
                               undefined: undefResult)
      of sxUnknown:
        SymexResult[`tupleTy`](status: sxUnknown,
                               abstractions: raw.abstractions,
                               obligations: raw.obligations,
                               callStats: raw.callStats,
                               errors: raw.errors,
                               annotationViolations: raw.annotationViolations,
                               soundness: raw.soundness,   ## RFC-0005 S11
                               bounds: raw.bounds,         ## RFC-0005 S11
                               diagnostics: diagResult,
                               undefined: undefResult)
      of sxRaised:
        # Phase 15 E2b. The walker reached a reachable `raise`; surface the
        # raised type id PLUS the reconstructed witness that reaches it (solved
        # from the raise-path condition). `witId` binds `raw.raisedWitness` so
        # the shared `witnessTup` reader reconstructs the SUT input tuple exactly
        # as on the `sxSat` path.
        let `witId` = raw.raisedWitness
        `extBind`
        SymexResult[`tupleTy`](status: sxRaised,
                               raisedTypeId: raw.raisedTypeId,
                               raisedMsg: raw.raisedMsg,   # RFC-0016 HRV-12
                               raisedWitness: `witnessExpr`,
                               entryApply: `entryApplyExpr`,
                               abstractions: raw.abstractions,
                               obligations: raw.obligations,
                               callStats: raw.callStats,
                               heapSnapshot: readHeapSnapshot(`witId`),
                               errors: raw.errors,
                               annotationViolations: raw.annotationViolations,
                               soundness: raw.soundness,   ## RFC-0005 S11
                               bounds: raw.bounds,         ## RFC-0005 S11
                               diagnostics: diagResult,
                               undefined: undefResult)
  # RFC-0016 HRV-21c: marked, so that a search of a routine holding this
  # expansion declines at it (`dsl_parser.isEntryExpansion`).
  result = newTree(nnkStmtListExpr,
                   newCall(bindSym"symexEntryExpansion"), result)

proc concolicCollectImpl*(self: NimNode; fn: NimNode; trace: NimNode; bindings: NimNode; settings: SymexSettings; maxDraws: int): NimNode =
  ## RFC-0016 D6: the body of the `concolicCollect` macro (`symex.nim`); `self` is the macro's symbol.
  # RFC-0005 S8bn (item 6): register the methods `fn` calls, then again.
  # Review R1-11: the prelude and the parse are `entryParse`'s.
  let e = entryParse(fn, "concolicCollect", settings,
    newCall(self, fn, trace, bindings, newLit(settings),
            newLit(maxDraws)))
  if e.again != nil: return e.again
  let progExpr = e.prog
  result = quote do:
    block:
      let prog = `progExpr`
      runConcolicCollectImpl(prog, `trace`, `bindings`, `settings`, `maxDraws`)

proc concolicFlipImpl*(self: NimNode; fn: NimNode; trace: NimNode; bindings: NimNode; targetBranchIndex: NimNode; settings: SymexSettings; maxDraws: int; maxRelaxationAttempts: int; z3TimeoutMs: uint; queryMemo: NimNode): NimNode =
  ## RFC-0016 D6: the body of the `concolicFlip` macro (`symex.nim`); `self` is the macro's symbol.
  # RFC-0005 S8bn (item 6): register the methods `fn` calls, then again.
  # Review R1-11: the prelude and the parse are `entryParse`'s.
  let e = entryParse(fn, "concolicFlip", settings,
    newCall(self, fn, trace, bindings, targetBranchIndex,
            newLit(settings), newLit(maxDraws), newLit(maxRelaxationAttempts),
            newLit(z3TimeoutMs), queryMemo))
  if e.again != nil: return e.again
  let progExpr = e.prog
  result = quote do:
    block:
      let prog = `progExpr`
      runConcolicFlipImpl(prog, `trace`, `bindings`, `targetBranchIndex`,
                         `settings`, `maxDraws`, `maxRelaxationAttempts`,
                         `z3TimeoutMs`, `queryMemo`)

