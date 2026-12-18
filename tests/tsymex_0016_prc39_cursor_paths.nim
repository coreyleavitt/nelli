## RFC-0016 PRC-39: an exact local `{.cursor.}` model, a cursor's own source path, a nil ref and a const seq (PRC-56, PRC-59b).
##
## A cursor local is a non-owning alias of its source's storage: no copy, no
## destroy. `var c {.cursor.} = gs; gs[0] = 9` reads 9 through `c`, and a
## write through `c` shows in the source (probed natively on c and cpp under
## orc, the verified build: `zz_p39_probe`, the table in the handoff; refc,
## refused at import, ignores the pragma on a seq). The walk spells a
## provable cursor as its source before it walks (`rewriteCursorLocals`), so
## every analysis reads the source by name. A source moved while a cursor is
## in scope (a resize, a reassignment) leaves the cursor dangling natively, so
## it declines by name, as does every shape the rewrite does not prove.
##
## Each exact shape has a sat twin and a refuting twin (`pinExact` judges both
## by the native replay); each shape not admitted is pinned as its precise
## decline (`feLocalPragma`, the message names the shape).
##
## One of three suites split from `tsymex_0016_prc39_cursor` for cost; the shapes
## are in `s39_cursor_shapes`.
include ./s39_cursor_shapes

suite "RFC-0016 PRC-39: an exact local cursor (paths)":
  test "a cursor over a call result or a constructor is a plain local (PRC-56)":
    discard pinExact(rCallSeq, cur)
    discard pinExact(rCallSeqOld, cur)
    discard pinExact(rCallRef, cur)
    discard pinExact(rCallRefOld, cur)
    discard pinExact(rCtorSeq, cur)
    discard pinExact(rCtorSeqOld, cur)
    discard pinExact(rCallCopyOfGlobal, cur)
    discard pinExact(rCallCopyOfGlobalOld, cur)

  test "a cursor over a `var` or `lent` result declines (PRC-56)":
    pinDecline(dCallVar, cur, feLocalPragma, needle = "returns a `var`")
    pinDecline(dCallLent, cur, feLocalPragma, needle = "returns a `var`")

  test "a cursor over a value-object field path is exact (PRC-56)":
    discard pinExact(fSeqField, cur)
    discard pinExact(fSeqFieldOld, cur)
    discard pinExact(fSeqSibling, cur)
    discard pinExact(fSeqSiblingOld, cur)
    discard pinExact(fSeqThrough, cur)
    discard pinExact(fSeqThroughOld, cur)
    discard pinExact(fSeqNested, cur)
    discard pinExact(fSeqNestedOld, cur)
    discard pinExact(fRefField, cur)
    discard pinExact(fRefFieldOld, cur)

  test "a field path that moves, or runs through a ref, declines (PRC-56)":
    pinDecline(dFieldGrow, cur, feLocalPragma, needle = "dangles")
    pinDecline(dFieldWhole, cur, feLocalPragma, needle = "dangles")
    pinDecline(dFieldPrefix, cur, feLocalPragma, needle = "dangles")

  test "a field path through a ref declines (PRC-56)":
    pinDecline(dFieldRef, cur, feLocalPragma, needle = "SIGSEGV at the bind")

  test "a cursor over an element with a stable index is exact (PRC-56)":
    discard pinExact(eElem, cur)
    discard pinExact(eElemOld, cur)
    discard pinExact(eElemIdx, cur)
    discard pinExact(eElemIdxOld, cur)
    discard pinExact(eElemOther, cur)
    discard pinExact(eElemOtherOld, cur)
    discard pinExact(eElemUnused, cur, target = tRaisedExn("IndexDefect"))
    discard pinExact(eElemUnusedOld, cur, target = tRaisedExn("IndexDefect"))

  test "an element that is replaced, grown past or re-indexed declines (PRC-56)":
    pinDecline(dElemReplace, cur, feLocalPragma, needle = "dangles")
    pinDecline(dElemGrow, cur, feLocalPragma, needle = "dangles")
    pinDecline(dElemIdxWritten, cur, feLocalPragma, needle = "index is written")

  test "a cursor over a by-value formal is exact while nothing writes (PRC-56)":
    discard pinExact(fFormal, cur)
    discard pinExact(fFormalOld, cur)

  test "a cursor over a formal written through or beside a call declines (PRC-56)":
    pinDecline(dFormalCall, cur, feLocalPragma, needle = "a routine is called")
    pinDecline(dFormalWrite, cur, feLocalPragma, needle = "written through")

  test "a field cursor through a nil ref is the native crash (PRC-56b)":
    check pinFind(nrBind, tNilAccess()).status == sxRaised
    check pinFind(nrBind, tLabel("hit")).status != sxSat
    let r = pinFind(nrTry, tLabel("caught"))
    checkpoint show(r.errors)
    check r.status != sxSat
    for f in ["nrBind", "nrTry"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)

  test "a routine ending in a bare expression keeps its cursor exact (PRC-56b)":
    discard pinExact(fTrailFormal, cur)
    discard pinExact(fTrailFormalOld, cur)
    discard pinExact(fTrailLocal, cur)
    discard pinExact(fTrailLocalOld, cur)

  test "a cursor over an array element or an expression index is exact (PRC-56b)":
    discard pinExact(aElem, cur)
    discard pinExact(aElemOld, cur)
    discard pinExact(eExprIdx, cur)
    discard pinExact(eExprIdxOld, cur)
    discard pinExact(eExprIdxOther, cur)
    discard pinExact(eExprIdxOtherOld, cur)
    pinDecline(dArrReplace, cur, feLocalPragma, needle = "dangles")
    pinDecline(dArrWhole, cur, feLocalPragma, needle = "dangles")
    pinDecline(dExprIdxWritten, cur, feLocalPragma, needle = "index is written")
    pinDecline(dExprIdxCall, cur, feLocalPragma, needle = "index is not")

  test "a formal's cursor survives a call that cannot reach it (PRC-56b)":
    discard pinExact(fFormalPure, cur)
    discard pinExact(fFormalPureOld, cur)

  test "a callee that moves a global source after the cursor's last use is exact (PRC-57b)":
    discard pinExact(lcGrow, cur)
    discard pinExact(lcGrowOld, cur)
    discard pinExact(lcWhole, cur)
    discard pinExact(lcWholeOld, cur)
    pinDecline(dCalleeBeforeUse, cur, feLocalPragma, needle = "reached by a callee")

  test "a write through a cursor of a const seq is the native crash (PRC-59b)":
    check pinFind(cwStore, tNilAccess()).status == sxRaised
    check pinFind(cwStore, tLabel("hit")).status == sxRaised
    check pinFind(dConstSeq, tNilAccess()).status == sxRaised
    check pinFind(cwIdx, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(cwIdx, tNilAccess()).status == sxRaised
    discard pinExact(cwElse, cur)
    discard pinExact(cwElseOld, cur)
    check pinFind(cwElse, tNilAccess()).status == sxRaised

  test "a crash after the label marks the witness unsafe (PRC-59b, INT-136)":
    let r = pinFind(cwAfterLabel, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.soundness.witnessUnsafe
    check not r.soundness.hostRunnable

  test "the const seq store dies natively with SIGSEGV (PRC-59b)":
    for f in ["cwStore", "cwAfterLabel"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)

  test "another write through a const seq cursor keeps a named decline (PRC-59b)":
    pinDecline(dConstAdd, cur, feLocalPragma, needle = "`const`")
    pinDecline(dConstVar, cur, feLocalPragma, needle = "`const`")
