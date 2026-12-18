## RFC-0016 PRC-39: an exact local `{.cursor.}` model, hooked types, a moved source, a callee's effects and a global source (PRC-55d, PRC-57, PRC-58, PRC-59).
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

suite "RFC-0016 PRC-39: an exact local cursor (moves)":
  test "a cursor of a hooked type reads the source's value (PRC-55d)":
    discard pinExact(lHookCopy, cur)
    discard pinExact(lHookCopyOld, cur)
    discard pinExact(lHookDestroy, cur)
    discard pinExact(lHookDestroyOld, cur)
    discard pinExact(lHookNested, cur)
    discard pinExact(lHookNestedOld, cur)
    discard pinExact(lHookArray, cur)
    discard pinExact(lHookArrayOld, cur)
    discard pinExact(lHookTuple, cur)
    discard pinExact(lHookTupleOld, cur)
    discard pinExact(lHookGen, cur)
    discard pinExact(lHookGenOld, cur)

  test "a hook's own effects stay unproved, as with a plain local (PRC-55d)":
    # natively: the cursor runs no hook (c.a == k, copies == 0, destroys == 0),
    # the plain `var` runs `=copy` and `=destroy` once each (c.a == k + 1)
    var bump, cnt, plain: bool
    for n in [-5, 1, 3, 12, 49]:
      if "hit" in nativeRun(lHookBump(n)).hits: bump = true
      if "hit" in nativeRun(lHookCounts(n)).hits: cnt = true
      if "hit" in nativeRun(lHookPlain(n)).hits: plain = true
      check "hit" notin nativeRun(lHookPlainOld(n)).hits
      check "hit" in nativeRun(lHookBumpPlain(n)).hits
    check bump and cnt and plain
    pinDecline(lHookBump, cur, feGlobalRouteUnproved,
               needle = "does not make the plain copy")
    pinDecline(lHookCounts, cur, feGlobalRouteUnproved)
    pinDecline(lHookPlain, cur, feGlobalRouteUnproved)

  test "a source moved while the cursor is in scope declines":
    pinDecline(dSourceGrow, cur, feLocalPragma, needle = "dangles")
    pinDecline(dSourceWhole, cur, feLocalPragma, needle = "dangles")
    pinDecline(dCalleeGrow, cur, feLocalPragma, needle = "reached by a callee")
    pinDecline(dCalleeWhole, cur, feLocalPragma, needle = "reached by a callee")
    pinDecline(dRefReassign, cur, feLocalPragma, needle = "dangles")
    pinDecline(dLoopMove, cur, feLocalPragma, needle = "dangles")
    pinDecline(dMoveThenUse, cur, feLocalPragma, needle = "dangles")

  test "a source moved after the cursor's last use is exact (PRC-57a)":
    discard pinExact(lLateGrow, cur)
    discard pinExact(lLateGrowOld, cur)
    discard pinExact(lLateWhole, cur)
    discard pinExact(lLateWholeOld, cur)
    discard pinExact(lLateBranch, cur)
    discard pinExact(lLateBranchOld, cur)
    discard pinExact(lUseInIf, cur)
    discard pinExact(lUseInIfOld, cur)
    discard pinExact(lLateRef, cur)
    discard pinExact(lLateRefOld, cur)

  test "a `var` actual of an element-only callee is exact (PRC-58)":
    discard pinExact(vElemArg, cur)
    discard pinExact(vElemArgOld, cur)

  test "a copy `var d = c` is independent (PRC-58)":
    discard pinExact(vCopyVar, cur)
    discard pinExact(vCopyVarOld, cur)

  test "a copy `let e = c` is independent (PRC-58)":
    discard pinExact(vCopyLet, cur)
    discard pinExact(vCopyLetOld, cur)

  test "a nested routine naming neither cursor nor source is exact (PRC-58)":
    discard pinExact(vNestedFree, cur)
    discard pinExact(vNestedFreeOld, cur)

  test "a nested routine capturing an unrelated local is exact (PRC-58)":
    discard pinExact(vNestedOther, cur)
    discard pinExact(vNestedOtherOld, cur)

  test "a cursor resized, passed to a resizing `var` callee, or captured declines":
    pinDecline(dCursorAdd, cur, feLocalPragma, needle = "cursor is resized")
    pinDecline(dCursorVarArg, cur, feLocalPragma, needle = "cursor is resized")
    pinDecline(dNested, cur, feLocalPragma, needle = "cursor is resized")
    pinDecline(dNestedCursor, cur, feLocalPragma, needle = "cursor is resized")
    pinDecline(dGlobalGrow, cur, feLocalPragma, needle = "cursor is resized")

  test "a write through a cursor of a module-level seq is exact (PRC-59)":
    discard pinExact(gGlobalThrough, cur)
    discard pinExact(gGlobalThroughOld, cur)

  test "a cursor store in a callee, two calls deep, is a store to the global (PRC-59)":
    discard pinExact(gCalleeCursor, cur)
    discard pinExact(gCalleeCursorOld, cur)
    discard pinExact(gCalleeCursorPlain, cur)

  test "a callee that resizes through its own cursor keeps the decline (PRC-59)":
    pinDecline(dCalleeCursorGrow, cur, feLocalPragma, needle = "reached by a callee")

  test "a write through a cursor of a `let` seq is exact (PRC-59)":
    discard pinExact(xLet, cur)
    discard pinExact(xLetOld, cur)
    discard pinExact(xModLet, cur)

  test "a read through a cursor of a `const` seq is exact (PRC-59b)":
    discard pinExact(cwRead, cur)
    discard pinExact(cwReadOld, cur)
    check pinFind(dConstSeqRead, tLabel("hit")).status == sxSat

  test "a cursor of a module-level ref no routine reassigns is exact (PRC-59)":
    discard pinExact(gGlobalRef, cur)
    discard pinExact(gGlobalRefOld, cur)
    discard pinExact(gGlobalRefThrough, cur)
    discard pinExact(gGlobalRefThroughOld, cur)
    discard pinExact(gGlobalRefCallee, cur)
    discard pinExact(gGlobalRefCalleeOld, cur)

  test "a cursor of a module-level ref a callee reassigns declines (PRC-59)":
    pinDecline(dGlobalRefAssign, cur, feLocalPragma, needle = "reassign")
    pinDecline(dGlobalRefAssign2, cur, feLocalPragma, needle = "reassign")
    pinDecline(dGlobalRefKept, cur, feLocalPragma, needle = "reassign")

  test "a `var` actual of the cursor's global ref declines (PRC-59)":
    pinDecline(dVarActual, cur, feLocalPragma, needle = "reassign")
    pinDecline(dVarActual2, cur, feLocalPragma, needle = "reassign")
    pinDecline(dVarActualCallee, cur, feLocalPragma, needle = "reassign")
    pinDecline(dVarActualParam, cur, feLocalPragma, needle = "reassign")
    pinDecline(dVarParamCursor, cur, feLocalPragma, needle = "plain local")

  test "a `var` actual after the cursor's last use is exact (PRC-59)":
    discard pinExact(vVarActualAfter, cur)
    discard pinExact(vVarActualAfterOld, cur)
