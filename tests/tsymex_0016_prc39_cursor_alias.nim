## RFC-0016 PRC-39: an exact local `{.cursor.}` model, the alias shapes: seq, string and ref cursors, scalar and aggregate leaves (PRC-39, PRC-55a/b).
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

suite "RFC-0016 PRC-39: an exact local cursor (alias)":
  test "the walker version floor":
    check parseInt(symexWalkerVersion) >= 771
    check parseInt(symexWalkerVersion) >= 787

  test "a seq cursor reads a write to its source":
    discard pinExact(lSeqSrc, cur)
    discard pinExact(lSeqSrcOld, cur)
    discard pinExact(gSeqSrc, cur)
    discard pinExact(gSeqSrcOld, cur)
    discard pinExact(lLetCursor, cur)
    discard pinExact(lLetCursorOld, cur)

  test "a write through a seq cursor shows in its source":
    discard pinExact(lSeqThrough, cur)
    discard pinExact(lSeqThroughOld, cur)

  test "a callee's element store to the source shows through the cursor":
    discard pinExact(gSeqCallee, cur)
    discard pinExact(gSeqCalleeOld, cur)

  test "the cursor reads the source's length":
    discard pinExact(lSeqLen, cur)
    discard pinExact(lSeqLenOld, cur)

  test "a string cursor over a heap payload aliases its source":
    discard pinExact(dStrSrc, cur)
    discard pinExact(dStrSrcOld, cur)
    discard pinExact(dStrThrough, cur)
    discard pinExact(dStrThroughOld, cur)
    discard pinExact(dStrGlobal, cur)
    discard pinExact(dStrGlobalOld, cur)

  test "a string cursor over a literal-backed string is a copy":
    discard pinExact(dStrLit, cur)
    discard pinExact(dStrLitOld, cur)
    discard pinExact(dStrLitThrough, cur)
    discard pinExact(dStrLitThroughOld, cur)
    discard pinExact(dStrLitBoth, cur)
    discard pinExact(dStrLitBothOld, cur)

  test "a string cursor over a path-dependent payload follows the path":
    discard pinExact(dStrPath, cur)
    discard pinExact(dStrPathLit, cur)
    discard pinExact(dStrPathAliasLow, cur)
    discard pinExact(dStrPathCopyHigh, cur)

  test "a call result's provenance follows the callee's paths":
    discard pinExact(dStrUnknown, cur)

  test "a string resize declines by name":
    pinDecline(dStrAppend, cur, feLocalPragma, needle = "dangles")
    pinDecline(dStrCursorAppend, cur, feLocalPragma, needle = "cursor is resized")

  test "a ref cursor":
    discard pinExact(lRefSrc, cur)
    discard pinExact(lRefSrcOld, cur)
    discard pinExact(lRefThrough, cur)
    discard pinExact(lRefThroughOld, cur)

  test "a cursor of a cursor, in a loop, unused":
    discard pinExact(lCursorOfCursor, cur)
    discard pinExact(lCursorOfCursorOld, cur)
    discard pinExact(lCursorLoop, cur)
    discard pinExact(lCursorLoopOld, cur)
    discard pinExact(lUnused, cur)

  test "a scalar cursor is a plain copy":
    discard pinExact(lScalar, cur)
    discard pinExact(lScalarOld, cur)

  test "a destructor-free aggregate is a plain copy (PRC-55a)":
    discard pinExact(lPodSrc, cur)
    discard pinExact(lPodSrcOld, cur)
    discard pinExact(lPodThrough, cur)
    discard pinExact(lPodThroughOld, cur)
    discard pinExact(lArrSrc, cur)
    discard pinExact(lArrSrcOld, cur)
    discard pinExact(lArrThrough, cur)
    discard pinExact(lArrThroughOld, cur)
    discard pinExact(lTupSrc, cur)
    discard pinExact(lTupSrcOld, cur)
    discard pinExact(lPodNest, cur)
    discard pinExact(lPodNestOld, cur)
    discard pinExact(lPodLet, cur)
    discard pinExact(lPodLetOld, cur)
    discard pinExact(lPodGlobal, cur)
    discard pinExact(lPodGlobalOld, cur)
    discard pinExact(lPodField, cur)
    discard pinExact(lPodFieldOld, cur)

  test "an aggregate's plain leaf is a snapshot (PRC-55b)":
    discard pinExact(mPlain, cur)
    discard pinExact(mPlainOld, cur)
    discard pinExact(mPlainW, cur)
    discard pinExact(mPlainWOld, cur)

  test "an aggregate's seq leaf is shared both ways (PRC-55b)":
    discard pinExact(mSeqSrc, cur)
    discard pinExact(mSeqSrcOld, cur)
    discard pinExact(mSeqThrough, cur)
    discard pinExact(mSeqThroughOld, cur)
    discard pinExact(mSeqLen, cur)
    discard pinExact(mSeqLenOld, cur)

  test "a nested object and an array of seqs follow the rule per leaf (PRC-55b)":
    discard pinExact(mNest, cur)
    discard pinExact(mNestOld, cur)
    discard pinExact(mNestOld2, cur)
    discard pinExact(mArr, cur)
    discard pinExact(mArrOld, cur)
    discard pinExact(mArrObj, cur)
    discard pinExact(mArrObjOld, cur)

  test "a ref leaf is shared (PRC-55b)":
    discard pinExact(mRef, cur)
    discard pinExact(mRefOld, cur)

  test "a string leaf aliases only when heap-owned (PRC-55b)":
    discard pinExact(mStrHeap, cur)
    discard pinExact(mStrHeapOld, cur)
    discard pinExact(mStrHeapThrough, cur)
    discard pinExact(mStrHeapThroughOld, cur)
    discard pinExact(mStrLit, cur)
    discard pinExact(mStrLitOld, cur)
    discard pinExact(mStrTwo, cur)
    discard pinExact(mStrTwoOld, cur)

  test "an aggregate cursor used whole, resized, moved or unknown declines (PRC-55b)":
    pinDecline(dAggWhole, cur, feLocalPragma, needle = "whole use")
    pinDecline(dAggWholeEq, cur, feLocalPragma, needle = "whole use")
    pinDecline(dAggPart, cur, feLocalPragma, needle = "whole use")
    pinDecline(dAggGrow, cur, feLocalPragma, needle = "dangles")
    pinDecline(dAggCursorGrow, cur, feLocalPragma, needle = "cursor is resized")
    pinDecline(dAggMoved, cur, feLocalPragma, needle = "dangles")
    pinDecline(dAggUnknown, cur, feLocalPragma, needle = "unknown leaf")

  test "an aggregate cursor over a field path is exact per leaf (PRC-55f)":
    discard pinExact(fgSeqSrc, cur)
    discard pinExact(fgSeqSrcOld, cur)
    discard pinExact(fgSeqSrcOld2, cur)
    discard pinExact(fgSeqThrough, cur)
    discard pinExact(fgSeqThroughOld, cur)
    discard pinExact(fgRef, cur)
    discard pinExact(fgRefOld, cur)

  test "an aggregate cursor over a built value is a plain local (PRC-55f)":
    discard pinExact(fbSeq, cur)
    discard pinExact(fbSeqOld, cur)
    discard pinExact(fbCons, cur)
    discard pinExact(fbConsOld, cur)

  test "growth through a cursor over a built value declines (PRC-55g)":
    discard pinExact(dfSeqRead, cur)
    discard pinExact(dfSeqReadOld, cur)
    pinDecline(dfAddCons, cur, feLocalPragma, needle = "destroyed at scope end")
    pinDecline(dfAddCall, cur, feLocalPragma, needle = "destroyed at scope end")
    pinDecline(dfReplace, cur, feLocalPragma, needle = "destroyed at scope end")
    pinDecline(dfSeqAdd, cur, feLocalPragma, needle = "destroyed at scope end")

  test "an aggregate cursor over a by-value formal is exact while nothing writes (PRC-55f)":
    discard pinExact(fgFormal, cur)
    discard pinExact(fgFormalOld, cur)
    pinDecline(dgFormalWrite, cur, feLocalPragma, needle = "written through")
    pinDecline(dgFormalCall, cur, feLocalPragma, needle = "a routine is called")

  test "an aggregate cursor over a path whose source moves, or an element, declines (PRC-55f)":
    pinDecline(dgGrow, cur, feLocalPragma, needle = "resized")
    pinDecline(dgReplace, cur, feLocalPragma, needle = "dangles")
    pinDecline(dgWhole, cur, feLocalPragma, needle = "whole use")
    pinDecline(deElem, cur, feLocalPragma, needle = "an element")
