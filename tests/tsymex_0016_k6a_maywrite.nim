## RFC-0016 K6a (W-08, row W-08) -- `mayWrite`, the one "may this write memory" oracle
## behind the S8cn `lent` / `let` decline (`mayWriteRoot`'s pointer branch).
##
## A write-shape corpus. Each SUT iterates a global seq (`for x in gs`, the
## element's own memory) while the body writes that memory through `gpq`, a
## pointer to the seq, in one shape. `mayWrite` is an allowlist of
## node kinds proved read-only: a shape it does not know, an opaque callee, a
## cycle and a proc value all read as "may write", and the loop declines
## (`sxUnknown`, "written through a pointer or a ref"). A shape proved
## read-only stays decided. Each pin names which side of that line the
## verdict is on. Native runs confirm the aliasing (`x` sees the write) for
## the may-write shapes and the unchanged element for the read-only ones.
##
## RFC-0016 PRC-05r (walker 860): a store into an ELEMENT through the pointer
## (`gpq[][0] = 99`, `inc`, `swap`, in the body or a walked callee) leaves the
## seq's storage where it is, so the loop is PRC-05a's read-again view and the
## read-only table admits it on `rrLentView` (`lentview/elem-store`): the store
## is exact now, the live label reached and the dead one refuted, as the native
## run sees. RFC-0016 PRC-05t (walker 870): `inc`, `dec` and `swap` on that
## element are its read and store through the assignment's own arm, exact as
## well (`readWriteTarget`). The `lent/` rows they pinned are held by shapes that
## move the storage (a whole assignment, an `add`), which the view refuses.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

const ns = [-5, -1, 1, 3, 4, 7, 12, 49, 51]

template nativeSees(fn: typed; live, dead: static string) =
  ## The may-write shapes are not decided, so the native run is checked here;
  ## the read-only ones are checked by `pinExact`'s witness and domain.
  block:
    var l = false
    var d = false
    for n in ns:
      let h = nativeRun(fn(n)).hits
      if live in h: l = true
      if dead in h: d = true
    check l
    check not d

template mayWriteDeclines(fn: typed; lbl: static string; cell: static string) =
  ## The verdict that follows from `mayWrite == true`.
  pinDecline(fn, cellKey(axReadOnly, cell), feUnsupportedOp, tLabel(lbl),
             needle = "written through a pointer or a ref")

template readOnlyDecides(fn: typed; live, dead: static string;
                         cell: static string) =
  ## The verdict that follows from `mayWrite == false`: the live label is
  ## reached (the witness hits natively), the dead one is not (no domain value
  ## hits it natively).
  block:
    let a = pinExact(fn, cellKey(axReadOnly, cell), tLabel(live))
    check a.status == sxSat
    let b = pinExact(fn, cellKey(axReadOnly, cell), tLabel(dead))
    check b.status == sxUnsat

var gs: seq[int]
var gpq: ptr seq[int]
var gother: int

# ---- callees ---------------------------------------------------------------
proc bump() = inc(gpq[][0])                       # walked, writes
proc bumpDeep() = bump()
proc grow() = gpq[].add 1                       # walked, moves the storage
proc pongW(k: int)
proc pingW(k: int) =                           # recursive pair, writes
  if k > 0: pongW(k - 1) else: inc(gpq[][0])
proc pongW(k: int) = pingW(k)
proc pongP(k: int): int
proc pingP(k: int): int =                      # recursive pair, pure
  if k > 0: pongP(k - 1) else: 0
proc pongP(k: int): int = pingP(k)
proc pureAdd(a, b: int): int = a + b           # walked, pure
proc peek(): int = gother                        # walked, reads another global
proc pureDeep(a: int): int = pureAdd(pureAdd(a, 1), 2)
proc cMemset(s: pointer; c: cint; n: csize_t): pointer
  {.importc: "memset", header: "<string.h>", discardable.}   # opaque

# ---- the corpus: one write shape per SUT -------------------------------------
template shape(name: untyped; lNew, lOld: static string; newV: untyped;
               body: untyped) {.dirty.} =
  proc name(n: int) =
    if n > 1000 or n < -1000 or n == 99 or n == 0: return
    gs = @[n]
    gpq = addr gs
    var t = 99
    for x in gs:
      body
      if x == newV: symexTarget(lNew)
      if x == n: symexTarget(lOld)

shape(wDeref, "wDeref_new", "wDeref_old", 99): gpq[][0] = 99
shape(wInc, "wInc_new", "wInc_old", n + 1): inc(gpq[][0])
shape(wSwap, "wSwap_new", "wSwap_old", 99): swap(gpq[][0], t)
shape(wDec, "wDec_new", "wDec_old", n - 1): dec(gpq[][0])
shape(wIncN, "wIncN_new", "wIncN_old", n + 3): inc(gpq[][0], 3)
shape(wIncVar, "wIncVar_new", "wIncVar_old", n + n): inc(gpq[][0], n)
shape(wCopyMem, "wCopyMem_new", "wCopyMem_old", 99): copyMem(addr gpq[][0], addr t, 8)
shape(wZeroMem, "wZeroMem_new", "wZeroMem_old", 0): zeroMem(addr gpq[][0], 8)
shape(wCast, "wCast_new", "wCast_old", n + 1): inc(cast[ptr int](cast[pointer](addr gpq[][0]))[])
shape(wEmit, "wEmit_new", "wEmit_old", 99): {.emit: "`gs`.p->data[0] = 99;".}
shape(wWalked, "wWalked_new", "wWalked_old", n + 1): bump()
shape(wWalkedDeep, "wWalkedDeep_new", "wWalkedDeep_old", n + 1): bumpDeep()
shape(wRecPair, "wRecPair_new", "wRecPair_old", n + 1): pingW(2)
shape(wWhole, "wWhole_new", "wWhole_old", 99): gpq[] = @[99]
shape(wGrow, "wGrow_new", "wGrow_old", n + 1): gpq[].add 1
shape(wWalkedGrow, "wWalkedGrow_new", "wWalkedGrow_old", n + 1): grow()
shape(wOpaque, "wOpaque_new", "wOpaque_old", 0): cMemset(addr gpq[][0], 0, 8)
shape(wProcValue, "wProcValue_new", "wProcValue_old", n + 1):
  var pf: proc () = bump
  pf()
# a cycle with no write in it: a cycle defaults to may-write
shape(wRecPure, "wRecPure_new", "wRecPure_old", 99): discard pingP(2)
# PRC-05t: the step outside a loop, where the verdict is the step's own
var gctr = 0
proc nextI(): int =
  inc gctr
  0
proc wOvf(n: int) =
  ## overflow past `high`: n in 0 .. 1 is a defect, 2 .. 3 steps
  if n < 0 or n > 3: return
  gs = @[high(int) - n]
  gpq = addr gs
  inc(gpq[][0], 2)
  symexTarget("wOvf_ok")
proc wOvfAll(n: int) =
  if n < 0 or n > 1: return
  gs = @[high(int) - n]
  gpq = addr gs
  inc(gpq[][0], 2)
  symexTarget("wOvfAll_ok")
proc wOvfSafe(n: int) =
  if n < 2 or n > 3: return
  gs = @[high(int) - n]
  gpq = addr gs
  inc(gpq[][0], 2)
  symexTarget("wOvfSafe_ok")
proc wDecSafe(n: int) =
  if n < 2 or n > 3: return
  gs = @[low(int) + n]
  gpq = addr gs
  dec(gpq[][0], 2)
  symexTarget("wDecSafe_ok")
proc wSwapIdx(n: int) =
  if n < 0 or n > 1: return
  gs = @[1, 2]
  gpq = addr gs
  swap(gpq[][0], gpq[][n])
  symexTarget("wSwapIdx_ok")
proc wDecLow(n: int) =
  if n < 0 or n > 3: return
  gs = @[low(int) + n]
  gpq = addr gs
  dec(gpq[][0], 2)
  symexTarget("wDecLow_ok")
proc wSwapAlias(n: int) =
  ## n == 0: both operands are the one element (a swap with itself)
  if n < 0 or n > 1: return
  gs = @[7, 8]
  gpq = addr gs
  swap(gpq[][0], gpq[][n])
  if gs[0] == 8: symexTarget("wSwapAlias_swapped")
  if gs[0] == 7: symexTarget("wSwapAlias_same")
  if gs[1] == 7: symexTarget("wSwapAlias_moved")
proc wSwapAliasSame(n: int) =
  if n != 0: return
  gs = @[7, 8]
  gpq = addr gs
  swap(gpq[][0], gpq[][n])
  if gs[0] == 8: symexTarget("wSwapAliasSame_swapped")
  if gs[0] == 7 and gs[1] == 8: symexTarget("wSwapAliasSame_same")
proc wSwapTwo(n: int) =
  ## two pointer elements, both reads before either store
  if n < -1000 or n > 1000: return
  gs = @[n, 5]
  gpq = addr gs
  swap(gpq[][0], gpq[][1])
  if gs[0] == 5 and gs[1] == n: symexTarget("wSwapTwo_new")
  if gs[0] == n and n != 5: symexTarget("wSwapTwo_old")
proc wOnce(n: int) =
  ## the index's call runs once
  if n < -1000 or n > 1000: return
  gs = @[n, n]
  gpq = addr gs
  gctr = 0
  inc(gpq[][nextI()])
  if gctr == 1 and gs[0] == n + 1: symexTarget("wOnce_once")
  if gctr != 1: symexTarget("wOnce_twice")
proc wSwapOob(n: int) =
  ## the index is checked: a defect, not a no-op
  if n < 0 or n > 2: return
  gs = @[1, 2]
  gpq = addr gs
  swap(gpq[][0], gpq[][n])
  symexTarget("wSwapOob_ok")
# PRC-05u: a character of a string through a pointer keeps its decline
var gstr: string
var gps: ptr string
proc wStrInc(n: int) =
  if n < 0 or n > 3: return
  gstr = "a"
  gps = addr gstr
  inc(gps[][0])
  symexTarget("wStrInc_ok")
# read-only: no pointer is set (the walker declines `addr` outright)
template roShape(name: untyped; lNew, lOld: static string;
                 body: untyped) {.dirty.} =
  proc name(n: int) =
    if n > 1000 or n < -1000 or n == 99 or n == 0: return
    gs = @[n]
    for x in gs:
      body
      if x == 99: symexTarget(lNew)
      if x == n: symexTarget(lOld)

roShape(rPure, "rPure_new", "rPure_old"): discard pureAdd(x, 1)
roShape(rPureDeep, "rPureDeep_new", "rPureDeep_old"): discard pureDeep(x)
roShape(rLocal, "rLocal_new", "rLocal_old"):
  var acc = 0
  acc += x
  if acc < 0: acc = -acc
roShape(rPeek, "rPeek_new", "rPeek_old"): discard peek()
roShape(rReadDeref, "rReadDeref_new", "rReadDeref_old"):
  discard gother
# `doAssert` expands to a pragma block (`{.line.}:`), which writes nothing
roShape(rAssert, "rAssert_new", "rAssert_old"):
  doAssert x < 100000

suite "K6a: version floor":
  test "K6a changed the decline set: walker 299 or later":
    check parseInt(symexWalkerVersion) >= 299

suite "K6a: the write-shape corpus (mayWrite == true declines)":
  test "native: the element's memory sees the write":
    nativeSees(wDeref, "wDeref_new", "wDeref_old")
    nativeSees(wInc, "wInc_new", "wInc_old")
    nativeSees(wSwap, "wSwap_new", "wSwap_old")
    nativeSees(wCopyMem, "wCopyMem_new", "wCopyMem_old")
    nativeSees(wZeroMem, "wZeroMem_new", "wZeroMem_old")
    nativeSees(wCast, "wCast_new", "wCast_old")
    nativeSees(wEmit, "wEmit_new", "wEmit_old")
    nativeSees(wWalked, "wWalked_new", "wWalked_old")
    nativeSees(wWalkedDeep, "wWalkedDeep_new", "wWalkedDeep_old")
    nativeSees(wRecPair, "wRecPair_new", "wRecPair_old")
    nativeSees(wOpaque, "wOpaque_new", "wOpaque_old")
    nativeSees(wProcValue, "wProcValue_new", "wProcValue_old")
  test "a direct store through the pointer that moves the storage":
    mayWriteDeclines(wWhole, "wWhole_new", "lent/deref-store")
  test "a stdlib `var`-formal routine fed a dereference that moves it":
    mayWriteDeclines(wGrow, "wGrow_new", "lent/var-formal")
  test "a stdlib routine given a pointer":
    mayWriteDeclines(wCopyMem, "wCopyMem_new", "lent/stdlib-pointer-arg")
    mayWriteDeclines(wZeroMem, "wZeroMem_new", "lent/stdlib-pointer-arg")
  test "a cast, an emit":
    mayWriteDeclines(wCast, "wCast_new", "lent/cast-emit")
    # K2F-1: the loop-variable scan reads the `emit` pragma itself and names
    # it, where it used to fall through to the pointer-reach judgement.
    pinDecline(wEmit, cellKey(axReadOnly, "lent/cast-emit"), feUnsupportedOp,
               tLabel("wEmit_new"), needle = "foreign code (an `emit`)")
  test "a walked callee recurses":
    mayWriteDeclines(wWalkedGrow, "wWalkedGrow_new", "lent/walked-write")
  test "a recursive pair that writes":
    mayWriteDeclines(wRecPair, "wRecPair_new", "lent/recursive-write")
  test "an opaque callee may write anything":
    mayWriteDeclines(wOpaque, "wOpaque_new", "lent/opaque-callee")
  test "a proc value may write anything":
    # declined by the by-name scan before the pointer branch is reached
    pinDecline(wProcValue, cellKey(axReadOnly, "lent/proc-value"),
               feUnsupportedOp, tLabel("wProcValue_new"),
               needle = "may write it")
  test "a cycle defaults to may-write (conservative: nothing in it writes)":
    nativeSees(wRecPure, "wRecPure_old", "wRecPure_new")
    mayWriteDeclines(wRecPure, "wRecPure_old", "lent/recursive-pure")

suite "PRC-05r: an element store through the pointer is the view's":
  test "walker 860 or later":
    check parseInt(symexWalkerVersion) >= 767
  test "a direct element store":
    readOnlyDecides(wDeref, "wDeref_new", "wDeref_old", "lentview/elem-store")
  test "walker 870 or later":
    check parseInt(symexWalkerVersion) >= 870
  test "a writing magic on the element is the view's, exact":
    # PRC-05t: the step is the element's read and store through the
    # assignment's arm, so the route's verdict is exact, as natively.
    readOnlyDecides(wInc, "wInc_new", "wInc_old", "lentview/elem-store")
    readOnlyDecides(wSwap, "wSwap_new", "wSwap_old", "lentview/elem-store")
    readOnlyDecides(wWalked, "wWalked_new", "wWalked_old",
                    "lentview/elem-store")
    readOnlyDecides(wWalkedDeep, "wWalkedDeep_new", "wWalkedDeep_old",
                    "lentview/elem-store")
  test "dec, inc with a count, inc with a variable count":
    nativeSees(wDec, "wDec_new", "wDec_old")
    nativeSees(wIncN, "wIncN_new", "wIncN_old")
    nativeSees(wIncVar, "wIncVar_new", "wIncVar_old")
    readOnlyDecides(wDec, "wDec_new", "wDec_old", "lentview/elem-store")
    readOnlyDecides(wIncN, "wIncN_new", "wIncN_old", "lentview/elem-store")
    readOnlyDecides(wIncVar, "wIncVar_new", "wIncVar_old",
                    "lentview/elem-store")

suite "PRC-05t: inc, dec and swap on an element through a pointer":
  let k = cellKey(faGeneric, "prc05t_derefstep")
  test "inc past high is the defect, decided; a step short of it is not":
    # n in 0 .. 1 overflows, 2 .. 3 steps: both outcomes are reachable
    # (a Defect surfaces as `sxRaised` under any target)
    check pinExact(wOvf, k, tLabel("wOvf_ok")).status == sxSat
    check pinExact(wOvf, k, tRaisedExn("OverflowDefect")).status == sxRaised
    # n in 0 .. 1 only: the step never completes
    check pinExact(wOvfAll, k, tLabel("wOvfAll_ok")).status == sxRaised
    # n in 2 .. 3 only: no defect
    check pinExact(wOvfSafe, k, tLabel("wOvfSafe_ok")).status == sxSat
    check pinExact(wOvfSafe, k, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "dec below low is the defect as well":
    check pinExact(wDecLow, k, tLabel("wDecLow_ok")).status == sxSat
    check pinExact(wDecLow, k, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinExact(wDecSafe, k, tLabel("wDecSafe_ok")).status == sxSat
    check pinExact(wDecSafe, k, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "swap with aliasing indices: an element swapped with itself":
    check pinExact(wSwapAlias, k, tLabel("wSwapAlias_swapped")).status == sxSat
    check pinExact(wSwapAlias, k, tLabel("wSwapAlias_same")).status == sxSat
    check pinExact(wSwapAliasSame, k,
                   tLabel("wSwapAliasSame_same")).status == sxSat
    check pinExact(wSwapAliasSame, k,
                   tLabel("wSwapAliasSame_swapped")).status == sxUnsat
  test "swap of two elements reads both before either store":
    check pinExact(wSwapTwo, k, tLabel("wSwapTwo_new")).status == sxSat
    check pinExact(wSwapTwo, k, tLabel("wSwapTwo_old")).status == sxUnsat
  test "a call in the index runs once":
    check pinExact(wOnce, k, tLabel("wOnce_once")).status == sxSat
    check pinExact(wOnce, k, tLabel("wOnce_twice")).status == sxUnsat
  test "swap's index is checked":
    check pinExact(wSwapOob, k, tLabel("wSwapOob_ok")).status == sxSat
    check pinExact(wSwapOob, k, tRaisedExn("IndexDefect")).status == sxRaised
    check pinExact(wSwapIdx, k, tLabel("wSwapIdx_ok")).status == sxSat
    check pinExact(wSwapIdx, k, tRaisedExn("IndexDefect")).status == sxUnsat

suite "PRC-05u: a character through a pointer to a string":
  test "inc keeps its named decline (only a seq pointee is modelled)":
    pinDecline(wStrInc, cellKey(faGeneric, "prc05u_strderefstep"),
               feUnsupportedOp, tLabel("wStrInc_ok"),
               needle = "is not modelled")

suite "K6a: the write-shape corpus (mayWrite == false decides)":
  test "a walked pure callee, a nest of them":
    readOnlyDecides(rPure, "rPure_old", "rPure_new", "lent/walked-pure")
    readOnlyDecides(rPureDeep, "rPureDeep_old", "rPureDeep_new",
                    "lent/walked-pure")
  test "local scalar work":
    readOnlyDecides(rLocal, "rLocal_old", "rLocal_new", "lent/local-work")
  test "a read of the container, direct or in a walked callee":
    readOnlyDecides(rPeek, "rPeek_old", "rPeek_new", "lent/global-read")
    readOnlyDecides(rReadDeref, "rReadDeref_old", "rReadDeref_new",
                    "lent/global-read")
  test "a pragma block (`doAssert`) is read-only, its children decide":
    readOnlyDecides(rAssert, "rAssert_old", "rAssert_new", "lent/pragma-block")
