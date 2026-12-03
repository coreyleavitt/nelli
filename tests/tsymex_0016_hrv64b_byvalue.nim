## RFC-0016 HRV-64b -- the by-value and allocation declines HRV-64 kept by
## name, each measured natively (Nim 2.2.10, c and cpp) first.
##
## Fixed (walker 699):
##  * an augmented assignment whose target is a range-typed location reached
##    through a ref, a ptr, a value field or a seq element (`r.r += v`,
##    `o.r -= v`, `p.r += v`, `s[i] += v`, `r.r *= v` over `range[0 .. 9]`).
##    Probed: `+=` and `-=` are the `Inc` / `Dec` magics, `OverflowDefect`
##    past the range's own bounds; the operand's conversion into `y: T` is a
##    `RangeDefect` (`r.r += 15`); `*=` is system's `x = x * y`, a
##    `RangeDefect` at its conversion. The simple variable's range arm,
##    read and written back through the location;
##  * `cstring(s)` of a by-value `string` formal: never nil (probed: of an
##    empty `s` too), its bytes up to the first NUL (probed: `$` and `len` of
##    `cstring("a\0b")` read "a"), under INT-87's alias rule for the run.
## Exact before this row (W-40h, stale in the row): `finished` of a `var`
## bound to a named closure iterator.
## Kept declined by name (moved to HRV-64c): `finished` of a lambda
## iterator, a user `=destroy` that writes a global, a by-value `let` array
## to a `lent`-result routine, `s[^k] op= v` (and `s[^k]` read and written
## through `[]` / `[]=`), `cstring(s)` of a local or a `var` formal. `<` over
## pointers stays declined by design (STY-03: the order of two addresses is
## the allocator's).
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  Rng = ref object
    r: range[0 .. 9]
  ORng = object
    r: range[0 .. 9]
  RS = ref object
    s: seq[int]
  Dh = object
    a: int

# ---- a range-typed augmented target -----------------------------------------
proc rAdd(n: int) =
  if n < 0 or n > 5: return
  var r = Rng(r: 1)
  r.r += n
  if r.r == 4: symexTarget("hit")
proc rAddRef(n: int) =
  if n < 0 or n > 5: return
  var r = Rng(r: 1)
  r.r += n
  if r.r == 4 and n != 3: symexTarget("hit")
proc rAddOv(n: int) =
  if n < 0 or n > 3: return
  var r = Rng(r: 8)
  r.r += n
proc rAddOvNo(n: int) =
  if n < 0 or n > 1: return
  var r = Rng(r: 8)
  r.r += n
proc rAddConv(n: int) =
  if n < 0 or n > 20: return
  var r = Rng(r: 0)
  r.r += n
proc rSubOv(n: int) =
  if n < 0 or n > 3: return
  var r = Rng(r: 1)
  r.r -= n
proc rMul(n: int) =
  if n < 0 or n > 20: return
  var r = Rng(r: 1)
  r.r *= n
  if r.r == 4: symexTarget("hit")
proc rMulRef(n: int) =
  if n < 0 or n > 9: return
  var r = Rng(r: 1)
  r.r *= n
  if r.r == 4 and n != 4: symexTarget("hit")
proc rMulRange(n: int) =
  if n < 0 or n > 20: return
  var r = Rng(r: 1)
  r.r *= n
proc rMulRangeNo(n: int) =
  if n < 0 or n > 9: return
  var r = Rng(r: 1)
  r.r *= n
proc rVal(n: int) =
  if n < 0 or n > 5: return
  var o = ORng(r: 2)
  o.r -= n
  if o.r == 0: symexTarget("hit")
proc rValRef(n: int) =
  if n < 0 or n > 2: return
  var o = ORng(r: 2)
  o.r -= n
  if o.r == 0 and n != 2: symexTarget("hit")
proc rPtr(n: int) =
  if n < 0 or n > 3: return
  var o = ORng(r: 8)
  let p = addr o
  p.r += n
  if o.r == 9: symexTarget("hit")
proc rPtrRef(n: int) =
  if n < 0 or n > 1: return
  var o = ORng(r: 8)
  let p = addr o
  p.r += n
  if o.r == 9 and n != 1: symexTarget("hit")
proc rSeq(n: int) =
  if n < 0 or n > 3: return
  var s: seq[range[0 .. 9]] = @[range[0 .. 9](7)]
  s[0] += n
  if s[0] == 9: symexTarget("hit")
proc rSeqRef(n: int) =
  if n < 0 or n > 2: return
  var s: seq[range[0 .. 9]] = @[range[0 .. 9](7)]
  s[0] += n
  if s[0] == 9 and n != 2: symexTarget("hit")

# ---- cstring(s) of a by-value string formal ----------------------------------
proc cHeld(s: string) =
  let c = cstring(s)
  if $c == "ab" and s.len == 2: symexTarget("hit")
proc cHeldRef(s: string) =
  let c = cstring(s)
  if $c == "ab" and s.len == 1: symexTarget("hit")
proc cNulCut(s: string) =
  let c = cstring(s)
  if s.len == 3 and c.len == 1 and $c == "a": symexTarget("hit")
proc cNulCutRef(s: string) =
  let c = cstring(s)
  if s.len == 3 and s[1] == '\0' and c.len > 1: symexTarget("hit")
proc cNotNil(s: string) =
  let c = cstring(s)
  if not c.isNil and s.len == 0: symexTarget("hit")
proc cNotNilRef(s: string) =
  let c = cstring(s)
  if c.isNil: symexTarget("hit")
proc cVarFormal(s: var string) =
  let c = cstring(s)
  if $c == "ab": symexTarget("hit")
var gS = ""
proc cGlobalWrite(s: string) =
  let c = cstring(s)
  gS = "x"
  if $c == "ab": symexTarget("hit")
proc cResult(s: string): cstring =
  result = cstring(s)
  if s.len == 2: symexTarget("hit")

# ---- finished of a var bound to a named closure iterator (W-40h) -------------
iterator gen(): int {.closure.} =
  yield 1
proc finVar(n: int) =
  var c = gen
  discard c()
  discard c()
  if finished(c) and n == 3: symexTarget("hit")
proc finVarRef(n: int) =
  var c = gen
  discard c()
  if finished(c) and n == 3: symexTarget("hit")

# ---- kept declined, by name (HRV-64c) ----------------------------------------
proc ptrLt(n: int) =
  var a, b: int
  if cast[pointer](addr a) < cast[pointer](addr b) or n == 1:
    symexTarget("hit")
proc finLambda(n: int) =
  let it = iterator (): int {.closure.} =
    yield 1
  discard it()
  if finished(it) and n == 3: symexTarget("hit")
var dcount = 0
proc `=destroy`(d: var Dh) = inc dcount
proc destroyHook(n: int) =
  dcount = 0
  block:
    var d = Dh(a: n)
  if dcount == 1 and n == 3: symexTarget("hit")
proc firstA(a: array[2, int]): lent int = a[0]
proc lentArr(n: int) =
  let a = [n, 2]
  if firstA(a) == 4: symexTarget("hit")
proc bwAug(n: int) =
  if n < -100 or n > 100: return
  var r = RS(s: @[1, n])
  r.s[^1] += 2
  if r.s[1] == 5: symexTarget("hit")
proc bwRead(n: int) =
  var r = RS(s: @[1, n])
  if r.s[^1] == 5: symexTarget("hit")
proc cLocal(n: int) =
  let s = "a" & '\0' & "b"
  let c = cstring(s)
  if $c == "a" and n == 1: symexTarget("hit")

template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = symexFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

suite "RFC-0016 HRV-64b: a range-typed augmented target":
  test "`+=` through a ref field (sat, refuted)":
    check pinFind(rAdd, tLabel("hit")).status == sxSat
    check pinFind(rAddRef, tLabel("hit")).status == sxUnsat
  test "`+=` past the range is an OverflowDefect (sat, refuted)":
    let r = pinFind(rAddOv, tRaisedExn("OverflowDefect"))
    check r.status == sxRaised
    check r.raisedTypeId.endsWith("OverflowDefect")
    check pinFind(rAddOvNo, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "the operand's conversion into the range is a RangeDefect":
    let r = pinFind(rAddConv, tRaisedExn("RangeDefect"))
    check r.status == sxRaised
    check r.raisedTypeId.endsWith("RangeDefect")
  test "`-=` below the range is an OverflowDefect":
    let r = pinFind(rSubOv, tRaisedExn("OverflowDefect"))
    check r.status == sxRaised
    check r.raisedTypeId.endsWith("OverflowDefect")
  test "`*=` through a ref field (sat, refuted)":
    check pinFind(rMul, tLabel("hit")).status == sxSat
    check pinFind(rMulRef, tLabel("hit")).status == sxUnsat
  test "`*=` past the range is a RangeDefect (sat, refuted)":
    let r = pinFind(rMulRange, tRaisedExn("RangeDefect"))
    check r.status == sxRaised
    check r.raisedTypeId.endsWith("RangeDefect")
    check pinFind(rMulRangeNo, tRaisedExn("RangeDefect")).status == sxUnsat
  test "`-=` on a value object's field (sat, refuted)":
    check pinFind(rVal, tLabel("hit")).status == sxSat
    check pinFind(rValRef, tLabel("hit")).status == sxUnsat
  test "`+=` through a ptr (sat, refuted)":
    check pinFind(rPtr, tLabel("hit")).status == sxSat
    check pinFind(rPtrRef, tLabel("hit")).status == sxUnsat
  test "`+=` on a seq element (sat, refuted)":
    check pinFind(rSeq, tLabel("hit")).status == sxSat
    check pinFind(rSeqRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-64b: cstring(s) of a by-value string formal":
  test "`$` of it (sat, refuted)":
    check pinFind(cHeld, tLabel("hit")).status == sxSat
    check pinFind(cHeldRef, tLabel("hit")).status == sxUnsat
  test "its bytes stop at the first NUL (sat, refuted)":
    check pinFind(cNulCut, tLabel("hit")).status == sxSat
    check pinFind(cNulCutRef, tLabel("hit")).status == sxUnsat
  test "it is never nil, of an empty string too (sat, refuted)":
    check pinFind(cNotNil, tLabel("hit")).status == sxSat
    check pinFind(cNotNilRef, tLabel("hit")).status == sxUnsat
  test "of a `var` formal it stays declined":
    declined(cVarFormal, feUnsupportedOp)
  test "beside a global write it declines (INT-87's alias rule)":
    declined(cGlobalWrite, feUnsupportedOp)
  test "a routine returning it declines (the caller's string may be a temporary)":
    declined(cResult, feUnsupportedOp)

suite "RFC-0016 HRV-64b: finished of a var iterator value (exact since W-40h)":
  test "finished after the last yield (sat, refuted)":
    check pinFind(finVar, tLabel("hit")).status == sxSat
    check pinFind(finVarRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-64b: kept declined by name":
  test "`<` over pointers (STY-03, by design)":
    declined(ptrLt, feUnsupportedOp)
  test "`finished` of a lambda iterator (HRV-64c)":
    declined(finLambda, feUnsupportedOp)
  test "a user `=destroy` that writes a global (HRV-64c)":
    declined(destroyHook, feGlobalRouteUnproved)
  test "a `let` array to a `lent`-result routine (HRV-64c)":
    declined(lentArr, feUnsupportedOp)
  test "`r.s[^1] += v` (HRV-64c)":
    declined(bwAug, feUnsupportedStmtKind)
  test "`r.s[^1]` read (HRV-64c)":
    declined(bwRead, feUnsupportedExprKind)
  test "`cstring(s)` of a local (HRV-64c)":
    declined(cLocal, feUnsupportedOp)

suite "RFC-0016 HRV-64b: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 699
