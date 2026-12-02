## RFC-0016 HRV-64 -- by-value and allocation shapes that declined with a
## known Nim answer, re-verified at walker 613 (the row was harvested at 272).
##
## Fixed (walker 616):
##  * an augmented assignment (`+=`, `-=`, `*=`, `&=`) whose target is a
##    numeric or string location reached through a ref, a ptr, a seq element or
##    a chain of them (`r.x += 2`, `p.x -= 1`, `s[i].x += 1`, `r.s[i] += 1`,
##    `r.f *= 2.0`, `r.st &= "x"`) declined `feUnsupportedStmtKind` ("LHS is
##    not a simple variable"); it is the read, operate and write-back of the
##    simple variable's arm;
##  * `{.bycopy.}` on an object type (`pragma:type/bycopy`, `feUnsupportedOp`)
##    is read: the type is passed by value at any size, the walk's own model,
##    so a by-value formal of one is judged copied whatever it weighs.
## Exact at 613 before this row (stale in the harvest, each probed on c with a
## refuting twin): a by-value copy of a string from a param object's field, a
## seq element or `$n`; `cstring` of a literal with `isNil`, `$`; `newSeqUninit`
## in a variant result; a set, an array and an array of arrays by value;
## a `lent` result; `dec`, `+=` on a local object field, array element and seq
## element; `setLen`, `move` and `new` of a field or element; a constructor
## omitting a `seq[byte]` field.
## Kept declined by name (HRV-64b): `<` over pointers (STY-03), `finished` of a
## lambda iterator or a `var` iterator value, `cstring(s)` of a held string,
## a user `=destroy` that writes a global, a by-value array to a `lent`-result
## routine (its formal's address), `deepCopy` and `shallowCopy` (never: they
## do not compile under orc without `--deepcopy:on`, or at all).
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  Q = object
    x, y: int
  RR = ref object
    x: int
    f: float
    st: string
    n: RR
    s: seq[int]
    q: Q
  TQ = tuple[r: RR, k: int]
  V = object
    case k: bool
    of true: s: seq[int]
    else: z: int
  Pb = object
    a: int
    b: seq[byte]
  Hs = object
    s: string
    q: Q
  Fl = enum fa, fb, fc
  ByC {.bycopy.} = object
    x, b, c, d, e: int
  Rng = ref object
    r: range[0 .. 9]

var gByC: ByC

# ---- augmented assignment through a ref, a ptr, a seq element ----------------
proc aRef(n: int) =
  if n < -100 or n > 100: return
  var r = RR(x: n)
  r.x += 2
  if r.x == 5: symexTarget("hit")
proc aRefRef(n: int) =
  if n < -100 or n > 100: return
  var r = RR(x: n)
  r.x += 2
  if r.x == 6 and n == 3: symexTarget("hit")
proc aRefSub(n: int) =
  if n < -100 or n > 100: return
  var r = RR(n: RR(x: n))
  r.n.x -= 2
  if r.n.x == 1: symexTarget("hit")
proc aRefSubRef(n: int) =
  if n < -100 or n > 100: return
  var r = RR(n: RR(x: n))
  r.n.x -= 2
  if r.n.x == 1 and n == 4: symexTarget("hit")
proc aRefMul(n: int) =
  if n < -100 or n > 100: return
  var r = RR(x: n)
  r.x *= 3
  if r.x == 9: symexTarget("hit")
proc aRefMulRef(n: int) =
  if n < -100 or n > 100: return
  var r = RR(x: n)
  r.x *= 3
  if r.x == 9 and n != 3: symexTarget("hit")
proc aRefFloat(n: int) =
  var r = RR(f: 1.5)
  r.f *= 2.0
  if r.f == 3.0 and n == 1: symexTarget("hit")
proc aRefFloatRef(n: int) =
  var r = RR(f: 1.5)
  r.f *= 2.0
  if r.f == 1.5 and n == 1: symexTarget("hit")
proc aRefStr(n: int) =
  var r = RR(st: "a")
  r.st &= "x"
  if r.st == "ax" and n == 1: symexTarget("hit")
proc aRefStrRef(n: int) =
  var r = RR(st: "a")
  r.st &= "x"
  if r.st == "a" and n == 1: symexTarget("hit")
proc aPtr(n: int) =
  if n < -100 or n > 100: return
  var q = Q(x: n)
  let p = addr q
  p.x += 2
  if q.x == 5: symexTarget("hit")
proc aPtrRef(n: int) =
  if n < -100 or n > 100: return
  var q = Q(x: n)
  let p = addr q
  p.x += 2
  if q.x == 5 and n == 4: symexTarget("hit")
proc aPtrDeref(n: int) =
  if n < -100 or n > 100: return
  var q = Q(y: n)
  let p = addr q
  p[].y -= 2
  if q.y == 1: symexTarget("hit")
proc aPtrDerefRef(n: int) =
  if n < -100 or n > 100: return
  var q = Q(y: n)
  let p = addr q
  p[].y -= 2
  if q.y == 1 and n == 4: symexTarget("hit")
proc aRefSeq(n: int) =
  if n < -100 or n > 100: return
  var r = RR(s: @[n, 1])
  r.s[0] += 2
  if r.s[0] == 5: symexTarget("hit")
proc aRefSeqRef(n: int) =
  if n < -100 or n > 100: return
  var r = RR(s: @[n, 1])
  r.s[0] += 2
  if r.s[0] == 5 and r.s[1] == 2: symexTarget("hit")
proc aSeqObj(n: int) =
  if n < -100 or n > 100: return
  var s = @[Q(x: n)]
  s[0].x += 1
  if s[0].x == 4: symexTarget("hit")
proc aSeqObjRef(n: int) =
  if n < -100 or n > 100: return
  var s = @[Q(x: n)]
  s[0].x += 1
  if s[0].x == 4 and n == 4: symexTarget("hit")
proc aTupRef(n: int) =
  if n < -100 or n > 100: return
  var o: TQ = (r: RR(x: n), k: 0)
  o.r.x += 1
  if o.r.x == 4: symexTarget("hit")
proc aTupRefRef(n: int) =
  if n < -100 or n > 100: return
  var o: TQ = (r: RR(x: n), k: 0)
  o.r.x += 1
  if o.r.x == 4 and n == 4: symexTarget("hit")
proc aOverflow(n: int) =
  var r = RR(x: n)
  r.x += 1
proc aOverflowNo(n: int) =
  var r = RR(x: n)
  r.x += 0
proc aIndex(n: int) =
  var r = RR(s: @[1, 2])
  r.s[n] += 1
proc aIndexNo(n: int) =
  var r = RR(s: @[1, 2])
  r.s[n and 1] += 1
proc aRange(n: int) =
  var r = Rng(r: 1)
  r.r += 2
  if n == 1: symexTarget("hit")

# ---- {.bycopy.} ---------------------------------------------------------------
proc wByC(a: ByC): int =
  gByC.x = 50
  a.x
proc bCopy(n: int) =
  if n == 50: return
  gByC = ByC(x: n)
  let r = wByC(gByC)
  if r == n: symexTarget("hit")
proc bCopyRef(n: int) =
  if n == 50: return
  gByC = ByC(x: n)
  let r = wByC(gByC)
  if r == 50: symexTarget("hit")

# ---- exact at 613, pinned as evidence ----------------------------------------
proc sParam(h: Hs) =
  var u = h.s
  u.add 'x'
  if u.len == h.s.len + 1 and h.q.x == 1: symexTarget("hit")
proc sParamRef(h: Hs) =
  var u = h.s
  u.add 'x'
  if u.len == h.s.len and h.q.x == 1: symexTarget("hit")
proc sElem(s: seq[string]) =
  if s.len > 0:
    var u = s[0]
    u.add 'x'
    if u.len == s[0].len + 1: symexTarget("hit")
proc sElemRef(s: seq[string]) =
  if s.len > 0:
    var u = s[0]
    u.add 'x'
    if u.len == s[0].len: symexTarget("hit")
proc cNil(n: int) =
  let c: cstring = "abc"
  if not c.isNil and $c == "abc" and n == 3: symexTarget("hit")
proc cNilRef(n: int) =
  let c: cstring = "abc"
  if c.isNil and n == 3: symexTarget("hit")
proc mkV(n: int): V =
  var s = newSeqUninit[int](n)
  V(k: true, s: s)
proc vUninit(n: int) =
  if n in 0 .. 3:
    let v = mkV(n)
    if v.k and v.s.len == 2: symexTarget("hit")
proc vUninitRef(n: int) =
  if n in 0 .. 3:
    let v = mkV(n)
    if v.k and v.s.len == 5: symexTarget("hit")
proc setVal(n: int) =
  var a = {fa, fb}
  var b = a
  b.incl fc
  if fc notin a and fc in b and n == 1: symexTarget("hit")
proc setValRef(n: int) =
  var a = {fa, fb}
  var b = a
  b.incl fc
  if fc in a and n == 1: symexTarget("hit")
proc arrVal(n: int) =
  var a: array[2, array[2, int]]
  var b = a
  b[1][1] = n
  if a[1][1] == 0 and b[1][1] == 3: symexTarget("hit")
proc arrValRef(n: int) =
  var a: array[2, array[2, int]]
  var b = a
  b[1][1] = n
  if a[1][1] == 3: symexTarget("hit")
proc firstL(s: seq[int]): lent int = s[0]
proc lentRes(n: int) =
  let s = @[n, 2]
  if firstL(s) == 4: symexTarget("hit")
proc lentResRef(n: int) =
  let s = @[n, 2]
  if firstL(s) == 4 and n == 5: symexTarget("hit")
proc decInc(n: int) =
  if n < -100 or n > 100: return
  var a = [n, 2]
  dec a[0]
  var q = Q(x: n)
  dec q.x, 2
  q.y += 3
  if a[0] == 4 and q.x == 3 and q.y == 3: symexTarget("hit")
proc decIncRef(n: int) =
  if n < -100 or n > 100: return
  var a = [n, 2]
  dec a[0]
  if a[0] == n: symexTarget("hit")
proc setLenTgt(n: int) =
  var r = RR(s: @[1, 2, 3])
  r.s.setLen(1)
  if r.s.len == 1 and n == 1: symexTarget("hit")
proc setLenTgtRef(n: int) =
  var r = RR(s: @[1, 2, 3])
  r.s.setLen(1)
  if r.s.len == 3 and n == 1: symexTarget("hit")
proc moveTgt(n: int) =
  var r = RR(s: @[n])
  let m = move(r.s)
  if r.s.len == 0 and m.len == 1: symexTarget("hit")
proc moveTgtRef(n: int) =
  var r = RR(s: @[n])
  let m = move(r.s)
  if r.s.len == 1: symexTarget("hit")
proc newTgt(n: int) =
  var w = (a: RR(), b: 1)
  new(w.a)
  w.a.x = n
  if w.a.x == 3: symexTarget("hit")
proc newTgtRef(n: int) =
  var w = (a: RR(x: 7), b: 1)
  new(w.a)
  if w.a.x == 7: symexTarget("hit")
proc ctorOmit(n: int) =
  let p = Pb(a: n)
  if p.b.len == 0 and p.a == 3: symexTarget("hit")
proc ctorOmitRef(n: int) =
  let p = Pb(a: n)
  if p.b.len == 1: symexTarget("hit")

# ---- kept declined, by name ---------------------------------------------------
proc ptrLt(n: int) =
  var a, b: int
  if cast[pointer](addr a) < cast[pointer](addr b) or n == 1:
    symexTarget("hit")
proc finLambda(n: int) =
  let it = iterator (): int {.closure.} =
    yield 1
  discard it()
  if finished(it) and n == 3: symexTarget("hit")
iterator gen(): int {.closure.} =
  yield 1
proc finVar(n: int) =
  var c = gen
  discard c()
  if finished(c) and n == 3: symexTarget("hit")
proc cstrHeld(s: string) =
  let c = cstring(s)
  if $c == "ab" and s.len == 2: symexTarget("hit")
type Dh = object
  a: int
var dcount = 0
proc `=destroy`(d: var Dh) = inc dcount
proc destroyHook(n: int) =
  dcount = 0
  block:
    var d = Dh(a: n)
  if dcount == 1 and n == 3: symexTarget("hit")

suite "RFC-0016 HRV-64: augmented assignment through a ref, ptr or element":
  test "ref field `+=` (sat)":
    check pinFind(aRef, tLabel("hit")).status == sxSat
  test "ref field `+=` (refuted)":
    check pinFind(aRefRef, tLabel("hit")).status == sxUnsat
  test "nested ref field `-=` (sat)":
    check pinFind(aRefSub, tLabel("hit")).status == sxSat
  test "nested ref field `-=` (refuted by its guard)":
    check pinFind(aRefSubRef, tLabel("hit")).status == sxUnsat
  test "ref field `*=` (sat)":
    check pinFind(aRefMul, tLabel("hit")).status == sxSat
  test "ref field `*=` (refuted)":
    check pinFind(aRefMulRef, tLabel("hit")).status == sxUnsat
  test "ref float field `*=` (sat)":
    check pinFind(aRefFloat, tLabel("hit")).status == sxSat
  test "ref float field `*=` (refuted)":
    check pinFind(aRefFloatRef, tLabel("hit")).status == sxUnsat
  test "ref string field `&=` (sat)":
    check pinFind(aRefStr, tLabel("hit")).status == sxSat
  test "ref string field `&=` (refuted)":
    check pinFind(aRefStrRef, tLabel("hit")).status == sxUnsat
  test "ptr field `+=` (sat)":
    check pinFind(aPtr, tLabel("hit")).status == sxSat
  test "ptr field `+=` (refuted by its guard)":
    check pinFind(aPtrRef, tLabel("hit")).status == sxUnsat
  test "ptr deref field `-=` (sat)":
    check pinFind(aPtrDeref, tLabel("hit")).status == sxSat
  test "ptr deref field `-=` (refuted by its guard)":
    check pinFind(aPtrDerefRef, tLabel("hit")).status == sxUnsat
  test "seq element of a ref field `+=` (sat)":
    check pinFind(aRefSeq, tLabel("hit")).status == sxSat
  test "seq element of a ref field `+=` (refuted)":
    check pinFind(aRefSeqRef, tLabel("hit")).status == sxUnsat
  test "field of a seq element `+=` (sat)":
    check pinFind(aSeqObj, tLabel("hit")).status == sxSat
  test "field of a seq element `+=` (refuted by its guard)":
    check pinFind(aSeqObjRef, tLabel("hit")).status == sxUnsat
  test "ref in a tuple `+=` (sat)":
    check pinFind(aTupRef, tLabel("hit")).status == sxSat
  test "ref in a tuple `+=` (refuted by its guard)":
    check pinFind(aTupRefRef, tLabel("hit")).status == sxUnsat
  test "overflow through a ref field raises (sat)":
    check pinFind(aOverflow, tRaisedExn("OverflowDefect")).status == sxRaised
  test "adding zero through a ref field does not overflow (refuted)":
    check pinFind(aOverflowNo, tRaisedExn("OverflowDefect")).status == sxUnsat
  test "an index out of range raises through a ref field (sat)":
    check pinFind(aIndex, tRaisedExn("IndexDefect")).status == sxRaised
  test "a masked index does not raise (refuted)":
    check pinFind(aIndexNo, tRaisedExn("IndexDefect")).status == sxUnsat
  test "a range-typed ref field stays declined (no range fork)":
    let r = symexFind(aRange, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedStmtKind)

suite "RFC-0016 HRV-64: {.bycopy.}":
  test "a bycopy object passed by value is a copy (sat)":
    check pinFind(bCopy, tLabel("hit")).status == sxSat
  test "a callee's write to the global does not show in the formal (refuted)":
    check pinFind(bCopyRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-64: exact before this row, pinned":
  test "string copy from a param object's field (sat, refuted)":
    check pinFind(sParam, tLabel("hit")).status == sxSat
    check pinFind(sParamRef, tLabel("hit")).status == sxUnsat
  test "string copy from a seq element (sat, refuted)":
    check pinFind(sElem, tLabel("hit")).status == sxSat
    check pinFind(sElemRef, tLabel("hit")).status == sxUnsat
  test "cstring of a literal: isNil and $ (sat, refuted)":
    check pinFind(cNil, tLabel("hit")).status == sxSat
    check pinFind(cNilRef, tLabel("hit")).status == sxUnsat
  test "newSeqUninit in a variant result (sat, refuted)":
    check pinFind(vUninit, tLabel("hit")).status == sxSat
    check pinFind(vUninitRef, tLabel("hit")).status == sxUnsat
  test "a set by value (sat, refuted)":
    check pinFind(setVal, tLabel("hit")).status == sxSat
    check pinFind(setValRef, tLabel("hit")).status == sxUnsat
  test "an array of arrays by value (sat, refuted)":
    check pinFind(arrVal, tLabel("hit")).status == sxSat
    check pinFind(arrValRef, tLabel("hit")).status == sxUnsat
  test "a lent result (sat, refuted)":
    check pinFind(lentRes, tLabel("hit")).status == sxSat
    check pinFind(lentResRef, tLabel("hit")).status == sxUnsat
  test "dec and += on a local's elements (sat, refuted)":
    check pinFind(decInc, tLabel("hit")).status == sxSat
    check pinFind(decIncRef, tLabel("hit")).status == sxUnsat
  test "setLen of a ref field (sat, refuted)":
    check pinFind(setLenTgt, tLabel("hit")).status == sxSat
    check pinFind(setLenTgtRef, tLabel("hit")).status == sxUnsat
  test "move of a ref field (sat, refuted)":
    check pinFind(moveTgt, tLabel("hit")).status == sxSat
    check pinFind(moveTgtRef, tLabel("hit")).status == sxUnsat
  test "new of a tuple's ref field (sat, refuted)":
    check pinFind(newTgt, tLabel("hit")).status == sxSat
    check pinFind(newTgtRef, tLabel("hit")).status == sxUnsat
  test "a constructor omitting a seq[byte] field (sat, refuted)":
    check pinFind(ctorOmit, tLabel("hit")).status == sxSat
    check pinFind(ctorOmitRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-64: kept declined by name (HRV-64b)":
  test "`<` over pointers":
    block:
      let r = symexFind(ptrLt, tLabel("hit"))
      check r.status == sxUnknown
      check r.errors.named(feUnsupportedOp)
  test "`finished` of a lambda iterator":
    block:
      let r = symexFind(finLambda, tLabel("hit"))
      check r.status == sxUnknown
      check r.errors.named(feUnsupportedOp)
  test "`finished` of a `var` iterator value":
    block:
      let r = symexFind(finVar, tLabel("hit"))
      check r.status == sxUnknown
      check r.errors.named(feUnsupportedStmtKind)
  test "`cstring(s)` of a held string":
    block:
      let r = symexFind(cstrHeld, tLabel("hit"))
      check r.status == sxUnknown
      check r.errors.named(feUnsupportedOp)
  test "a user `=destroy` that writes a global":
    block:
      let r = symexFind(destroyHook, tLabel("hit"))
      check r.status == sxUnknown
      check r.errors.named(feGlobalRouteUnproved)

suite "RFC-0016 HRV-64: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 616
