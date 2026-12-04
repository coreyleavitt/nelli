## RFC-0016 HRV-64c -- the by-value declines HRV-64b kept by name, each
## measured natively (Nim 2.2.10, c and cpp, identical) first.
##
## Fixed (walker 741, placeholder):
##  * system's `s[^k]` on a seq or a string: a local, a field through a ref
##    or a value object, a `let` seq, a `let b = ^1` read back, a symbolic
##    `k`. Read (`[]`), stored (`[]=`, a routine whose body the walk
##    declined) and updated (`op=` through the `var` `[]`). Probed: `s[^1]`
##    is the last element; `s[^0]`, a `k` past the length, a negative `k`
##    and any `k` of an empty seq raise `IndexDefect`; `s[^low(int)]`
##    raises `OverflowDefect` (`len - int(k)` is checked); `r.s[^1] = 9`,
##    `r.s[^1] += 2`, `r.s[^2] *= 5`, `o.s[^1] -= 1`, `r.t[^1] = 'z'`;
##  * a `let` array handed to a routine whose only address of the formal is
##    its `lent` result (`proc firstA(a: array[2, int]): lent int = a[0]`):
##    probed `firstA(a)` with `let a = [n, 2]` is `n`. It declined as
##    possibly constant data (S8ch); nothing writes through that address.
## Kept declined by name (HRV-64d): `finished` of a lambda iterator, a user
## `=destroy` that writes a global, `cstring(s)` of a local, `a[^k]` of an
## array, `inc s[^k]` and `swap(s[^k], ..)`, a `const` array to a `lent`
## routine, a store by `^k` whose value calls a routine.
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  RS = ref object
    s: seq[int]
    t: string
    a: array[3, int]
  OS = object
    s: seq[int]

# ---- s[^k]: read -------------------------------------------------------------
proc bwRead(n: int) =
  var r = RS(s: @[1, n])
  if r.s[^1] == 5: symexTarget("hit")
proc bwReadRef(n: int) =
  var r = RS(s: @[1, n])
  if r.s[^1] == 5 and n != 5: symexTarget("hit")
proc bwReadVal(n: int) =
  if n < -100 or n > 100: return   # the sum stays in range
  var o = OS(s: @[1, n])
  if o.s[^2] + o.s[^1] == 5: symexTarget("hit")
proc bwReadValRef(n: int) =
  if n < -100 or n > 100: return   # the sum stays in range
  var o = OS(s: @[1, n])
  if o.s[^2] + o.s[^1] == 5 and n != 4: symexTarget("hit")
proc locRead(n: int) =
  let s = @[1, 2, n]
  if s[^1] == 5: symexTarget("hit")
proc locReadRef(n: int) =
  let s = @[1, 2, n]
  if s[^1] == 5 and s[2] != 5: symexTarget("hit")
proc heldBack(n: int) =
  let s = @[1, 2, n]
  let b = ^1
  if s[b] == 5: symexTarget("hit")
proc heldBackRef(n: int) =
  let s = @[1, 2, n]
  let b = ^1
  if s[b] == 5 and n != 5: symexTarget("hit")
proc symK(n: int) =
  if n < 1 or n > 3: return
  var r = RS(s: @[1, 2, 3])
  if r.s[^n] == 2: symexTarget("hit")
proc symKRef(n: int) =
  if n < 1 or n > 3: return
  var r = RS(s: @[1, 2, 3])
  if r.s[^n] == 2 and n != 2: symexTarget("hit")
proc strRead(n: int) =
  var r = RS(t: "ab")
  if r.t[^1] == 'b' and n == 1: symexTarget("hit")
proc strReadRef(n: int) =
  var r = RS(t: "ab")
  if r.t[^1] == 'a' and n == 1: symexTarget("hit")
proc varFormal(s: var seq[int]; n: int) =
  if s.len == 2 and s[^2] == n and n == 7: symexTarget("hit")
proc viaVar(n: int) =
  var s = @[n, 1]
  varFormal(s, n)
proc viaVarRef(n: int) =
  var s = @[1, n]
  varFormal(s, n)

# ---- s[^k]: defects ----------------------------------------------------------
proc emptyRead(n: int) =
  var r = RS()
  if r.s[^1] == n: symexTarget("hit")
proc kZero(n: int) =
  var s = @[1, n]
  if s[^0] == 5: symexTarget("hit")
proc kPast(n: int) =
  if n < 0 or n > 2: return
  var s = @[1, 2]
  if s[^n] == 1: symexTarget("hit")
proc kPastNo(n: int) =
  if n < 1 or n > 2: return
  var s = @[1, 2]
  if s[^n] == 1: symexTarget("hit")
proc kOvf(n: int) =
  if n > low(int) + 1: return     # only `2 - n` overflowing, no IndexDefect
  var r = RS(s: @[1, 2])
  if r.s[^n] == 2: symexTarget("hit")
proc kOvfNo(n: int) =
  if n < 1 or n > 2: return
  var r = RS(s: @[1, 2])
  if r.s[^n] == 2: symexTarget("hit")

# ---- s[^k] = v ----------------------------------------------------------------
proc bwAsgn(n: int) =
  var r = RS(s: @[1, 2])
  r.s[^1] = n
  if r.s[1] == 5: symexTarget("hit")
proc bwAsgnRef(n: int) =
  var r = RS(s: @[1, 2])
  r.s[^1] = n
  if r.s[0] == 5: symexTarget("hit")
proc locAsgn(n: int) =
  var s = @[1, 2, 3]
  s[^2] = n
  if s == @[1, 9, 3]: symexTarget("hit")
proc locAsgnRef(n: int) =
  var s = @[1, 2, 3]
  s[^2] = n
  if s == @[1, 2, 9] and n == 9: symexTarget("hit")
proc strAsgn(n: int) =
  var r = RS(t: "ab")
  r.t[^1] = 'z'
  if r.t == "az" and n == 1: symexTarget("hit")
proc strAsgnRef(n: int) =
  var r = RS(t: "ab")
  r.t[^1] = 'z'
  if r.t == "zb" and n == 1: symexTarget("hit")
proc emptyAsgn(n: int) =
  var r = RS()
  r.s[^1] = n

# ---- s[^k] op= y ---------------------------------------------------------------
proc bwAug(n: int) =
  if n < -100 or n > 100: return
  var r = RS(s: @[1, n])
  r.s[^1] += 2
  if r.s[1] == 5: symexTarget("hit")
proc bwAugRef(n: int) =
  if n < -100 or n > 100: return
  var r = RS(s: @[1, n])
  r.s[^1] += 2
  if r.s[1] == 5 and n != 3: symexTarget("hit")
proc mulAug(n: int) =
  if n < -100 or n > 100: return
  var r = RS(s: @[n, 3])
  r.s[^2] *= 5
  if r.s[0] == 10: symexTarget("hit")
proc mulAugRef(n: int) =
  if n < -100 or n > 100: return
  var r = RS(s: @[n, 3])
  r.s[^2] *= 5
  if r.s[0] == 10 and n != 2: symexTarget("hit")
proc valAug(n: int) =
  if n < -100 or n > 100: return
  var o = OS(s: @[1, n])
  o.s[^1] -= 2
  if o.s[1] == 5: symexTarget("hit")
proc valAugRef(n: int) =
  if n < -100 or n > 100: return
  var o = OS(s: @[1, n])
  o.s[^1] -= 2
  if o.s[0] == 5: symexTarget("hit")
proc emptyAug(n: int) =
  var r = RS()
  r.s[^1] += n
proc augOvf(n: int) =
  var r = RS(s: @[1, n])
  r.s[^1] += 1
proc augOvfNo(n: int) =
  if n > 100: return
  var r = RS(s: @[1, n])
  r.s[^1] += 1

# ---- a `let` array to a `lent`-result routine --------------------------------
proc firstA(a: array[2, int]): lent int = a[0]
proc secondA(a: array[2, int]): lent int = a[1]
proc lentArr(n: int) =
  let a = [n, 2]
  if firstA(a) == 4: symexTarget("hit")
proc lentArrRef(n: int) =
  let a = [n, 2]
  if firstA(a) == 4 and n != 4: symexTarget("hit")
proc lentTwo(n: int) =
  if n < -100 or n > 100: return   # the sum stays in range
  let a = [1, n]
  let b = [n, 7]
  if secondA(a) + firstA(b) == 10: symexTarget("hit")
proc lentTwoRef(n: int) =
  if n < -100 or n > 100: return   # the sum stays in range
  let a = [1, n]
  let b = [n, 7]
  if secondA(a) + firstA(b) == 10 and n != 5: symexTarget("hit")

# ---- kept declined, by name (HRV-64d) ----------------------------------------
proc finLambda(n: int) =
  let it = iterator (): int {.closure.} =
    yield 1
  discard it()
  if finished(it) and n == 3: symexTarget("hit")
type Dh = object
  a: int
var dcount = 0
proc `=destroy`(d: var Dh) = inc dcount
proc destroyHook(n: int) =
  dcount = 0
  block:
    var d = Dh(a: n)
  if dcount == 1 and n == 3: symexTarget("hit")
proc cLocal(n: int) =
  let s = "a" & '\0' & "b"
  let c = cstring(s)
  if $c == "a" and n == 1: symexTarget("hit")
proc arrBack(n: int) =
  var r = RS(a: [1, 2, n])
  if r.a[^1] == 5: symexTarget("hit")
proc incBack(n: int) =
  var s = @[1, 2, n]
  inc s[^1]
  if s[2] == 5: symexTarget("hit")
const cArr = [4, 2]
proc lentConst(n: int) =
  if firstA(cArr) == n: symexTarget("hit")
proc bump(x: var int): int =
  inc x
  x
proc asgnCall(n: int) =
  var s = @[1, 2]
  var k = n
  s[^1] = bump(k)
  if s[1] == 5: symexTarget("hit")

template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = symexFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

template raisesExn(f: untyped; exn: string) =
  block:
    let r = pinFind(f, tRaisedExn(exn))
    check r.status == sxRaised
    check r.raisedTypeId.endsWith(exn)

suite "RFC-0016 HRV-64c: s[^k] read":
  test "through a ref field (sat, refuted)":
    check pinFind(bwRead, tLabel("hit")).status == sxSat
    check pinFind(bwReadRef, tLabel("hit")).status == sxUnsat
  test "through a value field, `^2` and `^1` (sat, refuted)":
    check pinFind(bwReadVal, tLabel("hit")).status == sxSat
    check pinFind(bwReadValRef, tLabel("hit")).status == sxUnsat
  test "of a `let` seq (sat, refuted)":
    check pinFind(locRead, tLabel("hit")).status == sxSat
    check pinFind(locReadRef, tLabel("hit")).status == sxUnsat
  test "by a held `let b = ^1` (sat, refuted)":
    check pinFind(heldBack, tLabel("hit")).status == sxSat
    check pinFind(heldBackRef, tLabel("hit")).status == sxUnsat
  test "a symbolic `k` (sat, refuted)":
    check pinFind(symK, tLabel("hit")).status == sxSat
    check pinFind(symKRef, tLabel("hit")).status == sxUnsat
  test "a string's byte (sat, refuted)":
    check pinFind(strRead, tLabel("hit")).status == sxSat
    check pinFind(strReadRef, tLabel("hit")).status == sxUnsat
  test "of a `var` formal (sat, refuted)":
    check pinFind(viaVar, tLabel("hit")).status == sxSat
    check pinFind(viaVarRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-64c: s[^k] defects":
  test "an empty seq raises IndexDefect":
    raisesExn(emptyRead, "IndexDefect")
  test "`^0` raises IndexDefect":
    raisesExn(kZero, "IndexDefect")
  test "a `k` past the length raises IndexDefect (sat, refuted)":
    raisesExn(kPast, "IndexDefect")
    check pinFind(kPastNo, tRaisedExn("IndexDefect")).status == sxUnsat
  test "`len - k` overflowing raises OverflowDefect (sat, refuted)":
    raisesExn(kOvf, "OverflowDefect")
    check pinFind(kOvfNo, tRaisedExn("OverflowDefect")).status == sxUnsat

suite "RFC-0016 HRV-64c: s[^k] = v":
  test "through a ref field (sat, refuted)":
    check pinFind(bwAsgn, tLabel("hit")).status == sxSat
    check pinFind(bwAsgnRef, tLabel("hit")).status == sxUnsat
  test "a local seq, `^2` (sat, refuted)":
    check pinFind(locAsgn, tLabel("hit")).status == sxSat
    check pinFind(locAsgnRef, tLabel("hit")).status == sxUnsat
  test "a string field's byte (sat, refuted)":
    check pinFind(strAsgn, tLabel("hit")).status == sxSat
    check pinFind(strAsgnRef, tLabel("hit")).status == sxUnsat
  test "an empty seq raises IndexDefect":
    raisesExn(emptyAsgn, "IndexDefect")

suite "RFC-0016 HRV-64c: s[^k] op= y":
  test "`+=` through a ref field (sat, refuted)":
    check pinFind(bwAug, tLabel("hit")).status == sxSat
    check pinFind(bwAugRef, tLabel("hit")).status == sxUnsat
  test "`*=` at `^2` (sat, refuted)":
    check pinFind(mulAug, tLabel("hit")).status == sxSat
    check pinFind(mulAugRef, tLabel("hit")).status == sxUnsat
  test "`-=` through a value field (sat, refuted)":
    check pinFind(valAug, tLabel("hit")).status == sxSat
    check pinFind(valAugRef, tLabel("hit")).status == sxUnsat
  test "an empty seq raises IndexDefect":
    raisesExn(emptyAug, "IndexDefect")
  test "`+=` past high(int) raises OverflowDefect (sat, refuted)":
    raisesExn(augOvf, "OverflowDefect")
    check pinFind(augOvfNo, tRaisedExn("OverflowDefect")).status == sxUnsat

suite "RFC-0016 HRV-64c: a `let` array to a `lent`-result routine":
  test "the first element (sat, refuted)":
    check pinFind(lentArr, tLabel("hit")).status == sxSat
    check pinFind(lentArrRef, tLabel("hit")).status == sxUnsat
  test "two calls, two arrays (sat, refuted)":
    check pinFind(lentTwo, tLabel("hit")).status == sxSat
    check pinFind(lentTwoRef, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-64c: kept declined by name (HRV-64d)":
  test "`finished` of a lambda iterator":
    declined(finLambda, feUnsupportedOp)
  test "a user `=destroy` that writes a global":
    declined(destroyHook, feGlobalRouteUnproved)
  test "`cstring(s)` of a local":
    declined(cLocal, feUnsupportedOp)
  test "`a[^k]` of an array":
    declined(arrBack, feUnadmitted)
  test "`inc s[^k]`":
    declined(incBack, feUnsupportedOp)
  test "a `const` array to a `lent` routine":
    declined(lentConst, feUnsupportedOp)
  test "`s[^k] = v` whose value calls a routine":
    declined(asgnCall, feUnsupportedOp)

suite "RFC-0016 HRV-64c: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 741
