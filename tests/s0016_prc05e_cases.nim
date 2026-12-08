## RFC-0016 PRC-05e. The cases `tsymex_0016_prc05e_orc` and
## `tsymex_0016_prc05e_arc` pin, one file per memory manager (each with its
## `.nim.cfg`), so no test branches on the build. Included, never compiled
## alone.
##
## `let c = s` over a by-value formal `s` while a pointer or a ref the callee
## also gets writes the actual. Under orc and arc the formal is the caller's
## seq header, its payload shared, and cursor inference (Nim 2.2.10
## `compiler/varpartitions.nim` `deps` l. 675) lets `c` borrow from a formal:
## `c` reads the payload the pointer writes. Measured natively (c and cpp;
## orc and arc, each at default, `-d:release`, `-d:danger`): an element write
## through `p[]` or `r.s` is read through `c` (9); a small final object with
## no managed memory is a copy at the call (1); a whole assignment, an `add`
## or a string write through the pointer reads freed or copy-on-write memory
## (no model: declined).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05e")

type
  R = ref object
    s: seq[int]
  Sm = object
    a, b: int
  H = object
    s: seq[int]

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 9: return

# 1. A pointer reaches the actual: the element write is read through `c`.
proc lfPtr(s: seq[int]; p: ptr seq[int]) =
  let c = s
  p[][0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc ptrElem(n: int) =
  guardN()
  var s = @[n]
  lfPtr(s, addr s)

# 1h. The formal is an object holding the seq (copied header, shared payload).
proc lfHolder(h: H; p: ptr H) =
  let c = h.s
  p[].s[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc ptrHolder(n: int) =
  guardN()
  var h = H(s: @[n])
  lfHolder(h, addr h)

# 2. A ref reaches the actual: the actual is a field of the ref object.
proc lfRef(s: seq[int]; r: R) =
  let c = s
  r.s[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc refElem(n: int) =
  guardN()
  let r = R(s: @[n])
  lfRef(r.s, r)

# 3. A small final object is a copy at the call: the pointer write is unseen.
proc lfSmall(o: Sm; p: ptr Sm) =
  let c = o
  p[].a = 9
  if c.a == 9: symexTarget("new")
  if c.a != 9: symexTarget("old")
proc smallObj(n: int) =
  guardN()
  var o = Sm(a: n, b: 2)
  lfSmall(o, addr o)

# 4. No pointer or ref reaches the actual: a copy and a cursor agree.
proc lfPlain(s: seq[int]) =
  var other = @[0]
  let c = s
  other[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc plainFormal(n: int) =
  guardN()
  var s = @[n]
  lfPlain(s)

# Declined by name: a whole assignment or an `add` through the pointer frees
# or moves the payload `c` still reads; a string's payload may be a literal
# the write copies first.
proc lfWhole(s: seq[int]; p: ptr seq[int]) =
  let c = s
  p[] = @[9]
  if c[0] == 9: symexTarget("new")
proc ptrWhole(n: int) =
  guardN()
  var s = @[n]
  lfWhole(s, addr s)
proc lfAdd(s: seq[int]; p: ptr seq[int]) =
  let c = s
  p[].add 9
  if c.len == 2: symexTarget("new")
proc ptrAdd(n: int) =
  guardN()
  var s = @[n]
  lfAdd(s, addr s)
proc lfRefWhole(s: seq[int]; r: R) =
  let c = s
  r.s = @[9]
  if c[0] == 9: symexTarget("new")
proc refWhole(n: int) =
  guardN()
  let r = R(s: @[n])
  lfRefWhole(r.s, r)
proc lfStr(s: string; p: ptr string) =
  let c = s
  p[][0] = 'z'
  if c[0] == 'z': symexTarget("new")
proc ptrStr(n: int) =
  guardN()
  var s = "a" & $n
  lfStr(s, addr s)

# PRC-05e-b. The callee calls a user routine, or writes a non-local the
# location cannot be. Measured natively (c and cpp; orc and arc, each at
# default, `-d:release`, `-d:danger`; all twelve identical): each reads 9.
type Q = ref object
  f: int
  s: seq[int]
var gbI: int
var gbS = @[0]
proc bPure(a: int): int = a + 1
proc bSetElem(q: ptr seq[int]; v: int) = q[][0] = v
proc bSetElemR(q: R; v: int) = q.s[0] = v
proc bWholeP(q: ptr seq[int]) = q[] = @[9]
proc bBumpG() = gbI = 7

# 5. A user routine that reaches nothing of the location.
proc lfPure(s: seq[int]; p: ptr seq[int]) =
  let c = s
  p[][0] = bPure(8)
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc pureCall(n: int) =
  guardN()
  var s = @[n]
  lfPure(s, addr s)

# 6. The pointer handed on to a routine that writes an element through it.
proc lfTrans(s: seq[int]; p: ptr seq[int]) =
  let c = s
  bSetElem(p, 9)
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc transPtr(n: int) =
  guardN()
  var s = @[n]
  lfTrans(s, addr s)

# 6r. The ref handed on to such a routine.
proc lfTransR(s: seq[int]; r: R) =
  let c = s
  bSetElemR(r, 9)
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc transRef(n: int) =
  guardN()
  let r = R(s: @[n])
  lfTransR(r.s, r)

# 7. A routine writing a global, and the callee writing globals itself.
proc lfCallG(s: seq[int]; p: ptr seq[int]) =
  let c = s
  bBumpG()
  p[][0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc callGlobal(n: int) =
  guardN()
  var s = @[n]
  lfCallG(s, addr s)
proc lfWriteG(s: seq[int]; p: ptr seq[int]) =
  let c = s
  gbI = 3
  gbS = @[4]
  p[][0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc writeGlobal(n: int) =
  guardN()
  var s = @[n]
  lfWriteG(s, addr s)

# 8. A `var` formal whose actual is another root.
proc lfVarO(s: seq[int]; p: ptr seq[int]; v: var seq[int]) =
  let c = s
  v[0] = 5
  p[][0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc varOther(n: int) =
  guardN()
  var s = @[n]
  var o = @[1]
  lfVarO(s, addr s, o)

# 9. A ref of another type written beside the ref that reaches the actual.
proc lfRefO(s: seq[int]; r: R; q: Q) =
  let c = s
  q.f = 5
  q.s[0] = 5
  r.s[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc refOther(n: int) =
  guardN()
  let r = R(s: @[n])
  let q = Q(s: @[1])
  lfRefO(r.s, r, q)

# Declined by name: a routine assigning the whole seq through the pointer it
# is handed (the formal's payload is freed: natively 1), and a `var` formal
# whose actual is the same root (natively 9; not proved apart).
proc lfTransW(s: seq[int]; p: ptr seq[int]) =
  let c = s
  bWholeP(p)
  if c[0] == 9: symexTarget("new")
proc transWhole(n: int) =
  guardN()
  var s = @[n]
  lfTransW(s, addr s)
proc lfVarS(s: seq[int]; p: ptr seq[int]; v: var seq[int]) =
  let c = s
  v[0] = 9
  p[][0] = 9
  if c[0] == 9: symexTarget("new")
proc varSame(n: int) =
  guardN()
  var s = @[n]
  lfVarS(s, addr s, s)

# 10. The same ref passed twice: the second formal reaches the actual too,
# and the write through it is the element write (natively 9).
proc lfRefS(s: seq[int]; r: R; q: R) =
  let c = s
  q.s[0] = 9
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc refSame(n: int) =
  guardN()
  let r = R(s: @[n])
  lfRefS(r.s, r, r)

# 11. A call through a proc value while the ref is held (RFC-0016 PRC-05e-c,
# this row): the routine the value names is not scanned, so the call is not
# specialised and declines. Measured natively (c and cpp; orc and arc, each
# at default, `-d:release`, `-d:danger`; n over -3, 0, 1, 3, 7, 49, 51, 99):
# a whole assignment in the routine leaves `c` on the payload the ref held
# (9, "new"), which the location spelling would read as 5; an element write
# there is read through `c` (5, "old").
proc lfRefCb(s: seq[int]; r: R; cb: proc ()) =
  let c = s
  r.s[0] = 9
  cb()
  if c[0] == 9: symexTarget("new")
  if c[0] != 9: symexTarget("old")
proc refCbWhole(n: int) =
  guardN()
  let r = R(s: @[n])
  lfRefCb(r.s, r, proc () = r.s = @[5])
var gRc: R
proc wrRcW() = gRc.s = @[5]
proc wrRcE() = gRc.s[0] = 5
proc refCbTopWhole(n: int) =
  guardN()
  gRc = R(s: @[n])
  let r = gRc
  lfRefCb(r.s, r, wrRcW)
proc refCbElem(n: int) =
  guardN()
  let r = R(s: @[n])
  lfRefCb(r.s, r, proc () = r.s[0] = 5)
proc refCbTopElem(n: int) =
  guardN()
  gRc = R(s: @[n])
  let r = gRc
  lfRefCb(r.s, r, wrRcE)

template twinsNew(p: untyped) =
  check pinFind(p, tLabel("new")).status == sxSat
  check pinFind(p, tLabel("old")).status == sxUnsat

template twinsOld(p: untyped) =
  check pinFind(p, tLabel("old")).status == sxSat
  check pinFind(p, tLabel("new")).status == sxUnsat

proc prc05eSuite*(mmName: string) =
  suite "PRC-05e: a `let` over a by-value formal a pointer writes (" & mmName & ")":
    test "walker version floor":
      check parseInt(symexWalkerVersion) >= 742
    test "a pointer reaches the actual: `c` reads the element write":
      twinsNew(ptrElem)
      twinsNew(ptrHolder)
    test "a ref reaches the actual":
      twinsNew(refElem)
    test "a small final object is a copy at the call":
      twinsOld(smallObj)
    test "no pointer or ref reaches the actual":
      twinsOld(plainFormal)
    test "a whole assignment, an add or a string write: declined by name":
      pinDecline(ptrWhole, declKey, feUnsupportedOp, needle = "memory")
      pinDecline(ptrAdd, declKey, feUnsupportedOp, needle = "memory")
      pinDecline(ptrStr, declKey, feUnsupportedOp, needle = "memory")
      pinDecline(refWhole, declKey, feUnsupportedOp, needle = "memory")
    test "PRC-05e-b: walker version floor":
      check parseInt(symexWalkerVersion) >= 747
    test "PRC-05e-b: a user routine the location is beyond":
      twinsNew(pureCall)
      twinsNew(callGlobal)
    test "PRC-05e-b: the pointer or ref handed on to an element write":
      twinsNew(transPtr)
      twinsNew(transRef)
    test "PRC-05e-b: a non-local the location cannot be":
      twinsNew(writeGlobal)
      twinsNew(varOther)
      twinsNew(refOther)
      twinsNew(refSame)
    test "PRC-05e-b: a handed-on whole assignment, a same-root `var`: declined":
      pinDecline(transWhole, declKey, feUnsupportedOp, needle = "memory")
      pinDecline(varSame, declKey, feUnsupportedOp, needle = "memory")
    test "PRC-05e-c: a call through a proc value: declined":
      pinDecline(refCbWhole, declKey, feUnsupportedOp, target = tLabel("new"))
      pinDecline(refCbWhole, declKey, feUnsupportedOp, target = tLabel("old"))
      pinDecline(refCbTopWhole, declKey, feUnsupportedOp, target = tLabel("new"))
      pinDecline(refCbTopWhole, declKey, feUnsupportedOp, target = tLabel("old"))
      pinDecline(refCbElem, declKey, feUnsupportedOp, target = tLabel("new"))
      pinDecline(refCbElem, declKey, feUnsupportedOp, target = tLabel("old"))
      pinDecline(refCbTopElem, declKey, feUnsupportedOp, target = tLabel("new"))
      pinDecline(refCbTopElem, declKey, feUnsupportedOp, target = tLabel("old"))
