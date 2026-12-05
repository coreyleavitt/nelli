## RFC-0016 PRC-05c: a by-value seq actual the callee reaches by NAME and
## writes elements of (`wrG(gsq)` with `gsq[0] = 99; s[0]`).
##
## Native (probed: refc, orc and arc, c and cpp): a seq passed by value is its
## header, the payload shared, so the formal reads the element the name wrote.
## The callee is specialised with the formal spelled as the global
## (`globalAliasBinds`). A callee that writes the seq whole, adds, or sets its
## length keeps the decline by design (the formal keeps the old header, its
## payload possibly freed under orc). PRC-05c-b: an array and an object the
## code generator passes by address take the same specialisation; a small
## final object is a copy; an object holding a seq and a string stay declined.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05_cg")

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7: return

var gsq: seq[int]

proc wrG(s: seq[int]): int =
  gsq[0] = 99
  s[0]
proc cgBy(n: int) =
  guardN()
  gsq = @[n]
  if wrG(gsq) == 99: symexTarget("hit")
proc cgByNot(n: int) =
  guardN()
  gsq = @[n]
  if wrG(gsq) == n: symexTarget("hit")

proc wrI(s: seq[int]; i: int): int =
  gsq[i] = 7
  s[i] + s[0]
proc cgIdx(n: int) =
  guardN()
  gsq = @[n, n]
  if wrI(gsq, 1) == 7 + n: symexTarget("hit")
proc cgIdxNot(n: int) =
  guardN()
  gsq = @[n, n]
  if wrI(gsq, 1) == 7 + 7: symexTarget("hit")

proc readThenWrite(s: seq[int]): int =
  let a = s[0]
  gsq[0] = 99
  a + s[0]
proc cgRtw(n: int) =
  guardN()
  gsq = @[n]
  if readThenWrite(gsq) == n + 99: symexTarget("hit")
proc cgRtwNot(n: int) =
  guardN()
  gsq = @[n]
  if readThenWrite(gsq) == 2 * n: symexTarget("hit")

proc helperW() = gsq[0] = 99
proc viaHelper(s: seq[int]): int =
  helperW()
  s[0]
proc cgHelper(n: int) =
  guardN()
  gsq = @[n]
  if viaHelper(gsq) == 99: symexTarget("hit")

proc loopSum(s: seq[int]): int =
  for i in 0 ..< s.len:
    gsq[i] = gsq[i] + 1
    result += s[i]
proc cgLoop(n: int) =
  guardN()
  gsq = @[n, n]
  if loopSum(gsq) == 2 * n + 2: symexTarget("hit")
proc cgLoopNot(n: int) =
  guardN()
  gsq = @[n, n]
  if loopSum(gsq) == 2 * n: symexTarget("hit")

# ---- still declined: the header changes -----------------------------------
proc wrAdd(s: seq[int]): int =
  gsq.add 1
  gsq[0] = 99
  s.len
proc cgAdd(n: int) =
  guardN()
  gsq = @[n]
  if wrAdd(gsq) == 1: symexTarget("hit")
proc wrWhole(s: seq[int]): int =
  gsq = @[7]
  s[0]
proc cgWhole(n: int) =
  guardN()
  gsq = @[n]
  if wrWhole(gsq) == n: symexTarget("hit")

# ---- PRC-05c-b: an array and a larger object are passed by address --------
# Native (probed: orc, orc -d:release, arc, refc; c and cpp agree): the C
# code generator passes an array, and an object `ccgIntroducedPtr` puts
# behind a pointer (larger than three floats, not final, `{.byref.}`), as
# the actual's address, so a write by name is read through the formal (99).
# A final object of at most three words, or `{.bycopy.}`, is a copy (1).
type
  O2 = object
    a, b: int
  O3 = object
    a, b, c: int
  O5 = object
    a, b, c, d, e: int
  I6 = object
    a, b, c, d, e, f: int32
  I7 = object
    a, b, c, d, e, f, g: int32
  Inh = object of RootObj
    a: int
  OBC {.bycopy.} = object
    a, b, c, d, e: int
  OBR {.byref.} = object
    a: int
  OSq = object
    s: seq[int]
    a: int

var gA: array[4, int]
var gO2: O2
var gO3: O3
var gO5: O5
var gI6: I6
var gI7: I7
var gInh: Inh
var gBC: OBC
var gBR: OBR
var gOSq: OSq
var gStr: string

proc wrA(x: array[4, int]): int =
  gA[0] = 99
  x[0]
proc cbArr(n: int) =
  guardN()
  gA = [n, 0, 0, 0]
  if wrA(gA) == 99: symexTarget("hit")
proc cbArrNot(n: int) =
  guardN()
  gA = [n, 0, 0, 0]
  if wrA(gA) == n: symexTarget("hit")
proc wrAW(x: array[4, int]): int =
  gA = [99, 99, 99, 99]
  x[0] + x[3]
proc cbArrWhole(n: int) =
  guardN()
  gA = [n, 0, 0, n]
  if wrAW(gA) == 198: symexTarget("hit")
proc cbArrWholeNot(n: int) =
  guardN()
  gA = [n, 0, 0, n]
  if wrAW(gA) == 2 * n: symexTarget("hit")

proc wrO5(x: O5): int =
  gO5.a = 99
  x.a + x.e
proc cbO5(n: int) =
  guardN()
  gO5 = O5(a: n, e: n)
  if wrO5(gO5) == 99 + n: symexTarget("hit")
proc cbO5Not(n: int) =
  guardN()
  gO5 = O5(a: n, e: n)
  if wrO5(gO5) == 2 * n: symexTarget("hit")
proc wrO5W(x: O5): int =
  gO5 = O5(a: 99)
  x.a + x.e
proc cbO5Whole(n: int) =
  guardN()
  gO5 = O5(a: n, e: n)
  if wrO5W(gO5) == 99: symexTarget("hit")
proc cbO5WholeNot(n: int) =
  guardN()
  gO5 = O5(a: n, e: n)
  if wrO5W(gO5) == 2 * n: symexTarget("hit")

proc wrO2(x: O2): int =
  gO2.a = 99
  x.a
proc cbO2Copy(n: int) =
  guardN()
  gO2 = O2(a: n)
  if wrO2(gO2) == n: symexTarget("hit")
proc cbO2CopyNot(n: int) =
  guardN()
  gO2 = O2(a: n)
  if wrO2(gO2) == 99: symexTarget("hit")

# The threshold: three words (24 bytes) is a copy, 28 bytes of int32 is not.
proc wrO3(x: O3): int =
  gO3.a = 99
  x.a
proc cbO3Copy(n: int) =
  guardN()
  gO3 = O3(a: n)
  if wrO3(gO3) == 99: symexTarget("hit")
proc wrI6(x: I6): int =
  gI6.a = 99
  x.a.int
proc cbI6Copy(n: int) =
  guardN()
  gI6 = I6(a: n.int32)
  if wrI6(gI6) == 99: symexTarget("hit")
proc wrI7(x: I7): int =
  gI7.a = 99
  x.a.int
proc cbI7(n: int) =
  guardN()
  gI7 = I7(a: n.int32)
  if wrI7(gI7) == 99: symexTarget("hit")
proc cbI7Not(n: int) =
  guardN()
  gI7 = I7(a: n.int32)
  if wrI7(gI7) == n: symexTarget("hit")

# Not final: by address at one word.
proc wrInh(x: Inh): int =
  gInh.a = 99
  x.a
proc cbInh(n: int) =
  guardN()
  gInh.a = n
  if wrInh(gInh) == 99: symexTarget("hit")
proc cbInhNot(n: int) =
  guardN()
  gInh.a = n
  if wrInh(gInh) == n: symexTarget("hit")

# `{.bycopy.}` at five words is a copy; `{.byref.}` at one word is not.
proc wrBC(x: OBC): int =
  gBC.a = 99
  x.a
proc cbByCopy(n: int) =
  guardN()
  gBC = OBC(a: n)
  if wrBC(gBC) == 99: symexTarget("hit")
proc cbByCopyNot(n: int) =
  guardN()
  gBC = OBC(a: n)
  if wrBC(gBC) == n: symexTarget("hit")
proc wrBR(x: OBR): int =
  gBR.a = 99
  x.a
proc cbByRef(n: int) =
  guardN()
  gBR.a = n
  if wrBR(gBR) == 99: symexTarget("hit")
proc cbByRefNot(n: int) =
  guardN()
  gBR.a = n
  if wrBR(gBR) == n: symexTarget("hit")

# Declined by name: an object holding a seq (its size, so its passing, is the
# memory manager's: 24 bytes under orc and 16 under refc), and a string.
proc wrOSq(x: OSq): int =
  gOSq.a = 99
  x.a
proc cbOSq(n: int) =
  guardN()
  gOSq.a = n
  if wrOSq(gOSq) == 99: symexTarget("hit")
proc wrStr(x: string): int =
  gStr[0] = 'z'
  x[0].int
proc cbStr(n: int) =
  guardN()
  gStr = "a" & $n
  if wrStr(gStr) == 122: symexTarget("hit")

suite "PRC-05c-b: an array or object the callee writes by name":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 769

  test "an array is the global's memory: exact":
    check pinFind(cbArr, tLabel("hit")).status == sxSat
    check pinFind(cbArrNot, tLabel("hit")).status == sxUnsat
    check pinFind(cbArrWhole, tLabel("hit")).status == sxSat
    check pinFind(cbArrWholeNot, tLabel("hit")).status == sxUnsat

  test "an object larger than three words is the global's memory: exact":
    check pinFind(cbO5, tLabel("hit")).status == sxSat
    check pinFind(cbO5Not, tLabel("hit")).status == sxUnsat
    check pinFind(cbO5Whole, tLabel("hit")).status == sxSat
    check pinFind(cbO5WholeNot, tLabel("hit")).status == sxUnsat

  test "a small final object is a copy: exact":
    check pinFind(cbO2Copy, tLabel("hit")).status == sxSat
    check pinFind(cbO2CopyNot, tLabel("hit")).status == sxUnsat

  test "the threshold: 24 bytes copies, 28 bytes does not":
    check pinFind(cbO3Copy, tLabel("hit")).status == sxUnsat
    check pinFind(cbI6Copy, tLabel("hit")).status == sxUnsat
    check pinFind(cbI7, tLabel("hit")).status == sxSat
    check pinFind(cbI7Not, tLabel("hit")).status == sxUnsat

  test "not final and bycopy follow the code generator":
    check pinFind(cbInh, tLabel("hit")).status == sxSat
    check pinFind(cbInhNot, tLabel("hit")).status == sxUnsat
    check pinFind(cbByCopy, tLabel("hit")).status == sxUnsat
    check pinFind(cbByCopyNot, tLabel("hit")).status == sxSat

  test "a `{.byref.}` type is declined by the pragma axis, before the call":
    # Natively the address (99); the walk's object model does not take the
    # type at all (`pragma:type/byref`), so the decline is earlier than here.
    pinDecline(cbByRef, declKey, feUnsupportedOp, needle = "{.byref.}")
    pinDecline(cbByRefNot, declKey, feUnsupportedOp, needle = "{.byref.}")

  test "an object holding a seq and a string stay declined by name":
    pinDecline(cbOSq, declKey, feUnsupportedOp, needle = "reaches by name")
    pinDecline(cbStr, declKey, feUnsupportedOp, needle = "reaches by name")

suite "PRC-05c: a by-value seq the callee writes by name":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 574

  test "the callee's element write is read through the formal: exact":
    check pinFind(cgBy, tLabel("hit")).status == sxSat
    check pinFind(cgByNot, tLabel("hit")).status == sxUnsat
    check pinFind(cgIdx, tLabel("hit")).status == sxSat
    check pinFind(cgIdxNot, tLabel("hit")).status == sxUnsat
    check pinFind(cgRtw, tLabel("hit")).status == sxSat
    check pinFind(cgRtwNot, tLabel("hit")).status == sxUnsat

  test "a write through a helper and in a loop: exact":
    check pinFind(cgHelper, tLabel("hit")).status == sxSat
    check pinFind(cgLoop, tLabel("hit")).status == sxSat
    check pinFind(cgLoopNot, tLabel("hit")).status == sxUnsat

  test "a callee that adds or reassigns the seq keeps its decline (by design)":
    # A seq header write leaves the formal on the old header, whose payload
    # orc may free: undefined natively, so the decline is by design.
    pinDecline(cgAdd, declKey, feUnsupportedOp, needle = "reaches by name")
    pinDecline(cgWhole, declKey, feUnsupportedOp, needle = "reaches by name")
