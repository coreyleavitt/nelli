## RFC-0016 PRC-HEAPA part 2 (PRC-19, PRC-20, PRC-21). Every shape goes through
## `symexFind`, pinned against the compiled program.
##
## PRC-21: `procCall f(args)` is a static call of the routine the compiler
## resolved. A method it names is walked as itself, never dispatched on the
## receiver's dynamic type.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Bs = ref object of RootObj
    v: int
  Dv = ref object of Bs
  Ev = ref object of Dv

proc setIt(x: var int) = x = 5
proc idf(x: int): int = x
method m(b: Bs): int {.base.} = 1
method m(d: Dv): int = procCall(m(Bs(d))) + 1
method m(e: Ev): int = procCall(m(Dv(e))) + 10

# -- PRC-21: procCall --
proc h1(k: int) =
  var a = k
  procCall setIt(a)
  if a == 5 and k == 3: symexTarget("hit")
proc h1d(k: int) =
  var a = k
  procCall setIt(a)
  if a == k and k != 5: symexTarget("hit")
proc h2(k: int) =
  let r = procCall(idf(k))
  if r == 3: symexTarget("hit")
proc h2d(k: int) =
  let r = procCall(idf(k))
  if r == 3 and k != 3: symexTarget("hit")
# the static type picks the body, not the dynamic one
proc h3(k: int) =
  let d = Dv(v: k)
  if m(d) == 2 and k == 3: symexTarget("hit")
proc h3d(k: int) =
  let d = Dv(v: k)
  if m(d) == 1: symexTarget("hit")
proc h4(k: int) =
  let d: Bs = Dv(v: k)
  if procCall(m(d)) == 1 and k == 3: symexTarget("hit")
proc h4d(k: int) =
  let d: Bs = Dv(v: k)
  if procCall(m(d)) == 2: symexTarget("hit")
proc h5(k: int) =
  let d: Bs = Dv(v: k)
  if m(d) == 2 and k == 3: symexTarget("hit")
proc h6(k: int) =
  let e = Ev(v: k)
  if m(e) == 12 and k == 3: symexTarget("hit")
proc h6d(k: int) =
  let e = Ev(v: k)
  if m(e) == 11 or m(e) == 2: symexTarget("hit")
proc h7(k: int) =
  let e: Dv = Ev(v: k)
  if procCall(m(e)) == 2 and k == 3: symexTarget("hit")
proc h7d(k: int) =
  let e: Dv = Ev(v: k)
  if procCall(m(e)) == 12: symexTarget("hit")

let pcCell = cellKey(axMagic, "ProcCall")
let idom = sampled([0, 1, 3, 4])

suite "PRC-HEAPA part 2":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 540
  test "PRC-21: procCall of a routine":
    check pinExact(h1, pcCell, domain = idom).status == sxSat
    check pinExact(h1d, pcCell, domain = idom).status == sxUnsat
    check pinExact(h2, pcCell, domain = idom).status == sxSat
    check pinExact(h2d, pcCell, domain = idom).status == sxUnsat
  test "PRC-21: procCall of a method is a static call":
    check pinExact(h3, pcCell, domain = idom).status == sxSat
    check pinExact(h3d, pcCell, domain = idom).status == sxUnsat
    check pinExact(h4, pcCell, domain = idom).status == sxSat
    check pinExact(h4d, pcCell, domain = idom).status == sxUnsat
    check pinExact(h5, pcCell, domain = idom).status == sxSat
    check pinExact(h6, pcCell, domain = idom).status == sxSat
    check pinExact(h6d, pcCell, domain = idom).status == sxUnsat
    check pinExact(h7, pcCell, domain = idom).status == sxSat
    check pinExact(h7d, pcCell, domain = idom).status == sxUnsat

# -- PRC-19: new(p, finalizer) --
type
  Q = ref object
    a: int
  W = ref object
    a: int
  X = ref object
    a: int
  Y = ref object
    a: int
var gFin = 0
proc finQ(x: Q) = discard
proc finW(x: W) = gFin = gFin + 1
proc finX(x: X) = raise newException(ValueError, "f")
proc finY(x: Y) = x.a = 0

proc n1(k: int) =
  var p: Q
  new(p, finQ)
  p.a = k
  if p.a == 3: symexTarget("hit")
proc n1d(k: int) =
  var p: Q
  new(p, finQ)
  if p.a != 0: symexTarget("hit")
proc n2(k: int) =
  var p: Q
  new(p, finQ)
  p.a = k
  p = nil
  if k == 3: symexTarget("hit")
proc n3(k: int) =
  gFin = 0
  var p: W
  new(p, finW)
  p.a = k
  p = nil
  if gFin == 1 and k == 3: symexTarget("hit")
proc n4(k: int) =
  var p: X
  new(p, finX)
  p.a = k
  if p.a == 3: symexTarget("hit")
proc n5(k: int) =
  var p: Y
  new(p, finY)
  p.a = k
  if p.a == 3: symexTarget("hit")

let finCell = cellKey(axMagic, "NewFinalize")

suite "PRC-19: new(p, finalizer)":
  test "a finalizer with nothing to observe is new(p)":
    check pinExact(n1, finCell, domain = idom).status == sxSat
    check pinExact(n1d, finCell, domain = idom).status == sxUnsat
    check pinExact(n2, finCell, domain = idom).status == sxSat
    # a finalizer writing only the dying cell is nothing to observe
    check pinExact(n5, finCell, domain = idom).status == sxSat
  test "a finalizer that may be observed declines by name":
    pinDecline(n3, finCell, feUnsupportedOp, needle = "finalizer")
    pinDecline(n4, finCell, feUnsupportedOp, needle = "finalizer")

# -- PRC-20: GC_ref / GC_unref --
type
  R = ref object
    a: int
  S = ref object
    a: int
    next: S
  T = ref object
    a: int
proc finT(x: T) = discard
proc g1(k: int) =
  var p: ref int
  new(p)
  GC_ref(p)
  p[] = k
  if p[] == 3: symexTarget("hit")
proc g1d(k: int) =
  var p: ref int
  new(p)
  GC_ref(p)
  p[] = k
  if p[] != k: symexTarget("hit")
proc g2(k: int) =
  var p: ref int
  new(p)
  GC_ref(p)
  GC_unref(p)
  p[] = k
  if p[] == 3: symexTarget("hit")
proc g3(k: int) =
  var p: S
  new(p)
  GC_ref(p)
  p.a = k
  if p.a == 3 and p.next.isNil: symexTarget("hit")
  GC_unref(p)
proc g4(k: int) =
  var p: ref int
  new(p)
  GC_ref(p)
  p[] = k
  if p[] == 3: symexTarget("hit")
  GC_unref(p)
# a release with no earlier GC_ref destroys the cell under a live reference
proc u1(k: int) =
  var p: ref int
  new(p)
  GC_unref(p)
  if k == 3: symexTarget("hit")
proc u2(k: int) =
  var p: ref int
  new(p)
  GC_ref(p)
  GC_unref(p)
  GC_unref(p)
  if k == 3: symexTarget("hit")
proc u3(k: int) =
  var p: ref int
  new(p)
  GC_ref(p)
  new(p)
  GC_unref(p)
  if k == 3: symexTarget("hit")
# a type with a finalizer: the count decides when it runs
proc t1(k: int) =
  var p: T
  new(p, finT)
  GC_ref(p)
  if k == 3: symexTarget("hit")

let gcCell = cellKey(axMagic, "GCref")
let gcuCell = cellKey(axMagic, "GCunref")

suite "PRC-20: GC_ref and GC_unref":
  test "a count nothing reads is nothing":
    check pinExact(g1, gcCell, domain = idom).status == sxSat
    check pinExact(g1d, gcCell, domain = idom).status == sxUnsat
    check pinExact(g4, gcCell, domain = idom).status == sxSat
  test "a release of an earlier GC_ref is nothing":
    check pinExact(g2, gcuCell, domain = idom).status == sxSat
    check pinExact(g4, gcuCell, domain = idom).status == sxSat
  test "a GC_unref that is not a release declines by name":
    pinDecline(u1, gcuCell, feUnsupportedOp, needle = "GC_unref")
    pinDecline(u2, gcuCell, feUnsupportedOp, needle = "GC_unref")
    pinDecline(u3, gcuCell, feUnsupportedOp, needle = "GC_unref")
  test "an object pointee declines by name (its hooks are not read at the parse)":
    pinDecline(g3, gcCell, feUnsupportedOp, needle = "GC_ref")
  test "a cell whose type has a finalizer declines by name":
    pinDecline(t1, gcCell, feUnsupportedOp, needle = "GC_ref")
