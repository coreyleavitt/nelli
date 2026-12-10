## RFC-0016 INT-104: a label in the body of a lambda called with an argument
## whose location the body might also reach (RFC-0005 S8bh, `lambdaEffects`).
##
## A label (`symexTarget`) is nelli's marker runtime: it records the hit and,
## inside a replay's child, reports it through the global proc value
## `symexHitSink` (S8ct). It touches no memory of the program (INT-102).
##
## Every definite verdict is `pinFind`: the compiled run replays each sat; each
## shape has a refuting twin that must be exact `sxUnsat`, and a label-free
## twin. A lambda that calls a REAL program proc value through a global still
## declines (on reading it); one that names the handed location itself, or
## reaches it through a captured closure, was already exact and stays so.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type B = ref object
  x: int
type S = ref object
  s: seq[int]

var gv: int                    # a module-level variable handed by `var`
var gcb: proc () {.nimcall.}   # a program proc value, reached by name

# --- (A) a heap location to a `var` formal -----------------------------------
proc aL(a: int) =
  var p = B(x: a)
  let f = proc (x: var int) =
    inc x
    if x == 5: symexTarget("in")
  f(p.x)
  if p.x == 4: symexTarget("hit")
proc aLd(a: int) =
  if a > 100 or a < -100: return
  var p = B(x: a)
  let f = proc (x: var int) =
    inc x
    if x == 5: symexTarget("in")
  f(p.x)
  if p.x != a + 1: symexTarget("hit")
proc aN(a: int) =
  var p = B(x: a)
  let f = proc (x: var int) = inc x
  f(p.x)
  if p.x == 4: symexTarget("hit")

# --- (B) a module-level variable to a `var` formal ---------------------------
proc bL(a: int) =
  gv = a
  let f = proc (x: var int) =
    inc x
    if x == 5: symexTarget("in")
  f(gv)
  if gv == 4: symexTarget("hit")
proc bLd(a: int) =
  if a > 100 or a < -100: return
  gv = a
  let f = proc (x: var int) =
    inc x
    if x == 5: symexTarget("in")
  f(gv)
  if gv != a + 1: symexTarget("hit")
proc bN(a: int) =
  gv = a
  let f = proc (x: var int) = inc x
  f(gv)
  if gv == 4: symexTarget("hit")

# --- (C) a captured local to a `var` formal of a capturing closure -----------
proc cL(a: int) =
  if a > 100 or a < -100: return
  var m = a
  var k = 1
  let g = proc (): int = m
  let f = proc (x: var int) =
    x += k
    if x == 5: symexTarget("in")
  f(m)
  if g() == 4: symexTarget("hit")
proc cLd(a: int) =
  if a > 100 or a < -100: return
  var m = a
  var k = 1
  let g = proc (): int = m
  let f = proc (x: var int) =
    x += k
    if x == 5: symexTarget("in")
  f(m)
  if g() != a + 1: symexTarget("hit")
proc cN(a: int) =
  if a > 100 or a < -100: return
  var m = a
  var k = 1
  let g = proc (): int = m
  let f = proc (x: var int) = x += k
  f(m)
  if g() == 4: symexTarget("hit")

# --- (D) a by-value seq the formal shares (S8cq) -----------------------------
proc dL(a: int) =
  var s = @[a]
  let f = proc (q: seq[int]): int =
    if q[0] == 5: symexTarget("in")
    q[0] + 1
  if f(s) == 4: symexTarget("hit")
proc dLd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a]
  let f = proc (q: seq[int]): int =
    if q[0] == 5: symexTarget("in")
    q[0] + 1
  if f(s) != a + 1: symexTarget("hit")
proc dN(a: int) =
  var s = @[a]
  let f = proc (q: seq[int]): int = q[0] + 1
  if f(s) == 4: symexTarget("hit")

# --- (E) called in a loop -----------------------------------------------------
proc eL(a: int) =
  var p = B(x: a)
  let f = proc (x: var int) =
    inc x
    if x == 5: symexTarget("in")
  for i in 0 .. 1: f(p.x)
  if p.x == 4: symexTarget("hit")
proc eLd(a: int) =
  if a > 100 or a < -100: return
  var p = B(x: a)
  let f = proc (x: var int) =
    inc x
    if x == 5: symexTarget("in")
  for i in 0 .. 1: f(p.x)
  if p.x != a + 2: symexTarget("hit")
proc eN(a: int) =
  var p = B(x: a)
  let f = proc (x: var int) = inc x
  for i in 0 .. 1: f(p.x)
  if p.x == 4: symexTarget("hit")

# --- (F) direct calls: a heap `var openArray` view, an `addr` of a heap field -
proc bumpV(v: var openArray[int]) =
  v[0] += 1
  if v[0] == 5: symexTarget("in")
proc bumpP(q: ptr int) =
  q[] += 1
  if q[] == 5: symexTarget("in")
proc fL(a: int) =
  var p = S(s: @[a])
  bumpV(p.s)
  if p.s[0] == 4: symexTarget("hit")
proc fLd(a: int) =
  if a > 100 or a < -100: return
  var p = S(s: @[a])
  bumpV(p.s)
  if p.s[0] != a + 1: symexTarget("hit")
proc gL(a: int) =
  var p = B(x: a)
  bumpP(addr p.x)
  if p.x == 4: symexTarget("hit")
proc gLd(a: int) =
  if a > 100 or a < -100: return
  var p = B(x: a)
  bumpP(addr p.x)
  if p.x != a + 1: symexTarget("hit")

# --- kept conservative, or exact for their own reason ------------------------------------------------------
proc k1(a: int) =              # a label and a real proc value through a global
  gv = a
  let f = proc (x: var int) =
    if gcb != nil: gcb()
    inc x
    if x == 5: symexTarget("in")
  f(gv)
  if gv == 4: symexTarget("hit")
proc k2(a: int) =              # a label, and the body writes the location
  var p = B(x: a)              # through a capture (one cell natively)
  let f = proc (x: var int) =
    p.x = 7
    inc x
    if x == 5: symexTarget("in")
  f(p.x)
  if p.x == 8: symexTarget("hit")
proc k2d(a: int) =
  var p = B(x: a)
  let f = proc (x: var int) =
    p.x = 7
    inc x
    if x == 5: symexTarget("in")
  f(p.x)
  if p.x != 8: symexTarget("hit")
proc k3(a: int) =              # a label, and the body names the global
  gv = a
  let f = proc (x: var int) =
    gv = 7
    inc x
    if x == 5: symexTarget("in")
  f(gv)
  if gv == 8: symexTarget("hit")
proc k3d(a: int) =
  gv = a
  let f = proc (x: var int) =
    gv = 7
    inc x
    if x == 5: symexTarget("in")
  f(gv)
  if gv != 8: symexTarget("hit")
proc k3n(a: int) =             # label-free twin of k3d
  gv = a
  let f = proc (x: var int) =
    gv = 7
    inc x
  f(gv)
  if gv != 8: symexTarget("hit")
proc k4(a: int) =              # a label, and a program proc value captured
  gv = a
  let h = proc () = gv = 7
  let f = proc (x: var int) =
    h()
    inc x
    if x == 5: symexTarget("in")
  f(gv)
  if gv == 8: symexTarget("hit")
proc k4d(a: int) =
  gv = a
  let h = proc () = gv = 7
  let f = proc (x: var int) =
    h()
    inc x
    if x == 5: symexTarget("in")
  f(gv)
  if gv != 8: symexTarget("hit")

let declKey = cellKey(faGeneric, "int104")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "INT-104: a label in a lambda reaches no memory of the program":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 870

  test "label-free twins (exact)":
    sat(aN); sat(bN); sat(cN); sat(dN); sat(eN)

  test "a heap location":
    sat(aL); unsat(aLd)
  test "a module-level variable":
    sat(bL); unsat(bLd)
  test "a captured local":
    sat(cL); unsat(cLd)
  test "a shared by-value seq":
    sat(dL); unsat(dLd)
  test "called in a loop":
    sat(eL); unsat(eLd)

  test "a direct call: a heap `var openArray` view":
    sat(fL); unsat(fLd)
  test "a direct call: `addr` of a heap field":
    sat(gL); unsat(gLd)

  test "a real program proc value reached by name: declined":
    pinDecline(k1, declKey, feGlobalReadUnmodelled, needle = "gcb")
  test "the body writes the location through a capture: exact":
    sat(k2); unsat(k2d)
  test "the body names the handed global (by name, exact)":
    sat(k3); unsat(k3d); unsat(k3n)
  test "the body reaches the handed global through a captured closure":
    sat(k4); unsat(k4d)
