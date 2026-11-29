## RFC-0016 PRC-CALL part 7 (PRC-52c): a call through a proc value returning
## `var T`, when the routine it holds is not one `let`.
##
## A `var` proc value that may hold several routines returns a location that
## depends on the routine held; a closure returning a `var` of a captured local
## returns that local. Every definite verdict is pinned against the compiled
## program's own run. The proc-value spellings are c only (cpp: see the note
## on the `when` below).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  O = object
    x, y, z: int
  OF = proc (o: var O): var int
  PF = proc (x: var int): var int
  VF = proc (): var int
  KF = proc (k: int): var int

proc fx(o: var O): var int = o.x
proc fy(o: var O): var int = o.y
proc fz(o: var O): var int = o.z
proc pick(x: var int): var int = x
proc bump(x: var int) = inc x

# --- a proc value that may hold several routines -----------------------------
proc m1(a: int) =
  var f: OF = fx
  if a > 0: f = fy
  var o = O(x: 0, y: 0)
  f(o) = 5
  if o.y == 5: symexTarget("hit")
proc m1d(a: int) =
  var f: OF = fx
  if a > 0: f = fy
  var o = O(x: 0, y: 0)
  f(o) = 5
  if o.x == 5 and a > 0: symexTarget("hit")
proc m2(a: int) =
  var f: OF = fx
  if a > 0: f = fy
  var o = O(x: 0, y: 0)
  inc(f(o))
  if o.y == 1: symexTarget("hit")
proc m3(a: int) =
  var f: OF = fx
  if a > 0: f = fy
  var o = O(x: 0, y: 0)
  bump(f(o))
  if o.y == 1: symexTarget("hit")
proc m3d(a: int) =
  var f: OF = fx
  if a > 0: f = fy
  var o = O(x: 0, y: 0)
  bump(f(o))
  if o.y == 1 and o.x == 1: symexTarget("hit")
# three routines
proc t1(a: int) =
  var f: OF = fx
  if a == 1: f = fy
  elif a == 2: f = fz
  var o = O()
  f(o) = 7
  if o.z == 7 and a == 2: symexTarget("hit")
proc t1d(a: int) =
  var f: OF = fx
  if a == 1: f = fy
  elif a == 2: f = fz
  var o = O()
  f(o) = 7
  if o.z == 7 and a == 1: symexTarget("hit")
# never reassigned
proc n1(a: int) =
  var f: OF = fx
  var o = O(y: a)
  inc(f(o))
  if o.x == 1 and o.y == 3: symexTarget("hit")
# switched between two calls
proc s1(a: int) =
  if a > 100 or a < -100: return
  var f: OF = fx
  var o = O()
  let b = a + 1
  f(o) = a
  f = fy
  f(o) = b
  if o.x == 4 and o.y == 5: symexTarget("hit")
proc s1d(a: int) =
  if a > 100 or a < -100: return
  var f: OF = fx
  var o = O()
  let b = a + 1
  f(o) = a
  f = fy
  f(o) = b
  if o.x == 4 and o.y == 4: symexTarget("hit")
# a formal-rooted target whose path is the formal itself
proc p1(a: int) =
  var f: PF = pick
  var l = a
  inc(f(l))
  if l == 4: symexTarget("hit")
# a proc value that is a parameter: the routines it may hold are the caller's
proc viaParam(f: OF; a: int) =
  var o = O()
  f(o) = a
  if o.y == 5: symexTarget("hit")
proc viaParamRoot(a: int) = viaParam(fy, a)

# --- a closure returning a var of a captured local ---------------------------
proc c1(a: int) =
  var l = a
  let f = proc (): var int = l
  inc(f())
  if l == 4: symexTarget("hit")
proc c1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  inc(f())
  if l == a: symexTarget("hit")
proc c2(a: int) =
  var l = 0
  let f = proc (): var int = l
  f() = a
  if l == 4: symexTarget("hit")
proc c3(a: int) =       # a captured local handed by address to a callee: declined
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  bump(f())
  bump(f())
  if l == 5: symexTarget("hit")
proc c3i(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  inc(f())
  inc(f())
  if l == a + 2: symexTarget("hit")
proc c3id(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  inc(f())
  inc(f())
  if l == a + 1: symexTarget("hit")
proc c4(a: int) =
  var o = O(y: 1)
  let f = proc (): var int = o.x
  f() = a
  if o.x == 5 and o.y == 1: symexTarget("hit")
proc c5(a: int) =
  var arr = [0, 0, 0]
  let f = proc (k: int): var int = arr[k]
  if a < 0 or a > 2: return
  f(a) = 9
  if arr[1] == 9: symexTarget("hit")
proc c5d(a: int) =
  var arr = [0, 0, 0]
  let f = proc (k: int): var int = arr[k]
  if a < 0 or a > 2: return
  f(a) = 9
  if arr[1] == 9 and a == 2: symexTarget("hit")
proc c6(a: int) =       # the captured local is written after the closure
  var l = 0
  let f = proc (): var int = l
  l = a
  inc(f())
  if l == 4: symexTarget("hit")
proc c7(a: int) =       # a nested routine returning a var of a captured local
  var l = a
  proc g(): var int = l
  inc(g())
  if l == 4: symexTarget("hit")
proc c8(a: int) =       # a var proc value holding one closure
  var l = a
  var f = proc (): var int = l
  inc(f())
  if l == 4: symexTarget("hit")

let declKey = cellKey(faGeneric, "prc_call7")
let varRetCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-52c":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 566

  when not defined(cpp):
    test "a var proc value that may hold several routines":
      check pinFind(m1, tLabel("hit")).status == sxSat
      check pinFind(m1d, tLabel("hit")).status == sxUnsat
      check pinFind(m2, tLabel("hit")).status == sxSat
      check pinFind(m3, tLabel("hit")).status == sxSat
      check pinFind(m3d, tLabel("hit")).status == sxUnsat
      check pinFind(t1, tLabel("hit")).status == sxSat
      check pinFind(t1d, tLabel("hit")).status == sxUnsat
      check pinFind(n1, tLabel("hit")).status == sxSat
      check pinFind(s1, tLabel("hit")).status == sxSat
      check pinFind(s1d, tLabel("hit")).status == sxUnsat
      check pinFind(p1, tLabel("hit")).status == sxSat

    test "a closure returning a var of a captured local":
      check pinFind(c1, tLabel("hit")).status == sxSat
      check pinFind(c1d, tLabel("hit")).status == sxUnsat
      check pinFind(c2, tLabel("hit")).status == sxSat
      check pinFind(c3i, tLabel("hit")).status == sxSat
      check pinFind(c3id, tLabel("hit")).status == sxUnsat
      check pinFind(c4, tLabel("hit")).status == sxSat
      check pinFind(c5, tLabel("hit")).status == sxSat
      check pinFind(c5d, tLabel("hit")).status == sxUnsat
      check pinFind(c6, tLabel("hit")).status == sxSat
      check pinFind(c7, tLabel("hit")).status == sxSat
      check pinFind(c8, tLabel("hit")).status == sxSat

    test "a captured local handed by address declines by name":
      pinDecline(c3, declKey, ceCaptureByRefUnmodelled, needle = "capture")

    test "a proc value parameter still declines by name":
      pinDecline(viaParamRoot, varRetCell, feUnsupportedOp, needle = "proc value")
