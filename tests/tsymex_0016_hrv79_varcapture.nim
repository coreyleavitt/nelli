## RFC-0016 HRV-79: a closure that captures a `var T` formal.
##
## Native Nim rejects the capture at compile time ("cannot be captured as it
## would violate memory safety") for every closure shape: an anonymous proc, a
## nested proc (a nested proc that reads an outer local is a closure whether or
## not it is spelled `{.closure.}`), and an inline iterator. So a `var T`
## formal never reaches a closure environment in a compilable program and no
## producer of `ceCaptureByRefUnmodelled` is a `var T` capture: the kind is
## produced for a captured LOCAL written by a closure applied outside its
## frame, or whose value reaches heap cells (see runtime.nim writeBack).
## What does compile next to the rejected capture is pinned exact here: a
## `{.inline.}` template that writes the formal, a captured `ptr T` (of a
## formal's `addr` or of a local), and a closure over a by-value copy of the
## formal that is written back by hand.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc tplBump(x: var int) =
  template t() = x += 1
  t()
proc t1(n: int) =
  if n > 100 or n < -100: return
  var v = n
  tplBump(v)
  if v == 5: symexTarget("hit")
proc t1d(n: int) =
  if n > 100 or n < -100: return
  var v = n
  tplBump(v)
  if v == 5 and n == 3: symexTarget("hit")

proc viaPtr(x: ptr int): int =
  let f = proc(): int = x[] + 1
  f()
proc t2(n: int) =
  if n > 100 or n < -100: return
  var v = n
  if viaPtr(addr v) == 5: symexTarget("hit")
proc t2d(n: int) =
  if n > 100 or n < -100: return
  var v = n
  if viaPtr(addr v) == 5 and v == 99: symexTarget("hit")

proc bumpPtr(x: var int) =
  let p = addr x
  let f = proc(): int = (p[] += 1; p[])
  discard f()
proc t3(n: int) =
  if n > 100 or n < -100: return
  var v = n
  bumpPtr(v)
  if v == 5: symexTarget("hit")
proc t3d(n: int) =
  if n > 100 or n < -100: return
  var v = n
  bumpPtr(v)
  if v == n: symexTarget("hit")

proc bumpCopy(x: var int) =
  var y = x
  let f = proc(): int = (inc y; y)
  discard f()
  x = y
proc t4(n: int) =
  if n > 100 or n < -100: return
  var v = n
  bumpCopy(v)
  if v == 5: symexTarget("hit")
proc t4d(n: int) =
  if n > 100 or n < -100: return
  var v = n
  bumpCopy(v)
  if v == n: symexTarget("hit")

proc t5(n: int) =
  if n > 100 or n < -100: return
  var v = n
  let f = proc() = v += 1
  f()
  if v == 5: symexTarget("hit")
proc t5d(n: int) =
  if n > 100 or n < -100: return
  var v = n
  let f = proc() = v += 1
  f()
  if v == n: symexTarget("hit")

proc bumpRead(x: var int; g: proc (): int): int =
  inc x
  g()
proc c5(a: int) =       # the callee runs the closure over a captured local
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if bumpRead(f(), g) == a + 1: symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79: the natively compilable neighbours of a var capture":
  test "walker version floor":
    check symexWalkerVersion.len > 0
  test "template writing a var formal":
    sat(t1); unsat(t1d)
  test "ptr T captured by a closure":
    sat(t2); unsat(t2d)
  test "closure over the addr of a var formal":
    sat(t3); unsat(t3d)
  test "closure over a copy of a var formal, written back":
    sat(t4); unsat(t4d)
  test "closure writing a captured local":
    sat(t5); unsat(t5d)

suite "HRV-79b: what stays declined, by name":
  test "a callee that runs a closure over a captured local":
    pinDecline(c5, declKey, ceCaptureByRefUnmodelled, needle = "capture")
