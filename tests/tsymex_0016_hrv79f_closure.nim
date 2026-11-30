## RFC-0016 HRV-79f: what HRV-79e left declined about closure callees and
## closure choices.
##
## (4) `h(m, g)` with `h` a closure that calls the proc value `k`, and `m` a
## local no closure captures and nothing takes the address of. A proc value's
## environment holds only what some closure captured, so `k` cannot reach
## `m`; the S8bh touch no longer counts the call as reaching every actual.
## A local some closure captures keeps the decline.
##
## (3) A closure-returning closure whose exits return tuples holding
## different closures (and different scalars): the closures are a guarded
## choice (one component per closure slot), the scalars merge by the exits'
## conditions.
##
## Every definite verdict is `pinFind` with a refuting `sxUnsat` twin.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- (4) a proc value cannot reach an uncaptured local -----------------------
proc p1(a: int) =       # k is a formal; m captured by nothing
  if a > 100 or a < -100: return
  var m = a
  var l = a
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(m, g) == a and m == a + 1: symexTarget("hit")
proc p1d(a: int) =
  if a > 100 or a < -100: return
  var m = a
  var l = a
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(m, g) == a and m == a: symexTarget("hit")
proc p2(a: int) =       # k captured by h, not a formal
  if a > 100 or a < -100: return
  var m = a
  var l = a * 2
  let g = proc (): int = l
  let h = proc (x: var int): int = (x += 3; g())
  if h(m) == 2 * a and m == a + 3: symexTarget("hit")
proc p2d(a: int) =
  if a > 100 or a < -100: return
  var m = a
  var l = a * 2
  let g = proc (): int = l
  let h = proc (x: var int): int = (x += 3; g())
  if h(m) == 2 * a and m == a + 4: symexTarget("hit")
proc p3(a: int) =       # k writes its own capture, h writes the formal
  if a > 100 or a < -100: return
  var m = a
  var l = 0
  let g = proc () = l += 5
  let h = proc (x: var int; k: proc ()) = (k(); x += l)
  h(m, g)
  if m == a + 5 and l == 5: symexTarget("hit")
proc p3d(a: int) =
  if a > 100 or a < -100: return
  var m = a
  var l = 0
  let g = proc () = l += 5
  let h = proc (x: var int; k: proc ()) = (k(); x += l)
  h(m, g)
  if m == a + 5 and l == 4: symexTarget("hit")

# --- still declined: m is reachable by a proc value ---------------------------
proc q1(a: int) =       # a closure captures m
  if a > 100 or a < -100: return
  var m = a
  let g = proc (): int = m
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(m, g) == a + 1: symexTarget("hit")
proc q1d(a: int) =
  if a > 100 or a < -100: return
  var m = a
  let g = proc (): int = m
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(m, g) == a: symexTarget("hit")
proc q2(a: int) =       # the address of m is taken
  if a > 100 or a < -100: return
  var m = a
  var l = a
  let pm = addr m
  let g = proc (): int = pm[]
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(m, g) == a + 1: symexTarget("hit")
proc q3(a: int) =       # a closure built later captures m
  if a > 100 or a < -100: return
  var m = a
  var l = a
  var g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  var r = 0
  for i in 0 .. 1:
    r += h(m, g)
    g = proc (): int = m
  if r == a + a + 2: symexTarget("hit")

# --- (3) exits returning tuples holding different closures --------------------
proc t1(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, int) =
    if n > 0: result = (proc (): int = n, 1)
    else: result = (proc (): int = n + 1, 2)
  let t = o()
  if t[0]() == a + 1 and t[1] == 2: symexTarget("hit")
proc t1d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, int) =
    if n > 0: result = (proc (): int = n, 1)
    else: result = (proc (): int = n + 1, 2)
  let t = o()
  if t[0]() == a + 1 and t[1] == 2 and a > 0: symexTarget("hit")
proc t2(a: int) =       # two closure slots
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, proc (): int) =
    if n > 0: result = (proc (): int = n, proc (): int = n * 2)
    else: result = (proc (): int = n + 1, proc (): int = n - 1)
  let t = o()
  if t[0]() + t[1]() == 3 * a and a > 0: symexTarget("hit")
proc t2d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, proc (): int) =
    if n > 0: result = (proc (): int = n, proc (): int = n * 2)
    else: result = (proc (): int = n + 1, proc (): int = n - 1)
  let t = o()
  if t[0]() + t[1]() == 2 * a and a > 0: symexTarget("hit")
proc t3(a: int) =       # one closure on both exits, different scalars
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, int) =
    if n > 0: result = (proc (): int = n, 1)
    else: result = (proc (): int = n, 2)
  let t = o()
  if t[0]() + t[1] == a + 2: symexTarget("hit")
proc t3d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, int) =
    if n > 0: result = (proc (): int = n, 1)
    else: result = (proc (): int = n, 2)
  let t = o()
  if t[0]() + t[1] == a + 2 and a > 0: symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79f")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79f: a proc value cannot reach an uncaptured local":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 674
  test "k a formal, m captured by nothing":
    sat(p1); unsat(p1d)
  test "k a capture of h":
    sat(p2); unsat(p2d)
  test "k writes its own capture, h writes the formal":
    sat(p3); unsat(p3d)

suite "HRV-79f: a proc value that can reach the local stays declined":
  test "a closure captures m (its env cell, exact since HRV-79e)":
    sat(q1); unsat(q1d)
  test "the address of m is taken":
    pinDecline(q2, declKey, ceCaptureByRefUnmodelled, needle = "can also be reached")
  test "a closure built later captures m":
    pinDecline(q3, declKey, ceCaptureByRefUnmodelled, needle = "can also be reached")

suite "HRV-79f: exits returning tuples holding different closures":
  test "a closure slot and a scalar":
    sat(t1); unsat(t1d)
  test "two closure slots":
    sat(t2); unsat(t2d)
  test "one closure on both exits, different scalars":
    sat(t3); unsat(t3d)
