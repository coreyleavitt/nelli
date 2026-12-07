## RFC-0016 PRC-05h: two `var` actuals that may be one location.
##
## `f(s[i], s[0], s)`, `f(s[0], s[0], s)` and a direct `f(x, x)`. Nim passes
## each `var` actual by address, and a seq (by `var`, or by value: Nim passes
## it by pointer) is the same memory as each element's cell, so a write
## through any of the formals is read through the others. Measured natively
## (c and cpp, orc, identical): `f3(s[0], s[0], s)` with `a = 99` reads
## `b == 99` and `s == @[99, 2]`; `f3(s[1], s[0], s)` reads `b == 1`;
## `g2(x, x)` reads `b == 99` and leaves `x == 99`.
##
## The call is specialised to one location where the two are one (the second
## formal spelled as the first, `ensureProcRegistered`'s alias pair), and
## forked on the index equality where it is computed. A callee that changes
## the seq's header while an element is held is undefined natively (the
## payload may move) and stays declined by name.
import std/unittest
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05h_twoelems")

template guardNI(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 77 or n == 55: return
  if i < 0 or i > 1: return

proc g2(a, b: var int) =
  a = 99
  if b == 99: symexTarget("hit")

# ---- 1. f(s[i], s[0], s) ------------------------------------------------------
proc wA(a, b: var int; s: var seq[int]) =
  a = 99
  if b == 99: symexTarget("hit")
proc wARef(a, b: var int; s: var seq[int]) =
  a = 99
  if b == 99 and s[1] == 99: symexTarget("hit")
proc wS(a, b: var int; s: var seq[int]) =
  s[0] = 77
  if a == 77: symexTarget("hit")
proc wSRef(a, b: var int; s: var seq[int]) =
  s[0] = 77
  if a == 77 and b != 77: symexTarget("hit")
proc wB(a, b: var int; s: var seq[int]) =
  b = 55
  if s[0] == 55 and a == 55: symexTarget("hit")
proc wBRef(a, b: var int; s: var seq[int]) =
  b = 55
  if s[0] != 55: symexTarget("hit")
proc wV(a, b: var int; s: seq[int]) =
  a = 99
  if s[0] == 99: symexTarget("hit")
proc wVRef(a, b: var int; s: seq[int]) =
  a = 99
  if s[0] == 99 and b != 99: symexTarget("hit")

proc cA(n, i: int) =
  guardNI()
  var s = @[n, n]
  wA(s[i], s[0], s)
proc cARef(n, i: int) =
  guardNI()
  var s = @[n, n]
  wARef(s[i], s[0], s)
proc cS(n, i: int) =
  guardNI()
  var s = @[n, n]
  wS(s[i], s[0], s)
proc cSRef(n, i: int) =
  guardNI()
  var s = @[n, n]
  wSRef(s[i], s[0], s)
proc cB(n, i: int) =
  guardNI()
  var s = @[n, n]
  wB(s[i], s[0], s)
proc cBRef(n, i: int) =
  guardNI()
  var s = @[n, n]
  wBRef(s[i], s[0], s)
proc cV(n, i: int) =
  guardNI()
  var s = @[n, n]
  wV(s[i], s[0], s)
proc cVRef(n, i: int) =
  guardNI()
  var s = @[n, n]
  wVRef(s[i], s[0], s)
proc cAfter(n, i: int) =
  # The element formal written last: the seq holds it after the call.
  guardNI()
  var s = @[n, n]
  wB(s[i], s[0], s)
  if s[0] == 55 and s[i] == 55: symexTarget("after")
proc cAfterRef(n, i: int) =
  guardNI()
  var s = @[n, n]
  wA(s[i], s[0], s)
  if i == 0 and s[0] != 99: symexTarget("after")

proc rA(a, b: var int; s: var seq[int]): int =
  a = 99
  b + s[1]
proc cRet(n, i: int) =
  # A result read after the forked call: `99 + n` on both arms (natively:
  # `b` is the written cell at `i == 0`, `s[1]` is at `i == 1`).
  guardNI()
  var s = @[n, n]
  let r = rA(s[i], s[0], s)
  if r == 99 + n and i == 0: symexTarget("hit")
proc cRetRef(n, i: int) =
  guardNI()
  var s = @[n, n]
  let r = rA(s[i], s[0], s)
  if r != 99 + n: symexTarget("hit")
proc wN(a, b: var int; s: var seq[int]) =
  # The two formals passed on: one location again in the inner call.
  g2(a, b)
proc cNest(n, i: int) =
  guardNI()
  var s = @[n, n]
  wN(s[i], s[0], s)
  if i == 0 and s[0] != 99: symexTarget("after")

# ---- 2. f(s[0], s[0], s) ------------------------------------------------------
proc sameA(n, i: int) =
  guardNI()
  var s = @[n, n]
  wA(s[0], s[0], s)
proc sameRef(n, i: int) =
  guardNI()
  var s = @[n, n]
  wA(s[0], s[0], s)
  if s[0] != 99: symexTarget("after")

# ---- 3. f(x, x) ---------------------------------------------------------------
proc g2b(a, b: var int) =
  b = 7
  if a != 7: symexTarget("hit")
proc xx(n, i: int) =
  guardNI()
  var x = n
  g2(x, x)
proc xxAfter(n, i: int) =
  guardNI()
  var x = n
  g2(x, x)
  if x != 99: symexTarget("after")
proc xxGone(n, i: int) =
  guardNI()
  var x = n
  g2b(x, x)
  if x != 7: symexTarget("after")

# ---- 4. the seq's header changed while an element is held ---------------------
proc wGrow(a, b: var int; s: var seq[int]) =
  s.add 5
  a = 99
  if b == 99: symexTarget("hit")
proc grow(n, i: int) =
  guardNI()
  var s = @[n, n]
  wGrow(s[i], s[0], s)

suite "RFC-0016 PRC-05h: two var actuals that may be one location":
  test "f(s[i], s[0], s): sat twins":
    check pinFind(cA, tLabel("hit")).status == sxSat
    check pinFind(cS, tLabel("hit")).status == sxSat
    check pinFind(cB, tLabel("hit")).status == sxSat
    check pinFind(cV, tLabel("hit")).status == sxSat
    check pinFind(cAfter, tLabel("after")).status == sxSat

  test "f(s[i], s[0], s): refuting twins":
    check pinFind(cARef, tLabel("hit")).status == sxUnsat
    check pinFind(cSRef, tLabel("hit")).status == sxUnsat
    check pinFind(cBRef, tLabel("hit")).status == sxUnsat
    check pinFind(cVRef, tLabel("hit")).status == sxUnsat
    check pinFind(cAfterRef, tLabel("after")).status == sxUnsat

  test "f(s[i], s[0], s): a result, and the two formals passed on":
    check pinFind(cRet, tLabel("hit")).status == sxSat
    check pinFind(cRetRef, tLabel("hit")).status == sxUnsat
    check pinFind(cNest, tLabel("after")).status == sxUnsat
    check pinFind(cNest, tLabel("hit")).status == sxSat

  test "f(s[0], s[0], s): one location":
    check pinFind(sameA, tLabel("hit")).status == sxSat
    check pinFind(sameRef, tLabel("after")).status == sxUnsat

  test "f(x, x): one location":
    check pinFind(xx, tLabel("hit")).status == sxSat
    check pinFind(xxAfter, tLabel("after")).status == sxUnsat
    check pinFind(xxGone, tLabel("hit")).status == sxUnsat
    check pinFind(xxGone, tLabel("after")).status == sxUnsat

  test "a header change while an element is held declines by name":
    pinDecline(grow, declKey, feUnsupportedOp, needle = "resized")
