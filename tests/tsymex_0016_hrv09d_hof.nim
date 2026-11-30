## RFC-0016 HRV-09d. The remainder of HRV-09c's `map`/`filter` past
## `seqInlineThreshold`.
##
## (0) A closure body's descent left the caller-path threadvars
## (`currentCallerPc`, `currentCallerTaint`, `currentCallerUb`) as the
## body's own last statement had seeded them (`seedCallerHeapThreadvars`),
## and nothing put them back: everything after the descent that read "the
## calling path" read the body's path instead. Two readers: (a) a SECOND
## closure call in the same expression descended with the first body's
## pc as its caller pc (`closureBodyCallerPc`), so a target in the second
## body was solved without the caller's own branch conditions (`w1r`); (b)
## `lowerHofSymbolic`'s dead-raise refutation ran under the body's pc, not
## the caller's, so the `OverflowDefect` of `x mod 10 + c` stayed live
## though the caller bounds `c` (`m5`, `m6`, `c2`: the budget before).
## Every definite verdict is pinned against the compiled program's own run
## (`pinFind`), a sat twin and a refuting twin each.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

type Box = ref object
  v: int

# --- (0a) a second closure call in one expression ---------------------------
proc w1s(c: int) =
  let f = proc(y: int): int = (if y > 0: y else: 0)
  let g = proc(y: int): int =
    if y < 0: symexTarget("hit")
    y
  if c > 5 and c < 1000:
    let k = f(1) + g(c - 10)
    if k == 1000: echo k
proc w1r(c: int) =
  let f = proc(y: int): int = (if y > 0: y else: 0)
  let g = proc(y: int): int =
    if y < 0: symexTarget("hit")
    y
  if c > 5 and c < 1000:
    let k = f(1) + g(c)
    if k == 1000: echo k
# A NESTED second call: `g(f(c), c)` descends into `g` while lowering `f`'s
# value, with no reseed between the two, so `g`'s caller pc is whatever the
# descent into `f` left. `f`'s last-walked body path is its fall-through
# (`y >= 1000`), which contradicts the caller's `c < 1000`: unrestored, the
# target in `g` was solved under that pc instead of the caller's (`n1s`
# refuted, `n1r` solved).
proc n1s(c: int) =
  let f = proc(y: int): int =
    if y < 1000: return y
    y
  let g = proc(y, z: int): int =
    if z == 500: symexTarget("hit")
    y
  if c > 5 and c < 1000:
    let k = g(f(c), c)
    if k == 1000: echo k
proc n1r(c: int) =
  let f = proc(y: int): int =
    if y < 1000: return y
    y
  let g = proc(y, z: int): int =
    if z > 1000: symexTarget("hit")
    y
  if c > 5 and c < 1000:
    let k = g(f(c), c)
    if k == 1000: echo k
# --- (0b) a capture in a checked addition, past the bound -------------------
proc m5s(xs: seq[int], c: int) =
  if c > -100 and c < 100:
    let k = xs.map(proc(x: int): int = x mod 10 + c)
    if xs.len == 10 and xs[9] == 13 and c == 2 and k[9] == 5: symexTarget("hit")
proc m5r(xs: seq[int], c: int) =
  if c > -100 and c < 100 and xs.len == 10:
    let k = xs.map(proc(x: int): int = x mod 10 + c)
    if xs[9] == 13 and c == 2 and k[9] != 5: symexTarget("hit")
proc m6s(xs: seq[int], c: int) =
  if c > -100 and c < 100:
    let b = Box(v: c)
    let k = xs.map(proc(x: int): int = x mod 10 + b.v)
    if xs.len == 10 and xs[9] == 13 and c == 2 and k[9] == 5: symexTarget("hit")
proc m6r(xs: seq[int], c: int) =
  if c > -100 and c < 100 and xs.len == 10:
    let b = Box(v: c)
    let k = xs.map(proc(x: int): int = x mod 10 + b.v)
    if xs[9] == 13 and c == 2 and k[9] != 5: symexTarget("hit")
proc c2s(a: int, c: int) =
  if c > -100 and c < 100:
    let xs = @[a, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    let k = xs.map(proc(x: int): int = x mod 10 + c)
    if k[0] == 7 and k[9] == c: symexTarget("hit")
proc c2r(a: int, c: int) =
  if c > -100 and c < 100:
    let xs = @[a, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    let k = xs.map(proc(x: int): int = x mod 10 + c)
    if k[9] != c or k[1] != 2 + c: symexTarget("hit")
# The bound matters: unbounded, `+ c` overflows for an element (`m8`), and
# where the caller's bound excludes it no element can (`m9`).
proc m8(xs: seq[int], c: int) =
  if xs.len == 10:
    discard xs.map(proc(x: int): int = x mod 10 + c)
proc m9(xs: seq[int], c: int) =
  if xs.len == 10 and c > -100 and c < 100:
    discard xs.map(proc(x: int): int = x mod 10 + c)
# --- (1) a raising body past the bound ---------------------------------------
proc u1s(xs: seq[int]) =
  if xs.len == 12 and xs[0] > 0:
    let k = xs.map(proc(x: int): int = 10 div x)
    if k[0] == 5: symexTarget("hit")
proc u3s(xs: seq[int]) =
  if xs.len == 12 and xs[11] == 0:
    discard xs.map(proc(x: int): int = 10 div x)
# A concrete length past the bound whose one free element alone can raise:
# the refuting twins are not drowned by a reachable defect.
proc u4s(a: int) =
  let xs = @[a, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let k = xs.map(proc(x: int): int = 10 div x)
  if a == 2 and k[0] == 5 and k[1] == 10: symexTarget("hit")
proc u4r(a: int) =
  let xs = @[a, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  if a == 2:
    let k = xs.map(proc(x: int): int = 10 div x)
    if k[0] != 5 or k[11] != 0: symexTarget("hit")
proc u5s(a: int) =
  let xs = @[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, a]
  discard xs.map(proc(x: int): int = 10 div x)
proc u5r(a: int) =
  let xs = @[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, a]
  if a != 0:
    discard xs.map(proc(x: int): int = 10 div x)
proc f5s(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let k = xs.filter(proc(x: int): bool = 10 div x > 2)
  if a == 1 and k.len == 4: symexTarget("hit")
proc f5r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  if a == 1:
    let k = xs.filter(proc(x: int): bool = 10 div x > 2)
    if k.len != 4: symexTarget("hit")
proc f6s(a: int) =
  let xs = @[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, a]
  discard xs.filter(proc(x: int): bool = 10 div x > 2)
# The FIRST raising element decides: element 0 raises `DivByZeroDefect`
# where `a == 0`, so a later element's `OverflowDefect` never happens.
# (The `DivByZeroDefect` is caught, so it does not stand for every target.)
proc o1s(a, c: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  try: discard xs.map(proc(x: int): int = 10 div x + c)
  except DivByZeroDefect: discard
proc o1r(a, c: int) =
  if a == 0:
    let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
    try: discard xs.map(proc(x: int): int = 10 div x + c)
    except DivByZeroDefect: symexTarget("caught")
# HRV-09e: a body raising a `CatchableError` it builds (`newException`)
# keeps the unroll's budget past the bound.
proc big(x: int): int =
  if x > 1000: raise newException(ValueError, "big")
  x
proc v1s(a, b: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  let k = xs.map(proc(x: int): int = big(x))
  if k[9] == 7: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-09d":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 644

  test "(0a) a second closure call is solved under the caller's pc":
    sat(w1s); unsat(w1r)
    sat(n1s); unsat(n1r)

  test "(0b) a capture in a checked addition past the bound is exact":
    sat(m5s); unsat(m5r)
    sat(m6s); unsat(m6r)
    sat(c2s); unsat(c2r)

  test "(0b) the overflow forks where the caller leaves it possible":
    check pinFind(m8, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinFind(m9, tRaisedExn("OverflowDefect")).status == sxUnsat

  test "(1) a raising body past the bound: the value is exact":
    sat(u1s); sat(u4s); unsat(u4r)
    sat(f5s); unsat(f5r)

  test "(1) a raising body past the bound: the raise is exact":
    check pinFind(u3s, tRaisedExn("DivByZeroDefect")).status == sxRaised
    check pinFind(u5s, tRaisedExn("DivByZeroDefect")).status == sxRaised
    check pinFind(f6s, tRaisedExn("DivByZeroDefect")).status == sxRaised
    check pinFind(u5r, tRaisedExn("DivByZeroDefect")).status == sxUnsat
    check pinFind(o1s, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinFind(o1r, tRaisedExn("OverflowDefect")).status == sxUnsat
    check pinFind(o1r, tLabel("caught")).status == sxSat

  test "HRV-09e: a body raising an exception it builds keeps the budget":
    let r = pinFind(v1s, tLabel("hit"))
    check r.status == sxUnknown
    check named(r.errors, beBudgetExhaustedUnmodelled)
