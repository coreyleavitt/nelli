## RFC-0016 HRV-09. `map` and `filter` over a seq of symbolic length with a
## closure (`x.map(proc ...)`, `xs.filter(proc ...)`), a `map` whose closure
## captures a parameter or a local, and the sequtils templates over one
## (`mapIt`, `filterIt`, `anyIt`, `allIt`, `countIt`, `foldl`, `foldr`).
##
## `map` and `filter` declined `ceUnsupportedHof` (no Z3 seq filter; a
## capturing `map` has no unary function symbol). They now unroll to
## `seqInlineThreshold` elements, each application guarded by `index < len`
## (the seq index loop's model); a length past the bound is the deposit
## `beBudgetExhaustedUnmodelled`, tainted, so an UNSAT is withheld and a SAT
## replay-gated there only. Every definite verdict is pinned against the
## compiled program's own run, a sat twin and a refuting twin each.
## `foldl` over a parameter seq declined `feUnsupportedOp` (`lent/unlisted`):
## the scan did not list `nnkPragmaExpr`, the `a {.inject.}` of its body.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- map, capture-free -------------------------------------------------------
proc m1s(xs: seq[int]) =
  let k = xs.map(proc(x: int): int = x mod 10 + 1)
  if xs.len == 2 and xs[1] == 4 and k[1] == 5: symexTarget("hit")
proc m1r(xs: seq[int]) =
  if xs.len == 2:
    let k = xs.map(proc(x: int): int = x mod 10 + 1)
    if xs[1] == 4 and k[1] != 5: symexTarget("hit")
# --- map capturing a parameter / a local ------------------------------------
proc m2s(xs: seq[int], c: int) =
  if c > -100 and c < 100:
    let k = xs.map(proc(x: int): int = x mod 10 + c)
    if xs.len == 2 and xs[1] == 13 and c == 2 and k[1] == 5: symexTarget("hit")
proc m2r(xs: seq[int], c: int) =
  if c > -100 and c < 100:
    if xs.len == 2:
      let k = xs.map(proc(x: int): int = x mod 10 + c)
      if xs[1] == 13 and c == 2 and k[1] != 5: symexTarget("hit")
proc m3s(xs: seq[int], c: int) =
  if c > -100 and c < 100:
    let d = c * 2
    let k = xs.map(proc(x: int): int = x mod 10 + d)
    if xs.len == 1 and xs[0] == 3 and c == 4 and k[0] == 11: symexTarget("hit")
proc m3r(xs: seq[int], c: int) =
  if c > -100 and c < 100:
    let d = c * 2
    if xs.len == 1:
      let k = xs.map(proc(x: int): int = x mod 10 + d)
      if xs[0] == 3 and c == 4 and k[0] != 11: symexTarget("hit")
# --- filter ------------------------------------------------------------------
proc f1s(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len == 3 and k.len == 2 and k[1] == 7: symexTarget("hit")
proc f1r(xs: seq[int]) =
  if xs.len == 3:
    let k = xs.filter(proc(x: int): bool = x > 0)
    if k.len > 3: symexTarget("hit")
proc f1r2(xs: seq[int]) =
  if xs.len == 2:
    let k = xs.filter(proc(x: int): bool = x > 0)
    if xs[0] > 0 and xs[1] > 0 and k.len != 2: symexTarget("hit")
proc f2s(xs: seq[int], c: int) =
  let k = xs.filter(proc(x: int): bool = x > c)
  if xs.len == 2 and c == 5 and xs[0] == 9 and xs[1] == 1 and k.len == 1:
    symexTarget("hit")
proc f2r(xs: seq[int], c: int) =
  if xs.len == 2:
    let k = xs.filter(proc(x: int): bool = x > c)
    if c == 5 and xs[0] == 9 and xs[1] == 1 and k.len != 1:
      symexTarget("hit")
# --- a raise in the body: only for an element the seq holds -----------------
proc r1(xs: seq[int]) =
  if xs.len == 1:
    discard xs.map(proc(x: int): int = 10 div x)
    symexTarget("hit")
proc r2(xs: seq[int]) =
  if xs.len == 1 and xs[0] > 0:
    discard xs.map(proc(x: int): int = 10 div x)
    symexTarget("hit")
# --- past the bound: declined by name ---------------------------------------
proc b1(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len == 9 and k.len == 9: symexTarget("hit")
proc b2(xs: seq[int]) =
  let k = xs.map(proc(x: int): int = x mod 10)
  if xs.len == 9 and k[8] == 3: symexTarget("hit")
# --- HRV-09b: a concrete length past the bound is the budget deposit -------
proc c1(a: int) =
  let xs = @[1, 2, 3, 4, 5, 6, 7, 8, 9, a]
  let k = xs.filter(proc(x: int): bool = x > 3)
  if k.len == 7: symexTarget("hit")
# --- the sequtils templates --------------------------------------------------
proc t1s(xs: seq[int]) =
  if xs.len == 2 and xs.anyIt(it == 3) and xs[0] == 1: symexTarget("hit")
proc t1r(xs: seq[int]) =
  if xs.len == 2 and xs[0] != 3 and xs[1] != 3 and xs.anyIt(it == 3):
    symexTarget("hit")
proc t2s(xs: seq[int]) =
  if xs.len == 2 and xs.allIt(it > 0) and xs[0] == 1: symexTarget("hit")
proc t2r(xs: seq[int]) =
  if xs.len == 2 and xs[0] <= 0 and xs.allIt(it > 0): symexTarget("hit")
proc t3s(xs: seq[int]) =
  if xs.len == 3 and xs.countIt(it == 3) == 2: symexTarget("hit")
proc t3r(xs: seq[int]) =
  if xs.len == 2 and xs.countIt(it == 3) == 3: symexTarget("hit")
proc t4s(xs: seq[int]) =
  let k = xs.mapIt(it mod 10)
  if xs.len == 2 and xs[1] == 14 and k[1] == 4: symexTarget("hit")
proc t4r(xs: seq[int]) =
  if xs.len == 2:
    let k = xs.mapIt(it mod 10)
    if xs[1] == 14 and k[1] != 4: symexTarget("hit")
proc t5s(xs: seq[int]) =
  if xs.len == 3 and xs.filterIt(it > 0).len == 2: symexTarget("hit")
proc t5r(xs: seq[int]) =
  if xs.len == 2 and xs.filterIt(it > 0).len > 2: symexTarget("hit")
proc t6s(xs: seq[int]) =
  if xs.len == 2 and xs[0] == 2 and xs[1] == 4 and
     xs.foldl(a xor b, 0) == 6: symexTarget("hit")
proc t6r(xs: seq[int]) =
  if xs.len == 2 and xs[0] == 2 and xs[1] == 4 and
     xs.foldl(a xor b, 0) != 6: symexTarget("hit")
proc t7s(xs: seq[int]) =
  if xs.len == 2 and xs[0] == 2 and xs[1] == 4 and
     xs.foldr(a xor b) == 6: symexTarget("hit")
proc t7r(xs: seq[int]) =
  if xs.len == 2 and xs[0] == 2 and xs[1] == 4 and
     xs.foldr(a xor b) != 6: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-09":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 620

  test "map over a seq of unknown length":
    sat(m1s); unsat(m1r)
    sat(m2s); unsat(m2r)
    sat(m3s); unsat(m3r)

  test "filter over a seq of unknown length":
    sat(f1s); unsat(f1r); unsat(f1r2)
    sat(f2s); unsat(f2r)

  test "a body's raise is forked only for an element the seq holds":
    check pinFind(r1, tRaisedExn("DivByZeroDefect")).status == sxRaised
    check pinFind(r2, tRaisedExn("DivByZeroDefect")).status == sxUnsat

  test "HRV-09c: past the bound a pure body is exact (a recursive count, a lambda)":
    for f in [pinFind(b1, tLabel("hit")), pinFind(b2, tLabel("hit"))]:
      check f.status == sxSat
      check not named(f.errors, beBudgetExhaustedUnmodelled)

  test "HRV-09c: a concrete length past seqInlineThreshold is exact":
    let r = pinFind(c1, tLabel("hit"))
    check r.status == sxSat
    check not named(r.errors, beBudgetExhaustedUnmodelled)
    check not named(r.errors, ceUnsupportedHof)

  test "the sequtils templates over a seq of unknown length":
    sat(t1s); unsat(t1r)
    sat(t2s); unsat(t2r)
    sat(t3s); unsat(t3r)
    sat(t4s); unsat(t4r)
    sat(t5s); unsat(t5r)
    sat(t6s); unsat(t6r)
    sat(t7s); unsat(t7r)
