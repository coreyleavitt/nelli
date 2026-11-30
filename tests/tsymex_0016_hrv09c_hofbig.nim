## RFC-0016 HRV-09c. `map` and `filter` with a closure past `seqInlineThreshold`.
##
## (1) A PURE body (no raise, no write to a capture or the heap, no nested
## closure descent) is modelled for every length at once, with one body
## descent at a free index (`lowerHofSymbolic`): a `map` result is the Z3
## lambda `lambda i. body(xs[i])` over the seq's own length; a `filter` is
## the recursive count `cnt(n)` (`Z3_add_rec_def`) with element `k` at
## `nth(k, 0)`. Exact for a symbolic length past the bound, a free length,
## and a concrete length past the bound (the former budget deposit
## `beBudgetExhaustedUnmodelled`, `c1` and `c3` of HRV-09b). A body whose
## checked addition reads a capture (`x mod 10 + c`: `m5`, `m6`, `c2`) is
## still the budget past the bound, pinned as HRV-09d's first remainder: its
## `OverflowDefect` fork is dead only under the caller's bound on `c`, and
## the purity check does not refute it. The bound is not
## raised: a body a lambda cannot carry (a raise, a heap write) keeps the
## bounded unroll and its named budget past it.
## (2) A body calling a captured closure value: the capture contributed no
## funcSym domain sort (`seUnsupportedCompoundSortLeaf`); it contributes
## none now, and the call is a closure call like any other.
## (3) A body that havocs a heap epoch (an opaque call) declines
## `ceUnsupportedHof` in `applyClosureGuarded`, pinned.
## Every definite verdict is pinned against the compiled program's own run
## (`pinFind`), a sat twin and a refuting twin each.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

type Box = ref object
  v: int

# --- (1) map, symbolic length past the bound ---------------------------------
proc m1s(xs: seq[int]) =
  let k = xs.map(proc(x: int): int = x mod 10)
  if xs.len == 9 and k[8] == 3: symexTarget("hit")
proc m1r(xs: seq[int]) =
  if xs.len == 9:
    let k = xs.map(proc(x: int): int = x mod 10)
    if xs[8] == 13 and k[8] != 3: symexTarget("hit")
# --- (1) map, a free length --------------------------------------------------
proc m2s(xs: seq[int]) =
  let k = xs.map(proc(x: int): int = x mod 10 + 1)
  if xs.len > 20 and k[20] == 7 and k.len == xs.len: symexTarget("hit")
proc m2r(xs: seq[int]) =
  let k = xs.map(proc(x: int): int = x mod 10 + 1)
  if xs.len > 20 and (k[20] != xs[20] mod 10 + 1 or k.len != xs.len):
    symexTarget("hit")
# --- (1) map, a branching body (implicit and explicit exits) ----------------
proc m3s(xs: seq[int]) =
  let k = xs.map(proc(x: int): int = (if x > 0: 1 else: 2))
  if xs.len == 12 and xs[11] > 0 and k[11] == 1 and k[0] == 2: symexTarget("hit")
proc m3r(xs: seq[int]) =
  if xs.len == 12:
    let k = xs.map(proc(x: int): int = (if x > 0: 1 else: 2))
    if xs[11] <= 0 and k[11] != 2: symexTarget("hit")
proc m4s(xs: seq[int]) =
  let k = xs.map(proc(x: int): int =
    if x > 5: return 10
    if x > 0: return 1
    return 0)
  if xs.len == 11 and k[10] == 10 and k[9] == 1 and k[0] == 0: symexTarget("hit")
proc m4r(xs: seq[int]) =
  if xs.len == 11:
    let k = xs.map(proc(x: int): int =
      if x > 5: return 10
      if x > 0: return 1
      return 0)
    if k[10] != 10 and k[10] != 1 and k[10] != 0: symexTarget("hit")
# --- (1) map, a capture, and a heap-reading body ------------------------------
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
# --- (1) map to another element type ----------------------------------------
proc m7s(xs: seq[int]) =
  let k = xs.map(proc(x: int): bool = x > 3)
  if xs.len == 10 and k[9] and xs[9] == 5: symexTarget("hit")
proc m7r(xs: seq[int]) =
  if xs.len == 10:
    let k = xs.map(proc(x: int): bool = x > 3)
    if k[9] and xs[9] == 2: symexTarget("hit")
# --- (1) map and filter over a concrete length past the bound --------------
proc c1s(a: int) =
  let xs = @[1, 2, 3, 4, 5, 6, 7, 8, 9, a]
  let k = xs.filter(proc(x: int): bool = x > 3)
  if k.len == 7: symexTarget("hit")
proc c1r(a: int) =
  let xs = @[1, 2, 3, 4, 5, 6, 7, 8, 9, a]
  let k = xs.filter(proc(x: int): bool = x > 3)
  if k.len == 8 or k.len < 6: symexTarget("hit")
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
proc c3s(a: int) =
  let xs = @[a, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let k = xs.map(proc(x: int): int = x mod 10)
  if k[0] == 7: symexTarget("hit")
proc c3r(a: int) =
  let xs = @[a, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let k = xs.map(proc(x: int): int = x mod 10)
  if k[9] != 0 or k.len != 10: symexTarget("hit")
# --- (1) filter, symbolic length past the bound ------------------------------
proc f1s(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len == 9 and k.len == 9: symexTarget("hit")
proc f1r(xs: seq[int]) =
  if xs.len == 9 and xs[0] <= 0:
    let k = xs.filter(proc(x: int): bool = x > 0)
    if k.len == 9: symexTarget("hit")
proc f2s(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len == 10 and k.len == 2 and k[1] == 7 and xs[9] == 7: symexTarget("hit")
proc f2r(xs: seq[int]) =
  if xs.len == 10 and xs[0] > 0:
    let k = xs.filter(proc(x: int): bool = x > 0)
    if k[0] != xs[0]: symexTarget("hit")
proc f3s(xs: seq[int], c: int) =
  let k = xs.filter(proc(x: int): bool = x > c)
  if xs.len == 10 and c == 5 and xs[9] == 9 and xs[0] == 1 and k.len == 1:
    symexTarget("hit")
proc f3r(xs: seq[int], c: int) =
  if xs.len == 10:
    let k = xs.filter(proc(x: int): bool = x > c)
    if c == 5 and xs[9] == 9 and k.len == 0: symexTarget("hit")
# --- (1) filter, a free length ----------------------------------------------
proc f4s(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len > 20 and k.len == 0: symexTarget("hit")
proc f4r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if k.len > xs.len: symexTarget("hit")
# --- the bound is not raised: a body with a raise keeps the unroll ----------
proc u1(xs: seq[int]) =
  if xs.len == 12 and xs[0] > 0:
    let k = xs.map(proc(x: int): int = 10 div x)
    if k[0] == 5: symexTarget("hit")
proc u2(xs: seq[int]) =
  if xs.len == 1:
    discard xs.map(proc(x: int): int = 10 div x)
    symexTarget("hit")
# --- (2) a body calling a captured closure value ----------------------------
proc g1s(xs: seq[int]) =
  let g = proc(y: int): int = y mod 7
  let k = xs.map(proc(x: int): int = g(x) + 1)
  if xs.len == 2 and xs[0] == 9 and k[0] == 3: symexTarget("hit")
proc g1r(xs: seq[int]) =
  if xs.len == 2:
    let g = proc(y: int): int = y mod 7
    let k = xs.map(proc(x: int): int = g(x) + 1)
    if xs[0] == 9 and k[0] != 3: symexTarget("hit")
proc g2s(xs: seq[int]) =
  let g = proc(y: int): bool = y mod 7 == 0
  let k = xs.filter(proc(x: int): bool = g(x))
  if xs.len == 3 and xs[0] == 14 and xs[1] == 1 and xs[2] == 21 and k.len == 2:
    symexTarget("hit")
proc g2r(xs: seq[int]) =
  if xs.len == 3 and xs[0] == 14 and xs[1] == 1 and xs[2] == 21:
    let g = proc(y: int): bool = y mod 7 == 0
    let k = xs.filter(proc(x: int): bool = g(x))
    if k.len != 2 or k[1] != 21: symexTarget("hit")
# --- (3) a body that havocs a heap epoch -------------------------------------
proc ext(b: Box) {.symexOpaque.} =
  b.v = 7
proc e1(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x + b.v)
  if xs.len == 2 and k[0] == 9: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-09c":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 643

  test "map over a symbolic length past the bound":
    sat(m1s); unsat(m1r)
    sat(m2s); unsat(m2r)

  test "map with a branching body":
    sat(m3s); unsat(m3r)
    sat(m4s); unsat(m4r)

  test "HRV-09d (0): a capture in a checked addition, `x mod 10 + c`, is the budget":
    # The body's `+ c` forks an `OverflowDefect` dead only under the caller's
    # bound on `c`; the purity check does not refute it (probe: the fork's
    # condition is the bit-vector overflow of `bvsrem(x, 10) + c`), so past
    # the bound the unroll runs and deposits its budget. Pinned as it is.
    template budget(f: untyped) =
      let r = pinFind(f, tLabel("hit"))
      check r.status == sxUnknown
      check named(r.errors, beBudgetExhaustedUnmodelled)
    budget(m5s); budget(m5r)
    budget(m6s); budget(m6r)
    budget(c2s); budget(c2r)

  test "map to another element type":
    sat(m7s); unsat(m7r)

  test "map and filter over a concrete length past the bound (HRV-09b's c1 and c3)":
    sat(c1s); unsat(c1r)
    sat(c3s); unsat(c3r)

  test "filter over a symbolic length past the bound":
    sat(f1s); unsat(f1r)
    sat(f2s); unsat(f2r)
    sat(f3s); unsat(f3r)

  test "filter over a free length":
    sat(f4s); unsat(f4r)

  test "the bound is not raised: a body with a raise keeps the unroll":
    let r = pinFind(u1, tLabel("hit"))
    check r.status == sxUnknown
    check named(r.errors, beBudgetExhaustedUnmodelled)
    check pinFind(u2, tRaisedExn("DivByZeroDefect")).status == sxRaised

  test "(2) a body calling a captured closure value is exact":
    for f in [pinFind(g1s, tLabel("hit")), pinFind(g2s, tLabel("hit"))]:
      check f.status == sxSat
      check not named(f.errors, seUnsupportedCompoundSortLeaf)
    unsat(g1r); unsat(g2r)

  test "(3) a body that havocs a heap epoch declines by name":
    let r = pinFind(e1, tLabel("hit"))
    check r.status == sxUnknown
    check named(r.errors, ceUnsupportedHof)
