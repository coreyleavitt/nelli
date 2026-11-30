## RFC-0016 HRV-09b. `map` and `filter` with a closure where HRV-09's
## bounded unroll did not apply.
##
## (2) A body that reaches the heap (a captured ref it reads or writes, or a
## proc value it calls) over a seq of unknown length. The unroll applies it
## per element, guarded by `index < len`; its heap effects are now guarded
## too: the heap after application `i` is `ite(i < len, exit_i, before_i)`,
## so an element the seq does not hold writes nothing. Exact, as HRV-09's
## pure bodies; a length past the bound is HRV-09's budget deposit.
##
## (1) A concrete length above `seqInlineThreshold` took the old axiom path
## (`filter` declined `ceUnsupportedHof`; a capturing `map` declined; a
## capture-free `int -> int` `map` mapped an unconstrained symbol). It now
## takes the same unroll: the first `seqInlineThreshold` elements modelled,
## the rest the named budget `beBudgetExhaustedUnmodelled` (its overflow
## condition is `true`), so the verdict is an honest `sxUnknown` by that name.
## The bound is not raised; an exact model past it is HRV-09c.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

type Box = ref object
  v: int

# --- (2) a body that writes the heap, unknown length -------------------------
proc h1s(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    b.v = b.v + 1
    x)
  if xs.len == 2 and b.v == 2 and k.len == 2: symexTarget("hit")
proc h1r(xs: seq[int]) =
  if xs.len == 2:
    let b = Box(v: 0)
    let k = xs.map(proc(x: int): int =
      b.v = b.v + 1
      x)
    if b.v != 2 or k.len != 2: symexTarget("hit")
proc h2s(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.filter(proc(x: int): bool =
    if x > 0: b.v = b.v + x
    x > 0)
  if xs.len == 3 and k.len == 2 and b.v == 12 and xs[0] == 5:
    symexTarget("hit")
proc h2r(xs: seq[int]) =
  if xs.len == 3 and xs[0] > 0 and xs[0] < 100 and xs[1] <= 0 and
     xs[2] > 0 and xs[2] < 100:
    let b = Box(v: 0)
    let k = xs.filter(proc(x: int): bool =
      if x > 0: b.v = b.v + x
      x > 0)
    if b.v != xs[0] + xs[2] or k.len != 2: symexTarget("hit")
# --- (2) a body that reads the heap, unknown length --------------------------
proc h3s(xs: seq[int], c: int) =
  if c > -100 and c < 100:
    let b = Box(v: c)
    let k = xs.map(proc(x: int): int = x mod 10 + b.v)
    if xs.len == 2 and xs[1] == 13 and c == 2 and k[1] == 5:
      symexTarget("hit")
proc h3r(xs: seq[int], c: int) =
  if c > -100 and c < 100 and xs.len == 2:
    let b = Box(v: c)
    let k = xs.map(proc(x: int): int = x mod 10 + b.v)
    if xs[1] == 13 and c == 2 and k[1] != 5: symexTarget("hit")
# --- (2) a body that calls a captured closure value (`*`) -------------------
# Unrolled now; the capture of a closure value is its own gap
# (`seUnsupportedCompoundSortLeaf`, HRV-09c), so the verdict stays unknown.
proc h4s(xs: seq[int]) =
  let g = proc(y: int): int = y mod 7
  let k = xs.map(proc(x: int): int = g(x) + 1)
  if xs.len == 2 and xs[0] == 9 and k[0] == 3: symexTarget("hit")
proc h4r(xs: seq[int]) =
  if xs.len == 2:
    let g = proc(y: int): int = y mod 7
    let k = xs.map(proc(x: int): int = g(x) + 1)
    if xs[0] == 9 and k[0] != 3: symexTarget("hit")
# --- (2) concrete length within the bound: the inline unroll ----------------
proc h5s(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 2, 3]
  let k = xs.filter(proc(x: int): bool =
    b.v = b.v + 1
    x > 1)
  if b.v == 3 and k.len == 3: symexTarget("hit")
proc h5r(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 2, 3]
  let k = xs.filter(proc(x: int): bool =
    b.v = b.v + 1
    x > 1)
  if b.v != 3 or k.len < 2: symexTarget("hit")
# --- (1) a concrete length above the bound ------------------------------------
proc c1(a: int) =
  let xs = @[1, 2, 3, 4, 5, 6, 7, 8, 9, a]
  let k = xs.filter(proc(x: int): bool = x > 3)
  if k.len == 7: symexTarget("hit")
proc c2(a: int, c: int) =
  if c > -100 and c < 100:
    let xs = @[a, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    let k = xs.map(proc(x: int): int = x mod 10 + c)
    if k[0] == 7: symexTarget("hit")
proc c3(a: int) =
  let xs = @[a, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let k = xs.map(proc(x: int): int = x mod 10)
  if k[0] == 7: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-09b":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 635

  test "a heap-writing body over a seq of unknown length":
    sat(h1s); unsat(h1r)
    sat(h2s); unsat(h2r)

  test "a heap-reading body over a seq of unknown length":
    sat(h3s); unsat(h3r)

  test "HRV-09c: a body calling a captured closure value is exact (the capture contributes no sort)":
    let f = pinFind(h4s, tLabel("hit"))
    check f.status == sxSat
    check not named(f.errors, seUnsupportedCompoundSortLeaf)
    unsat(h4r)

  test "a heap-writing body over a concrete length within the bound":
    sat(h5s); unsat(h5r)

  test "HRV-09c: a concrete length above the bound is exact (a lambda, a recursive count)":
    template exact(f: untyped) =
      let r = pinFind(f, tLabel("hit"))
      check r.status == sxSat
      check not named(r.errors, beBudgetExhaustedUnmodelled)
    exact(c1); exact(c3)
    # HRV-09d (0): `c2`'s `x mod 10 + c` reads a capture in a checked addition;
    # its overflow fork is not refuted by the purity check, so the unroll's
    # budget stands.
    let r2 = pinFind(c2, tLabel("hit"))
    check r2.status == sxUnknown
    check named(r2.errors, beBudgetExhaustedUnmodelled)
