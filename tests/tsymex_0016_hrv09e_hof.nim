## RFC-0016 HRV-09e. The remainder of HRV-09d's `map`/`filter` past
## `seqInlineThreshold`.
##
## (a) A body that calls a named proc with a raise or a second return
## (`big(x)`, `two(x)`) was the budget past the bound. The cause, by probe,
## was not the exception object (the raise path's heap and allocation
## counters were unchanged: `sameHeap` held): a call the walker does not
## inline binds its value to a fresh constant `<ret>_c<N>` and conjoins
## `c == value` to each returning path, so the exit-coverage fact (and the
## arm's value) mentioned a constant that is no function of the element,
## and the partition check "`ok(i)` or a live raise, exhaustively" failed on
## `x <= 1000 and c /= x`. Each such equation is now eliminated where it
## sits (`lowerHofSymbolic`: `elimConj`/`elimTerm`).
## (b) An application that certainly happens (a concrete length past the
## bound: the guard folds to `true`) moves an epoch exactly as an unguarded
## call does; only one that may not happen (a free length) stays declined.
## (c) Definitional lemmas of the kept count, instantiated at the first few
## indices and at `len - 1`, close the prefix refutations over a free length.
## (d) A `map` whose result is a string, a tuple, an object, a seq or a ref
## kept the unroll: the one descent minted a name (`degradeSymCounter`
## moved). HRV-09f traced it to the descent's own structured result
## (`__closureRet.structured#<N>`) and made those results exact.
## Every definite verdict is pinned against the compiled program's own run
## (`pinFind`), a sat twin and a refuting twin each.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Box = ref object
    v: int
  Pt = object
    a: int
    b: bool
  Col = enum cR, cG, cB

# --- (a) a named callee with a raise, or a second return ---------------------
proc big(x: int): int =
  if x > 1000: raise newException(ValueError, "big")
  x
proc v1s(a, b: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  let k = xs.map(proc(x: int): int = big(x))
  if k[9] == 7: symexTarget("hit")
proc v1r(a, b: int) =
  if a > 1000 or b > 1000: return
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  let k = xs.map(proc(x: int): int = big(x))
  if k[9] != b: symexTarget("hit")
proc v2(a, b: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  discard xs.map(proc(x: int): int = big(x))
proc v3s(a, b: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  try:
    discard xs.map(proc(x: int): int = big(x))
  except ValueError as ex:
    if ex.msg == "big": symexTarget("hit")
proc v3r(a, b: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  try:
    discard xs.map(proc(x: int): int = big(x))
  except ValueError as ex:
    if ex.msg != "big": symexTarget("hit")
proc two(x: int): int =
  if x > 5: return 1
  return 2
proc br1(a, b: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  let k = xs.map(proc(x: int): int = two(x))
  if k[9] == 2 and b <= 5: symexTarget("hit")
proc br2(a, b: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, b]
  let k = xs.map(proc(x: int): int = two(x))
  if k[9] == 2 and b > 5: symexTarget("hit")

# --- (b) an epoch havoc ------------------------------------------------------
proc ext(b: Box) {.symexOpaque.} =
  b.v = 7
proc e3(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): int =
    ext(b)
    x + b.v)
  if k[0] == 9: symexTarget("hit")
proc e4(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): int =
    ext(b)
    x + b.v)
  if k.len != 10: symexTarget("hit")

# --- (c) an inductive filter refutation over a free length -------------------
proc c1r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len >= 1 and xs[0] > 0 and k.len == 0: symexTarget("hit")
proc c2r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len > 0 and k.len == xs.len and xs[xs.len - 1] <= 0: symexTarget("hit")
proc c3r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if k.len > 0 and k[0] <= 0: symexTarget("hit")
proc c4r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len > 2 and xs[0] > 0 and xs[1] > 0 and k.len < 2: symexTarget("hit")
proc c5r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  let m = k.filter(proc(x: int): bool = x > 5)
  if m.len > xs.len: symexTarget("hit")
proc c7r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if k.len > 2 and k[2] <= 0: symexTarget("hit")
proc c6s(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len == 3 and k.len == 2: symexTarget("hit")
proc c8s(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if k.len > 1 and k[1] == 7: symexTarget("hit")

# --- (d) a result the element arrays do not fit ------------------------------
proc d1(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): string = (if x > 0: "p" else: "n"))
  if k[0] == "n": symexTarget("hit")
proc d2(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): (int, bool) = (x, x > 0))
  if k[0][1] == false: symexTarget("hit")
proc d5(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Pt = Pt(a: x, b: x > 0))
  if k[0].a == 3: symexTarget("hit")
proc d8(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): string = $x)
  if k[0] == "3": symexTarget("hit")
proc d3(a: float) =
  let xs = @[a, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0]
  let k = xs.map(proc(x: float): float = x + 1.0)
  if k[0] > 5.0: symexTarget("hit")
proc d6(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Col = (if x > 0: cR else: cB))
  if k[0] == cB: symexTarget("hit")
proc d7(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): int8 = int8(x and 7))
  if k[0] == 3: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template budget(f: untyped) =
  let r = pinFind(f, tLabel("hit"))
  check r.status == sxUnknown
  check named(r.errors, beBudgetExhaustedUnmodelled)

suite "HRV-09e":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 649

  test "(a) a body calling a named proc with a raise is exact past the bound":
    sat(v1s); unsat(v1r)
    check pinFind(v2, tRaisedExn("ValueError")).status == sxRaised
    sat(v3s); unsat(v3r)

  test "(a) a named callee with two returns is exact past the bound":
    sat(br1); unsat(br2)

  test "(b) an epoch moved by an application that certainly happens":
    for f in [pinFind(e3, tLabel("hit")), pinFind(e4, tLabel("hit"))]:
      check f.status == sxUnknown
      check named(f.errors, feOpaqueEffectHavoc)
      check not named(f.errors, ceUnsupportedHof)

  test "(c) a filter refutation over a free length":
    unsat(c1r); unsat(c2r); unsat(c3r); unsat(c4r); unsat(c5r); unsat(c7r)
    sat(c6s); sat(c8s)

  test "(d) a scalar-leaved result is exact":
    sat(d3); sat(d6); sat(d7)

  test "(d) a string, tuple or object result is exact (HRV-09f; was the budget)":
    # RFC-0016 HRV-09f: the one descent's own structured result is no
    # placeholder; refuting twins in `tsymex_0016_hrv09f_hof`.
    sat(d1); sat(d2); sat(d5); sat(d8)
