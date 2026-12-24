## RFC-0016 HRV-09h. A `map` whose body makes an opaque call (the havoc's
## taint no longer drops the body's value arms: the length and every value
## that does not flow from the opaque result stay exact, the havocked values
## are fresh per element); an allocating `map` body past the bound that
## raises; one-round `filter` instantiation.
##
## Every definite verdict is pinned against the compiled program's own run
## (`pinFind`), a sat twin and a refuting twin each; every refutation is
## also run natively over a range of inputs here.
import std/[unittest, strutils, sequtils, sets]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Box = ref object
    v: int

proc ext(b: Box) {.symexOpaque.} =
  b.v = 7
proc ext2(b: Box; x: int) {.symexOpaque.} =
  b.v = x and 1023
proc ext3(b: Box; x: int) {.symexOpaque.} =
  b.v = x * 3

# --- (1) a map body that makes an opaque call, within the bound -------------
# A havocked value read back (`b.v`): fresh per element, bounded by the body.
proc h1(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    (x and 255) + (b.v and 255))
  if k[0] >= 7 and a == 2: symexTarget("hit")
proc h1r(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    (x and 255) + (b.v and 255))
  if k[0] > 510 or k[1] < 0: symexTarget("hit")
# The length, whatever the body does.
proc h2(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    x)
  if k.len == 2 and a == 4: symexTarget("hit")
proc h2r(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    x)
  if k.len != 2: symexTarget("hit")
# A value that does not flow from the opaque call.
proc h3(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    x)
  if k[1] == 5: symexTarget("hit")
proc h3r(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    x)
  if k[1] != c or k[0] != a: symexTarget("hit")
# Two elements' havocked values are not forced equal (a refutation of
# `k[0] != k[1]` would be a false `sxUnsat`: natively `@[1, 2]` reaches it).
proc h4(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext2(b, x)
    b.v)
  if k[0] != k[1]: symexTarget("hit")
proc h4s(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext2(b, x)
    (b.v and 15) + 100)
  if k[1] >= 100 and c == 1: symexTarget("hit")
proc h4r(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext2(b, x)
    (b.v and 15) + 100)
  if k[0] < 100 or k[1] > 115: symexTarget("hit")
# The same over an opaque call that may raise (`x * 3` overflows): HRV-09j (straight-line too, `tsymex_0016_hrv09i_havocsym` `u2`).
proc h4o(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext3(b, x)
    (b.v and 15) + 100)
  if k[0] < 100 or k[1] > 115: symexTarget("hit")
# An explicit `return` after the opaque call.
proc h5(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    if x > 3: return x - 1
    return x + 1)
  if k[0] == 9: symexTarget("hit")
proc h5r(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    if x > 3: return x - 1
    return x + 1)
  if k[0] == a or k[1] == c: symexTarget("hit")
# Three elements, a value through the havoc that cancels.
proc h6(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2]
  let k = xs.map(proc(x: int): int =
    ext(b)
    x + (b.v and 0))
  if k[0] == 9: symexTarget("hit")
proc h6r(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2]
  let k = xs.map(proc(x: int): int =
    ext(b)
    x + (b.v and 0))
  if k.len != 3 or k[2] != 2 or k[0] != a: symexTarget("hit")

# --- (1) a free length: the symbolic model, the havoc lifted (HRV-09i) -------
proc v1r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if xs.len == 2 and k.len != 2: symexTarget("hit")
proc v2r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if xs.len == 2 and k[1] != xs[1]: symexTarget("hit")

# --- (1) past the bound: the symbolic model too (HRV-09i) ---------------------
proc p1r(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if k.len != 10: symexTarget("hit")

# --- (2) an allocating map body past the bound that raises -------------------
proc d1(xs: seq[int]) =
  try:
    let k = xs.map(proc(x: int): Box =
      if x == 5: raise newException(ValueError, "five")
      Box(v: x))
    if k.len > 9 and k[9].v == 4: symexTarget("hit")
  except ValueError:
    discard

# --- (3) a filter refutation that needs a chain of instances ------------------
proc f1(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0 and x < 4)
  if k.len > 2 and k[0] >= 0 and k[0] < k.len and k[k[0]] == 3:
    symexTarget("hit")
proc f1r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0 and x < 4)
  if k.len > 2 and k[0] >= 0 and k[0] < k.len and k[k[0]] <= 0:
    symexTarget("hit")

# --- (4) a havocked body whose arithmetic may overflow -----------------------
# `x + b.v` over the havocked cell is an unbounded sum bound to the call's
# result: the binding holds only where the body survived its own
# `OverflowDefect`, so that raise stays reachable (`n` near `high(int)`).
proc o1(n: int) =
  let b = Box(v: 0)
  let f = proc(x: int): int =
    ext(b)
    x + b.v
  if f(n) == 9 and n == 2: symexTarget("hit")
proc o2(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext(b)
    x + b.v)
  if k[0] == 9 and a == 2: symexTarget("hit")
# The refuting twin: a masked sum never overflows.
proc o1r(n: int) =
  let b = Box(v: 0)
  let f = proc(x: int): int =
    ext(b)
    (x and 255) + (b.v and 255)
  if f(n) == 9 and n == 2: symexTarget("hit")

proc raisesOverflow(f: proc()): bool =
  try: f()
  except OverflowDefect: result = true

template expect(f: untyped; want: SymexStatusKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint astToStr(f) & ": " & $r.status & " " & show(r.errors)
    check r.status == want
template sat(f: untyped) = expect(f, sxSat)
template unsat(f: untyped) = expect(f, sxUnsat)

suite "HRV-09h":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 695

  test "native: the refuting twins never reach the label":
    symexCaptureBegin()
    for a in -20 .. 20:
      h6r(a); p1r(a)
      for c in -20 .. 20:
        h1r(a, c); h2r(a, c); h3r(a, c); h4r(a, c); h4o(a, c); h5r(a, c)
    for n in 0 .. 12:
      for v in -3 .. 6:
        var xs = newSeq[int](n)
        for j in 0 ..< n: xs[j] = v + j
        v1r(xs); v2r(xs); f1r(xs)
    check "hit" notin symexCaptureEnd()
    check raisesOverflow(proc() = h4o(high(int), 0))   # WIN-F3a: the raise is native
    for f in [proc() = h1(2, 0), proc() = h2(4, 0), proc() = h3(0, 5),
              proc() = h4(1, 2), proc() = h4s(0, 1), proc() = h5(10, 0),
              proc() = h6(9), proc() = f1(@[2, 1, 3])]:
      symexCaptureBegin()
      f()
      check "hit" in symexCaptureEnd()

  test "(1) an opaque call's havoc binds the body's value arms":
    sat(h1); unsat(h1r)
    sat(h2); unsat(h2r)
    sat(h3); unsat(h3r)
    sat(h4s); unsat(h4r)
    sat(h5); unsat(h5r)
    sat(h6); unsat(h6r)

  test "(1) two elements' havocs are not forced equal":
    let r = pinFind(h4, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status in {sxSat, sxUnknown}

  test "(1) an opaque call in the body that may raise refutes nothing (HRV-09j)":
    let r = pinFind(h4o, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    # RFC-0016 WIN-F3a: was `sxUnknown` (the first havoc model was refuted).
    # `ext3` writes `x * 3`, which overflows natively for a large `x`
    # (`h4o(high(int), 0)` raises `OverflowDefect` inside the call, checked
    # in the native test below), so the claim the replay confirms once the
    # candidate is refined under the sampled calls is the native truth.
    check r.status == sxRaised
    check named(r.errors, feOpaqueEffectHavoc)

  test "(1) a free length is exact (HRV-09i: the havoc lifted per index)":
    # Was the unroll's budget deposit (`sxUnknown`); the sat twins are
    # `tsymex_0016_hrv09i_havocsym` `v1`, `p1`.
    unsat(v1r); unsat(v2r)

  test "(1) past the bound the havocked map is exact (HRV-09i)":
    unsat(p1r)

  test "(2) an allocating body past the bound that raises (HRV-09j)":
    let r = pinFind(d1, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check named(r.errors, beBudgetExhaustedUnmodelled)

  test "(3) a filter refutation through an instance's own read":
    sat(f1); unsat(f1r)

  test "(4) a havocked body's overflow stays reachable":
    check raisesOverflow(proc() = o1(high(int)))
    check raisesOverflow(proc() = o2(high(int), 0))
    for n in [low(int), -1, 0, 2, high(int) - 7, high(int)]:
      check not raisesOverflow(proc() = o1r(n))
    for f in [proc() = o1(2), proc() = o2(2, 0), proc() = o1r(2)]:
      symexCaptureBegin()
      f()
      check "hit" in symexCaptureEnd()
    sat(o1); sat(o1r)
    let r1 = pinFind(o1, tRaisedExn("OverflowDefect"))
    checkpoint $r1.status & " " & show(r1.errors)
    check r1.status == sxRaised
    let r2 = pinFind(o2, tRaisedExn("OverflowDefect"))
    checkpoint $r2.status & " " & show(r2.errors)
    check r2.status == sxRaised
    let u = pinFind(o1r, tRaisedExn("OverflowDefect"))
    checkpoint $u.status & " " & show(u.errors)
    check u.status == sxUnsat
