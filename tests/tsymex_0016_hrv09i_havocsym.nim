## RFC-0016 HRV-09i. A `map` whose body makes an opaque call, over a free
## length or a concrete one past `seqInlineThreshold`: the symbolic model
## (`lowerHofSymbolic`) lifts the call's havoc to a function of the index,
## so the length and every value that does not flow from the havoc are
## exact, each element's havocked contents are its own, the heap an
## application starts from is the map's at index 0 and any contents after,
## and the heap after the map is what the last application left. An opaque
## call that may raise out of the run is diagnosed: a straight-line call
## gives the same `sxUnknown`, and with the raise caught the refutation is
## exact.
##
## Every definite verdict is pinned against the compiled program's own run
## (`pinFind`), a sat twin and a refuting twin each; every refutation is
## also run natively over a range of inputs here.
import std/[unittest, strutils, sequtils]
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

# --- (1) a free length: the length and the untouched values ------------------
proc v1(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if k.len == 3 and k[2] == 4: symexTarget("hit")
proc v1r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if k.len != xs.len: symexTarget("hit")
proc v2r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if xs.len >= 2 and k[1] != xs[1]: symexTarget("hit")

# --- (1) a free length: a havocked value, bounded by the body ----------------
proc w1(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    (x and 255) + (b.v and 255))
  if k.len > 9 and xs[9] == 0 and k[9] >= 7: symexTarget("hit")
proc w1r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    (x and 255) + (b.v and 255))
  if k.len > 0 and (k[k.len - 1] > 510 or k[0] < 0): symexTarget("hit")
# Two elements' havocs are their own: `k[0] != k[1]` is natively reachable
# (`@[1, 2]`), so a refutation of it would be a false `sxUnsat`.
proc w2(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext2(b, x)
    b.v)
  if k.len >= 2 and k[0] != k[1]: symexTarget("hit")

# --- (1) the heap an application starts from ---------------------------------
# A read before the call sees the map's starting heap at index 0 only; at a
# later index it sees what the previous call left (natively 7).
proc s1(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    let old = b.v
    ext(b)
    old)
  if xs.len >= 2 and k[1] != 0: symexTarget("hit")
proc s1r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    let old = b.v
    ext(b)
    old)
  if xs.len >= 1 and k[0] != 0: symexTarget("hit")

# --- (1) the heap after the map ----------------------------------------------
proc a1(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if k.len > 0 and b.v == 7: symexTarget("hit")
proc a1r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if k.len == 0 and b.v != 0: symexTarget("hit")
# A write after the call: the last application's.
proc a2(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    b.v = x
    x)
  if k.len == 3 and b.v == 5: symexTarget("hit")
proc a2r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    b.v = x
    x)
  if k.len > 0 and b.v != xs[xs.len - 1]: symexTarget("hit")

# --- (2) a concrete length past the bound ------------------------------------
proc p1(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if k[0] == 12: symexTarget("hit")
proc p1r(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if k.len != 10 or k[9] != 9 or k[0] != a: symexTarget("hit")

# --- (3) an opaque call in the body that may raise ---------------------------
# Caught, the refutation is exact, in a map and in a straight-line call.
proc c1(a, c: int) =
  try:
    let b = Box(v: 0)
    let k = @[a, c].map(proc(x: int): int =
      ext3(b, x)
      (b.v and 15) + 100)
    if k[1] == 103 and c == 1: symexTarget("hit")
  except OverflowDefect: discard
proc c1r(a, c: int) =
  try:
    let b = Box(v: 0)
    let k = @[a, c].map(proc(x: int): int =
      ext3(b, x)
      (b.v and 15) + 100)
    if k[0] < 100 or k[1] > 115: symexTarget("hit")
  except OverflowDefect: discard
proc c2r(a: int) =
  try:
    let b = Box(v: 0)
    ext3(b, a)
    if (b.v and 15) + 100 < 100: symexTarget("hit")
  except OverflowDefect: discard
# Uncaught, the run may end in the call's `OverflowDefect` (natively at
# `|x| > high(int) div 3`), which no witness reaches: the opaque call's
# raise has no condition the walker can solve for. A straight-line call is
# the same (`u2`): HRV-09j.
proc u1(a, c: int) =
  let b = Box(v: 0)
  let k = @[a, c].map(proc(x: int): int =
    ext3(b, x)
    (b.v and 15) + 100)
  if k[0] < 100 or k[1] > 115: symexTarget("hit")
proc u2(a: int) =
  let b = Box(v: 0)
  ext3(b, a)
  if (b.v and 15) + 100 < 100: symexTarget("hit")
# Over a free length, a body whose opaque call may raise keeps the unroll's
# deposit: HRV-09j.
proc u3(xs: seq[int]) =
  try:
    let b = Box(v: 0)
    let k = xs.map(proc(x: int): int =
      ext3(b, x)
      x)
    if k.len != xs.len: symexTarget("hit")
  except OverflowDefect: discard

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

suite "HRV-09i":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 711

  test "native: the refuting twins never reach the label":
    symexCaptureBegin()
    for a in -20 .. 20:
      p1r(a); c2r(a)
      for c in -20 .. 20: c1r(a, c)
    for a in [low(int), high(int), high(int) div 3 + 1]:
      p1r(a); c2r(a); c1r(a, 0); c1r(0, a)
    for n in 0 .. 12:
      for v in -3 .. 6:
        var xs = newSeq[int](n)
        for j in 0 ..< n: xs[j] = v + j
        v1r(xs); v2r(xs); w1r(xs); s1r(xs); a1r(xs); a2r(xs); u3(xs)
    check "hit" notin symexCaptureEnd()
    for f in [proc() = v1(@[0, 0, 4]),
              proc() = w1(@[1, 1, 1, 1, 1, 1, 1, 1, 1, 0]),
              proc() = w2(@[1, 2]), proc() = s1(@[0, 0]),
              proc() = a1(@[3]), proc() = a2(@[0, 0, 5]), proc() = p1(12),
              proc() = c1(0, 1)]:
      symexCaptureBegin()
      f()
      check "hit" in symexCaptureEnd()
    check raisesOverflow(proc() = u1(high(int), 0))
    check raisesOverflow(proc() = u2(high(int)))

  test "(1) a free length: the length and the untouched values are exact":
    sat(v1); unsat(v1r); unsat(v2r)

  test "(1) a free length: a havocked value is the body's, per element":
    sat(w1); unsat(w1r)
    let r = pinFind(w2, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status in {sxSat, sxUnknown}

  test "(1) an application starts from the map's heap at index 0 only":
    sat(s1); unsat(s1r)

  test "(1) the heap after the map is the last application's":
    sat(a1); unsat(a1r)
    sat(a2); unsat(a2r)

  test "(2) a concrete length past the bound":
    sat(p1); unsat(p1r)

  test "(3) an opaque call that may raise, caught, refutes exactly":
    sat(c1); unsat(c1r); unsat(c2r)

  test "(3) an uncaught opaque raise is no witness, straight-line too (HRV-09j)":
    let r1 = pinFind(u1, tLabel("hit"))
    checkpoint $r1.status & " " & show(r1.errors)
    # RFC-0016 WIN-F3a: was `sxUnknown` (the first havoc model was refuted).
    # The raise is native (`raisesOverflow` above): `ext3` writes `x * 3`, and
    # the replay confirms the refined candidate, as for hrv09h `h4o`.
    check r1.status == sxRaised
    check named(r1.errors, feOpaqueEffectHavoc)
    let r2 = pinFind(u2, tLabel("hit"))
    checkpoint $r2.status & " " & show(r2.errors)
    check r2.status == sxRaised   # WIN-F3a, as `r1`
    check named(r2.errors, feOpaqueEffectHavoc)

  test "(3) a raising opaque call over a free length keeps the deposit (HRV-09j)":
    let r = pinFind(u3, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check named(r.errors, beBudgetExhaustedUnmodelled)
