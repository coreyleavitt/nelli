## RFC-0016 HRV-09g. A closure returning a `ref`, and a `map` to a `ref`
## (within the unroll bound, past it, over a free length); a free-length
## `map` whose body makes an opaque call.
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

# --- (1a) a closure returning a ref, applied directly ------------------------
proc a1(a: int) =
  let f = proc(x: int): Box = Box(v: x)
  let b = f(a)
  if b.v == 3: symexTarget("hit")
proc a1r(a: int) =
  let f = proc(x: int): Box = Box(v: x)
  let b = f(a)
  if b.v != a or b == nil: symexTarget("hit")
proc a2(a: int) =
  let f = proc(x: int): Box = Box(v: x)
  let b1 = f(a)
  let b2 = f(a)
  if b1.v == b2.v and a == 4: symexTarget("hit")
proc a2r(a: int) =
  let f = proc(x: int): Box = Box(v: x)
  let b1 = f(a)
  let b2 = f(a)
  if b1 == b2: symexTarget("hit")
proc a3(a: int) =
  let f = proc(x: int): Box = Box(v: x)
  let b1 = f(a)
  let b2 = f(a)
  b1.v = 5
  if b2.v == 5: symexTarget("hit")
proc a3r(a: int) =
  let f = proc(x: int): Box = Box(v: x)
  let b1 = f(a)
  let b2 = f(a)
  b1.v = 5
  if b2.v == 5 and a != 5: symexTarget("hit")
proc a4(a: int) =
  let c = Box(v: a)
  let g = proc(): Box = c
  let d = g()
  d.v = 9
  if c.v == 9 and a == 1: symexTarget("hit")
proc a4r(a: int) =
  let c = Box(v: a)
  let g = proc(): Box = c
  let d = g()
  d.v = 9
  if c.v != 9 or d != c: symexTarget("hit")
proc a5(a: int) =
  let h = proc(x: int): Box = (if x > 0: Box(v: x) else: nil)
  let d = h(a)
  if d != nil and d.v == 2: symexTarget("hit")
proc a5r(a: int) =
  let h = proc(x: int): Box = (if x > 0: Box(v: x) else: nil)
  let d = h(a)
  if (d == nil) == (a > 0): symexTarget("hit")
proc a6r(a: int) =
  let f = proc(x: int): Box = Box(v: x)
  let c = Box(v: 1)
  let b = f(a)
  let e = Box(v: 2)
  if b == c or b == e: symexTarget("hit")

# --- (1b) a map to a ref within the unroll bound ------------------------------
proc m1(a: int) =
  let xs = @[a, 1, 2]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if k[0].v == 3: symexTarget("hit")
proc m1r(a: int) =
  let xs = @[a, 1, 2]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if k[0].v != a or k[0] == k[1] or k[2].v != 2: symexTarget("hit")

# --- (1c) a map to a ref past the bound ----------------------------------------
proc r1(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if k[0].v == 3: symexTarget("hit")
proc r1r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if k[0].v != a or k[9].v != 9 or k.len != 10: symexTarget("hit")
proc r2r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if k[0] == k[9] or k[3] == nil: symexTarget("hit")
proc r3(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  k[0].v = 50 + a
  if k[0].v == 52 and k[1].v == 1: symexTarget("hit")
proc r3r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  k[0].v = 50
  if k[1].v == 50 or k[0].v != 50: symexTarget("hit")
proc r4r(a: int) =
  let c = Box(v: a)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  let e = Box(v: 0)
  if k[a and 7] == c or k[2] == e or c.v != a: symexTarget("hit")

# --- (1d) a map to a ref over a free length -----------------------------------
proc v1(xs: seq[int]) =
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if xs.len > 9 and k[9].v == 4: symexTarget("hit")
proc v1r(xs: seq[int]) =
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if xs.len > 9 and (k[9].v != xs[9] or k.len != xs.len): symexTarget("hit")
proc v2r(xs: seq[int]; m: int) =
  let c = Box(v: 0)
  let k = xs.map(proc(x: int): Box = Box(v: x))
  let e = Box(v: 0)
  if m >= 0 and m < xs.len and (k[m] == c or k[m] == e or k[m] == nil):
    symexTarget("hit")
proc v3r(xs: seq[int]; m: int) =
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if m > 0 and m < xs.len and k[m] == k[m - 1]: symexTarget("hit")
proc v4(xs: seq[int]; m: int) =
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if m > 0 and m < xs.len:
    k[m].v = 7
    if k[m - 1].v == 7: symexTarget("hit")
proc v4r(xs: seq[int]; m: int) =
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if m > 0 and m < xs.len:
    k[m].v = 7
    if k[m - 1].v == 7 and xs[m - 1] != 7: symexTarget("hit")

# --- (2) a free-length map whose body makes an opaque call ---------------------
proc ext(b: Box) {.symexOpaque.} =
  b.v = 7
proc e1(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    (x and 255) + (b.v and 255))
  if xs.len == 2 and k[0] == 9: symexTarget("hit")
proc e1r(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if xs.len == 2 and k.len != 2: symexTarget("hit")
proc e1v(xs: seq[int]) =
  let b = Box(v: 0)
  let k = xs.map(proc(x: int): int =
    ext(b)
    x)
  if xs.len == 2 and k[1] != xs[1]: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-09g":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 681

  test "native: the refuting twins never reach the label":
    symexCaptureBegin()
    for a in -20 .. 20:
      a1r(a); a2r(a); a3r(a); a4r(a); a5r(a); a6r(a); m1r(a)
      r1r(a); r2r(a); r3r(a); r4r(a)
    for n in 0 .. 12:
      for v in -3 .. 3:
        var xs = newSeq[int](n)
        for j in 0 ..< n: xs[j] = v + j
        v1r(xs); e1r(xs); e1v(xs)
        for m in -1 .. 13:
          v2r(xs, m); v3r(xs, m); v4r(xs, m)
    check "hit" notin symexCaptureEnd()
    for f in [proc() = a1(3), proc() = a2(4), proc() = a3(5), proc() = a4(1),
              proc() = a5(2), proc() = m1(3), proc() = r1(3), proc() = r3(2),
              proc() = v1(@[0, 0, 0, 0, 0, 0, 0, 0, 0, 4]),
              proc() = v4(@[7, 0], 1)]:
      symexCaptureBegin()
      f()
      check "hit" in symexCaptureEnd()

  test "(1a) a closure returning a ref is a fresh cell per call":
    sat(a1); unsat(a1r)
    sat(a2); unsat(a2r)
    sat(a3); unsat(a3r)
    sat(a4); unsat(a4r)
    sat(a5); unsat(a5r)
    unsat(a6r)

  test "(1b) a map to a ref within the bound":
    sat(m1); unsat(m1r)

  test "(1c) a map to a ref past the bound":
    sat(r1); unsat(r1r)
    unsat(r2r)
    sat(r3); unsat(r3r)
    unsat(r4r)

  test "(1d) a map to a ref over a free length":
    sat(v1); unsat(v1r)
    unsat(v2r); unsat(v3r)
    sat(v4); unsat(v4r)

  test "(2) a free-length map with an opaque call is the opaque havoc":
    let r = pinFind(e1, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status in {sxSat, sxUnknown}
    if r.status == sxUnknown: check named(r.errors, feOpaqueEffectHavoc)
    check not named(r.errors, ceUnsupportedHof)

  test "(2) over a free length the havocked map is the unroll's deposit (HRV-09i, pinned)":
    # RFC-0016 HRV-09h: the tainted body's value arms bind
    # (`tsymex_0016_hrv09h_havocmap`); what keeps these `sxUnknown` is the
    # free length's budget deposit.
    for r in [pinFind(e1r, tLabel("hit")), pinFind(e1v, tLabel("hit"))]:
      checkpoint $r.status & " " & show(r.errors)
      check r.status == sxUnknown
      check named(r.errors, beBudgetExhaustedUnmodelled)
      check not named(r.errors, ceClosureBodyUncertain)
      check not named(r.errors, ceUnsupportedHof)
