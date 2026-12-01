## RFC-0016 HRV-09f. The remainder of HRV-09e's `map` past
## `seqInlineThreshold`.
##
## (1) A `map` whose result is a string, a tuple, an object or a seq kept the
## unroll's budget. The cause, by probe (a trace in `freshDegradeName`
## around `lowerHofSymbolic`'s one descent, removed): the one name the
## descent minted was `__closureRet.structured#<N>`, the fresh per-occurrence
## result `applyClosureGround` allocates for a structured return type
## (`closureRetStructured`), not a degrade placeholder. The purity gate read
## any moved `degradeSymCounter` as a placeholder. That result is the call's
## value, bound to each arm's value by axioms the withdrawal drops; the arms
## carry the values. It is now exempt by name, and checked to reach no term
## the model keeps. The result's leaves are the per-leaf data arrays a seq of
## that element is held at (`allocateSeqArrs`), each the lambda of one leaf.
## A `ref` result is not this gap: a closure returning a `ref` has no result
## binding at all (`feUnsupportedOp`, the unroll included), pinned below.
## Every definite verdict is pinned against the compiled program's own run
## (`pinFind`), a sat twin and a refuting twin each; every refutation is
## backed by a native run of the same procedure over a range of inputs.
import std/[unittest, strutils, sequtils, sets]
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

# --- a string result ---------------------------------------------------------
proc s1(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): string = (if x > 0: "p" else: "n"))
  if k[0] == "n": symexTarget("hit")
proc s1r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): string = (if x > 0: "p" else: "n"))
  if a > 0 and k[0] == "n": symexTarget("hit")
proc s2(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): string = $x)
  if k[0] == "3": symexTarget("hit")
proc s2r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): string = $x)
  if k[9] != "9" or k.len != 10: symexTarget("hit")
proc s3(xs: seq[int]) =
  let k = xs.map(proc(x: int): string = (if x > 0: "p" else: "n"))
  if xs.len > 9 and k[9] == "n": symexTarget("hit")
proc s3r(xs: seq[int]) =
  let k = xs.map(proc(x: int): string = (if x > 0: "p" else: "n"))
  if xs.len > 9 and xs[9] > 0 and k[9] == "n": symexTarget("hit")

# --- a tuple result ----------------------------------------------------------
proc t1(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): (int, bool) = (x, x > 0))
  if k[0][1] == false: symexTarget("hit")
proc t1r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): (int, bool) = (x, x > 0))
  if k[0][1] == false and k[0][0] > 0: symexTarget("hit")
proc t2(xs: seq[int]) =
  let k = xs.map(proc(x: int): (int, bool) = (x div 2, x > 0))
  if xs.len > 10 and k[10][0] == 8: symexTarget("hit")
proc t2r(xs: seq[int]) =
  let k = xs.map(proc(x: int): (int, bool) = (x div 2, x > 0))
  if xs.len > 10 and k[10][0] == 8 and not k[10][1]: symexTarget("hit")

# --- an object result --------------------------------------------------------
proc o1(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Pt = Pt(a: x, b: x > 0))
  if k[0].a == 3: symexTarget("hit")
proc o1r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Pt = Pt(a: x, b: x > 0))
  if k[0].a == 3 and not k[0].b: symexTarget("hit")

# --- a seq result ------------------------------------------------------------
proc q1(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): seq[int] = @[x, x and 7])
  if k[0][1] == 3: symexTarget("hit")
proc q1r(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): seq[int] = @[x, x and 7])
  if k[0].len != 2 or k[0][1] > 7 or k[0][1] < 0: symexTarget("hit")

# --- a ref result: not a HOF gap, the closure result has no binding ----------
proc r1(a: int) =
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): Box = Box(v: x))
  if k[0].v == 3: symexTarget("hit")

# --- a heap-writing body keeps the unroll and its budget ----------------------
proc w1(a: int) =
  let b = Box(v: 0)
  let xs = @[a, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  let k = xs.map(proc(x: int): int =
    b.v = x
    x)
  if k[0] == 3: symexTarget("hit")

# --- (3) a filter refutation past the instantiated prefix --------------------
proc f1(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len > 6 and xs[5] > 0 and xs[6] > 0 and k.len == 2: symexTarget("hit")
proc f1r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if xs.len > 6 and xs[5] > 0 and xs[6] > 0 and k.len < 2: symexTarget("hit")
proc f2(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if k.len > 5 and k[5] == 7: symexTarget("hit")
proc f2r(xs: seq[int]) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if k.len > 5 and k[5] <= 0: symexTarget("hit")
proc f3(xs: seq[int]; m: int) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if m >= 0 and k.len > m and m == 6 and k[m] == 3: symexTarget("hit")
proc f3r(xs: seq[int]; m: int) =
  let k = xs.filter(proc(x: int): bool = x > 0)
  if m >= 0 and k.len > m and k[m] <= 0: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-09f":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 661

  test "native: the refuting twins never reach the label":
    symexCaptureBegin()
    for a in -50 .. 150:
      s1r(a); s2r(a); t1r(a); o1r(a); q1r(a)
    for n in 0 .. 12:
      for v in -3 .. 6:
        var xs = newSeq[int](n)
        for j in 0 ..< n: xs[j] = v + j - 10
        s3r(xs); t2r(xs); f1r(xs); f2r(xs)
        for m in -2 .. 13: f3r(xs, m)
    for v in -40 .. 40:
      var xs = @[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, v]
      t2r(xs)
      for j in 0 ..< 11: xs[j] = v - j
      f1r(xs); f2r(xs)
      for m in 0 .. 11: f3r(xs, m)
    check "hit" notin symexCaptureEnd()
    for f in [proc() = s1(0), proc() = s2(3), proc() = t1(-1),
              proc() = o1(3), proc() = q1(3),
              proc() = s3(@[1, 1, 1, 1, 1, 1, 1, 1, 1, 0]),
              proc() = t2(@[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]),
              proc() = f1(@[0, 0, 0, 0, 0, 1, 1]),
              proc() = f2(@[1, 1, 1, 1, 1, 7]),
              proc() = f3(@[1, 1, 1, 1, 1, 1, 3], 6)]:
      symexCaptureBegin()
      f()
      check "hit" in symexCaptureEnd()

  test "a string result past the bound is exact":
    sat(s1); unsat(s1r)
    sat(s2); unsat(s2r)

  test "a string result over a free length is exact":
    sat(s3); unsat(s3r)

  test "a tuple result is exact":
    sat(t1); unsat(t1r)
    sat(t2); unsat(t2r)

  test "an object result is exact":
    sat(o1); unsat(o1r)

  test "a seq result is exact":
    sat(q1); unsat(q1r)

  test "(3) a filter refutation past the instantiated prefix":
    sat(f1); unsat(f1r)
    sat(f2); unsat(f2r)
    check pinFind(f3, tLabel("hit")).status == sxSat
    check pinFind(f3r, tLabel("hit")).status == sxUnsat

  test "a ref result: the closure result has no binding (pinned decline)":
    let r = pinFind(r1, tLabel("hit"))
    check r.status == sxUnknown
    check named(r.errors, feUnsupportedOp)

  test "a heap-writing body keeps the unroll's budget (pinned decline)":
    let r = pinFind(w1, tLabel("hit"))
    check r.status == sxUnknown
    check named(r.errors, beBudgetExhaustedUnmodelled)
    for e in r.errors:
      if e.severity == sevError: check e.kind == beBudgetExhaustedUnmodelled
