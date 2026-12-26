## RFC-0016 WIN-F3d. What the opaque-call sampling (WIN-F3a) does NOT decide
## for a scalar-keyed effect, pinned by name against the compiled program's
## own run. Sampling enumerates a scalar key and cannot invert an opaque
## function (the sat-findable bounded twin lives in
## `tsymex_0016_win_f3a_opaquesample`, `r5`).
##
## An effect that is a function of a scalar input. `ext2(b, x)` writes
## `b.v = x and 16_777_215` (a 24-bit key); the hit needs `b.v == 4_000_005`,
## natively `x == 4_000_005` or `20_777_221`. The samples are points of the
## function: each refuted model adds one and excludes that `x`, so the
## refinement enumerates inputs until the tainted solve's rlimit is spent
## without generalising or inverting the function. The candidate stays
## `sxUnknown` with its refutation named.
##
## What is decidable (the refinement is a CEGAR loop over an uninterpreted
## function: solve under the observed facts `f(k_i) = v_i`, replay natively at
## the model's key, add the fact the replay observed, repeat within the one
## tainted solve allowance):
##   * a hit whose key the path pins, or bounds to a few values, converges: a
##     fact at the key fixes the effect there, and the next model's replay
##     confirms (`r6` pins the key, `r5` of the opaquesample file bounds it);
##   * a hit that needs the effect to take a value at an unconstrained wide key
##     is a search for a preimage of a black box: each round learns one point
##     and no finite set of points inverts the function (`r4`);
##   * an `sxUnsat` is never claimed from observations, so a refuting twin
##     (`r6r`: the effect observed at the pinned key, `4_000_005 and 255 == 5`,
##     contradicts the path) is
##     the same named decline.
import std/[unittest, strutils, sets]
import nelli
import nelli/symex
import ./s8cu_helpers

type Box = ref object
  v: int

proc ext2(b: Box; x: int) {.symexOpaque.} =
  b.v = x and 16_777_215
proc r4(x, n: int) =
  let b = Box(v: 0)
  ext2(b, x)
  if b.v == 4_000_005 and n == b.v + 1: symexTarget("hit")

proc ext3(b: Box; x: int) {.symexOpaque.} =
  b.v = x and 255
proc r6(n: int) =
  let b = Box(v: 0)
  ext3(b, 4_000_005)
  if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
     b.v + n == 1_000_000: symexTarget("hit")
proc r6r(n: int) =
  let b = Box(v: 0)
  ext3(b, 4_000_005)
  if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
     b.v != 5 and b.v + n == 1_000_000: symexTarget("hit")

proc hinted(r: SymexResult; k: SymexErrorKind): bool =
  for e in r.errors:
    if e.kind == k: return true

suite "WIN-F3d":
  test "native: the scalar-keyed twin's own runs":
    for f in [proc() = r4(4_000_005, 4_000_006), proc() = r4(20_777_221, 4_000_006)]:
      symexCaptureBegin()
      f()
      check "hit" in symexCaptureEnd()
    symexCaptureBegin()
    for x in -20 .. 20:
      for n in -2 .. 8:
        r4(x, n)
    check "hit" notin symexCaptureEnd()

  test "a scalar-keyed effect is enumerated, not generalised (named decline)":
    let r = pinFind(r4, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check hinted(r, feReplayRefuted)

  test "native: the pinned-key twins":
    symexCaptureBegin()
    r6(999_995)
    check "hit" in symexCaptureEnd()
    symexCaptureBegin()
    for n in [0, 1, 5, 999_995, 1_000_000]: r6r(n)
    check "hit" notin symexCaptureEnd()

  test "a pinned wide key converges to a confirmed sat":
    let r = pinFind(r6, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed

  test "an effect the pinned key contradicts is a named decline, not unsat":
    let r = pinFind(r6r, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check hinted(r, feReplayRefuted)
