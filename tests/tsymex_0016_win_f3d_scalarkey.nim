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
