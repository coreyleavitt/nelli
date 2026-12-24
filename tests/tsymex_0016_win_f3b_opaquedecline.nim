## RFC-0016 WIN-F3b / WIN-F3c. What the opaque-call sampling (WIN-F3a) does
## NOT decide, pinned by name against the compiled program's own run.
##
## F3b. An effect that is a function of a scalar input. `ext2(b, x)` writes
## `b.v = x and 16_777_215`; the hit needs `b.v == 5`, natively `x == 5` or `1029`.
## The samples are points of the function: each refuted model adds one
## (`x -> x and 1023`) and excludes that `x`, so the refinement enumerates
## inputs until the tainted solve's rlimit is spent (104 rounds on c, Z3
## 5.1 at the time of writing) without generalising. The candidate stays
## `sxUnknown` with its refutation named.
##
## F3c. A callee with no body to observe (an `importc` routine): the replay
## child cannot record its calls (the observer wraps a body), so the walk
## keeps the pre-F3a havoc and the model-choice replay.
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

suite "WIN-F3b":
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
