## RFC-0016 WIN-F3a. Concolic sampling of an opaque call (higher-order test
## generation, Godefroid, PLDI 2011). A `{.symexOpaque.}` callee that writes a
## cell its argument reaches is havocked by the walk (`feOpaqueEffectHavoc`,
## a fresh constant per occurrence and cell), so a hit through it is a
## candidate the replay must confirm. Before this row the verdict was the
## solver's model choice: a model whose havoc value is not what the callee
## writes is refuted (`roRefuted`, `sxUnknown`), and only a lucky model
## confirmed. Now the replay child records each opaque call's inputs and its
## effect (`nelli/engine/opaque_observe.nim`), the report carries the samples
## (`O<n>\n...`), and a refuted candidate is re-solved under the samples as
## hypotheses (`effect(in) = out` at every site of the same callee on its
## path) until a model confirms, the hypotheses contradict the path, no new
## sample arrives, or the tainted solve's own rlimit is spent across the
## rounds.
##
## The shapes here are chosen so the FIRST model is refuted on Z3 5.1 and on
## 4.13.4 alike: the hit needs `b.v + n == 1_000_000` with `b.v` natively 7,
## so a model at either extreme (`b.v == 0` or `n == 0`) misses, and only the
## sampled fact `b.v == 7` after `ext(b)` reaches `n == 999_993`.
##
## Every definite verdict is pinned against the compiled program's own run
## (`pinFind`): a sat twin, a raise twin, and a refuting twin whose decline
## stays named (a hypothesis proves no `sxUnsat`).
import std/[unittest, strutils, sets]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type Box = ref object
  v: int

proc ext(b: Box) {.symexOpaque.} =
  b.v = 7

# --- the sat twin: the first model is at an extreme, the sample corrects it --
proc r1(n: int) =
  let b = Box(v: 0)
  ext(b)
  # Both bounded, so the sum cannot overflow and no raise fork competes.
  if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
     b.v + n == 1_000_000: symexTarget("hit")
# --- the raise twin: `n + b.v` overflows only with `b.v` pinned to 7 ----------
proc r3(n: int) =
  let b = Box(v: 0)
  ext(b)
  discard n + b.v
# --- the refuting twin: natively unreachable, and no hypothesis proves it ----
proc r1r(n: int) =
  let b = Box(v: 0)
  ext(b)
  if n > 1_000_000 and n <= 2_000_000 and b.v >= -1_000_000 and
     b.v + n == 1_000_000: symexTarget("hit")

# --- the scalar-keyed sat twin: a BOUNDED key, so enumeration terminates ------
proc ext4(b: Box; x: int) {.symexOpaque.} =
  b.v = x and 1
proc r5(x: int) =
  let b = Box(v: 0)
  ext4(b, x)
  if x >= 2 and x <= 5 and b.v == 1: symexTarget("hit")

proc hinted(r: SymexResult; k: SymexErrorKind): bool =
  ## A replay's hint (`sevHint`) does not taint the run, which `named` filters
  ## by; the decline's name is read off every error here.
  for e in r.errors:
    if e.kind == k: return true

proc raisesOverflow(f: proc()): bool =
  try: f()
  except OverflowDefect: result = true

suite "WIN-F3a":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 1004

  test "native: the twins' own runs":
    for f in [proc() = r1(999_993)]:
      symexCaptureBegin()
      f()
      check "hit" in symexCaptureEnd()
    symexCaptureBegin()
    for n in -20 .. 20: r1(n); r1r(n)
    for n in [999_992, 999_994, 1_000_000, 1_000_007, 2_000_000, high(int) - 7]:
      r1(n); r1r(n)
    check "hit" notin symexCaptureEnd()
    for x in [3, 5]:
      symexCaptureBegin()
      r5(x)
      check "hit" in symexCaptureEnd()
    symexCaptureBegin()
    for x in -20 .. 20:
      if x notin [3, 5]: r5(x)
    check "hit" notin symexCaptureEnd()
    check raisesOverflow(proc() = r3(high(int)))
    check raisesOverflow(proc() = r3(high(int) - 6))
    check not raisesOverflow(proc() = r3(high(int) - 7))
    check not raisesOverflow(proc() = r3(0))

  test "the sampled effect corrects a refuted model (sat twin)":
    let r = pinFind(r1, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed

  test "a bounded scalar key is enumerated to a confirmed hit (sat twin)":
    let r = pinFind(r5, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed

  test "the sampled effect corrects a refuted model (raise twin)":
    let r = pinFind(r3, tRaisedExn("OverflowDefect"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxRaised

  test "a hypothesis proves no sxUnsat: the refuting twin stays a named decline":
    let r = pinFind(r1r, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check hinted(r, feReplayRefuted)
