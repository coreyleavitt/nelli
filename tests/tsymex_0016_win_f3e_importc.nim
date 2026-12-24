## RFC-0016 WIN-F3e. A bodiless foreign callee (`importc`) is not observed:
## the replay child cannot record the calls of a routine with no Nim body to
## wrap, so the walk keeps the pre-WIN-F3a havoc (`feOpaqueEffectHavoc`) and
## the model-choice replay. The pin file records what that decline is today.
import std/[unittest, strutils, sets]
import nelli
import nelli/symex
import ./s8cu_helpers

type Box = ref object
  v: int

{.emit: "static void nelli_f3e_ext(void* b) { *(long long*)b = 7; }".}
proc ext(b: Box) {.importc: "nelli_f3e_ext", nodecl, cdecl, symexOpaque.}

proc r1(n: int) =
  let b = Box(v: 0)
  ext(b)
  if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
     b.v + n == 1_000_000: symexTarget("hit")

proc hinted(r: SymexResult; k: SymexErrorKind): bool =
  for e in r.errors:
    if e.kind == k: return true

suite "WIN-F3e":
  test "native: the stub writes 7":
    let b = Box(v: 0)
    ext(b)
    check b.v == 7
    symexCaptureBegin()
    r1(999_993)
    check "hit" in symexCaptureEnd()

  test "a bodiless foreign callee keeps the havoc decline (named, not observed)":
    let r = pinFind(r1, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    # The first model is refuted natively (`b.v` is 7, the model's havoc is
    # not), and no sample exists to correct it, so the candidate stays
    # unknown: never an `sxUnsat`, never a guessed `sxSat`.
    check r.status == sxUnknown
    check hinted(r, feOpaqueEffectHavoc)
    check hinted(r, feReplayRefuted)
