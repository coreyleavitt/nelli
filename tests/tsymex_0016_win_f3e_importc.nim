## RFC-0016 WIN-F3e. A bodiless C callee (`importc`) is observed like a Nim
## `symexOpaque` one: the macro pragma declares the foreign routine as a nested
## `importc` proc inside a wrapper that records the call's inputs and effect
## in the replay child, so a refuted candidate is re-solved under the observed
## effect and replayed at the model's own inputs (WIN-F3a). A sat the native
## replay confirms is a verdict; the refuting twin stays a named decline (a
## sample proves no `sxUnsat`).
import std/[unittest, strutils, sets]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type Box = ref object
  v: int

{.emit: "static void nelli_f3e_ext(void* b) { *(long long*)b = 7; }".}
proc ext(b: Box) {.importc: "nelli_f3e_ext", nodecl, cdecl, symexOpaque.}

proc r1r(n: int) =
  let b = Box(v: 0)
  ext(b)
  if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
     b.v != 7 and b.v + n == 1_000_000: symexTarget("hit")

proc r1(n: int) =
  let b = Box(v: 0)
  ext(b)
  if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
     b.v + n == 1_000_000: symexTarget("hit")

proc hinted(r: SymexResult; k: SymexErrorKind): bool =
  for e in r.errors:
    if e.kind == k: return true

suite "WIN-F3e":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 1020

  test "native: the stub writes 7":
    let b = Box(v: 0)
    ext(b)
    check b.v == 7
    symexCaptureBegin()
    r1(999_993)
    check "hit" in symexCaptureEnd()
    symexCaptureBegin()
    for n in -3 .. 1_000_010:
      if n mod 1000 == 0 or n in 999_990 .. 1_000_010: r1r(n)
    check "hit" notin symexCaptureEnd()

  test "a hit the foreign effect allows is a confirmed sat":
    let r = pinFind(r1, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed

  test "a hit the foreign effect forbids stays a named decline":
    # The first model's havoc (`b.v != 7`) is refuted natively; the observed
    # effect (`b.v == 7`) then contradicts the path, which proves nothing
    # about the foreign routine, so it is never an `sxUnsat`.
    let r = pinFind(r1r, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check hinted(r, feReplayRefuted)
