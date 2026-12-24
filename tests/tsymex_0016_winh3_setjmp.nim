## RFC-0016 WIN-H3 -- the engine's own stack under `--exceptions:setjmp`.
##
## WIN-H2 moved all deep engine work onto a `swapcontext` stack and saved and
## restored Nim's frame state (`getFrameState` / `setFrameState`) around the
## switch. Under setjmp exceptions that restore crashed the process (SIGSEGV
## in `runSymexCaught`) on the way back from the first walk, even though every
## field it wrote was unchanged, and five CI suites went red. The trampoline
## returns through its own epilogue, so nothing needed restoring.
##
## Pinned here, in a setjmp build where one exists (the `.nims` selects it on
## c; cpp and Windows run the same pins under their own exceptions): a walk returns across the
## switch; a walk that raises on the big stack hands the exception to the
## boundary on the caller's stack, which classifies it (`eeNotInHandler`); and
## the next walk, sat and unsat, still decides. The raise rides the
## `SymexNotInHandlerError` boundary arm, the only way a test reaches an
## exception through `runOnBigStack` without a test-only seam.
import std/unittest
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import ./s8cu_helpers

proc h3Reach(x: int) =
  if x == 3: symexTarget("h3_reach")

proc h3Refute(x: int) =
  if x == 3 and x == 4: symexTarget("h3_refute")

proc h3Raises(x: int): int =
  ## `getCurrentExceptionMsg` outside a handler raises inside the walk.
  result = x
  if getCurrentExceptionMsg() == "": symexTarget("h3_never")

suite "WIN-H3: the big stack under setjmp exceptions":
  test "a walk returns across the stack switch, sat and unsat":
    let a = pinFind(h3Reach, tLabel("h3_reach"))
    let b = pinFind(h3Refute, tLabel("h3_refute"))
    # k9d-witness: pinFind replays the witness natively on the sat side
    check a.status == sxSat
    check b.status == sxUnsat

  test "an exception raised on the big stack reaches the boundary":
    let r = pinFind(h3Raises, tLabel("h3_never"))
    check r.status == sxUnknown
    var seen = false
    for e in r.errors:
      if e.kind == eeNotInHandler: seen = true
    check seen

  test "the stack and handler chain survive the raise: walks decide again":
    # Repeated entries, the raise between two clean walks, so a handler or
    # frame chain left pointing into a dead stack would fault here.
    for i in 0 ..< 3:
      let a = pinFind(h3Reach, tLabel("h3_reach"))
      check a.status == sxSat
      let r = pinFind(h3Raises, tLabel("h3_never"))
      check r.status == sxUnknown
      check r.errors.named(eeNotInHandler)
      let b = pinFind(h3Refute, tLabel("h3_refute"))
      check b.status == sxUnsat
