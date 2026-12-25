## RFC-0016 INT-43 slice 5 -- the replay child establishes the
## indeterminate-read precondition itself.
##
## A witness through a read of a slot nothing wrote is confirmed only if the
## slot reads the model's value (zero) natively. The tests used to zero the
## HOST's stack before `pinFind` (`scrub()`), which does not reach the engine's
## own stack, where the forked child's frames land: whether the confirmation
## held depended on what the walk had left there, and on GitHub's Azure runner
## it did not (a refuted candidate, `sxUnknown`). The child now zeroes the
## stack below itself right before it calls the routine (`scrubStackBelow`),
## so there is no `scrub()` here: a routine that first runs a deep call, whose
## frames the walk dirties below the replay's, still confirms.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/[types, dsl, runtime, canonicalize, replayproc]
import nelli/engine/types
import ./s8cu_helpers

proc depth(n: int): int =
  if n <= 0: 0 else: depth(n - 1) + 1

proc sutDeepThenRead() =
  let k = depth(10)
  var x {.noinit.}: int
  if k == 10 and x == 0: symexTarget("z")

proc sutDeepThenWritten() =
  let k = depth(10)
  var y {.noinit.}: int
  y = 5
  if k == 10 and y == 5: symexTarget("w")

suite "INT-43 slice 5: the replay child scrubs its own frames":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 1034

  test "an unwritten read after a deep call is confirmed, never trusted":
    let r = pinFind(sutDeepThenRead, tLabel("z"))
    checkpoint show(r.errors) & " " & $r.soundness
    for e in r.errors: checkpoint $e.kind & ": " & e.msg
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.soundness.undefinedKinds == {UbKind(ubIndeterminateRead)}
    check not r.trusted
    check not hostRunnable(r.soundness)

  test "a written slot after the same deep call stays trusted":
    let r = pinFind(sutDeepThenWritten, tLabel("w"))
    check r.status == sxSat
    check r.soundness.witnessUndefined == {}
    check r.trusted
