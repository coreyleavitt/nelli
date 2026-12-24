## RFC-0016 WIN-I4 (the remainder, WIN-I6). A re-executed replay's footprint
## scan reads which types a module declares a hook for from the module's text
## (`replay_footprint.fileHooksOf`): a top-level `proc`/`func` declaration of a
## hook whose first parameter names one type is for that type alone. A
## declaration the scan cannot attribute to a named type (one nested in a
## `when`, a template or a macro, where the parameter's type may be the
## enclosing code's own parameter, or one generic over its own type parameter)
## is every type's in the module, so a routine that names an unrelated type of
## the module still declines, by name, where a forked child replays it. This
## file pins that decline; `tsymex_0016_wini4_ptrwire` pins that a hook for one
## named type does not open an unrelated routine.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/replayproc
import ./s8cu_helpers except show
from ./s8ct_platform import replayReexecs

type
  Hooked = object
    n: int
  Plain = object
    x: int

when true:
  proc `=destroy`(x: var Hooked) =
    discard

var gPlain = Plain(x: 5)
proc unrelated(k: int) =
  if k == 3 and gPlain.x == 5:
    symexTarget("t")

suite "WIN-I4 remainder: a hook the scan cannot attribute to a type":
  test "an unrelated routine of the module declines by name where fork replays":
    let r = replayWitness(unrelated, (3,), tLabel("t"), {})
    checkpoint r.detail
    when replayReexecs:
      check r.outcome == roDeclined
      check "replay not marshallable" in r.detail
      check "declares a hook" in r.detail
    else:
      check r.outcome == roConfirmed
