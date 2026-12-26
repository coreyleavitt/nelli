## RFC-0016 W-71h: an unconditional `isUndefined` halt is reached only on a
## feasible path. `decideUndefined` skipped the feasibility query when the
## undefined side was literally true (the `isUndefined` statement itself), so
## every such site halted whatever the path condition said: a false undefined
## verdict behind an infeasible guard. The site pinned here is the
## `--objChecks:off` object down-conversion (its `.nim.cfg`), natively a
## plain pointer reinterpretation whose failing side is type confusion and
## which no input can reach under `x > 5 and x < 3`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

type
  Base = ref object of RootObj
    x: int
  Der = ref object of Base
    y: int

const ubObj = {UbKind(ubInvalidObjConversion)}

# The conversion sits under a guard no input satisfies.
proc sutInfeasible(v: int) =
  if v > 5 and v < 3:
    let b: Base = Base(x: v)
    let d = Der(b)
    if d != nil: symexTarget("hit")

# The same conversion under a satisfiable guard: undefined on the Base side.
proc sutFeasible(v: int) =
  if v > 5 and v < 30:
    let b: Base = Base(x: v)
    let d = Der(b)
    if d != nil: symexTarget("hit")

suite "W-71h: an unconditional undefined halt asks its path":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 1033

  test "the conversion on an infeasible path is no undefined behaviour":
    let r = pinFind(sutInfeasible, tUndefined(ubObj))
    checkpoint show(r.errors)
    check r.status == sxUnsat

  test "the conversion on a feasible path is undefined":
    let r = pinFind(sutFeasible, tUndefined(ubObj))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.witness[0] > 5
    check r.witness[0] < 30
    check r.soundness.undefinedKinds == ubObj
