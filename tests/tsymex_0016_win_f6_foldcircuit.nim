## RFC-0016 WIN-F6. A guard over `fmodBits`'s circuit is folded without
## expanding the circuit. The walker simplifies each branch guard
## (`guardLiteral`) and reads the NaN-ness of a remainder's sign leaf
## (`fpSignLeaf`) before any solver runs. Over free operands Z3's rewriter
## expands the 2047-step circuit into a 314k-term goal and then decides
## nothing: 2 s on Z3 5.1, 55 to 170 s per guard on Z3 4.13.4, which put
## `tsymex_0016_prc41_libm_tab` (a table arm builds three such guards) past
## its 900 s bound. `simplifyAbstracted` reads a registered circuit term over
## non-ground operands as a fresh constant, so the rewrite is of the guard's
## own few terms; a circuit over ground operands still folds.
##
## The size pins below do not read a clock: they fail (a goal of hundreds of
## thousands of terms) on any Z3 version when the abstraction is removed.
import std/[unittest, strutils]
import z3
import nelli/smt/runtime_floats
import nelli/smt/canonicalize

proc exprs(b: Z3Bool): int =
  let g = newGoal(b.ctx)
  g.add b
  g.numExprs

suite "WIN-F6: guards over an fmod circuit fold without expanding it":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1015
  test "free operands: the circuit is one constant in the folded guard":
    let ctx = newContext()
    setCurrentContext(ctx)
    let x = mkFpVar[11, 53]("x")
    let y = mkFpVar[11, 53]("y")
    let r = fmodBits(x, y)
    check exprs(simplifyAbstracted(isNaN(r))) < 64
    check exprs(simplifyAbstracted(r == mkFp[11, 53](0.5))) < 64
    # open, as the unabstracted rewrite also leaves it
    check foldedBoolValueAbstracted(isNaN(r)) == Z3_L_UNDEF
  test "a guard true of every value of the term folds":
    let ctx = newContext()
    setCurrentContext(ctx)
    let x = mkFpVar[11, 53]("x")
    let y = mkFpVar[11, 53]("y")
    let r = fmodBits(x, y)
    check foldedBoolValueAbstracted(isNaN(r) or not isNaN(r)) == Z3_L_TRUE
    check foldedBoolValueAbstracted(isNaN(r) and not isNaN(r)) == Z3_L_FALSE
  test "ground operands: the circuit still folds to its value":
    let ctx = newContext()
    setCurrentContext(ctx)
    let r = fmodBits(mkFp[11, 53](5.5), mkFp[11, 53](2.0))
    check foldedBoolValueAbstracted(r == mkFp[11, 53](1.5)) == Z3_L_TRUE
    check foldedBoolValueAbstracted(r == mkFp[11, 53](1.0)) == Z3_L_FALSE
