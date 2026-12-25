## RFC-0016 WIN-F1d (Problem 2) -- a guard the walker folds does not depend
## on the host's speed.
##
## `Z3_simplify` is bounded only by its wall-clock `timeout`, and a cancelled
## simplify returns its INPUT with no error (Z3 `th_rewriter::operator()`).
## `guardLiteral` took "the term came back as it went in" for "open", so a
## ground guard that a slow host cut was open and the same guard on a fast
## host folded: the verdict depended on the clock. A ground guard the
## simplifier left as it was is now decided by two solver checks under an
## rlimit (units, the same on every host); one the limit ends is
## `beSolverUndef`.
##
## The term: a ground sum of `chain` ones, compared with its value. The
## rewriter polls its cancel flag once per frame, so a 1 ms bound cuts it on
## both Z3 4.13.4 and 5.1.
import std/[unittest, strutils]
import nelli/smt/canonicalize
import nelli/smt/symval
import nelli/smt/types
import nelli/smt/walk_types
import nelli/smt/lower_expr
import nelli/smt/z3check
import z3
import z3/ffi

const chain = 60000

proc sumGuard(want: int): Z3Bool =
  let ctx = newContext()
  var x = mkInt(ctx, 0)
  for i in 0 ..< chain: x = x + mkInt(ctx, 1)
  x == mkInt(ctx, want)

suite "WIN-F1d: the folded guard is the same at every simplify bound":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1027

  test "a ground guard a 1 ms simplify cuts is still decided (true twin)":
    let g = sumGuard(chain)
    # the simplifier itself is cut at 1 ms: it returns its input, unfolded
    check astId(g.ctx, simplifyBounded(g, 1'u).raw) == astId(g.ctx, g.raw)
    check guardLiteral(g, 1'u) == glTrue

  test "a ground guard a 1 ms simplify cuts is still decided (false twin)":
    let g = sumGuard(chain + 1)
    check guardLiteral(g, 1'u) == glFalse

  test "the verdict is the same at every bound":
    for t in [1'u, 5'u, 100'u, simplifyTimeoutMs]:
      check guardLiteral(sumGuard(chain), t) == glTrue
      check guardLiteral(sumGuard(chain + 1), t) == glFalse

  test "a check the resource limit ends is beSolverUndef, the guard open":
    loweringDegradeErrors.setLen 0
    check guardLiteral(sumGuard(chain), 1'u, 1'u) == glOpen
    var named = false
    for e in loweringDegradeErrors:
      if e.kind == beSolverUndef: named = true
    check named
    loweringDegradeErrors.setLen 0

  test "a small free guard is not asked: it stays open, nothing is named":
    let ctx = newContext()
    let y = mkIntVar(ctx, "y")
    loweringDegradeErrors.setLen 0
    check guardLiteral(y == y + mkInt(ctx, 0) and y > mkInt(ctx, 5), 1'u) ==
      glOpen
    check loweringDegradeErrors.len == 0

proc freeSumGuard(ctx: Z3Context; want: int): Z3Bool =
  ## `y + (chain ones) == y + want`: a FREE guard (`y` is uninterpreted)
  ## that the default simplify folds (`y` cancels) and a 1 ms one cuts.
  let y = mkIntVar(ctx, "y")
  var x = y
  for i in 0 ..< chain: x = x + mkInt(ctx, 1)
  x == y + mkInt(ctx, want)

suite "WIN-F1d: a free guard is the same at every simplify bound":
  test "the free guard folds at the default bound (the premise)":
    let ctx = newContext()
    check guardLiteral(freeSumGuard(ctx, chain)) == glTrue
    check guardLiteral(freeSumGuard(ctx, chain + 1)) == glFalse

  test "a free guard a 1 ms simplify cuts reads as it does at the default":
    for t in [1'u, 5'u, 100'u, simplifyTimeoutMs]:
      let ctx = newContext()
      check guardLiteral(freeSumGuard(ctx, chain), t) == glTrue
      check guardLiteral(freeSumGuard(ctx, chain + 1), t) == glFalse
