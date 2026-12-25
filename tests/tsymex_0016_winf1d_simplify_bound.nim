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
import z3/regex

const chain = 60000

proc sumGuard(want: int): Z3Bool =
  let ctx = newContext()
  var x = mkInt(ctx, 0)
  for i in 0 ..< chain: x = x + mkInt(ctx, 1)
  x == mkInt(ctx, want)

## A guard lighter than `guardSimplifyWeight` is simplified with NO timeout,
## so a 1 ms bound cannot cut it. The first simplify of a process is slow
## (about 300 ms of Z3 setup on this host), so a 1 ms bound reliably cuts it:
## this suite is first in the file and its first test is the process's first
## simplify. Before the change that call returned the guard unfolded and the
## verdict read open.
suite "WIN-F1d: a guard under the size gate cannot be cut":
  test "a small free guard folds at a 1 ms bound (first simplify of the process)":
    let ctx = newContext()
    let y = mkIntVar(ctx, "y")
    check foldedBoolValue(y + mkInt(ctx, 1) > y, 1'u) == Z3_L_TRUE
  test "a small free guard has the same verdict at every bound":
    for t in [1'u, 2'u, 5'u, 100'u, simplifyTimeoutMs]:
      let ctx = newContext()
      let y = mkIntVar(ctx, "y")
      check guardLiteral(y + mkInt(ctx, 1) > y, t) == glTrue
      check guardLiteral(y + mkInt(ctx, 1) <= y, t) == glFalse
      check guardLiteral(y > mkInt(ctx, 5), t) == glOpen
  test "the weight counts string literal bytes, not just nodes":
    let ctx = newContext()
    let big = mkString(ctx, "ab".repeat(50000))
    let g = big == mkString(ctx, "x")
    check guardShape(g).weight >= 100000
    check guardShape(g, guardSimplifyWeight).big
    # a regex literal's payload is its str.to_re string
    let r = mkRegex(mkString(ctx, "a".repeat(5000)))
    let m = mkString(ctx, "a").matches(r)
    check guardShape(m, guardSimplifyWeight).big
    check not guardShape(mkString(ctx, "a") == mkString(ctx, "b"),
                         guardSimplifyWeight).big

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

proc forallFree(ctx: Z3Context; want: int): Z3Bool =
  ## `forall y. y + (chain ones) == y + want`: a QUANTIFIED guard, heavy
  ## enough that the 1 ms bound cuts its simplify. Valid iff `want == chain`.
  let y = mkIntVar(ctx, "yq")
  var x = y
  for i in 0 ..< chain: x = x + mkInt(ctx, 1)
  forall(y, x == y + mkInt(ctx, want))

suite "WIN-F1d: a quantified guard is the same at every simplify bound":
  test "a quantified guard is weighed through its body":
    let ctx = newContext()
    let q = forallFree(ctx, chain)
    let sh = guardShape(q)
    check not sh.plain
    check sh.weight > chain
    check guardShape(q, guardSimplifyWeight).big

  test "a small quantified guard has the same verdict at every bound (the simplifier's: a forall it cannot fold is open)":
    for t in [1'u, 2'u, 5'u, 100'u, simplifyTimeoutMs]:
      let ctx = newContext()
      let y = mkIntVar(ctx, "yq")
      check guardLiteral(forall(y, y + mkInt(ctx, 1) > y), t) == glTrue
      check guardLiteral(forall(y, y + mkInt(ctx, 1) <= y), t) == glFalse
      check guardLiteral(forall(y, y > mkInt(ctx, 5)), t) == glOpen

  test "a heavy quantified guard a 1 ms simplify cuts is decided (true twin)":
    let ctx = newContext()
    let q = forallFree(ctx, chain)
    check astId(ctx, simplifyBounded(q, 1'u).raw) == astId(ctx, q.raw)
    check guardLiteral(q, 1'u) == glTrue

  test "a heavy quantified guard a 1 ms simplify cuts is decided (refuting twin)":
    let ctx = newContext()
    check guardLiteral(forallFree(ctx, chain + 1), 1'u) == glFalse

  test "the quantified verdict is the same at every bound":
    for t in [1'u, 5'u, 100'u, simplifyTimeoutMs]:
      let ctx = newContext()
      check guardLiteral(forallFree(ctx, chain), t) == glTrue
      check guardLiteral(forallFree(ctx, chain + 1), t) == glFalse

  test "a quantified check the resource limit ends is beSolverUndef, open":
    let ctx = newContext()
    loweringDegradeErrors.setLen 0
    check guardLiteral(forallFree(ctx, chain), 1'u, 1'u) == glOpen
    var named = false
    for e in loweringDegradeErrors:
      if e.kind == beSolverUndef: named = true
    check named
    loweringDegradeErrors.setLen 0
