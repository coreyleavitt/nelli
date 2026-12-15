## RFC-0016 slice 114w4: the edges of the guard interpreters.
## (1) The concrete guard interpreter declines on int64 overflow exactly as
## the symbolic one excludes it: a predicate whose `a*x+b` leaves int64 no
## longer raises `OverflowDefect` out of the concolic assist.

import std/[unittest, options, random]
import z3
import nelli
import nelli/concolic
import nelli/choice
import nelli/symex
import nelli/smt/transparency
import nelli/smt/runtime
from nelli/smt/heap_model import mkZ3IntLit

var gateHit = false

proc gate60(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 60: gateHit = true
  else: discard "miss"

template runSeed(strat, prop, corp: untyped): FuzzReport =
  block:
    gateHit = false
    let assist = concolicAssist(strat, prop)
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[corp]), assist = assist)

template runPlain(strat, prop, corp: untyped): FuzzReport =
  block:
    gateHit = false
    var frontier = newCoverageFrontier()
    fuzz(strat, inProcessTarget(prop), frontier,
         FuzzSettings(seed: 42'u64, maxIterations: 60,
                      initialIRCorpus: @[corp]))

suite "114w4: int64 overflow in a guard declines":
  test "an a*x+b that overflows does not crash the assist":
    # user code: (y - 5e18) + y never overflows for y = 4.62e18, but the
    # extracted affine form 2*y - 5e18 has the intermediate 2*y = 9.24e18
    let strat = integers(0, high(int)).flatMap(proc(y: int): auto =
      (if (y - 5_000_000_000_000_000_000) + y > 5:
         lists(integers(0, 100000).filter(proc(x: int): bool = x > 3), 0, 6)
       else: lists(integers(0, 100000), 0, 6)))
    let corpus = @[integerChoice(4_620_000_000_000_000_000, 0, high(int), 0),
                   booleanChoice(true, 0.9), integerChoice(900, 0, 100000, 0),
                   booleanChoice(false, 0.9)]
    let r = runSeed(strat, gate60, corpus)
    check r.coverageHits >= 1

  test "114w4': the (y - 5e18) + y guard now reaches its gate":
    # the final value 2*y - 5e18 fits int64 at y = 4.62e18; only the
    # intermediate 2*y does not, and user code never forms it
    let strat = integers(0, high(int)).flatMap(proc(y: int): auto =
      (if (y - 5_000_000_000_000_000_000) + y > 5:
         lists(integers(0, 100000).filter(proc(x: int): bool = x > 3), 0, 6)
       else: lists(integers(0, 100000), 0, 6)))
    let corpus = @[integerChoice(4_620_000_000_000_000_000, 0, high(int), 0),
                   booleanChoice(true, 0.9), integerChoice(900, 0, 100000, 0),
                   booleanChoice(false, 0.9)]
    let r = runSeed(strat, gate60, corpus)
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit

  test "114w4': a user intermediate that overflows yields no claim":
    # every y in the guard's true region (> 4.7e18) makes the user's own
    # `y + y` overflow, so the generator raises there: the extracted form is
    # satisfiable but the candidate is rejected on replay, never claimed
    let strat = integers(0, high(int)).flatMap(proc(y: int): auto =
      (if (y + y) - 5_000_000_000_000_000_000 > 5 and
          y > 4_700_000_000_000_000_000:
         lists(integers(0, 100000).filter(proc(x: int): bool = x > 3), 0, 6)
       else: lists(integers(0, 50), 0, 6)))
    let corpus = @[integerChoice(100, 0, high(int), 0),
                   booleanChoice(true, 0.9), integerChoice(20, 0, 50, 0),
                   booleanChoice(false, 0.9)]
    let r = runSeed(strat, gate60, corpus)
    check not gateHit
    check r.coverageHits == 1

# ---- overflow: concrete declines exactly where the symbolic excludes ------

const bigLits = [0'i64, 1, -1, 2, -2, 3, low(int64), high(int64),
                 low(int64) + 1, high(int64) - 1, 4_611_686_018_427_387_904'i64,
                 -4_611_686_018_427_387_904'i64, 1_000_000_000_000'i64]

suite "114w4: overflow is a decline on both interpreters":
  test "the unit edges decline instead of raising":
    let ge = PredicateSpec(a: 2, b: 0, op: poGt, lit: 5)
    check evalPredicateChecked(ge, high(int64)) == -1       # 2*x overflows
    check evalPredicateChecked(PredicateSpec(a: 1, b: 1, op: poGt, lit: 5),
                               high(int64)) == -1           # x+1 overflows
    check evalPredicateChecked(PredicateSpec(a: 1, b: -1, op: poGt, lit: 5),
                               high(int64)) == 1
    let x = @[GuardOp(kind: gkX)]
    check evalGuardProgram(x & @[GuardOp(kind: gkNeg)], true, low(int64),
                           false, false) == -1
    check evalGuardProgram(x & @[GuardOp(kind: gkAbs)], true, low(int64),
                           false, false) == -1
    check evalGuardProgram(x & @[GuardOp(kind: gkConst, ival: -1),
                                 GuardOp(kind: gkDiv)], true, low(int64),
                           false, false) == -1
    check evalGuardProgram(x & @[GuardOp(kind: gkConst, ival: 64),
                                 GuardOp(kind: gkShl)], true, 1,
                           false, false) == -1

  test "random overflow-prone predicates: no raise, symbolic == concrete":
    var r = initRand(1144)
    let ctx = newContext()
    withContext(ctx):
      const ops = [poEq, poNe, poLt, poLe, poGt, poGe]
      var nDecl, nTrue, nFalse = 0
      for i in 0 ..< 400:
        let pr = PredicateSpec(a: bigLits[r.rand(bigLits.high)],
                               b: bigLits[r.rand(bigLits.high)],
                               op: ops[r.rand(ops.high)],
                               lit: bigLits[r.rand(bigLits.high)])
        var prog = @[GuardOp(kind: gkPred, pred: pr)]
        if r.rand(3) == 0:
          prog = prog & @[GuardOp(kind: gkPred, pred: PredicateSpec(
            a: 1, b: 0, op: poLt, lit: 0)), GuardOp(kind: gkOr)]
        for j in 0 ..< 6:
          let x = bigLits[r.rand(bigLits.high)]
          let want = evalGuardProgram(prog, true, x, false, false)  # no try
          let t = guardProgramTerm(prog, mkZ3IntLit(x))
          check t.isSome
          let s = newSolver(ctx)
          s.add t.get
          let sat = s.check()
          if (sat == zsSat) != (want == 1):
            checkpoint "a=" & $pr.a & " b=" & $pr.b & " x=" & $x &
                       " concrete=" & $want & " symbolic=" & $sat
            fail()
          if want == 1: inc nTrue
          elif want == 0: inc nFalse
          else: inc nDecl
      check nDecl > 50
      check nTrue > 20
      check nFalse > 20

  test "114w4': decline set is the final value, concrete == symbolic":
    var r = initRand(2277)
    let ctx = newContext()
    withContext(ctx):
      const ops = [poEq, poNe, poLt, poLe, poGt, poGe]
      var nFit, nDecl, nWide = 0
      for i in 0 ..< 400:
        let a = [2'i64, 3, 4, -2, -3, 5][r.rand(5)]
        let x = [high(int64), high(int64) - 1, low(int64), low(int64) + 1,
                 4_620_000_000_000_000_000'i64,
                 -4_620_000_000_000_000_000'i64,
                 3_100_000_000_000_000_000'i64][r.rand(6)]
        # b cancels most of a*x, so the final value can fit where a*x does not
        let want = bigLits[r.rand(bigLits.high)]
        let b = (if (a > 0) == (x > 0): low(int64) + r.rand(3).int64 * 1_000_000
                 else: high(int64) - r.rand(3).int64 * 1_000_000)
        let pr = PredicateSpec(a: a, b: b, op: ops[r.rand(ops.high)],
                               lit: want)
        let prog = @[GuardOp(kind: gkPred, pred: pr)]
        let c = evalGuardProgram(prog, true, x, false, false)
        let t = guardProgramTerm(prog, mkZ3IntLit(x))
        check t.isSome
        let s = newSolver(ctx)
        s.add t.get
        let sat = s.check()
        if (sat == zsSat) != (c == 1):
          checkpoint "a=" & $a & " b=" & $b & " x=" & $x &
                     " concrete=" & $c & " symbolic=" & $sat
          fail()
        if c >= 0:
          inc nFit
          if abs(a.float * x.float) > 9.3e18: inc nWide
        else: inc nDecl
      check nWide > 20  # final fits although a*x alone does not
      check nFit > 50
      check nDecl > 50
