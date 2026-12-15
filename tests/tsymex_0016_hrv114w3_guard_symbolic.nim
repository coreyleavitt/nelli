## RFC-0016 slice 114w'': a guarded flatMap's first draw MOVES within the arm
## its recorded value selects. The guard is the one postfix `GuardOp` IR with
## two interpreters: the concrete `evalGuardProgram` and the symbolic
## `guardProgramTerm` ("defined and true at x"). Where the symbolic term
## cannot say (a bool draw, a malformed program) the draw stays pinned.
## Tests: reach with y moving, an infeasible twin, a decline edge (`div`),
## `and`/`or` guards, and a differential property test of the two interpreters.

import std/[unittest, random, options]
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

proc gateBelow10(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] < 10: gateHit = true
  else: discard "miss"

proc gate55(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 55: gateHit = true
  else: discard "miss"

proc gate5(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] == 5: gateHit = true
  else: discard "miss"

proc gate50(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] + 7 == 57: gateHit = true
  else: discard "miss"

proc gate45(s: seq[int]) {.cover.} =
  if s.len >= 4 and s[3] + 7 == 52: gateHit = true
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

proc one(y, a: int, lo = 0, hi = 100): seq[ChoiceNode] =
  @[integerChoice(y, lo, hi, 0), booleanChoice(true, 0.9),
    integerChoice(a, 0, 100000, 0), booleanChoice(false, 0.9)]

suite "114w'': the first draw moves within a guarded arm":
  test "y recorded 90 moves to 51..59 so an element above it can be 60":
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      (if y > 50: lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6)
       else: lists(integers(0, 100000), 0, 6)))
    let r = runSeed(strat, gate60, one(90, 900))
    check r.coverageHits == 2
    check r.stats.concolicYield.intendedCovered > 0
    check gateHit
    # the control: the fuzzer alone does not reach it
    discard runPlain(strat, gate60, one(90, 900))
    check not gateHit

  test "an infeasible twin: the gate needs y outside the arm, claims nothing":
    # inside `y > 50` every element exceeds 50, and so does every element of
    # the other arm (slice 114w5 lets a flip select another arm, so a free
    # `else` arm would make the gate reachable: both arms are constrained,
    # as in the div test below): the gate `< 10` is infeasible.
    let strat = integers(0, 100).flatMap(proc(y: int): auto =
      (if y > 50: lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x > 50), 0, 6)))
    let r = runSeed(strat, gateBelow10, one(90, 900))
    check r.coverageHits == 1
    check not gateHit
    check r.stats.concolicYield.unsat > 0

  test "a div guard: the solver never picks the y at which the guard declines":
    # `60 div (y - 50) < 5` holds for y in 40..49 (a negative quotient) and
    # DECLINES at y == 50, where a vector `bvsdiv` by zero would read -1 and
    # so "hold". Both arms keep only elements equal to y (a free `else` arm
    # would let the fuzzer's own mutation of y reach the gate), so so the gate `== 50` needs y == 50:
    # infeasible. The twin `== 45` needs y == 45: reached.
    let strat = integers(40, 60).flatMap(proc(y: int): auto =
      (if 60 div (y - 50) > 5:
         lists(integers(0, 100000).filter(proc(x: int): bool = x == y), 0, 6)
       else: lists(integers(0, 100000).filter(proc(x: int): bool = x == y), 0, 6)))
    let corpus = one(45, 45, 40, 60)
    discard runPlain(strat, gate50, corpus)   # the control: not reached unassisted
    check not gateHit
    let r = runSeed(strat, gate50, corpus)
    check r.coverageHits == 1
    check not gateHit
    check r.stats.concolicYield.unsat > 0
    let t = runSeed(strat, gate45, corpus)
    check t.coverageHits == 2
    check gateHit

  test "and / or guards: y moves inside the selected arm":
    # `and`: arm y in 51..79, recorded 79, elements > y; gate 55 needs y <= 54
    let sa = integers(0, 100).flatMap(proc(y: int): auto =
      (if y > 50 and y < 80:
         lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6)
       else: lists(integers(0, 100000), 0, 6)))
    let ra = runSeed(sa, gate55, one(79, 900))
    check ra.coverageHits == 2
    check ra.stats.concolicYield.intendedCovered > 0
    check gateHit
    # `or`: arm y < 10 or y > 90, recorded 95, elements > y; gate 5 needs y < 5
    let so = integers(0, 100).flatMap(proc(y: int): auto =
      (if y < 10 or y > 90:
         lists(integers(0, 100000).filter(proc(x: int): bool = x > y), 0, 6)
       else: lists(integers(0, 100000), 0, 6)))
    let ro = runSeed(so, gate5, one(95, 900))
    check ro.coverageHits == 2
    check ro.stats.concolicYield.intendedCovered > 0
    check gateHit

# ---- the differential property test -------------------------------------

const edgeLits = [0'i64, 1, -1, 2, -2, 3, 7, 62, 63, 64, 100, -100,
                  low(int64), high(int64), low(int64) + 1, high(int64) - 1]

proc pickLit(r: var Rand): int64 =
  if r.rand(2) == 0: edgeLits[r.rand(edgeLits.high)]
  else: int64(r.rand(40)) - 20

proc genInt(r: var Rand, d: int): seq[GuardOp]
proc genBool(r: var Rand, d: int): seq[GuardOp]

proc genInt(r: var Rand, d: int): seq[GuardOp] =
  if d == 0 or r.rand(3) == 0:
    if r.rand(1) == 0: return @[GuardOp(kind: gkX)]
    return @[GuardOp(kind: gkConst, ival: pickLit(r))]
  if r.rand(5) == 0:
    return genInt(r, d - 1) &
           @[GuardOp(kind: (if r.rand(1) == 0: gkNeg else: gkAbs))]
  const bins = [gkAdd, gkSub, gkMul, gkDiv, gkMod, gkShl, gkShr,
                gkBitAnd, gkBitOr, gkBitXor]
  let k = bins[r.rand(bins.high)]
  genInt(r, d - 1) & genInt(r, d - 1) & @[GuardOp(kind: k)]

proc genBool(r: var Rand, d: int): seq[GuardOp] =
  if d == 0 or r.rand(4) == 0:
    const ops = [poEq, poNe, poLt, poLe, poGt, poGe]
    return @[GuardOp(kind: gkPred, pred: PredicateSpec(
      a: int64(r.rand(4)) - 2, b: int64(r.rand(10)) - 5,
      op: ops[r.rand(ops.high)], lit: pickLit(r)))]
  case r.rand(4)
  of 0: genBool(r, d - 1) & @[GuardOp(kind: gkNot)]
  of 1: genBool(r, d - 1) & genBool(r, d - 1) & @[GuardOp(kind: gkAnd)]
  of 2: genBool(r, d - 1) & genBool(r, d - 1) & @[GuardOp(kind: gkOr)]
  else:
    const cmps = [gkEq, gkLt, gkLe]
    genInt(r, d - 1) & genInt(r, d - 1) & @[GuardOp(kind: cmps[r.rand(2)])]

proc concrete(prog: seq[GuardOp], x: int64): int =
  ## The concrete verdict; a predicate whose `a*x+b` overflows raises in
  ## `evalPredicate` (overflow checks), which is a decline.
  try: evalGuardProgram(prog, true, x, false, false)
  except OverflowDefect: -1

suite "114w'': the two guard interpreters agree":
  test "random postfix programs: symbolic == concrete, declines excluded":
    var r = initRand(114)
    let ctx = newContext()
    withContext(ctx):
      var nTrue, nFalse, nDecl, nNone = 0
      for i in 0 ..< 600:
        let prog = genBool(r, 4)
        for j in 0 ..< 5:
          let x = if r.rand(2) == 0: pickLit(r) else: int64(r.rand(200)) - 100
          let want = concrete(prog, x)
          let t = guardProgramTerm(prog, mkZ3IntLit(x))
          if t.isNone:
            inc nNone
            continue
          let s = newSolver(ctx)
          s.add t.get
          let sat = s.check()
          check sat != zsUnknown
          # sat means "defined and true"; unsat means false or declined
          if (sat == zsSat) != (want == 1):
            checkpoint "program len " & $prog.len & " x=" & $x &
                       " concrete=" & $want & " symbolic=" & $sat
            fail()
          # the negated program is "defined and false": it tells false from
          # a decline, which the plain term cannot
          let tn = guardProgramTerm(prog & @[GuardOp(kind: gkNot)],
                                    mkZ3IntLit(x))
          let s2 = newSolver(ctx)
          s2.add tn.get
          if (s2.check() == zsSat) != (want == 0):
            checkpoint "negated: program len " & $prog.len & " x=" & $x &
                       " concrete=" & $want
            fail()
          if want == 1: inc nTrue
          elif want == 0: inc nFalse
          else: inc nDecl
      check nTrue > 50
      check nFalse > 50
      check nDecl > 50
      check nNone == 0
