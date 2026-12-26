## RFC-0016 INT-43 slice 2 -- an own-context solve's spend is a function of
## the query and the Z3 version, not of the process's Z3 memory.
##
## Z3's default strategy reads the process-wide allocation (the `memory`
## probe and `max_memory` on a stage: `qfnia` drops its bit-blasting arm
## above 100 MB), so the same factoring query spent 72,162 units in a small
## process and 876,223 in one holding 100 MB of other contexts (RFC-0016
## S8cj, mode 17). Every own-context solver is now built from
## `nelliDefaultPipeline` (`nelli/smt/pipeline`), which has no memory or
## wall-clock stage.
##
## The first test solves S8by's factoring query (SAT) and a prime-product
## twin (UNSAT), holds 8 live contexts of 3000 Int constants each (Z3's own
## counter sees them; `malloc` ballast does not), solves again, and requires
## equal units and equal outcome. The second is a static pin: no `tryFor` and
## no `memory` probe is built under `src/nelli/smt`. The third pins the
## `string_solver = none` spelling of the sequence-theory-off `smt` stage on
## the linked Z3.
import std/[unittest, strutils, os, options]
import z3
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/runtime
import nelli/smt/pipeline

type Solve = tuple[outcome: Option[bool], infeasible: bool, units: int]

var solveOut: array[2, Solve]

proc ctxCount(ctx: Z3Context): int =
  let s = newSolver(ctx)
  discard s.check()
  let st = s.getStatistics()
  if st.contains("rlimit count"): st.getInt("rlimit count") else: 0

proc solveOnce(ctx: Z3Context; prod: int): Solve =
  ## The facts S8by's `scratchSolves` makes, with `prod` as the product.
  let x = mkIntVar(ctx, "x")
  let y = mkIntVar(ctx, "y")
  let one = mkInt(ctx, 1)
  let lim = mkInt(ctx, 2000)
  let facts = @[x > one, y > one, x < lim, y < lim,
                x * y == mkInt(ctx, prod)]
  let settings = SymexSettings(budget: ResourceBudget(queryRLimit: 50_000_000'u))
  let own = ownContextUnits
  let here = ctxCount(ctx)
  let o = concreteBranchOutcome(ctx, @[], x > one, settings, facts)
  result.outcome = o
  result.units = ownContextUnits - own + ctxCount(ctx) - here
  result.infeasible = concretelyInfeasible(ctx, @[], facts & @[x <= one], settings)

proc twoSolves(prod: int) {.thread.} =
  ## Solve, hold the ballast, solve again, release the ballast.
  {.cast(gcsafe).}:
    var first, second: Solve
    block:
      let ctx = newContext()
      first = solveOnce(ctx, prod)
      setCurrentContext(nil)
    block:
      var ballast: seq[Z3Context]
      for k in 0 ..< 8:
        let c = newContext()
        for i in 0 ..< 3000: discard mkIntVar(c, "b" & $i)
        ballast.add c
      let ctx = newContext()
      second = solveOnce(ctx, prod)
      setCurrentContext(nil)
      ballast.setLen(0)
    solveOut = [first, second]

proc run(prod: int): array[2, Solve] =
  var th: Thread[int]
  createThread(th, twoSolves, prod)
  joinThread(th)
  solveOut

suite "INT-43 (2): the spend does not follow the process's Z3 memory":
  test "a SAT and an UNSAT factoring solve cost the same with 8 live contexts held":
    for (name, prod) in [("sat 1022117", 1_022_117),
                         ("unsat, 3995989 is prime", 3_995_989)]:
      let r = run(prod)
      checkpoint name & ": before " & $r[0] & ", with ballast " & $r[1]
      check r[0].units > 0
      check r[1].units == r[0].units
      check r[1].outcome == r[0].outcome
      check r[1].infeasible == r[0].infeasible

  test "src/nelli/smt builds no tryFor and no memory probe":
    const smt = currentSourcePath().parentDir() / ".." / "src" / "nelli" / "smt"
    for p in walkFiles(smt / "*.nim"):
      var code = ""
      for l in readFile(p).splitLines:
        let t = l.strip()
        if not t.startsWith("#"): code.add l & "\n"
      checkpoint p
      check not code.contains("tryFor(")
      check not code.contains(".tryFor")
      for l in code.splitLines:
        check not (l.contains("mkProbe") and l.contains("\"memory\""))
      check not code.contains("max_memory")

  test "the walker version is at least 1032":
    check parseInt(symexWalkerVersion) >= 1032

  test "the theory-free smt stage answers SAT on str.len(x) < 0":
    ## `str.len(x) < 0` is UNSAT only under the sequence theory's length axiom.
    for seqTheory in [false, true]:
      let ctx = newContext()
      let x = mkStringVar(ctx, "x")
      let lenX = x.len
      let s = newSolverFromTactic(ctx, nelliSmtStage(ctx, seqTheory))
      let p = newParams(ctx)
      p.set("rlimit", 100_000'u)
      p.set("random_seed", 0'u)
      s.setParams(p)
      s.add lenX < mkInt(ctx, 0)
      let r = s.check()
      checkpoint "seqTheory=" & $seqTheory & ": " & $r
      check (r == zsSat) == (not seqTheory)
      setCurrentContext(nil)
