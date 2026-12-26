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
## the linked Z3. The last suite pins the own-context solver's arm dispatch
## (RFC-0016 INT-43 NIA): the arm `nelliDefaultPipeline`'s probes select is
## the only arm in the solver's tactic, so an arm the goal never takes cannot
## change what the taken one does.
import std/[unittest, strutils, os, options]
import z3
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/runtime
import nelli/smt/pipeline
import nelli/smt/walk_solve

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

  test "the walker version is at least 1025":
    check parseInt(symexWalkerVersion) >= 1025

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

proc bvIntFactoring(ctx: Z3Context; prod: int): seq[Z3Bool] =
  ## The bvIntForm query (`checkExact`'s wrapped form, `nia.complete`) of
  ## `s8bp_isolation`'s int6-bm16 and int6-bun steps, root for root: two int64 factors in
  ## (1, 2000) of `prod`, their product `m` a fresh Int, the wrapped result
  ## `v == m - 2^64 q` with `q == 0` when `m` is in range.
  let lo = mkInt(ctx, low(int))
  let hi = mkInt(ctx, high(int))
  let one = mkInt(ctx, 1)
  let lim = mkInt(ctx, 2000)
  let v11 = mkIntVar(ctx, "__bvi_v!11")
  let v12 = mkIntVar(ctx, "__bvi_v!12")
  let m13 = mkIntVar(ctx, "__bvi_m!13")
  let v14 = mkIntVar(ctx, "__bvi_v!14")
  let q15 = mkIntVar(ctx, "__bvi_q!15")
  @[one < v11 and one < v12 and v11 < lim and v12 < lim and
      v14 == mkInt(ctx, prod),
    implies(one < v11, implies(one < v12 and v11 < lim and v12 < lim,
      not (not (m13 <= hi) or not (lo <= m13)))),
    lo <= v11, v11 <= hi, lo <= v12, v12 <= hi,
    m13 == v11 * v12,
    lo <= v14, v14 <= hi,
    v14 == m13 - mkBigInt(ctx, "18446744073709551616") * q15,
    implies(lo <= m13 and m13 <= hi, q15 == mkInt(ctx, 0))]

const endsWithRunSmt2 =
  # S8bp (3)'s query: `s` ends in a run of `b`s and holds no `b`.
  "(declare-const s String)" &
  "(assert (str.in_re s (re.++ re.all (re.+ (str.to_re \"b\")))))" &
  "(assert (not (str.in_re s (re.++ re.all (str.to_re \"b\") re.all))))"

suite "INT-43 NIA: an untaken arm does not move the taken one":
  test "the wrapped factoring query is SAT under the default pipeline, its prime twin UNSAT":
    ## The goal takes the qfnia arm (`is-qfnia`; every earlier probe is 0).
    ## While `cond` held the untaken qfbv arm beside it, the solve ran out of
    ## its 1M units (nelliQfnia alone: SAT at 73,275).
    for (name, prod, want) in [("sat 1022117 = 1009 * 1013", 1_022_117, zsSat),
                               ("unsat, 3995989 is prime", 3_995_989, zsUnsat)]:
      let ctx = newContext()
      let r = querySolver(ctx, bvIntFactoring(ctx, prod), 1_000_000'u).check()
      checkpoint name & ": " & $r
      check r == want
      setCurrentContext(nil)

  test "the Nim dispatch selects the arm the cond chain selects":
    ## Z3's own `cond` chain over the same probes, with arm k `skip` and every
    ## other arm `fail`: it succeeds on a goal only when it selects k.
    proc condChainArm(ctx: Z3Context; roots: seq[Z3Bool]): seq[NelliArm] =
      for k in NelliArm:
        template leaf(a: NelliArm): Z3Tactic =
          (if a == k: tacticSkip(ctx) else: tacticFail(ctx))
        template pr(n: string): Z3Probe = mkProbe(ctx, n)
        let chain =
          cond(pr("is-propositional") and not pr("produce-proofs"), leaf(naQffd),
          cond(pr("is-qfbv"), leaf(naQfbv),
          cond(pr("is-qfaufbv"), leaf(naQfaufbv),
          cond(pr("is-qflia"), leaf(naQflia),
          cond(pr("is-qfauflia"), leaf(naQfauflia),
          cond(pr("is-qfnia"), leaf(naQfnia),
          cond(pr("is-qffp"), leaf(naQffp), leaf(naPreambleSmt))))))))
        let g = newGoal(ctx)
        for r in roots: g.add r
        try:
          discard andThen(mkTactic(ctx, "simplify"), chain).apply(g)
          result.add k
        except CatchableError:
          discard
    const ints = "(declare-const x Int)(declare-const y Int)"
    const corpus = [
      ("propositional", "(declare-const a Bool)(declare-const b Bool)(assert (or a b))", naQffd),
      ("qfbv", "(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) #x03))", naQfbv),
      ("qfaufbv", "(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const x (_ BitVec 8))" &
                  "(assert (= (f x) (bvadd x #x01)))", naQfaufbv),
      ("qflia", ints & "(assert (> (+ x y) 3))", naQflia),
      ("qfauflia", ints & "(declare-fun g (Int) Int)(assert (> (g x) y))", naQfauflia),
      ("qfnia", ints & "(assert (= (* x y) 6))(assert (> x 1))", naQfnia),
      ("qfnia, linear after simplify", ints & "(assert (= (* x (- y y)) 0))(assert (> x 1))", naQflia),
      ("qffp", "(declare-const f (_ FloatingPoint 8 24))" &
               "(assert (fp.lt f ((_ to_fp 8 24) RNE 1.0)))", naQffp),
      ("qfnra", "(declare-const r Real)(assert (= (* r r) 2.0))", naPreambleSmt),
      ("strings", "(declare-const s String)(assert (> (str.len s) 2))", naPreambleSmt)]
    for (name, src, want) in corpus:
      let ctx = newContext()
      let roots = parseSmt2String(ctx, src)
      let got = nelliSelectArm(ctx, roots)
      checkpoint name & ": " & $got
      check condChainArm(ctx, roots) == @[got]
      check got == want
      setCurrentContext(nil)
    block:
      ## `simplify` decides `false`, and `and_then` runs no arm on a decided
      ## goal: every leaf "succeeds", so the selection cannot matter.
      let ctx = newContext()
      let roots = parseSmt2String(ctx, "(assert false)")
      check condChainArm(ctx, roots).len == NelliArm.high.ord + 1
      check nelliSelectArm(ctx, roots) == naQffd
      setCurrentContext(nil)
    for prod in [1_022_117, 3_995_989]:
      let ctx = newContext()
      let roots = bvIntFactoring(ctx, prod)
      checkpoint "bvIntForm factoring " & $prod
      check condChainArm(ctx, roots) == @[naQfnia]
      check nelliSelectArm(ctx, roots) == naQfnia
      setCurrentContext(nil)
    block:
      ## S8bp (3)'s `s.endsWith(re"b+") and not s.contains(re"b")`: the
      ## selection is the chain's (one arm, or, on a goal `simplify`
      ## decides, every leaf).
      let ctx = newContext()
      let roots = parseSmt2String(ctx, endsWithRunSmt2)
      let got = nelliSelectArm(ctx, roots)
      let chain = condChainArm(ctx, roots)
      checkpoint "endsWith run: " & $got & " chain " & $chain
      check chain == @[got] or
        (chain.len == NelliArm.high.ord + 1 and got == naQffd)
      setCurrentContext(nil)

  test "a solver of every arm takes the walker's solver parameters":
    ## `querySolver` sets `smt.string_solver` (no sequence theory) and
    ## `ownContextCheck` sets `smt.arith.propagate_eqs` (S8ci's rest) on the
    ## solver. On the next call Z3 validates them against the tactic's own
    ## descriptions, which in `qffd` (SAT alone) have no `smt.*` key: such
    ## keys go only to an arm with an `smt` stage (`nelliArmRunsSmt`).
    for arm in NelliArm:
      for key in ["smt.string_solver", "smt.arith.propagate_eqs"]:
        let ctx = newContext()
        let s = newSolverFromTactic(ctx, nelliDefaultPipeline(ctx, arm, false))
        let p = newParams(ctx)
        if key == "smt.string_solver": p.set(key, "none")
        else: p.set(key, false)
        let a = mkBoolVar(ctx, "a") or mkBoolVar(ctx, "b")
        var raised = false
        try:
          s.setParams(p)
          s.add a
          discard s.check()
        except CatchableError: raised = true
        checkpoint $arm & " " & key & " raised=" & $raised
        check raised == not nelliArmRunsSmt(arm)
        setCurrentContext(nil)

  test "querySolver with no sequence theory decides a qffd goal":
    ## A goal `simplify` decides, or a propositional one, is sent to `qffd`
    ## (`nelliSelectArm`), whose solver takes no `smt.string_solver` key;
    ## set anyway, the check raised, and S8bp (3)'s step was `sxUnknown`.
    ## The endsWith run beside them: never SAT under the sequence theory
    ## (it has no model), SAT with its memberships uninterpreted, and no
    ## entry raises a Z3 parameter error. The sequence-theory entry is not
    ## pinned UNSAT: the 100k bound had no source, and the verdict there is
    ## per Z3 version. Measured (`querySolver` direct, eos): Z3 4.13.4 is
    ## UNKNOWN at 100,000 units and still UNKNOWN at 5,000,000, at the base
    ## 2d7e6598 as after INT-43 NIA (no sequence theory: SAT at 305); Z3
    ## 5.1.0 is UNSAT at 387 (no sequence theory: SAT at 300). The precision
    ## is carried at the walker level: S8bp (3)'s endsWith check
    ## (`tsymex_rfc0005_s8bp_isolation`) decides the step on both versions.
    for (name, src, seqTheory, want) in [
        ("false", "(assert false)", false, some(zsUnsat)),
        ("propositional", "(declare-const a Bool)(declare-const b Bool)" &
                          "(assert (and a (not b)))", false, some(zsSat)),
        ("endsWith run, sequence theory", endsWithRunSmt2, true,
         none(Z3Status)),
        ("endsWith run, no sequence theory", endsWithRunSmt2, false,
         some(zsSat))]:
      let ctx = newContext()
      var r = zsUnknown
      var err = ""
      try: r = querySolver(ctx, parseSmt2String(ctx, src), 100_000'u,
                           seqTheory = seqTheory).check()
      except CatchableError as e: err = e.msg.splitLines()[0]
      checkpoint name & ": " & $r & " " & err
      check err == ""
      if want.isSome: check r == want.get
      else: check r != zsSat
      setCurrentContext(nil)

  test "the walker version is at least 1026":
    check parseInt(symexWalkerVersion) >= 1026
