## RFC-0016 INT-43 (slice 2). The own-context solver's explicit tactic.
##
## `Z3_mk_solver`'s default strategy reads the process's Z3 allocation (the
## `memory` probe, `max_memory` on a stage) and wall clocks (`try_for`), so
## the same query spent different units depending on what else was alive in
## the process (RFC-0016 S8cj). `nelliDefaultPipeline` is the default tactic
## (`default_tactic.cpp`) written out with every stage kept whose selection
## is a function of the goal, and every stage deleted whose selection or end
## is memory or time; an `or_else` that lost an alternative falls through to
## the next goal-selected one. One pipeline for every linked Z3, in 5.1's
## form. Design and per-arm sources: `docs/rfc/0016-int43-tactic-design.md`.
##
## `lia2card.max_range` and `lia2card.max_ite_nesting` (5.1's limits on the
## default's `lia2card`, `qflia_tactic.cpp:195-199`) are not in `lia2card`'s
## parameter descriptions (`compile_equality` only), and
## `Z3_tactic_using_params` rejects an unknown parameter, so the stage runs
## on both Z3s with its own defaults. Likewise `smt [preprocess = false]`
## (see `nelliQfbv`) and `bv-divrem-bounds` (registered on 5.1, and omitted
## by decision).
##
## Z3-only: imports `z3` and nothing of the walker.
import z3

proc parms(ctx: Z3Context): Z3Params = newParams(ctx)

proc tac(ctx: Z3Context; name: string): Z3Tactic = mkTactic(ctx, name)

proc chain(ts: varargs[Z3Tactic]): Z3Tactic =
  result = ts[0]
  for i in 1 ..< ts.len: result = andThen(result, ts[i])

proc nelliSmtStage*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## The `smt` stage. `seqTheory = false` runs with no sequence theory
  ## registered (`string_solver = none`): every string operation the
  ## rewriter does not evaluate is an uninterpreted function.
  result = tac(ctx, "smt")
  if not seqTheory:
    let p = parms(ctx)
    p.set("string_solver", "none")
    result = withParams(result, p)

proc nelliPreamble*(ctx: Z3Context): Z3Tactic =
  ## `mk_preamble_tactic` (`qflia_tactic.cpp:182-209`, 5.1 form).
  let ctxSimp = parms(ctx)
  ctxSimp.set("max_depth", 30)
  ctxSimp.set("max_steps", 5_000_000)
  let simp = parms(ctx)
  simp.set("pull_cheap_ite", true)
  simp.set("push_ite_arith", false)
  simp.set("local_ctx", true)
  simp.set("local_ctx_limit", 10_000_000)
  simp.set("hoist_ite", true)
  chain(tac(ctx, "simplify"), tac(ctx, "propagate-values"),
        withParams(tac(ctx, "ctx-simplify"), ctxSimp),
        withParams(tac(ctx, "simplify"), simp),
        tac(ctx, "solve-eqs"),
        tac(ctx, "lia2card"),
        tac(ctx, "elim-uncnstr"))

proc nelliQfbv*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## `qfbv_tactic.cpp:37-123` without `when(memory < 300, ...)`. The
  ## default's `smt [preprocess = false]` after `bv1-blast` is plain `smt`
  ## here: `preprocess` is not in the `smt` tactic's parameter descriptions
  ## (Z3_tactic_using_params rejects it as an unknown parameter), so it
  ## cannot be set through the API.
  let main = parms(ctx)
  main.set("elim_and", true)
  main.set("push_ite_bv", true)
  main.set("blast_distinct", true)
  let noFlat = parms(ctx)
  noFlat.set("flat_and_or", false)
  let eqs = parms(ctx)
  eqs.set("solve_eqs_max_occs", 2)
  let s1 = parms(ctx)
  s1.set("som", true)
  s1.set("pull_cheap_ite", true)
  s1.set("push_ite_bv", false)
  s1.set("local_ctx", true)
  s1.set("local_ctx_limit", 10_000_000)
  s1.set("flat", true)
  s1.set("hoist_mul", false)
  s1.set("flat_and_or", false)
  let s2 = parms(ctx)
  s2.set("hoist_mul", true)
  s2.set("som", false)
  s2.set("flat_and_or", false)
  let pre = chain(withParams(tac(ctx, "simplify"), noFlat),
                  withParams(tac(ctx, "propagate-values"), noFlat),
                  withParams(tac(ctx, "solve-eqs"), eqs),
                  tac(ctx, "elim-uncnstr"),
                  tac(ctx, "reduce-bv-size"),
                  withParams(tac(ctx, "simplify"), s1),
                  withParams(tac(ctx, "simplify"), s2),
                  tac(ctx, "max-bv-sharing"),
                  tac(ctx, "ackermannize_bv"))
  let smt = nelliSmtStage(ctx, seqTheory)
  let tail = cond(mkProbe(ctx, "is-qfbv-eq"),
                  andThen(tac(ctx, "bv1-blast"), smt),
                  cond(mkProbe(ctx, "is-qfbv"),
                       andThen(tac(ctx, "bit-blast"), tac(ctx, "sat")), smt))
  withParams(andThen(pre, tail), main)

proc nelliQfniaBv(ctx: Z3Context): Z3Tactic =
  ## `mk_qfnia_bv_solver` (`qfnia_tactic.cpp:36-58`): the bit-blasting
  ## solver `nla2bv` hands its goal to. Its `max_memory = 100` is dropped;
  ## its `max_conflicts = 500` on the `sat` stage is Z3's own step bound.
  let p = parms(ctx)
  p.set("flat", false)
  p.set("hi_div0", true)
  p.set("elim_and", true)
  p.set("blast_distinct", true)
  let simp2 = parms(ctx)
  simp2.set("local_ctx", true)
  simp2.set("local_ctx_limit", 10_000_000)
  let sat = parms(ctx)
  sat.set("max_conflicts", 500)
  withParams(chain(tac(ctx, "simplify"), tac(ctx, "propagate-values"),
                   withParams(tac(ctx, "simplify"), simp2),
                   tac(ctx, "max-bv-sharing"), tac(ctx, "bit-blast"),
                   withParams(tac(ctx, "sat"), sat)), p)

proc nelliQfniaSat(ctx: Z3Context): Z3Tactic =
  ## `mk_qfnia_sat_solver` (`qfnia_tactic.cpp:94-106`): `nla2bv` to a
  ## bounded bit-vector problem, then SAT; `fail-if-undecided` hands an
  ## undecided result to the next alternative.
  let hoist = parms(ctx)
  hoist.set("hoist_mul", true)
  let nla = parms(ctx)
  nla.set("nla2bv_max_bv_size", 64)
  chain(withParams(tac(ctx, "simplify"), hoist),
        withParams(tac(ctx, "nla2bv"), nla),
        orElse(nelliQfniaBv(ctx), tacticSkip(ctx)),
        tac(ctx, "fail-if-undecided"))

proc nelliQfnia*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## `qfnia_tactic.cpp:61-134`: the preamble, then `or_else(sat arm,
  ## simplify [som]; smt)`. Deleted: `cofactor-term-ite` (`max_memory = 20`,
  ## no step bound), the `max_memory = 100` on the sat arm's bit-blast and
  ## sat, and the `try_for` stages (2000 ms smt, 3000 ms nlsat). The sat arm
  ## (`nla2bv`, then SAT with Z3's own `max_conflicts = 500`) is restored
  ## because it gains a verdict (INT-43 slice 2c: Z3 5.1
  ## `s8bp_isolation` "the walks reached every step"); no bound is invented
  ## for a deleted `try_for`, and the nlsat stage (no inventory query) stays out.
  let ctxSimp = parms(ctx)
  ctxSimp.set("max_depth", 30)
  ctxSimp.set("max_steps", 5_000_000)
  let simp = parms(ctx)
  simp.set("pull_cheap_ite", true)
  simp.set("local_ctx", true)
  simp.set("local_ctx_limit", 10_000_000)
  let som = parms(ctx)
  som.set("som", true)
  andThen(
    chain(tac(ctx, "simplify"), tac(ctx, "propagate-values"),
          tac(ctx, "solve-eqs"),
          withParams(tac(ctx, "ctx-simplify"), ctxSimp),
          withParams(tac(ctx, "simplify"), simp),
          tac(ctx, "elim-uncnstr"),
          tac(ctx, "lia2card"),
          tac(ctx, "card2bv")),
    orElse(nelliQfniaSat(ctx),
           andThen(withParams(tac(ctx, "simplify"), som),
                   nelliSmtStage(ctx, seqTheory))))

proc nelliQflia*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## `qflia_tactic.cpp:211-240` without its ilp, pb, quasi-pb and bounded
  ## arms and its `try_for` alternatives: `using_params(main, preamble;
  ## simplify [arith_lhs]; smt)`. INT-43 slice 2c measured them (28 inventory
  ## suites, Z3 5.1 and 4.13.4, with and without each arm restored): ilp is
  ## reached by no query, pb by none (`is-pb` goals are `is-propositional`
  ## and take `qffd`), quasi-pb by 2 (`s8ad_remainder`) and restoring it
  ## moves no verdict on either Z3, and the bounded arm is reached only
  ## after quasi-pb fails (it does not on those 2). A restored arm that
  ## changes nothing is dormant, so none is restored.
  let main = parms(ctx)
  main.set("elim_and", true)
  main.set("som", true)
  main.set("blast_distinct", true)
  main.set("blast_distinct_threshold", 128)
  let lhs = parms(ctx)
  lhs.set("arith_lhs", true)
  withParams(chain(nelliPreamble(ctx), withParams(tac(ctx, "simplify"), lhs),
                   nelliSmtStage(ctx, seqTheory)), main)

type NelliArm* = enum
  ## The arms of `mk_default_tactic` (`default_tactic.cpp:36-55`), in the
  ## order its probes are tried.
  naQffd        ## is-propositional and not produce-proofs: `qffd`
  naQfbv        ## is-qfbv: `nelliQfbv`
  naQfaufbv     ## is-qfaufbv: Z3's `qfaufbv`
  naQflia       ## is-qflia: `nelliQflia`
  naQfauflia    ## is-qfauflia: Z3's `qfauflia`
  naQfnia       ## is-qfnia: `nelliQfnia`
  naQffp        ## is-qffp: Z3's `qffp`
  naPreambleSmt ## none of them: `nelliPreamble`, then `smt`

proc holds(ctx: Z3Context; probe: string; g: Z3Goal): bool =
  ## A `cond` takes its first branch when the probe's value is not 0.
  mkProbe(ctx, probe).apply(g) != 0.0

proc nelliArmOf*(ctx: Z3Context; g: Z3Goal): NelliArm =
  ## The arm `mk_default_tactic`'s probe chain selects for `g` (a goal of
  ## `ctx`, already through the leading `simplify`): the same probes, in the
  ## same order, as the `cond` chain it replaces.
  if holds(ctx, "is-propositional", g) and not holds(ctx, "produce-proofs", g):
    naQffd
  elif holds(ctx, "is-qfbv", g): naQfbv
  elif holds(ctx, "is-qfaufbv", g): naQfaufbv
  elif holds(ctx, "is-qflia", g): naQflia
  elif holds(ctx, "is-qfauflia", g): naQfauflia
  elif holds(ctx, "is-qfnia", g): naQfnia
  elif holds(ctx, "is-qffp", g): naQffp
  else: naPreambleSmt

proc nelliArmTactic*(ctx: Z3Context; arm: NelliArm; seqTheory: bool): Z3Tactic =
  ## The tactic of one arm, built alone.
  case arm
  of naQffd: tac(ctx, "qffd")
  of naQfbv: nelliQfbv(ctx, seqTheory)
  of naQfaufbv: tac(ctx, "qfaufbv")
  of naQflia: nelliQflia(ctx, seqTheory)
  of naQfauflia: tac(ctx, "qfauflia")
  of naQfnia: nelliQfnia(ctx, seqTheory)
  of naQffp: tac(ctx, "qffp")
  of naPreambleSmt: andThen(nelliPreamble(ctx), nelliSmtStage(ctx, seqTheory))

proc nelliArmRunsSmt*(arm: NelliArm): bool =
  ## Whether `arm`'s tactic has an `smt` stage, so that a solver built on it
  ## takes `smt.*` parameters. `qffd` (`mk_qffd_tactic`) is SAT alone: Z3
  ## validates a solver's parameters against its tactic's descriptions and
  ## rejects every `smt.*` key there. Under the `cond` chain those
  ## descriptions were every arm's together, so the keys were accepted, and
  ## on a goal sent to `qffd` they changed nothing (its SAT stage reads no
  ## `smt.*` key).
  arm != naQffd

proc nelliSelectArm*(ctx: Z3Context; roots: openArray[Z3Bool]): NelliArm =
  ## The arm for a goal of `roots` (terms of `ctx`): the goal is made in a
  ## context of its own (so `ctx` gains no term and its `rlimit count` no
  ## step), put through `simplify` as the pipeline's first stage does, and
  ## probed (`nelliArmOf`). `simplify` yields exactly one subgoal; with none
  ## no arm would run, and the last one is returned.
  let prev = currentContext()
  let own = newContext()
  setCurrentContext(prev)
  let terms = newAstVector(ctx)
  for c in roots: terms.add toAnyAst(c)
  let g = newGoal(own)
  for c in translate(terms, own).toSeq(Z3Bool): g.add c
  let r = tac(own, "simplify").apply(g)
  if r.numSubgoals == 0: naPreambleSmt
  else: nelliArmOf(own, r.subgoal(0))

proc nelliDefaultPipeline*(ctx: Z3Context; arm: NelliArm;
                          seqTheory: bool): Z3Tactic =
  ## `mk_default_tactic` (`default_tactic.cpp:36-55`) with every memory- and
  ## time-selected stage deleted, for a goal its probes send to `arm`
  ## (`nelliSelectArm`): `simplify`, then that arm alone, dispatched here
  ## rather than by a `cond` chain inside the tactic.
  ##
  ## RFC-0016 INT-43 NIA. A `cond` forwards `updt_params`,
  ## `collect_param_descrs` and `cleanup` to both of its branches, and an
  ## arm the goal never took still changed what the taken one did: with the
  ## qfbv arm's tail (`cond(is-qfbv-eq, bv1-blast; smt, smt)`) beside it,
  ## `nelliQfnia` ran S8bp's wrapped factoring query (int6-bm16) out of its
  ## 1M units, where alone it is SAT at 73,275. With one arm in the tactic
  ## no arm can reach another. The selection is the `cond` chain's: the same
  ## probes, in the same order, on the same simplified goal.
  andThen(tac(ctx, "simplify"), nelliArmTactic(ctx, arm, seqTheory))

proc nelliDefaultPipeline*(ctx: Z3Context; roots: openArray[Z3Bool];
                          seqTheory: bool): Z3Tactic =
  ## The pipeline for a goal of `roots` (terms of `ctx`).
  nelliDefaultPipeline(ctx, nelliSelectArm(ctx, roots), seqTheory)
