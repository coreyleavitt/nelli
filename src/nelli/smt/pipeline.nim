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
  let l2c = parms(ctx)
  l2c.set("lia2card.max_range", 1)
  l2c.set("lia2card.max_ite_nesting", 1)
  chain(tac(ctx, "simplify"), tac(ctx, "propagate-values"),
        withParams(tac(ctx, "ctx-simplify"), ctxSimp),
        withParams(tac(ctx, "simplify"), simp),
        tac(ctx, "solve-eqs"),
        withParams(tac(ctx, "lia2card"), l2c),
        tac(ctx, "elim-uncnstr"))

proc nelliQfbv*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## `qfbv_tactic.cpp:37-123` without `when(memory < 300, ...)`.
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
  let noPre = parms(ctx)
  noPre.set("preprocess", false)
  let pre = chain(withParams(tac(ctx, "simplify"), noFlat),
                  withParams(tac(ctx, "propagate-values"), noFlat),
                  withParams(tac(ctx, "solve-eqs"), eqs),
                  tac(ctx, "elim-uncnstr"),
                  tac(ctx, "bv-size-reduction"),
                  withParams(tac(ctx, "simplify"), s1),
                  withParams(tac(ctx, "simplify"), s2),
                  tac(ctx, "max-bv-sharing"),
                  tac(ctx, "ackermannize_bv"))
  let smt = nelliSmtStage(ctx, seqTheory)
  let tail = cond(mkProbe(ctx, "is-qfbv-eq"),
                  andThen(tac(ctx, "bv1-blast"), withParams(smt, noPre)),
                  cond(mkProbe(ctx, "is-qfbv"),
                       andThen(tac(ctx, "bit-blast"), tac(ctx, "sat")), smt))
  withParams(andThen(pre, tail), main)

proc nelliQfnia*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## `qfnia_tactic.cpp:61-134` without its `max_memory` stages and
  ## `try_for` alternatives: the preamble, then `simplify [som]; smt`.
  let ctxSimp = parms(ctx)
  ctxSimp.set("max_depth", 30)
  ctxSimp.set("max_steps", 5_000_000)
  let simp = parms(ctx)
  simp.set("pull_cheap_ite", true)
  simp.set("local_ctx", true)
  simp.set("local_ctx_limit", 10_000_000)
  let l2c = parms(ctx)
  l2c.set("lia2card.max_range", 1)
  l2c.set("lia2card.max_ite_nesting", 1)
  let som = parms(ctx)
  som.set("som", true)
  chain(tac(ctx, "simplify"), tac(ctx, "propagate-values"),
        tac(ctx, "solve-eqs"),
        withParams(tac(ctx, "ctx-simplify"), ctxSimp),
        withParams(tac(ctx, "simplify"), simp),
        tac(ctx, "elim-uncnstr"),
        withParams(tac(ctx, "lia2card"), l2c),
        tac(ctx, "card2bv"),
        withParams(tac(ctx, "simplify"), som),
        nelliSmtStage(ctx, seqTheory))

proc nelliQflia*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## `qflia_tactic.cpp:211-240` without its two `try_for` alternatives:
  ## `using_params(main, preamble; simplify [arith_lhs]; smt)`.
  let main = parms(ctx)
  main.set("elim_and", true)
  main.set("som", true)
  main.set("blast_distinct", true)
  main.set("blast_distinct_threshold", 128)
  main.set("lia2card.max_range", 1)
  main.set("lia2card.max_ite_nesting", 1)
  let lhs = parms(ctx)
  lhs.set("arith_lhs", true)
  withParams(chain(nelliPreamble(ctx), withParams(tac(ctx, "simplify"), lhs),
                   nelliSmtStage(ctx, seqTheory)), main)

proc nelliDefaultPipeline*(ctx: Z3Context; seqTheory: bool): Z3Tactic =
  ## `mk_default_tactic` (`default_tactic.cpp:36-55`), probe-dispatched,
  ## with every memory- and time-selected stage deleted.
  let smt = nelliSmtStage(ctx, seqTheory)
  let arms =
    cond(mkProbe(ctx, "is-propositional") and not mkProbe(ctx, "produce-proofs"),
         tac(ctx, "qffd"),
    cond(mkProbe(ctx, "is-qfbv"), nelliQfbv(ctx, seqTheory),
    cond(mkProbe(ctx, "is-qfaufbv"), tac(ctx, "qfaufbv"),
    cond(mkProbe(ctx, "is-qflia"), nelliQflia(ctx, seqTheory),
    cond(mkProbe(ctx, "is-qfauflia"), tac(ctx, "qfauflia"),
    cond(mkProbe(ctx, "is-qfnia"), nelliQfnia(ctx, seqTheory),
    cond(mkProbe(ctx, "is-qffp"), tac(ctx, "qffp"),
         andThen(nelliPreamble(ctx), smt))))))))
  andThen(tac(ctx, "simplify"), arms)
