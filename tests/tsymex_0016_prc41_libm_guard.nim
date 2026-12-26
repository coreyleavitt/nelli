## RFC-0016 PRC-41b. `guardLiteral` simplifies a guard with every abstraction
## site of non-ground operands replaced by a fresh constant: a free `fmod`
## circuit is not rewritten (58 s on Z3 4.13.4 for `signbit(a mod b)`), and a
## circuit over numerals is still simplified in full, so a ground guard folds
## to the literal it always did.
import std/[unittest, sets]
import z3
import nelli/smt/walk_types
import nelli/smt/walk_state
import nelli/smt/lower_expr
import nelli/smt/runtime_floats
import nelli/smt/walk_solve
import nelli/smt/z3check

proc holdsFreeSite(t: Z3Bool): bool =
  ## `t` mentions a registered abstraction site whose operands are not
  ## ground: the term the simplifier must never be handed.
  var ids = initHashSet[int]()
  for st in abstractionSites:
    if st.term.ctx.raw != t.ctx.raw: continue
    var ground = true
    for a in st.args:
      if not groundTerm(t.ctx, a): ground = false
    if not ground: ids.incl astId(t.ctx, st.term.raw)
  var seen = initHashSet[int]()
  var stack = @[toAnyAst(t)]
  while stack.len > 0:
    let u = stack.pop()
    let id = astId(t.ctx, u.raw)
    if id in seen: continue
    seen.incl id
    if id in ids: return true
    if getAstKind(u) == akApp:
      for a in unpackApp(u).args: stack.add a
  false

suite "PRC-41b: guardLiteral over fmod circuits":
  test "a ground fmod circuit still folds to its literal":
    let ctx = newContext()
    let a = mkFp[11, 53](1e22)
    let b = mkFp[11, 53](7.0)
    let m = fmodBits(a, b)
    check guardLiteral(m == mkFp[11, 53](4.0)) == glTrue
    check guardLiteral(m == mkFp[11, 53](3.0)) == glFalse

  test "a free fmod circuit is left open":
    let ctx = newContext()
    let x = mkFpVar[11, 53]("nsg_x")
    let y = mkFpVar[11, 53]("nsg_y")
    let m = fmodBits(x, y)
    check guardLiteral(m == mkFp[11, 53](4.0)) == glOpen
    # one numeral operand and one free: not ground, so open
    check guardLiteral(fmodBits(mkFp[11, 53](1e22), y) == mkFp[11, 53](4.0)) ==
      glOpen

  test "foldedAbstractedBool: ground folds, free is left undecided":
    let ctx = newContext()
    let y = mkFpVar[11, 53]("nsg_fy")
    check foldedAbstractedBool(isNaN(fmodBits(mkFp[11, 53](1e22),
                                              mkFp[11, 53](7.0)))) == Z3_L_FALSE
    check foldedAbstractedBool(isNaN(fmodBits(mkFp[11, 53](1e22), y))) ==
      Z3_L_UNDEF

  test "the sign fold hands the simplifier no free fmod circuit":
    # `fpSignLeaf` asked Z3 to simplify `isNaN` over the 2047-step circuit:
    # 58 s on Z3 4.13.4, which cannot fold it. `abstractedGuard(isNaN(r))`
    # is the term it hands over now (`foldedAbstractedBool`): a free circuit
    # is abstracted out of it (so the fold is undecided at once), a ground
    # one is kept and folds.
    let ctx = newContext()
    let x = mkFpVar[11, 53]("nsg_sx")
    let y = mkFpVar[11, 53]("nsg_sy")
    let free = fmodBits(x, y)
    check holdsFreeSite(isNaN(free))
    check not holdsFreeSite(abstractedGuard(isNaN(free)))
    check foldedBoolValue(abstractedGuard(isNaN(free))) == Z3_L_UNDEF
    let ground = fmodBits(mkFp[11, 53](1e22), mkFp[11, 53](7.0))
    check not holdsFreeSite(abstractedGuard(isNaN(ground)))
    check foldedBoolValue(abstractedGuard(isNaN(ground))) == Z3_L_FALSE

suite "PRC-41b: the binade refinement":
  test "x > 1e20 and x mod 7.0 == 1.0 is decided inside the hook":
    # The `fmod` lemmas leave `x` unsteered towards a remainder, so three
    # rounds that each blocked one spurious point left the hook undecided
    # and the full 2047-step circuit paid (the 60 s clock on Z3 4.13.4).
    # A refuted point is now refined to its binade pair, where the circuit
    # is `d` steps (64 here), and the exact query asked there.
    abstractionSites.setLen(0)
    fmodTermIds.setLen(0)
    let ctx = newContext()
    let x = mkFpVar[11, 53]("nsg_rx")
    let q = x > mkFp[11, 53](1e20) and
            fmodBits(x, mkFp[11, 53](7.0)) == mkFp[11, 53](1.0)
    let fam = familyAbstractionCheck(ctx, [q], 0'u, 0'u)
    check fam.decided
    check fam.status == zsSat
    # bind first: unittest renders the operands of a failed `check`, and
    # `$` on a nil Z3Model (nim-z3 model.nim) segfaults, which aborted the
    # suite and hid every later pin
    let haveModel = fam.m != nil
    check haveModel
    if haveModel:
      # the model is a genuine one: the exact circuit agrees at it
      let xv = fam.m.eval(x, modelCompletion = true)
      check foldedBoolValue(fmodBits(xv, mkFp[11, 53](7.0)) ==
                            mkFp[11, 53](1.0)) == Z3_L_TRUE
      check foldedBoolValue(xv > mkFp[11, 53](1e20)) == Z3_L_TRUE
  test "a binade with no solution is blocked whole, which decides an unsat":
    # No `x` in [3.0, 4.0) has `fmod(x, 3.0) == 2.5` (its remainder there is
    # `x - 3.0 < 1.0`). The lemmas allow the point (`|r| < 3.0`), its
    # confirm refutes it, and the refined query on the binade pair ([2, 4)
    # for both operands: zero steps) is unsat, so the pair is blocked and
    # the next round's abstraction, which `x >= 3.0 and x < 4.0` keeps in
    # it, is unsat: the query's own verdict. Point blocks alone leave the
    # hook undecided here.
    abstractionSites.setLen(0)
    fmodTermIds.setLen(0)
    let ctx = newContext()
    let x = mkFpVar[11, 53]("nsg_bx")
    let q = x >= mkFp[11, 53](3.0) and x < mkFp[11, 53](4.0) and
            fmodBits(x, mkFp[11, 53](3.0)) == mkFp[11, 53](2.5)
    let fam = familyAbstractionCheck(ctx, [q], 0'u, 0'u)
    check fam.decided
    check fam.status == zsUnsat
