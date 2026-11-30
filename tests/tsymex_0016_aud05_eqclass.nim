## RFC-0016 AUD-05. Step 1c's equality classes close under word cancellation.
##
## `seqRangeFacts` joins the sides of every stated sequence equality, and a
## link between two terms of one class is guarded by their equality. A query
## that implies `y = z` without stating it (`y ++ "x" = z ++ "x"`) was not
## seen: step 1c, theory-free, could not derive the guard. Now such an
## equality emits `implies(A = B, y = z)` (cancel the common prefix and
## suffix terms: valid in the theory) and joins `y`, `z`.
##
## Invariant: every link is `implies(guard, fact)` with the guard the
## equality of the two terms; a class only picks which links are emitted, so
## a join the query does not imply leaves a valid but vacuous link, never a
## dropped fact. The cancellation fact is itself guarded by the equality it
## cancels. Pinned by the SAT twin (`or`-nested equality) below, and by a
## mutation of the fact to an unconditional one (see the handoff).
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/types
import nelli/smt/runtime
import nelli/smt/canonicalize
import z3
import ./s8cu_helpers

const decls = """
(declare-const s String) (declare-const y String) (declare-const z String)
(declare-const b Bool)
"""

proc q(ctx: Z3Context; src: string): seq[Z3Bool] =
  parseSmt2String(ctx, decls & src)

proc stepOneC(ctx: Z3Context; roots: seq[Z3Bool]): Z3Status =
  let sv = querySolver(ctx, roots, 1_000_000'u, seqTheory = false)
  for f in seqRangeFacts(ctx, roots): sv.add f
  sv.check()

suite "AUD-05: step 1c sees an equality the query implies by cancellation":
  test "suffix: y ++ x = z ++ x, indexof y found, z not contained: step 1c UNSAT":
    let ctx = newContext()
    let roots = q(ctx, """
      (assert (= (str.++ y "x") (str.++ z "x")))
      (assert (> (str.indexof s y 0) 200))
      (assert (not (str.contains s z)))""")
    check stepOneC(ctx, roots) == zsUnsat

  test "prefix: x ++ y = x ++ z":
    let ctx = newContext()
    let roots = q(ctx, """
      (assert (= (str.++ "x" y) (str.++ "x" z)))
      (assert (> (str.indexof s y 0) 200))
      (assert (not (str.contains s z)))""")
    check stepOneC(ctx, roots) == zsUnsat

  test "both ends, a term in the middle: p ++ y ++ q = p ++ z ++ q":
    let ctx = newContext()
    let roots = q(ctx, """
      (assert (= (str.++ "a" y "c") (str.++ "a" z "c")))
      (assert (> (str.indexof s y 0) 200))
      (assert (not (str.contains s z)))""")
    check stepOneC(ctx, roots) == zsUnsat

  test "twin: the equality only in a disjunct is not implied: step 1c not UNSAT":
    # The mutation target. `b` free, so `y != z` is satisfiable, and a
    # cancellation fact stated without its guard would refute this.
    let ctx = newContext()
    let roots = q(ctx, """
      (assert (or b (= (str.++ y "x") (str.++ z "x"))))
      (assert (> (str.indexof s y 0) 200))
      (assert (not (str.contains s z)))""")
    check stepOneC(ctx, roots) != zsUnsat

  test "twin: y ++ xa = z ++ a implies no y = z (it is z = y ++ x): not UNSAT":
    let ctx = newContext()
    let roots = q(ctx, """
      (assert (= (str.++ y "xa") (str.++ z "a")))
      (assert (> (str.indexof s y 0) 200))
      (assert (not (str.contains s z)))""")
    check stepOneC(ctx, roots) != zsUnsat

  test "AUD-05b (open): an equality implied through re-chunked literals is not seen":
    # `y ++ "x" ++ "a" = z ++ "xa"` implies `y = z`, but no term is common
    # to an end of both sides, so the cancellation does not fire. The real
    # theory decides it (next test); step 1c declines. Flip when AUD-05b closes.
    let ctx = newContext()
    let roots = q(ctx, """
      (assert (= (str.++ y "x" "a") (str.++ z "xa")))
      (assert (> (str.indexof s y 0) 200))
      (assert (not (str.contains s z)))""")
    check stepOneC(ctx, roots) != zsUnsat
    check querySolver(ctx, roots, 1_000_000'u).check() == zsUnsat

  test "the real theory agrees (soundness oracle)":
    let ctx = newContext()
    let roots = q(ctx, """
      (assert (= (str.++ "a" y "c") (str.++ "a" z "c")))
      (assert (> (str.indexof s y 0) 200))
      (assert (not (str.contains s z)))""")
    check querySolver(ctx, roots, 1_000_000'u).check() == zsUnsat

# ---- end to end: the walker's verdicts are unchanged (non-regression) -----
## Measured at b3f5bba7 and here, `pinFind` decides these the same: the
## uncapped steps decide them with or without the cancellation, and under a
## tight `seqQueryRLimit` (2_000) the walker's own query stays `sxUnknown`
## both ways (its find lowers to index splits; AUD-05b records that the
## cancellation does not reach step 1c through that route). So the gain is
## step 1c's, pinned above; these pin the verdicts a regression would break.

proc needleUnsat(s, y, z: string) =
  if y & "x" == z & "x" and s.find(y) > 20 and z notin s:
    symexTarget("aud05_needle_unsat")

proc needleSat(s, y, z: string) =
  if y & "x" == z & "x" and s.find(y) > 20 and z in s:
    symexTarget("aud05_needle_sat")

suite "AUD-05: end to end":
  test "implied needle equality, not contained: exactly sxUnsat":
    let r = pinFind(needleUnsat, tLabel("aud05_needle_unsat"))
    checkpoint show(r.errors)
    check r.status == sxUnsat

  test "refuting twin: implied needle equality, contained: sxSat, replays natively":
    let r = pinFind(needleSat, tLabel("aud05_needle_sat"))
    checkpoint show(r.errors)
    check r.status == sxSat

suite "AUD-05: walker version floor":
  test "symexWalkerVersion >= 647":
    check parseInt(symexWalkerVersion) >= 647
