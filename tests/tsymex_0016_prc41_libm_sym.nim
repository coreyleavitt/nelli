## RFC-0016 PRC-41 part 2 (PRC-41b): symbolic `fmod` shapes, the operands free.
##
## A free operand puts all 2047 restoring-division steps of `fmodBits` live,
## and the solver does not decide every such query. Each shape runs under a
## 60 s solver clock (`queryTimeoutMs`), so a query that cannot be decided
## comes back as `sxUnknown` (`beSolverUndef`) and never hangs the suite. The
## shapes the solver decides inside that clock are pinned exact (and, where
## definite, natively by `pinFind`); the rest are pinned `sxUnknown`, never
## trusted, and named in PRC-41b. The wall time of each is printed.
import std/[unittest, math, times]
import nelli/symex
import ./s8cu_helpers

template same(r, w: untyped): bool =
  ((w != w and r != r) or (w == w and r == w and signbit(r) == signbit(w)))

proc symSettings(): SymexSettings =
  result = defaultSymexSettings()
  result.budget.queryTimeoutMs = 60_000

const sym = symSettings()

template timed(name: string; e: untyped): untyped =
  let t0 = epochTime()
  let v = e
  echo name, ": ", v.status, " in ", epochTime() - t0, " s"
  v

proc modBelow(a, b: float) =
  # PRC-LIBM1's declined shape, now decided
  if a > 0.0 and b > 0.0 and a mod b < b: symexTarget("hit")

proc modSign(a, b: float) =
  # a non-zero result has `a`'s sign
  let r = a mod b
  if r == r and r != 0.0 and signbit(r) != signbit(a): symexTarget("hit")

proc modSmall(a: float) =
  # `|x| < |y|` returns `x`: a symbolic `a` against a literal divisor
  if a > 0.0 and a < 7.0 and a mod 7.0 != a: symexTarget("hit")


proc modFree(x: float) =
  if x > 1e20 and x mod 7.0 == 1.0: symexTarget("hit")

# Measured (c, local, load 80, Z3 5.1.0): modSmall unsat in 0.7 s, modFree sat
# in 3.7 s, modBelow sat in 1.6 s (the abstraction hook; 70.6 s and
# `sxUnknown` without it), modSign unsat in about 22 s (the pipeline). Without
# the clock the pin settings leave only the 600 s run backstop.
suite "PRC-41b: symbolic fmod shapes":
  test "a dividend below the divisor is returned unchanged (unsat, decided)":
    check timed("modSmall", pinFind(modSmall, tLabel("hit"), sym)).status == sxUnsat
  test "x > 1e20 and x mod 7.0 == 1.0 (sat, decided; hit natively)":
    let r = timed("modFree", pinFind(modFree, tLabel("hit"), sym))
    check r.status == sxSat
    check r.trusted
  test "a remainder below the divisor (sat, decided by the abstraction hook; hit natively)":
    # Every model of `familyAbstractionCheck`'s abstraction is a genuine one
    # here (`|fmod(a, b)| < |b|` for finite `a`, non-zero finite `b`), so the
    # first round's model is confirmed with the operands fixed. The whole
    # query keeps to the one 60 s clock (the hook's share and the full
    # circuit's rest): its wall time stays under it plus the walk's own.
    let t0 = epochTime()
    let r = timed("modBelow", pinFind(modBelow, tLabel("hit"), sym))
    check r.status == sxSat
    check r.trusted
    check epochTime() - t0 < 70.0
  test "a non-zero remainder carries the dividend's sign (unsat, decided by the bit-level pipeline)":
    # C fmod's result has the dividend's sign, so the label is unreachable;
    # `fmodPipeline` decides it inside the 60 s clock (9.9 s, Z3 5.1.0).
    let t0 = epochTime()
    check pinFind(modSign, tLabel("hit"), sym).status == sxUnsat
    echo "modSign: ", epochTime() - t0, " s"
    check epochTime() - t0 < 70.0
