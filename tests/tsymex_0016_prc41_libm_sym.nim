## RFC-0016 PRC-41 part 2 (PRC-41b): symbolic `fmod` shapes, the operands free.
##
## A free operand puts all 2047 restoring-division steps of `fmodBits` live,
## and the solver does not decide every such query. Each shape runs under a
## 60 s solver clock (`queryTimeoutMs`), so a query that cannot be decided
## comes back as `sxUnknown` (`beSolverUndef`) and never hangs the suite. The
## shapes the solver decides inside that clock are pinned exact (and, where
## definite, natively by `pinFind`); the rest are pinned `sxUnknown`, never
## trusted, and named in PRC-41b. The wall time of each is printed.
import std/[unittest, math, times, strutils]
import nelli/smt/canonicalize
import nelli/symex
import ./s8cu_helpers

template same(r, w: untyped): bool =
  ((w != w and r != r) or (w == w and r == w and signbit(r) == signbit(w)))

proc symSettings(): SymexSettings =
  result = defaultSymexSettings()
  result.budget.queryTimeoutMs = 60_000

const sym = symSettings()

proc shortSettings(): SymexSettings =
  # A clock the bit-level pipeline cannot decide within (its bit-blast alone
  # is about 12 s): a verdict under it is the abstraction hook's.
  result = defaultSymexSettings()
  result.budget.queryTimeoutMs = 8_000

const short = shortSettings()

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

proc modLoop(a, b: float) =
  # the loop path forced (`a > b > 0`): only `|fmod(a, b)| < |b|` makes it sat
  if a > b and b > 0.0 and a mod b < b: symexTarget("hit")

proc modSmall(a: float) =
  # `|x| < |y|` returns `x`: a symbolic `a` against a literal divisor
  if a > 0.0 and a < 7.0 and a mod 7.0 != a: symexTarget("hit")


proc modPinned(a, b: float) =
  # a table arm: the operands pinned by the path, the native result 1.5
  if same(a, 5.5) and same(b, 2.0) and not same(a mod b, 1.5): symexTarget("hit")

proc modFree(x: float) =
  if x > 1e20 and x mod 7.0 == 1.0: symexTarget("hit")

# Measured (c, local, load 80, Z3 5.1.0): modSmall unsat in 0.7 s, modFree sat
# in 4.0 s, modBelow sat in 1.8 s (the abstraction hook; 70.6 s and
# `sxUnknown` without it), modSign unsat in 4.0 s (the abstraction; about 22 s
# through the pipeline when the hook missed the term `signbit` reads). Without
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
  test "the loop path's remainder is below the divisor (sat, decided; hit natively)":
    # The abstraction's model needs the loop-path lemma `|r| < |y|`: without
    # it (or with it wrong) the abstraction is unsat and so is the verdict.
    let r = timed("modLoop", pinFind(modLoop, tLabel("hit"), sym))
    check r.status == sxSat
    check r.trusted
  test "a non-zero remainder carries the dividend's sign (unsat, decided)":
    # C fmod's result has the dividend's sign, so the label is unreachable;
    # the abstraction's sign lemma refutes it (4.0 s, Z3 5.1.0, load 80).
    let t0 = epochTime()
    check pinFind(modSign, tLabel("hit"), sym).status == sxUnsat
    echo "modSign: ", epochTime() - t0, " s"
    check epochTime() - t0 < 70.0
  test "the sign shape is refuted by the abstraction alone":
    # `signbit` follows `fmodBits`'s selects (SND-19b) to its loop-path
    # result: that term is the registered one, so the sign lemma refutes
    # the query without the circuit, inside a clock the pipeline cannot use.
    check timed("modSign/8s", pinFind(modSign, tLabel("hit"), short)).status == sxUnsat
  test "x > 1e20 and x mod 7.0 == 1.0 is decided by the abstraction alone":
    # The binade refinement: the refuted point's binade pair holds a
    # solution, and the 64-step circuit there decides inside a clock the
    # full pipeline cannot use.
    let r = timed("modFree/8s", pinFind(modFree, tLabel("hit"), short))
    check r.status == sxSat
    check r.trusted
  test "the walker records the binade refinement (version floor)":
    # RFC-0016 PRC-41b, the binade refinement (1023->1024): see
    # `symexWalkerVersion`'s lineage.
    check parseInt(symexWalkerVersion) >= 1024
  test "a table arm with pinned operands is decided by the abstraction alone":
    # The abstraction's point fixes the operands; the refinement pins them,
    # the remainder takes its value there, and the point is blocked.
    check timed("modPinned/8s", pinFind(modPinned, tLabel("hit"), short)).status == sxUnsat
