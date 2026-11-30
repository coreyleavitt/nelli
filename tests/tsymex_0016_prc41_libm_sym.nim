## RFC-0016 PRC-41 part 2 (PRC-41b): symbolic `fmod` shapes, the operands free.
##
## A free operand puts all 2047 restoring-division steps of `fmodBits` live,
## and the solver does not decide every such query. Each shape runs under a
## 60 s solver clock (`queryTimeoutMs`), so a query that cannot be decided
## comes back as `sxUnknown` (`beSolverUndef`) and never hangs the suite. The
## shapes the solver decides inside that clock are pinned exact (and, where
## definite, natively by `pinFind`); the rest are pinned `sxUnknown`, never
## trusted, and named in PRC-41b. The wall time of each is printed.
import std/[unittest, math]
import nelli/symex
import ./s8cu_helpers

template same(r, w: untyped): bool =
  ((w != w and r != r) or (w == w and r == w and signbit(r) == signbit(w)))

proc symSettings(): SymexSettings =
  result = defaultSymexSettings()
  result.budget.queryTimeoutMs = 60_000

const sym = symSettings()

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

# Measured (c, a host at load 70+): modSmall unsat in 1.3 s, modFree sat in
# 3.6 s, modBelow and modSign cut off by the 60 s clock (63.8 s and 66.4 s
# wall, the clock plus the build). Without the clock the pin settings leave
# only the 600 s run backstop, and the first PRC-41 run spent its 900 s there.
suite "PRC-41b: symbolic fmod shapes":
  test "a dividend below the divisor is returned unchanged (unsat, decided)":
    check pinFind(modSmall, tLabel("hit"), sym).status == sxUnsat
  test "x > 1e20 and x mod 7.0 == 1.0 (sat, decided; hit natively)":
    let r = pinFind(modFree, tLabel("hit"), sym)
    check r.status == sxSat
    check r.trusted
  test "a remainder below the divisor: decided sat, or cut off by the clock (PRC-41b)":
    # Whether the 60 s clock cuts it depends on the host (decided sat, trusted,
    # on an unloaded host; cut off at load 70+). Either way never sxUnsat: the
    # label is reachable (a mod b < b for positive finite operands).
    let r = pinFind(modBelow, tLabel("hit"), sym)
    check r.status in {sxSat, sxUnknown}
    if r.status == sxSat: check r.trusted
    else: check not r.trusted
  test "a non-zero remainder carries the dividend's sign: decided unsat, or cut off by the clock (PRC-41b)":
    # Host-dependent like modBelow; never sxSat: C fmod's result has the
    # dividend's sign, so the label is unreachable.
    let r = pinFind(modSign, tLabel("hit"), sym)
    check r.status in {sxUnsat, sxUnknown}
    if r.status == sxUnknown: check not r.trusted
