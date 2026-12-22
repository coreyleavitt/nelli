## RFC-0016 PRC-41b part 2: the two-operand libm functions (`arctan2`,
## `hypot`, `pow`) and the reciprocal compositions (`log`, `cot`, `sec`, ...)
## through the abstraction hook (`libmCall`'s table, `runtime_floats.nim`).
##
## A two-operand function is exact at the points C Annex F (F.10.1.4,
## F.10.4.3, F.10.4.4) fixes for every conforming libm, including the cells
## that break NaN propagation, and a free value elsewhere confirmed by
## running the routine in this binary on the model's operands. A composition
## is lowered as `std/math`'s own body (`cot(x) = 1.0 / tan(x)`, `log(x, b) =
## ln(x) / ln(b)`, `arcsec(x) = arccos(1.0 / x)`): IEEE operations around the
## modelled parts. Every definite verdict is replayed natively (`pinFind`).
import std/[unittest, math, times]
import nelli/symex
import ./s8cu_helpers

proc libmSettings(): SymexSettings =
  result = defaultSymexSettings()
  result.budget.queryTimeoutMs = 60_000

const libm = libmSettings()

template timed(name: string; e: untyped): untyped =
  let t0 = epochTime()
  let v = e
  echo name, ": ", v.status, " in ", epochTime() - t0, " s"
  v

template unsat2(sut: untyped; label: string; cond: untyped) =
  proc sut(x {.inject.}, y {.inject.}: float) =
    if cond: symexTarget("hit")
  test label & " (unsat)":
    check timed(astToStr(sut), pinFind(sut, tLabel("hit"), libm)).status == sxUnsat

template sat2(sut: untyped; cname: static string; label: string; T: typedesc; cond: untyped) =
  proc sut(x {.inject.}, y {.inject.}: T) =
    if cond: symexTarget("hit")
  test label & " (sat, confirmed natively)":
    let r = timed(astToStr(sut), pinFind(sut, tLabel("hit"), libm,
                                    cell = cellKey(axStdlibBody, "math." & cname)))
    check r.status == sxSat
    check r.trusted

template unsat1(sut: untyped; label: string; cond: untyped) =
  proc sut(x {.inject.}: float) =
    if cond: symexTarget("hit")
  test label & " (unsat)":
    check timed(astToStr(sut), pinFind(sut, tLabel("hit"), libm)).status == sxUnsat

template sat1(sut: untyped; cname: static string; label: string; T: typedesc; cond: untyped) =
  proc sut(x {.inject.}: T) =
    if cond: symexTarget("hit")
  test label & " (sat, confirmed natively)":
    let r = timed(astToStr(sut), pinFind(sut, tLabel("hit"), libm,
                                    cell = cellKey(axStdlibBody, "math." & cname)))
    check r.status == sxSat
    check r.trusted

suite "PRC-41b part 2: arctan2 (F.10.1.4)":
  # atan2(+-0, x) = +-0 for x > 0
  unsat2(uAtan2NegZero, "arctan2(-0.0, x > 0) is -0.0",
         y == 0.0 and signbit(y) and x > 0.0 and not signbit(arctan2(y, x)))
  # atan2(+-y, +inf) = +-0 for finite y > 0
  unsat2(uAtan2PosInf, "arctan2(finite y > 0, +inf) is +0",
         y > 0.0 and y < Inf and x == Inf and arctan2(y, x) != 0.0)
  # F.10 para 11: a NaN operand gives a NaN
  unsat2(uAtan2NaN, "arctan2(y, NaN) is NaN",
         isNaN(x) and arctan2(y, x) == arctan2(y, x))
  sat2(sAtan2, "arctan2", "arctan2 past 1", float,
       x > 1.0 and y > 1.0 and arctan2(y, x) > 0.5)
  sat2(sAtan2F32, "arctan2", "float32 arctan2 (atan2f)", float32,
       x > 1.0'f32 and y > 1.0'f32 and arctan2(y, x) > 0.5'f32)
  # atan2(+0, -0) = +pi: not representable, left free and confirmed natively
  sat2(sAtan2Pi, "arctan2", "arctan2(+0, -0) is pi (a free cell)", float,
       y == 0.0 and not signbit(y) and x == 0.0 and signbit(x) and
         arctan2(y, x) > 3.0)

suite "PRC-41b part 2: hypot (F.10.4.3)":
  # hypot(+-inf, y) = +inf even for a NaN y (breaks NaN propagation)
  unsat2(uHypotInfNaN, "hypot(-inf, NaN) is +inf",
         x == -Inf and isNaN(y) and hypot(x, y) != Inf)
  # ... and by the stated symmetry hypot(NaN, +-inf) = +inf
  unsat2(uHypotNaNInf, "hypot(NaN, +inf) is +inf",
         isNaN(x) and y == Inf and hypot(x, y) != Inf)
  # hypot(x, +-0) = fabs(x)
  unsat2(uHypotZero, "hypot(-3, 0) is 3",
         x == -3.0 and y == 0.0 and hypot(x, y) != 3.0)
  unsat2(uHypotNaN, "hypot(NaN, 1) is NaN",
         isNaN(x) and y == 1.0 and not isNaN(hypot(x, y)))
  sat2(sHypot, "hypot", "hypot past 1", float, x > 1.0 and y > 1.0 and hypot(x, y) > 1.5)

suite "PRC-41b part 2: pow (F.10.4.4)":
  # pow(x, +-0) = 1 for any x, even a NaN
  unsat2(uPowZeroExp, "pow(NaN, 0) is 1",
         isNaN(x) and y == 0.0 and pow(x, y) != 1.0)
  # pow(+1, y) = 1 for any y, even a NaN
  unsat2(uPowOneBase, "pow(1, NaN) is 1",
         x == 1.0 and isNaN(y) and pow(x, y) != 1.0)
  unsat2(uPowNaN, "pow(NaN, 2) is NaN",
         isNaN(x) and y == 2.0 and not isNaN(pow(x, y)))
  # pow(+-0, y) = +-inf for y an odd integer < 0
  unsat2(uPowNegZeroOdd, "pow(-0.0, -3) is -inf",
         x == 0.0 and signbit(x) and y == -3.0 and pow(x, y) != -Inf)
  # pow(+-0, y) = +inf for y < 0 finite, not an odd integer
  unsat2(uPowNegZeroEven, "pow(-0.0, -2) is +inf",
         x == 0.0 and signbit(x) and y == -2.0 and pow(x, y) != Inf)
  # pow(+-0, y) = +0 for y > 0 not an odd integer: -0 never comes out of an
  # even positive integer exponent (a symbolic exponent)
  unsat2(uPowNegZeroEvenSym, "pow(-0.0, even y > 0) is never -0.0",
         x == 0.0 and signbit(x) and y > 0.0 and y == trunc(y) and
           y * 0.5 == trunc(y * 0.5) and signbit(pow(x, y)))
  # pow(-inf, y) = -inf for y an odd integer > 0
  unsat2(uPowNegInfOdd, "pow(-inf, 3) is -inf",
         x == -Inf and y == 3.0 and pow(x, y) != -Inf)
  # pow(x, y) = NaN for finite x < 0 and finite non-integer y
  unsat2(uPowNegNonInt, "pow(negative, 0.5) is NaN",
         x < 0.0 and x > -Inf and y == 0.5 and pow(x, y) == pow(x, y))
  # pow(-1, +-inf) = 1
  unsat2(uPowNegOneInf, "pow(-1, -inf) is 1",
         x == -1.0 and y == -Inf and pow(x, y) != 1.0)
  # pow(x, +inf) = +0 for |x| < 1
  unsat2(uPowSmallPosInf, "pow(|x| < 1, +inf) is +0",
         x > -1.0 and x < 1.0 and y == Inf and
           (pow(x, y) != 0.0 or signbit(pow(x, y))))
  # pow(+inf, y) = +0 for y < 0
  unsat2(uPowInfNeg, "pow(+inf, y < 0) is +0",
         x == Inf and y < 0.0 and pow(x, y) != 0.0)
  sat2(sPow, "pow", "pow past 1", float, x > 1.0 and y > 1.0 and pow(x, y) > 1.5)
  sat2(sPowF32, "pow", "float32 pow (powf)", float32,
       x > 1.0'f32 and y > 1.0'f32 and pow(x, y) > 1.5'f32)
  # A negative base and an integer exponent off the table: free, confirmed
  sat2(sPowNegBase, "pow", "pow(negative, 3) is negative", float,
       x < -1.0 and y == 3.0 and pow(x, y) < -1.0)

suite "PRC-41b part 2: the compositions, as std/math defines them":
  # log(x, b) = ln(x) / ln(b): ln(0) = -inf, ln(1) = +0, -inf / +0 = -inf
  unsat2(uLogZeroOne, "log(0, 1) is -inf (Annex F parts)",
         x == 0.0 and y == 1.0 and log(x, y) != -Inf)
  sat2(sLogExact, "log", "log(8, 2) is ln(8) / ln(2)", float,
       x == 8.0 and y == 2.0 and log(x, y) == ln(x) / ln(y))
  # csc(x) = 1.0 / sin(x): sin(-0) = -0, 1 / -0 = -inf
  unsat1(uCscNegZero, "csc(-0.0) is -inf",
         x == 0.0 and signbit(x) and csc(x) != -Inf)
  # sec(x) = 1.0 / cos(x): cos(0) = 1
  unsat1(uSecZero, "sec(0) is 1", x == 0.0 and sec(x) != 1.0)
  # arcsec(x) = arccos(1.0 / x): arccos(1) = +0
  unsat1(uArcsecOne, "arcsec(1) is +0",
         x == 1.0 and (arcsec(x) != 0.0 or signbit(arcsec(x))))
  # arccoth(x) = arctanh(1.0 / x): arctanh(-1) = -inf
  unsat1(uArccothNegOne, "arccoth(-1) is -inf",
         x == -1.0 and arccoth(x) != -Inf)
  # arcsech(x) = arccosh(1.0 / x): 1 / x < 1 for x > 1, so NaN
  unsat1(uArcsechAbove, "arcsech above 1 is NaN",
         x > 1.0 and arcsech(x) == arcsech(x))
  # One exact value each: the composition equals its definition, run natively.
  sat1(sCot, "cot", "cot(0.5) is 1.0 / tan(0.5)", float,
       x == 0.5 and cot(x) == 1.0 / tan(x))
  sat1(sCotF32, "cot", "float32 cot(0.5) is 1.0 / tan(0.5)", float32,
       x == 0.5'f32 and cot(x) == 1.0'f32 / tan(x))
  sat1(sSec, "sec", "sec(0.5) is 1.0 / cos(0.5)", float,
       x == 0.5 and sec(x) == 1.0 / cos(x))
  sat1(sCsc, "csc", "csc(0.5) is 1.0 / sin(0.5)", float,
       x == 0.5 and csc(x) == 1.0 / sin(x))
  sat1(sCoth, "coth", "coth(0.5) is 1.0 / tanh(0.5)", float,
       x == 0.5 and coth(x) == 1.0 / tanh(x))
  sat1(sSech, "sech", "sech(0.5) is 1.0 / cosh(0.5)", float,
       x == 0.5 and sech(x) == 1.0 / cosh(x))
  sat1(sCsch, "csch", "csch(0.5) is 1.0 / sinh(0.5)", float,
       x == 0.5 and csch(x) == 1.0 / sinh(x))
  sat1(sArccot, "arccot", "arccot(3) is arctan(1.0 / 3)", float,
       x == 3.0 and arccot(x) == arctan(1.0 / x))
  sat1(sArcsec, "arcsec", "arcsec(3) is arccos(1.0 / 3)", float,
       x == 3.0 and arcsec(x) == arccos(1.0 / x))
  sat1(sArccsc, "arccsc", "arccsc(3) is arcsin(1.0 / 3)", float,
       x == 3.0 and arccsc(x) == arcsin(1.0 / x))
  sat1(sArccoth, "arccoth", "arccoth(3) is arctanh(1.0 / 3)", float,
       x == 3.0 and arccoth(x) == arctanh(1.0 / x))
  sat1(sArcsech, "arcsech", "arcsech(0.5) is arccosh(1.0 / 0.5)", float,
       x == 0.5 and arcsech(x) == arccosh(1.0 / x))
  sat1(sArccsch, "arccsch", "arccsch(3) is arcsinh(1.0 / 3)", float,
       x == 3.0 and arccsch(x) == arcsinh(1.0 / x))
  # A pinned value the refinement learns: cot(0.5) is about 1.830, so a
  # model needs tan(0.5) natively, and the query is then refuted.
  unsat1(uCotPinned, "cot(0.5) is not above 1.9 (learned natively)",
         x == 0.5 and cot(x) > 1.9)
