## RFC-0016 PRC-41b part 2: the one-operand libm functions through the
## abstraction hook (`libmCall`'s table, `runtime_floats.nim`).
##
## Each function is exact at the points C Annex F (F.10) fixes for every
## conforming libm and a free value elsewhere, confirmed by running the
## routine in this binary on the model's operand. Per function: one UNSAT by
## an Annex F point alone, and one SAT whose model is confirmed natively.
## Every definite verdict is replayed natively (`pinFind`).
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

template unsatCase(sut: untyped; label: string; cond: untyped) =
  proc sut(x {.inject.}: float) =
    if cond: symexTarget("hit")
  test label & " (unsat by an Annex F point)":
    check timed(astToStr(sut), pinFind(sut, tLabel("hit"), libm)).status == sxUnsat

template satCase(sut: untyped; cname: static string; label: string; T: typedesc; cond: untyped) =
  proc sut(x {.inject.}: T) =
    if cond: symexTarget("hit")
  test label & " (sat, confirmed natively)":
    let r = timed(astToStr(sut), pinFind(sut, tLabel("hit"), libm,
                                    cell = cellKey(axStdlibBody, "math." & cname)))
    check r.status == sxSat
    check r.trusted

suite "PRC-41b part 2: the one-operand libm functions, Annex F points":
  # F.10.4.1: cbrt(+-inf) = +-inf
  unsatCase(uCbrtNegInf, "cbrt(-inf) is -inf", x == -Inf and cbrt(x) != -Inf)
  # F.10.3.8: log10(1) = +0
  unsatCase(uLog10One, "log10(1) is +0", x == 1.0 and log10(x) != 0.0)
  # F.10.3.10: log2(x) = NaN for x < 0 (-inf included)
  unsatCase(uLog2Neg, "log2 of a negative is NaN", x < 0.0 and log2(x) == log2(x))
  # F.10.1.6: sin(+-0) = +-0 (the sign of zero)
  unsatCase(uSinNegZero, "sin(-0.0) is -0.0",
            x == 0.0 and signbit(x) and not signbit(sin(x)))
  # F.10.1.5: cos(+-0) = 1
  unsatCase(uCosZero, "cos(0) is 1", x == 0.0 and cos(x) != 1.0)
  # F.10.1.7: tan(+-inf) = NaN
  unsatCase(uTanInf, "tan(-inf) is NaN", x == -Inf and tan(x) == tan(x))
  # F.10.2.5: sinh(+-inf) = +-inf
  unsatCase(uSinhNegInf, "sinh(-inf) is -inf", x == -Inf and sinh(x) != -Inf)
  # F.10.2.4: cosh(+-inf) = +inf
  unsatCase(uCoshNegInf, "cosh(-inf) is +inf", x == -Inf and cosh(x) != Inf)
  # F.10.2.6: tanh(+-inf) = +-1
  unsatCase(uTanhNegInf, "tanh(-inf) is -1", x == -Inf and tanh(x) != -1.0)
  # F.10.1.2: asin(x) = NaN for |x| > 1 (the domain error)
  unsatCase(uArcsinTwo, "arcsin(2.0) is NaN", x == 2.0 and arcsin(x) == arcsin(x))
  # F.10.1.1: acos(1) = +0
  unsatCase(uArccosOne, "arccos(1) is +0",
            x == 1.0 and (arccos(x) != 0.0 or signbit(arccos(x))))
  # F.10.1.3: atan(+-0) = +-0
  unsatCase(uArctanNegZero, "arctan(-0.0) is -0.0",
            x == 0.0 and signbit(x) and not signbit(arctan(x)))
  # F.10.2.2: asinh(+-inf) = +-inf
  unsatCase(uArcsinhInf, "arcsinh(+inf) is +inf", x == Inf and arcsinh(x) != Inf)
  # F.10.2.1: acosh(x) = NaN for x < 1
  unsatCase(uArccoshBelow, "arccosh below 1 is NaN",
            x < 1.0 and arccosh(x) == arccosh(x))
  # F.10.2.3: atanh(+-1) = +-inf (a pole)
  unsatCase(uArctanhNegOne, "arctanh(-1) is -inf", x == -1.0 and arctanh(x) != -Inf)
  # F.10.5.1: erf(+-inf) = +-1
  unsatCase(uErfInf, "erf(+inf) is 1", x == Inf and erf(x) != 1.0)
  # F.10.5.2: erfc(-inf) = 2
  unsatCase(uErfcNegInf, "erfc(-inf) is 2", x == -Inf and erfc(x) != 2.0)
  # F.10.5.4: tgamma(x) = NaN for x a negative integer
  unsatCase(uGammaNegInt, "gamma(-3) is NaN", x == -3.0 and gamma(x) == gamma(x))
  # F.10.5.4: tgamma(+-0) = +-inf (a pole, signed)
  unsatCase(uGammaNegZero, "gamma(-0.0) is -inf",
            x == 0.0 and signbit(x) and gamma(x) != -Inf)
  # F.10.5.3: lgamma(2) = +0
  unsatCase(uLgammaTwo, "lgamma(2) is +0", x == 2.0 and lgamma(x) != 0.0)
  # F.10.5.3: lgamma(x) = +inf for x a negative integer (a pole)
  unsatCase(uLgammaNegInt, "lgamma(-2) is +inf", x == -2.0 and lgamma(x) != Inf)

suite "PRC-41b part 2: the one-operand libm functions, native confirmation":
  satCase(sCbrt, "cbrt", "cbrt past 1", float, x > 1.0 and cbrt(x) > 0.5)
  satCase(sLog10, "log10", "log10 past 10", float, x > 10.0 and log10(x) > 0.5)
  satCase(sLog2, "log2", "log2 past 4", float, x > 4.0 and log2(x) > 1.0)
  satCase(sSin, "sin", "sin on (0, 1)", float, x > 0.0 and x < 1.0 and sin(x) > 0.0)
  satCase(sSinF32, "sin", "float32 sin (sinf) on (0, 1)", float32,
          x > 0.0'f32 and x < 1.0'f32 and sin(x) > 0.0'f32)
  satCase(sCos, "cos", "cos on (0, 1)", float, x > 0.0 and x < 1.0 and cos(x) > 0.5)
  satCase(sTan, "tan", "tan on (0, 1)", float, x > 0.0 and x < 1.0 and tan(x) > 0.0)
  satCase(sSinh, "sinh", "sinh past 1", float, x > 1.0 and sinh(x) > 1.0)
  satCase(sCosh, "cosh", "cosh past 1", float, x > 1.0 and cosh(x) > 1.0)
  satCase(sTanh, "tanh", "tanh past 1", float, x > 1.0 and tanh(x) > 0.5)
  satCase(sArcsin, "arcsin", "arcsin on (0.5, 1)", float,
          x > 0.5 and x < 1.0 and arcsin(x) > 0.5)
  satCase(sArccos, "arccos", "arccos on (-1, 0)", float,
          x > -1.0 and x < 0.0 and arccos(x) > 1.5)
  satCase(sArctan, "arctan", "arctan past 1", float, x > 1.0 and arctan(x) > 0.5)
  satCase(sArcsinh, "arcsinh", "arcsinh past 1", float, x > 1.0 and arcsinh(x) > 0.5)
  satCase(sArccosh, "arccosh", "arccosh past 2", float, x > 2.0 and arccosh(x) > 1.0)
  satCase(sArctanh, "arctanh", "arctanh on (0.5, 1)", float,
          x > 0.5 and x < 1.0 and arctanh(x) > 0.5)
  satCase(sErf, "erf", "erf past 1", float, x > 1.0 and erf(x) > 0.5)
  satCase(sErfc, "erfc", "erfc past 1", float, x > 1.0 and erfc(x) < 0.5)
  satCase(sGamma, "gamma", "gamma past 3", float, x > 3.0 and gamma(x) > 1.0)
  satCase(sLgamma, "lgamma", "lgamma past 3", float, x > 3.0 and lgamma(x) > 0.5)
