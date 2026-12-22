## RFC-0016 PRC-41b part 2: `exp` and `ln` through the abstraction hook.
##
## A libm call is exact at the points C Annex F fixes for every conforming
## libm (NaN, the zeros, the infinities, `ln(1)`, `ln` of a negative) and a
## free value elsewhere (`libmCall`). An UNSAT is exact; a SAT model is
## confirmed by running the routine in this binary on the model's operand
## (`familyAbstractionCheck`), refined with that concrete equation when it
## disagrees, and otherwise `sxUnknown` by the reason `libmUnconfirmed`.
## Every definite verdict is replayed natively (`pinFind`).
import std/[unittest, math, times, strutils]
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

# (a) UNSAT by an Annex F point alone
proc expZero(x: float) =
  if x == 0.0 and exp(x) != 1.0: symexTarget("hit")
proc lnOne(x: float) =
  if x == 1.0 and ln(x) != 0.0: symexTarget("hit")
proc lnNeg(x: float) =
  # every negative operand, `-inf` among them, is NaN
  if x < 0.0 and ln(x) == ln(x): symexTarget("hit")
proc expInf(x: float) =
  if x == -Inf and (exp(x) != 0.0 or signbit(exp(x))): symexTarget("hit")

# (b) SAT confirmed natively on the first model
proc expBig(x: float) =
  if x > 700.0 and exp(x) > 10.0: symexTarget("hit")
proc lnSat(x: float) =
  if x > 2.0 and ln(x) > -1.0: symexTarget("hit")
proc expF32(x: float32) =
  if x > 80.0'f32 and exp(x) > 1.0'f32: symexTarget("hit")

# (c) one refinement round: the first abstract model gives `exp(1.0)` a
# value other than the platform's, the native equation is learnt, and the
# abstraction is then UNSAT (exact on this platform: the value is the
# routine's own in this binary)
proc expAtOne(x: float) =
  if x == 1.0 and exp(x) != exp(1.0'f64): symexTarget("hit")
proc expPinned(x: float) =
  if x == 2.0 and exp(x) != 7.38905609893065: symexTarget("hit")

# (d) still declined: refuting it needs monotonicity, which no lemma states
proc expMono(x: float) =
  if x > 1.0 and exp(x) < 1.0: symexTarget("hit")

proc reasonNamed[T](r: SymexResult[T]; needle: string): bool =
  for e in r.errors:
    if needle in e.msg: return true
  false

suite "PRC-41b part 2: exp and ln":
  test "(a) exp(0) is 1 (unsat by the Annex F point)":
    check timed("expZero", pinFind(expZero, tLabel("hit"), libm)).status == sxUnsat
  test "(a) ln(1) is +0 (unsat)":
    check timed("lnOne", pinFind(lnOne, tLabel("hit"), libm)).status == sxUnsat
  test "(a) ln of a negative is NaN (unsat)":
    check timed("lnNeg", pinFind(lnNeg, tLabel("hit"), libm)).status == sxUnsat
  test "(a) exp(-inf) is +0 (unsat)":
    check timed("expInf", pinFind(expInf, tLabel("hit"), libm)).status == sxUnsat
  test "(b) exp(x) > 10 past 700 (sat, confirmed natively)":
    let r = timed("expBig", pinFind(expBig, tLabel("hit"), libm,
                                  cell = cellKey(axStdlibBody, "math.exp")))
    check r.status == sxSat
    check r.trusted
  test "(b) ln(x) > -1 past 2 (sat, confirmed natively)":
    let r = timed("lnSat", pinFind(lnSat, tLabel("hit"), libm,
                                  cell = cellKey(axStdlibBody, "math.ln")))
    check r.status == sxSat
    check r.trusted
  test "(b) float32 exp (expf) past 80 (sat, confirmed natively)":
    let r = timed("expF32", pinFind(expF32, tLabel("hit"), libm,
                                  cell = cellKey(axStdlibBody, "math.exp")))
    check r.status == sxSat
    check r.trusted
  test "(c) exp(1.0) is the platform's value (unsat after one refinement)":
    check timed("expAtOne", pinFind(expAtOne, tLabel("hit"), libm)).status == sxUnsat
  test "(c) a table arm: exp(2.0) (unsat after one refinement)":
    check timed("expPinned", pinFind(expPinned, tLabel("hit"), libm)).status == sxUnsat
  test "(d) exp(x) < 1 past 1 needs monotonicity: sxUnknown, libmUnconfirmed":
    let r = timed("expMono", symexFind(expMono, tLabel("hit"), libm))
    check r.status == sxUnknown
    check not r.trusted
    check r.reasonNamed("libmUnconfirmed")
    check r.errors.named(beSolverUndef)   # a solver `zsUnknown` (K9c)
    if not r.reasonNamed("libmUnconfirmed"):
      for e in r.errors: echo "  ", e.kind, ": ", e.msg
