## RFC-0016 SND-19: the sign of a NaN.
##
## The SMT IEEE theory has one NaN and no sign, so `signbit` lowered to
## `isNegative`, which is false on NaN. Natively on x86-64 the default NaN
## (`0.0 / 0.0`, `inf - inf`, `0.0 * inf`, `sqrt(-1)`, a float32 conversion of
## one) has its sign bit SET, and a NaN made by `-x`, `abs`, `copySign`, a
## `NaN` constant or `parseFloat` has either sign (probed on c and cpp, Nim
## 2.2.10, x86-64; the table is in the handoff). So `if signbit(x / y)` with
## `x = y = 0.0` was a false `sxUnsat`, and `copySign(1.0, x / y)` read a
## positive sign natively negative.
##
## The sign bit of a NaN is a fresh boolean choice (`feUnsupportedOpHavoc`):
## a refutation holds for both signs, a candidate that needs one is replayed
## natively. The sign of every other value stays exact (`isNegative`).
import std/[unittest, strutils, math]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import ./s8cu_helpers

suite "SND-19: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 672
  test "walker version floor (SND-19b)":
    check parseInt(symexWalkerVersion) >= 737

# ---- signbit of a computed NaN: 0.0 / 0.0 is negative natively ---------------
proc sbDiv(x, y: float) =
  if x == 0.0 and y == 0.0 and signbit(x / y): symexTarget("hit")
proc sbDivPos(x, y: float) =
  if x == 0.0 and y == 0.0 and not signbit(x / y): symexTarget("hit")
# negating a NaN flips its sign: -(0.0 / 0.0) is positive
proc sbNeg(x, y: float) =
  if x == 0.0 and y == 0.0 and signbit(-(x / y)): symexTarget("hit")
proc sbNegPos(x, y: float) =
  if x == 0.0 and y == 0.0 and not signbit(-(x / y)): symexTarget("hit")
# `inf - inf`, `0 * inf`, `sqrt(-1)`: each negative natively
proc sbInfSub(x: float) =
  if x == Inf and signbit(x - x): symexTarget("hit")
proc sbZeroInf(x, y: float) =
  if x == 0.0 and y == Inf and signbit(x * y): symexTarget("hit")
proc sbSqrt(x: float) =
  if x == -1.0 and signbit(sqrt(x)): symexTarget("hit")
# the sign of a NaN that is not a NaN's is still decided (no NaN reachable)
proc sbDivOne(x, y: float) =
  if x == 1.0 and y == 1.0 and signbit(x / y): symexTarget("hit")
proc sbDivNegOne(x, y: float) =
  if x == 1.0 and y == -1.0 and signbit(x / y): symexTarget("hit")
# float32
proc sbDiv32(x, y: float32) =
  if x == 0.0'f32 and y == 0.0'f32 and signbit(x / y): symexTarget("hit")
proc sbDiv32One(x, y: float32) =
  if x == 1.0'f32 and y == 1.0'f32 and signbit(x / y): symexTarget("hit")

suite "SND-19: signbit of a NaN is a choice":
  test "0.0 / 0.0 reaches signbit natively, the walker does not refute it":
    check pinFind(sbDiv, tLabel("hit")).status == sxSat
  test "a NaN's sign choice does not refute the other sign either":
    check pinFind(sbNeg, tLabel("hit")).status in {sxSat, sxUnknown}
  test "inf - inf, 0 * inf, sqrt(-1)":
    check pinFind(sbInfSub, tLabel("hit")).status == sxSat
    check pinFind(sbZeroInf, tLabel("hit")).status == sxSat
    check pinFind(sbSqrt, tLabel("hit")).status == sxSat
  test "a finite quotient's sign stays exact, both ways":
    check pinFind(sbDivOne, tLabel("hit")).status == sxUnsat
    check pinFind(sbDivNegOne, tLabel("hit")).status == sxSat
  test "float32":
    check pinFind(sbDiv32, tLabel("hit")).status == sxSat
    check pinFind(sbDiv32One, tLabel("hit")).status == sxUnsat

# ---- the sign of a value that is not a NaN: exact ----------------------------
proc negZero(x: float) =
  if x == 0.0 and signbit(x): symexTarget("hit")
proc posZero(x: float) =
  if x == 0.0 and not signbit(x): symexTarget("hit")
proc negOne(x: float) =
  if x == -1.0 and signbit(x): symexTarget("hit")
proc negOneDead(x: float) =
  if x == -1.0 and not signbit(x): symexTarget("hit")
proc posOne(x: float) =
  if x == 1.0 and not signbit(x): symexTarget("hit")
proc posOneDead(x: float) =
  if x == 1.0 and signbit(x): symexTarget("hit")
proc infSigns(x: float) =
  if x == -Inf and signbit(x): symexTarget("hit")
proc infSignsDead(x: float) =
  if x == Inf and signbit(x): symexTarget("hit")
proc negOne32(x: float32) =
  if x == -1.0'f32 and signbit(x): symexTarget("hit")
proc negOne32Dead(x: float32) =
  if x == -1.0'f32 and not signbit(x): symexTarget("hit")
proc nonNanSign(x: float) =
  # not a NaN: the sign is `x < 0` or a negative zero
  if x == x and signbit(x) and x > 0.0: symexTarget("hit")

suite "SND-19: every non-NaN sign is exact":
  test "zeros":
    check pinFind(negZero, tLabel("hit")).status == sxSat
    check pinFind(posZero, tLabel("hit")).status == sxSat
  test "finite":
    check pinFind(negOne, tLabel("hit")).status == sxSat
    check pinFind(negOneDead, tLabel("hit")).status == sxUnsat
    check pinFind(posOne, tLabel("hit")).status == sxSat
    check pinFind(posOneDead, tLabel("hit")).status == sxUnsat
  test "infinities":
    check pinFind(infSigns, tLabel("hit")).status == sxSat
    check pinFind(infSignsDead, tLabel("hit")).status == sxUnsat
  test "float32":
    check pinFind(negOne32, tLabel("hit")).status == sxSat
    check pinFind(negOne32Dead, tLabel("hit")).status == sxUnsat
  test "a positive non-NaN is never negative":
    check pinFind(nonNanSign, tLabel("hit")).status == sxUnsat

# ---- copySign reads the sign of its second argument, a NaN's included --------
proc csNan(x, y: float) =
  if x == 0.0 and y == 0.0 and copySign(1.0, x / y) < 0.0: symexTarget("hit")
proc csNanPos(x, y: float) =
  if x == 0.0 and y == 0.0 and copySign(1.0, -(x / y)) > 0.0:
    symexTarget("hit")
proc csDead(x, y: float) =
  if x == 1.0 and y == 1.0 and copySign(1.0, x / y) < 0.0: symexTarget("hit")
proc csFinite(x: float) =
  if x == -2.0 and copySign(1.0, x) < 0.0: symexTarget("hit")
proc csFiniteDead(x: float) =
  if x == -2.0 and copySign(1.0, x) > 0.0: symexTarget("hit")
proc csNan32(x, y: float32) =
  if x == 0.0'f32 and y == 0.0'f32 and copySign(1.0'f32, x / y) < 0.0'f32:
    symexTarget("hit")
# the sign of the result of copySign(NaN, y) is y's
proc csResult(x, y: float) =
  if x == 0.0 and y == -1.0 and signbit(copySign(x / x, y)):
    symexTarget("hit")
proc csResultDead(x, y: float) =
  if x == 0.0 and y == 1.0 and signbit(copySign(x / x, y)):
    symexTarget("hit")

suite "SND-19: copySign of a NaN sign":
  test "copySign(1.0, 0.0 / 0.0) is -1.0":
    check pinFind(csNan, tLabel("hit")).status == sxSat
    check pinFind(csNan32, tLabel("hit")).status == sxSat
  test "a finite sign stays exact":
    check pinFind(csDead, tLabel("hit")).status == sxUnsat
    check pinFind(csFinite, tLabel("hit")).status == sxSat
    check pinFind(csFiniteDead, tLabel("hit")).status == sxUnsat

# ---- classify of a NaN is fcNaN whatever its sign ----------------------------
proc clNan(x, y: float) =
  if x == 0.0 and y == 0.0 and classify(x / y) == fcNan: symexTarget("hit")
proc clNanNeg(x, y: float) =
  if x == 0.0 and y == 0.0 and classify(-(x / y)) == fcNan: symexTarget("hit")
proc clNanDead(x, y: float) =
  if x == 0.0 and y == 0.0 and classify(x / y) != fcNan: symexTarget("hit")
proc clNegInfDead(x, y: float) =
  if x == 0.0 and y == 0.0 and classify(x / y) == fcNegInf: symexTarget("hit")

suite "SND-19: classify and isNaN are sign-independent":
  test "classify":
    check pinFind(clNan, tLabel("hit")).status == sxSat
    check pinFind(clNanNeg, tLabel("hit")).status == sxSat
    check pinFind(clNanDead, tLabel("hit")).status == sxUnsat
    check pinFind(clNegInfDead, tLabel("hit")).status == sxUnsat

suite "SND-19: the other sign of a NaN":
  test "a sign the native run has is found, one it lacks is never refuted":
    # natively 0.0 / 0.0 is negative: `not signbit` is not reached, and the
    # walker's other choice is a candidate the replay does not confirm
    block:
      let r = pinFind(sbDivPos, tLabel("hit"))
      check r.status == sxUnknown
      check named(r.errors, feUnsupportedOpHavoc)   # the NaN-sign choice taints; the replay refutation is a hint
    # natively -(0.0 / 0.0) is positive
    check pinFind(sbNegPos, tLabel("hit")).status == sxSat
    check pinFind(csNanPos, tLabel("hit")).status == sxSat
  test "the sign of copySign(NaN, y) is y's":
    check pinFind(csResult, tLabel("hit")).status == sxSat
    # SND-19b: copySign sets the sign to y's natively (C `copysign`), so the
    # walker refutes the other sign
    check pinFind(csResultDead, tLabel("hit")).status == sxUnsat

# ---- a sign read of a value that can be a NaN, decided at the hit ------------
# `a mod b` is a NaN where `b` is zero, so `isNaN(a mod b)` is live when
# `signbit` is read. The read forks nothing and issues no query: its `isNaN`
# fact rides the path (`Path.nanReads`) and the hit's model decides it. A
# refutation holds for both signs (the choice is free), a hit whose witness is
# not a NaN is exact, and only a hit with no non-NaN witness is a replayed
# candidate (`feUnsupportedOpHavoc`). The first cut forked clean / NaN at every
# read and solved the NaN side's feasibility with the bit-level fmod circuit in
# the query, which doubled the heavy solves of the `prc41_libm` pins (over the
# 900 s bound) and broke the short-circuit join, so the elif chain was walked
# once per fork.
proc sbModDead(a, b: float) =
  # 1e22 mod 7.0 is 4.0: never negative
  if a == 1e22 and b == 7.0 and signbit(a mod b): symexTarget("hit")
proc sbModLive(a, b: float) =
  # -6.5 mod 2.5 is -1.5
  if a == -6.5 and b == 2.5 and signbit(a mod b): symexTarget("hit")
proc sbModSame(a, b: float) =
  # the `same` shape of the libm pins: the sign is read after `r == w`
  let r = a mod b
  if a == 5.5 and b == 2.0 and r == 1.5 and signbit(r) != signbit(1.5):
    symexTarget("hit")
# the read comes BEFORE the fact that rules a NaN out: the fact is live at the
# read and false in the hit's model, so the hit is exact and nothing degrades
proc sbBeforeFact(x: float) =
  if signbit(x) and x == -1.0: symexTarget("hit")
# no fact rules a NaN out at all: a NaN model is replaced by a non-NaN one
proc sbFree(x: float) =
  if signbit(x): symexTarget("hit")
# an elif chain of sign reads over free operands, the libm pins' shape: every
# arm reads the sign of `a` and `b` where each may be a NaN
proc sbChain(a, b: float) =
  if a == 1.0 and signbit(a) == signbit(1.0) and b == 2.0 and
     signbit(b) == signbit(2.0):
    if a + b != 3.0: symexTarget("hit")
  elif a == -1.0 and signbit(a) == signbit(-1.0) and b == 2.0 and
       signbit(b) == signbit(2.0):
    if a + b != 1.0: symexTarget("hit")
  elif a == 1.0 and signbit(a) == signbit(1.0) and b == -2.0 and
       signbit(b) == signbit(-2.0):
    if a + b != -1.0: symexTarget("hit")
  elif a == -1.0 and signbit(a) == signbit(-1.0) and b == -2.0 and
       signbit(b) == signbit(-2.0):
    if a + b != -3.0: symexTarget("hit")

suite "SND-19c: a NaN-sign read is decided at the hit, not forked at the read":
  test "the sign of a finite fmod result is exact, both ways":
    check pinFind(sbModDead, tLabel("hit")).status == sxUnsat
    check pinFind(sbModLive, tLabel("hit")).status == sxSat
  test "the sign read after the value is pinned":
    check pinFind(sbModSame, tLabel("hit")).status == sxUnsat
  test "a read before the fact that rules a NaN out is exact at the hit":
    let r = pinFind(sbBeforeFact, tLabel("hit"))
    check r.status == sxSat
    check not named(r.errors, feUnsupportedOpHavoc)
  test "a non-NaN witness is preferred to a NaN one":
    let r = pinFind(sbFree, tLabel("hit"))
    check r.status == sxSat
    check not named(r.errors, feUnsupportedOpHavoc)
  test "a chain of sign reads over free operands is refuted exactly":
    let r = pinFind(sbChain, tLabel("hit"))
    check r.status == sxUnsat
    check not named(r.errors, feUnsupportedOpHavoc)

# ---- SND-19b: the sign through `abs`, unary `-` and `copySign` ---------------
# Natively (c and cpp, default and -d:release, x86-64; probed on the dev image)
# `abs` is C `fabs` (clears the sign bit), `copySign` is C `copysign` (y's
# sign), unary `-` is C `-(x)` (flips it): each is deterministic on a NaN of
# either sign. The walker tracks the sign through them; the sign of a NaN an
# operation makes (`0.0 / 0.0`) stays a choice (SND-19).
proc absDead(x, y: float) =
  if x == 0.0 and y == 0.0 and signbit(abs(x / y)): symexTarget("hit")
proc absLive(x, y: float) =
  if x == 0.0 and y == 0.0 and not signbit(abs(x / y)): symexTarget("hit")
proc negAbs(x, y: float) =
  if x == 0.0 and y == 0.0 and signbit(-abs(x / y)): symexTarget("hit")
proc negAbsDead(x, y: float) =
  if x == 0.0 and y == 0.0 and not signbit(-abs(x / y)): symexTarget("hit")
proc csAbsNeg(x, y: float) =
  # made non-negative by abs, then given a negative sign by copySign
  if x == 0.0 and y == 0.0 and signbit(copySign(abs(x / y), -1.0)):
    symexTarget("hit")
proc csAbsNegDead(x, y: float) =
  if x == 0.0 and y == 0.0 and not signbit(copySign(abs(x / y), -1.0)):
    symexTarget("hit")
proc csPosDead(x: float) =
  if x == 0.0 and signbit(copySign(x / x, 1.0)): symexTarget("hit")
proc csPosLive(x: float) =
  if x == 0.0 and not signbit(copySign(x / x, 1.0)): symexTarget("hit")
proc negNegAbsDead(x, y: float) =
  if x == 0.0 and y == 0.0 and signbit(-(-abs(x / y))): symexTarget("hit")
proc absLetDead(x, y: float) =
  let n = abs(x / y)
  if x == 0.0 and y == 0.0 and signbit(n): symexTarget("hit")
proc absMergeDead(x, y: float, b: bool) =
  var r = abs(x / y)
  if b: r = -r
  if x == 0.0 and y == 0.0 and not b and signbit(r): symexTarget("hit")
proc absMergeLive(x, y: float, b: bool) =
  var r = abs(x / y)
  if b: r = -r
  if x == 0.0 and y == 0.0 and b and signbit(r): symexTarget("hit")
proc abs32Dead(x, y: float32) =
  if x == 0.0'f32 and y == 0.0'f32 and signbit(abs(x / y)): symexTarget("hit")
# the raw default NaN's sign, flipped twice, is still the operation's choice
proc negNegRaw(x, y: float) =
  if x == 0.0 and y == 0.0 and not signbit(-(-(x / y))): symexTarget("hit")

suite "SND-19b: a NaN's sign through abs, - and copySign is determined":
  test "abs clears the sign":
    check pinFind(absDead, tLabel("hit")).status == sxUnsat
    check pinFind(absLive, tLabel("hit")).status == sxSat
    check pinFind(abs32Dead, tLabel("hit")).status == sxUnsat
  test "unary minus flips it":
    check pinFind(negAbs, tLabel("hit")).status == sxSat
    check pinFind(negAbsDead, tLabel("hit")).status == sxUnsat
    check pinFind(negNegAbsDead, tLabel("hit")).status == sxUnsat
  test "copySign gives y's sign":
    check pinFind(csAbsNeg, tLabel("hit")).status == sxSat
    check pinFind(csAbsNegDead, tLabel("hit")).status == sxUnsat
    check pinFind(csPosDead, tLabel("hit")).status == sxUnsat
    check pinFind(csPosLive, tLabel("hit")).status == sxSat
  test "through a let and a merge":
    check pinFind(absLetDead, tLabel("hit")).status == sxUnsat
    check pinFind(absMergeDead, tLabel("hit")).status == sxUnsat
    check pinFind(absMergeLive, tLabel("hit")).status == sxSat
  test "the default NaN's sign stays a choice, never refuted":
    # natively -(-(0.0 / 0.0)) is negative: the other sign is a candidate
    # the replay does not confirm, never a refutation
    block:
      let r = pinFind(negNegRaw, tLabel("hit"))
      check r.status == sxUnknown
      check named(r.errors, feUnsupportedOpHavoc)
    block:
      let r = pinFind(sbDivPos, tLabel("hit"))
      check r.status == sxUnknown
      check named(r.errors, feUnsupportedOpHavoc)
