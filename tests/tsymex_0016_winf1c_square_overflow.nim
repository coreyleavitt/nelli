## RFC-0016 WIN-F1c -- the overflow side of `x * x + k` is decided inside the
## integer form's budget on both pinned Z3s.
##
## Before: on Z3 4.13.4 the path raising `OverflowDefect` after `x = x * x + k`
## was asked of `bvIntForm`'s exact form and then its wrapped form (1M units
## each, both `unknown`) and then of the bit-vector query itself, which spent
## its whole `queryRLimit` (250M units, about 85 s) and ended `canceled`: a
## recorded `beSolverUndef` decline on a verdict that is exact on Z3 5.1
## (CRH-10, `tsymex_0016_crh09_harvest`). The exact form was `unknown` on 5.1
## too (a product of a term with itself bounded by a no-overflow fact: Z3's
## nonlinear arithmetic does not derive the root bound `|k| <= 3037000499`
## from `k * k <= 2^63 - 1`); the wrapped form only happened to be decided
## on 5.1. `bvIntForm` now states, once per squared operand and width, the
## two theorems `0 <= x * x` and `x * x <= hi(w) => |x| <= isqrt(hi(w))`
## (`squareLemmas`): the exact form is then decided on both Z3s.
##
## Pins: each verdict by `pinFind` (a SAT and a refuting twin), the SAT
## shape's cost per query in Z3 units (the unit count is deterministic, so
## this holds on a loaded host), and the version floor.
import std/[unittest, strutils, os]
import nelli
import nelli/symex
import nelli/smt/runtime
import nelli/smt/canonicalize
import ./s8cu_helpers

if getEnv("NELLI_PIN_DIR").len == 0:
  putEnv("NELLI_PIN_DIR", getTempDir() / ("winf1c_pins_" & $getCurrentProcessId()))

proc sqSat(k: int) =
  var x = k
  x = x * x + k
  if x == 12: symexTarget("hit")            # k = 3 or k = -4
proc sqUnsat(k: int) =
  var x = k
  x = x * x + k
  if x == 13: symexTarget("hit")            # k * (k + 1) is even
proc sqUnsatRange(k: int) =
  if k > 3 and k < 6:
    var x = k
    x = x * x + k
    if x == 12: symexTarget("hit")
const perQueryCeiling = 20_000_000
  ## Every query of the one-step shape, in Z3 units. The failing query cost
  ## 252M on Z3 4.13.4; the integer form decides each in under 1.1M on both.

suite "WIN-F1c: the overflow side of x * x + k":
  test "the version floor":
    check parseInt(symexWalkerVersion) >= 1009
  test "one step is exact and each query is cheap":
    symexQueryStats = @[]
    let r = pinFind(sqSat, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " & $r.errors
    check r.status == sxSat
    check r.errors.len == 0
    check r.trusted
    var worst = 0
    for q in symexQueryStats:
      worst = max(worst, q.rlimitDelta)
    echo "WIN-F1c worst query units: ", worst, " over ", symexQueryStats.len
    check symexQueryStats.len > 0
    check worst < perQueryCeiling
  test "the refuting twins":
    let r = pinFind(sqUnsatRange, tLabel("hit"), pinSettingsConst)
    check r.status == sxUnsat
    check r.errors.len == 0
    let u = pinFind(sqUnsat, tLabel("hit"), pinSettingsConst)
    checkpoint $u.status & " " & $u.errors
    check u.status in {sxUnsat, sxRaised}
