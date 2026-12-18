## RFC-0016 W-41n cost pin: the in-window `e`/`g` text circuit
## (`fmtSciRoundW`) lowers what the path leaves open and no more. A symbolic
## float the path bounds (`1 <= x < 313.4`) was formatted over the whole
## exponent field (0 .. 2047) with both the `j >= 0` arm (the scaled product
## and shifts) and the `j < 0` arm (the 64-bit division): 6.8M solver units for
## one `.2e` refutation. The path's exponent window (`provenFloatTextFacts`)
## now narrows the scale tables, and an arm the window cannot reach is not
## lowered.
##
## The load-bearing pins are structural, per run (`containerCard`):
## `floatCircuitWidthMax` (the widest exponent window a symbolic circuit was
## built over) and `floatCircuitArms` (the arms lowered, summed over symbolic
## circuits). Each has a symbolic twin the path leaves wide, where the bound
## must not hold, so the pin is not vacuous. The dead sign arm of a positive
## float builds no symbolic circuit (its facts query is UNSAT, so its circuit
## is ground, W-41m): pinned as half of a two-sign twin's count. Units are a
## secondary no-regression line.
import std/[unittest, strformat, strutils]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41n float arms: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 976

# 1 <= x < 313.4: the exponent field is 1023 .. 1031, `E0` is 0 .. 2, so
# `j = 2 - E0` is never negative
proc ePos(x: float) =
  if x >= 1.0 and x < 313.4 and fmt"{x:.2e}" == "3.14e+02": symexTarget("hit")
proc ePosSat(x: float) =
  if x >= 1.0 and x < 313.6 and fmt"{x:.2e}" == "3.14e+02": symexTarget("hit")
# both signs of the same magnitudes: the negative arm is live, so its four
# circuits are symbolic too
proc eBoth(x: float) =
  if (x >= 1.0 or x <= -1.0) and x > -313.4 and x < 313.4 and
     fmt"{x:.2e}" == "3.14e+02": symexTarget("hit")
# `g` over the same window
proc gPos(x: float) =
  if x >= 1.0 and x < 313.4 and fmt"{x:g}" == "3.14": symexTarget("hit")
# the twin: a path that leaves the exponent wide (1e-3 .. 1e6) reaches
# `j < 0` too (`g` is at `p = 5`, so it needs 1e9), and the window spans more than 16 fields
proc eWide(x: float) =
  if x >= 0.001 and x < 1e6 and fmt"{x:.2e}" == "3.14e+02": symexTarget("hit")
proc gWide(x: float) =
  if x >= 0.001 and x < 1e9 and fmt"{x:g}" == "3.14": symexTarget("hit")

type Run = tuple[u, sym, arms, width: int; status: SymexStatusKind]

template measure(fn: untyped): Run =
  symexQueryStats.setLen 0
  let r = pinFind(fn, tLabel("hit"))
  var u = 0
  for q in symexQueryStats: u += q.rlimitDelta
  let res: Run = (u, containerCard.floatCircuitSymbolic,
                  containerCard.floatCircuitArms,
                  containerCard.floatCircuitWidthMax, r.status)
  echo "W41NUNITS ", astToStr(fn), " units=", res.u, " sym=", res.sym,
       " arms=", res.arms, " width=", res.width, " ", r.status
  res

# Three times the largest solver-unit count of a narrowed pin after the fix
# (gPos, 5,010,983; ePos 3,321,850), measured on eos 2026-12-18, backend c.
# Before it ePos spent 7,817,277 and gPos 7,543,881 (eWide 8.06M -> 5.04M,
# gWide 10.12M -> 6.98M, eBoth 5.07M -> 3.67M). A window that stays wide
# (w41i's eSymInSat, `1 <= x < 1e6`, 20 fields, both arms) is not narrowed:
# it went 6.85M -> 10.03M, a different search over the same circuit.
const unitCeiling = 15_030_000

suite "W-41n float arms: a bounded float lowers a bounded circuit":
  test "a window of nine exponent fields lowers one arm per circuit":
    for r in [measure(ePos), measure(ePosSat), measure(gPos)]:
      check r.sym > 0
      check r.width <= 16
      check r.arms == r.sym
  test "the dead sign arm builds no symbolic circuit":
    let one = measure(ePos)
    let both = measure(eBoth)
    check both.sym == 2 * one.sym
  test "a wide path (the twin) keeps both arms and a wide window":
    for r in [measure(eWide), measure(gWide)]:
      check r.sym > 0
      check r.width > 16
      check r.arms == 2 * r.sym
  test "verdicts":
    check measure(ePos).status == sxUnsat
    check measure(ePosSat).status == sxSat
    check measure(gPos).status == sxSat
    check measure(eWide).status == sxSat
  test "units stay under the ceiling":
    for r in [measure(ePos), measure(ePosSat), measure(gPos)]:
      check r.u < unitCeiling
