## RFC-0016 W-41m cost pin: a float pinned to a literal by the path
## (`x == 0.1`) formats through a GROUND circuit. The in-window `e`/`g`
## text circuits (`fmtSciRoundW`, 224-bit scale, 128-bit `N`) were built over
## the symbolic exponent field even when the path fixed the whole pattern:
## one `.20e` pin spent 162M solver units (about 57 s on eos). They read the
## path's proven pattern now (`floatTextFacts`, `fixedOnly`), so a fixed
## pattern folds.
##
## The load-bearing pin is structural: the run's count of in-window circuits
## built over a pattern that is not a ground term
## (`containerCard.floatCircuitSymbolic`) is 0 for every fixed pin and above
## 0 for a symbolic twin (so the 0 is not vacuous). Units are a secondary
## no-regression line.
import std/[unittest, strformat, strutils]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41m float fmt cost: a fixed float formats as a ground circuit":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 693

proc e20(x: float) =
  if x == 0.1 and fmt"{x:.20e}" == "1.00000000000000005551e-01": symexTarget("hit")
proc e20Dead(x: float) =
  if x == 0.1 and fmt"{x:.20e}" == "1.00000000000000005552e-01": symexTarget("hit")
proc e32Mid(x: float) =
  if x == 123456.789 and fmt"{x:.32e}" == "1.23456789000000004307366907596588e+05": symexTarget("hit")
proc ff20(x: float) =
  if x == 0.1 and formatFloat(x, ffScientific, 20) == "1.00000000000000005551e-01":
    symexTarget("hit")
proc g20(x: float) =
  if x == 0.1 and fmt"{x:.20g}" == "0.10000000000000000555": symexTarget("hit")
# symbolic twins: the path leaves the pattern open, so the circuit is symbolic
proc e2Sym(x: float) =
  if x > 0.4 and x < 0.6 and fmt"{x:.2e}" == "5.00e-01": symexTarget("hit")
proc g20Sym(x: float) =
  if x > 0.09 and x < 0.11 and fmt"{x:.20g}" == "0.10000000000000000555": symexTarget("hit")

# Three times the largest solver-unit count of a fixed pin after the fix
# (g20, 5,033; e20 2,103, e20Dead 15, e32Mid 4,743, ff20 2,103), measured on
# eos 2026-12-18, backend c. Before it those pins spent 162.3M (e20, ff20),
# 51.4M (e20Dead), 26.9M (e32Mid), and g20 18.9K, with symbolic circuits.
# The sign fork of a fixed float walks a negative arm whose path is
# infeasible (`x == 0.1` and `x < 0`): the facts query there is UNSAT, and
# that arm's circuit is built ground too, which is why `sym` is 0, not 5.
const unitCeiling = 15_100

template units(fn: untyped; want: SymexStatusKind): tuple[u, sym: int] =
  symexQueryStats.setLen 0
  let r = pinFind(fn, tLabel("hit"))
  var u = 0
  for q in symexQueryStats: u += q.rlimitDelta
  echo "W41MUNITS ", astToStr(fn), " ", u, " sym=", containerCard.floatCircuitSymbolic,
       " ", r.status
  check r.status == want
  (u, containerCard.floatCircuitSymbolic)

template fixedPin(fn: untyped; want: SymexStatusKind) =
  block:
    let got = units(fn, want)
    checkpoint astToStr(fn)
    check got.sym == 0
    check got.u < unitCeiling

suite "W-41m float fmt cost: circuits over a fixed pattern are ground":
  test "ground .20e, its refuting twin, .32e, formatFloat and .20g build no symbolic circuit":
    fixedPin(e20, sxSat)
    fixedPin(e20Dead, sxUnsat)
    fixedPin(e32Mid, sxSat)
    fixedPin(ff20, sxSat)
    fixedPin(g20, sxSat)

  test "a symbolic twin builds one (the 0 above is not vacuous)":
    check units(e2Sym, sxSat).sym > 0
    check units(g20Sym, sxSat).sym > 0
