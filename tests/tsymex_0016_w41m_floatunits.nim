## RFC-0016 W-41m cost pin: a float pinned to a literal by the path
## (`x == 0.1`) formats through a GROUND circuit. The in-window `e`/`g`
## text circuits (`fmtSciRoundW`, 224-bit scale, 128-bit `N`) were built over
## the symbolic exponent field even when the path fixed the whole pattern:
## one `.20e` pin spent 162M solver units (about 57 s on eos). They read the
## path's proven pattern now (`floatTextFacts`, `fixedOnly`), so a fixed
## pattern folds. Pinned as units (deterministic), not seconds.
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
  if x == 0.5 and fmt"{x:.20g}" == "0.50000000000000000000": symexTarget("hit")

const unitCeiling = 20_000_000
  ## Each pin's measured units before the change were 27M to 162M (eos c).

template units(fn: untyped; want: SymexStatusKind): int =
  symexQueryStats.setLen 0
  let r = pinFind(fn, tLabel("hit"))
  var u = 0
  for q in symexQueryStats: u += q.rlimitDelta
  echo "W41MUNITS ", astToStr(fn), " ", u, " ", r.status
  check r.status == want
  u

suite "W-41m float fmt cost: units per pin":
  test "ground .20e, its refuting twin, .32e, formatFloat and g":
    check units(e20, sxSat) < unitCeiling
    check units(e20Dead, sxUnsat) < unitCeiling
    check units(e32Mid, sxSat) < unitCeiling
    check units(ff20, sxSat) < unitCeiling
    check units(g20, sxSat) < unitCeiling
