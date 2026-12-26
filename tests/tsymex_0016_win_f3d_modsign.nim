## RFC-0016 WIN-F3h (closed; opened on wip/w6-f3b as WIN-F3d, renamed at
## integration because wip/w6-win had opened its own WIN-F3d). `modSign` of
## `tsymex_0016_prc41_libm_sym` (`r = a mod b`, then `r == r and r != 0.0 and
## signbit(r) != signbit(a)`): the label is unreachable (C fmod's result has
## the dividend's sign). Before WIN-F6 and PRC-41b were integrated the walker
## spent 165 s (eos) to 278.7 s (local) on Z3 4.13.4 outside the solver, in
## `simplify` over a non-ground `fmodBits` circuit, against that suite's 70 s
## clock. At the integration (walker 1025) the guard is read through
## `foldedAbstractedBool` and the sign lemma refutes the query: modSign is
## `sxUnsat` in 1.09 to 1.13 s on 4.13.4 c and 1.08 s on 5.1 c (eos). This
## file records the exact verdict under an 8 s clock, inside the 70 s bound
## prc41_libm_sym holds it to.
import std/[unittest, strutils, math, times]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

proc shortSettings(): SymexSettings =
  result = defaultSymexSettings()
  result.budget.queryTimeoutMs = 8_000

const short = shortSettings()

proc modSign(a, b: float) =
  let r = a mod b
  if r == r and r != 0.0 and signbit(r) != signbit(a): symexTarget("hit")

suite "WIN-F3h: modSign (closed)":
  test "walker version floor":
    # The integration's walker, at which the closing times were measured.
    check parseInt(symexWalkerVersion) >= 1025
  test "the unreachable sign shape is refuted inside the suite's clock":
    let t0 = epochTime()
    check pinFind(modSign, tLabel("hit"), short).status == sxUnsat
    echo "modSign/8s: ", epochTime() - t0, " s"
    check epochTime() - t0 < 70.0
