## RFC-0016 WIN-F3h (open; opened on wip/w6-f3b as WIN-F3d, renamed at
## integration because wip/w6-win had opened its own WIN-F3d). `modSign` of `tsymex_0016_prc41_libm_sym`
## (`r = a mod b`, then `r == r and r != 0.0 and signbit(r) != signbit(a)`):
## the label is unreachable (C fmod's result has the dividend's sign), and
## Z3 decides that, but the walker spends 165 s (eos) to 278.7 s (local) on
## Z3 4.13.4 outside the solver, in `simplify` over a non-ground `fmodBits`
## circuit, against that suite's 70 s clock. The owner is WIN-F6's
## integration (`simplifyAbstracted`, wip/w6-f6; now `foldedAbstractedBool`): this branch changes
## `fmodBits`, that one changes `fmodPipeline`, and they compose. This file
## pins the one thing that must hold whatever the cost: the label is never
## reported reachable (a wrong `sxSat`). It runs under an 8 s clock, so it
## stays cheap; the exact `sxUnsat` inside 70 s stays in prc41_libm_sym
## until WIN-F6 lands, and then moves here.
import std/[unittest, strutils, math]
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

suite "WIN-F3h: modSign (open)":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1028
  test "the unreachable sign shape is never reported sat":
    check pinFind(modSign, tLabel("hit"), short).status != sxSat
