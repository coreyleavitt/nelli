## RFC-0016 WIN-F1e -- a chain of `x = x * x + k` steps is decided inside the
## integer form's budget on both pinned Z3s.
import std/[unittest, strutils, os]
import nelli
import nelli/symex
import nelli/smt/runtime
import nelli/smt/canonicalize
import ./s8cu_helpers

if getEnv("NELLI_PIN_DIR").len == 0:
  putEnv("NELLI_PIN_DIR", getTempDir() / ("winf1e_pins_" & $getCurrentProcessId()))

template step() = x = x * x + k
proc twoSat(k: int) =
  var x = k
  step(); step()
  if x == 38: symexTarget("hit")            # k = 2
proc twoUnsat(k: int) =
  if k > 2 and k < 6:
    var x = k
    step(); step()
    if x == 38: symexTarget("hit")
proc twoRaised(k: int) =
  var x = k
  step(); step()
  if x == 156: symexTarget("hit")           # no k; the overflow is reachable
const perQueryCeiling = 20_000_000

proc cost(r: auto): int =
  for q in symexQueryStats: result = max(result, q.rlimitDelta)

suite "WIN-F1e: a chain of x * x + k":
  test "the version floor":
    check parseInt(symexWalkerVersion) >= 1013
  test "two steps, SAT":
    symexQueryStats = @[]
    let r = pinFind(twoSat, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " & $r.errors
    echo "WIN-F1e twoSat worst: ", cost(r), " over ", symexQueryStats.len
    check r.status == sxSat
    check r.errors.len == 0
    check r.trusted
    check cost(r) < perQueryCeiling
  test "two steps, refuted":
    symexQueryStats = @[]
    let r = pinFind(twoUnsat, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " & $r.errors
    echo "WIN-F1e twoUnsat worst: ", cost(r), " over ", symexQueryStats.len
    check r.status == sxUnsat
    check r.errors.len == 0
    check cost(r) < perQueryCeiling
  test "two steps, the overflow is reachable":
    symexQueryStats = @[]
    let r = pinFind(twoRaised, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " & $r.errors
    echo "WIN-F1e twoRaised worst: ", cost(r), " over ", symexQueryStats.len
    check r.status == sxRaised
    check r.errors.len == 0
    check cost(r) < perQueryCeiling
