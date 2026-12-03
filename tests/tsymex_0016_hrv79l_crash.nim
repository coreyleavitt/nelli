## RFC-0016 HRV-79l: a run after a declined element store no longer kills the
## process.
##
## `s[3] = g()` where `g` deletes from the captured seq and then stores into
## it (`s.delete(0); s[0] = 9`). The first run declines (`classifyCapture`
## answers `cmReplaced`: `delete` is a replacement, the old last slot is past
## the new length) and left a `Z3Int` in `replacedLens`, a threadvar that was
## released only when the THREAD exited. The NEXT run in the process (the
## refuting twin, or the same query again) died inside Z3: `Z3_mk_lt`
## recursing `ast_manager::mk_app` -> `coerce_to` -> `mk_app` until the stack
## ended, a silent SIGSEGV (rc 139; rc 137 with an unlimited stack). Any two
## runs in one process, the first through that decline, reproduced it;
## bisected to `replacedLens` alone. Fixed by `resetElemStoreState` in the run
## start's reset list.
##
## Since the HRV-79l slice proper (walker 723) that shape is exact (`delete`
## then the closure's own store is the shifted buffer stored into), so the
## declined run here is a copy shifted and assigned back (`c1`, the same
## `cmReplaced` path: it still declines `past the new length`, HRV-79n).
##
## Every assertion is about a VERDICT: each run returns, and a decline names
## its kind (`k9c_census`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc m9(a: int) =       # delete, then the closure's own element store
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[0] = 9; 5)
  s[3] = g()
  if s.len == 3 and s[0] == 9 and s[1] == 3: symexTarget("hit")
proc m9d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[0] = 9; 5)
  s[3] = g()
  if s.len == 3 and s[0] == 2: symexTarget("hit")
proc c1(a: int) =       # a copy shifted, then assigned back (declined)
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc m9x(a: int) =      # the plain delete shape: exact since HRV-79k (`shiftRecs`)
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  if s.len == 3 and s[2] == 5: symexTarget("hit")
proc m9s(a: int) =      # its reachable twin
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  if s.len == 3 and s[0] == 2 and s[2] == 4: symexTarget("hit")

let crashKey = cellKey(faGeneric, "hrv79l")

const gone = "past the new length"

suite "HRV-79l: a run after a declined element store returns a verdict":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 679
  test "the declined query declines by name":
    pinDecline(c1, crashKey, ceCaptureByRefUnmodelled, needle = gone)
  test "the m9 shape returns after it (exact since HRV-79l)":
    check pinFind(m9, tLabel("hit")).status == sxSat
    check pinFind(m9d, tLabel("hit")).status == sxUnsat
  test "the declined query again, three times, each followed by m9":
    for i in 0 ..< 3:
      pinDecline(c1, crashKey, ceCaptureByRefUnmodelled, needle = gone)
      check pinFind(m9, tLabel("hit")).status == sxSat
  test "the plain delete shape (exact, it records a shift), then this one":
    # HRV-79k's `shiftRecs` holds SymVals of the run that recorded them, the
    # same class as `replacedLens`: reset at run start with the others.
    check pinFind(m9x, tLabel("hit")).status == sxUnsat
    pinDecline(c1, crashKey, ceCaptureByRefUnmodelled, needle = gone)
    check pinFind(m9s, tLabel("hit")).status == sxSat
    check pinFind(m9x, tLabel("hit")).status == sxUnsat
