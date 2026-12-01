## RFC-0016 HRV-79i: an element store into a captured seq, whose value
## applies a closure that also writes that seq.
##
## Native order (probed on c and cpp, `--mm:orc`, debug and `-d:release`,
## all four runs identical unless noted): `s[i] = f()` evaluates the call,
## then stores; the bounds check reads the length BEFORE the call.
##   - `f` writes elements only (`s[0] = 7`, `s[1] = 9`): the store lands
##     after, in the same buffer; the store wins at its own index, the
##     closure's write survives at every other (`s[0] = h(g)` with `g`
##     writing `s[0]` leaves the stored value; symbolic `i` likewise).
##   - `f` shrinks `s` (`setLen`): no IndexDefect for an index past the new
##     length (the check ran before); the slot is stored beyond `len`.
##   - `f` grows `s` past its capacity: c keeps the store (`s[0] == 5`), cpp
##     LOSES it (`s[0] == 1`, the address was taken before the realloc).
##   - the check reads the pre-call length: after a growing `f` an index
##     that the new length would admit still raises IndexDefect.
##   - `f` reassigns `s` whole: the store lands in the new buffer.
## Only the element-write case is one deterministic order on both backends;
## every other variant declines by name (`ceCaptureByRefUnmodelled`).
##
## The walk stored into the value of `s` as the statement began, a second
## write beside the cell `f` wrote, and declined. Now the store goes on the
## cell's value when `f` wrote elements only (the length term unchanged,
## each backing array the old one under `store`s), and the cell and the name
## hold it both (`walkIndexAssignArm`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc e1(a: int) =       # g writes s[1]; store at 0 (applied in h)
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[1] = 9; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 9 and a > 0: symexTarget("hit")
proc e1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[1] = 9; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 0 and a > 0: symexTarget("hit")
proc e2(a: int) =       # g writes the stored index: the store wins
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[0] = 7; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 0 and a != 5: symexTarget("hit")
proc e2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[0] = 7; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 7: symexTarget("hit")
proc e3(a: int) =       # in the building frame, symbolic index, g writes s[1]
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 1 and s[1] == 5 and s[0] == 10 and s[2] == 30: symexTarget("hit")
proc e3d(a: int) =
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 1 and s[1] == 9: symexTarget("hit")
proc e3b(a: int) =
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 2 and s[1] == 9 and s[2] == 5 and s[0] == 10: symexTarget("hit")
proc e3bd(a: int) =
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 2 and s[1] == 20: symexTarget("hit")
proc e4(a: int) =       # the stored index out of range raises
  var s = @[10, 20]
  let g = proc (): int = (s[1] = 9; 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 2: symexTarget("hit")
proc e4d(a: int) =
  var s = @[10, 20]
  let g = proc (): int = (s[1] = 9; 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 0 and a < 2: symexTarget("hit")
proc e5(a: int) =       # the closure also reads what the frame wrote before
  if a > 100 or a < -100: return
  var s = @[a, 0]
  s[1] = 3
  let g = proc (): int = (s[1] = s[1] + 1; s[1])
  s[0] = g()
  if s[0] == 4 and s[1] == 4: symexTarget("hit")
proc e5d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  s[1] = 3
  let g = proc (): int = (s[1] = s[1] + 1; s[1])
  s[0] = g()
  if s[0] == 4 and s[1] == 3: symexTarget("hit")

# Declined by name: the length changes, or the seq is replaced.
proc d1(a: int) =       # g appends (a realloc: c keeps the store, cpp loses it)
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.add 8; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5: symexTarget("hit")
proc d2(a: int) =       # g shrinks: the slot is stored beyond len
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s.setLen(1); 5)
  s[1] = g()
  if s.len == 1: symexTarget("hit")
proc d3(a: int) =       # g replaces the seq
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s = @[7, 8, 9]; 5)
  s[0] = g()
  if s[0] == 5: symexTarget("hit")
proc d4(a: int) =       # g pops
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (discard s.pop(); 5)
  s[0] = g()
  if s.len == 2: symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79i")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79i: an element store beside a closure's element write":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 692
  test "the closure writes another element, applied in h":
    sat(e1); unsat(e1d)
  test "the closure writes the stored element: the store wins":
    sat(e2); unsat(e2d)
  test "a symbolic index":
    sat(e3); unsat(e3d); sat(e3b); unsat(e3bd)
  test "an out-of-range index still raises":
    sat(e4); unsat(e4d)
  test "the closure reads what the frame wrote":
    sat(e5); unsat(e5d)

suite "HRV-79i: a closure that changes the length or replaces the seq":
  test "appends":
    pinDecline(d1, declKey, ceCaptureByRefUnmodelled,
               needle = "changed the length of the captured seq")
  test "shrinks":
    pinDecline(d2, declKey, ceCaptureByRefUnmodelled,
               needle = "changed the length of the captured seq")
  test "replaces it":
    pinDecline(d3, declKey, ceCaptureByRefUnmodelled,
               needle = "changed the length of the captured seq")
  test "pops":
    pinDecline(d4, declKey, ceCaptureByRefUnmodelled,
               needle = "changed the length of the captured seq")
