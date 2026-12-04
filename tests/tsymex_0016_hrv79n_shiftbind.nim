## RFC-0016 HRV-79n: a closure that shifts a captured seq with `delete`, read
## at an element equal to a symbolic input.
##
## `delete(s, i)` lowers to one `lambda j. ite(j < i, a[j], a[j + 1])` per
## data array. Inline, the lambda is only ever read through `select`, which
## Z3 beta-reduces: `s.delete(1)` then `s[0] == a` is `sxSat` in under a
## second. Through a closure, the write-back carried the capture back as a
## fresh seq `w` with the axiom `w.data == lambda ...` (`retBindEq`), and when
## the target equated a shifted element with the input, Z3's preprocessing
## substituted `a := w.data[0]` into the lambda: `w.data == lambda j. f(w.data,
## j)`, an equation between an array and a lambda over itself, which the
## array theory meets as a quantifier. The query ran until the clock (15 s,
## 30 s, the 1200 s default all ran out: `beSolverUndef`).
##
## Since HRV-79n a write-back whose exit values hold a lambda is carried as
## the defined term `lambda k. ite(pc_1, v_1[k], ... w[k])` instead (the
## fresh `w` still stands for an exit whose arm was dropped), with only the
## lengths bound by axiom: every read is a `select` Z3 beta-reduces, no
## quantifier. Each pin runs under a 15 s query clock, so a regression reads
## as a named `sxUnknown` in seconds, never a 900 s kill.
##
## Native: each `sxSat` witness is replayed by `pinFind` (c and cpp); the
## refuting twins hold for every input in range.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc h1(a: int) =       # HRV-79n item (1), q2: no element store beside it
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(1); 5)
  discard g()
  if s.len == 3 and s[0] == a and s[1] == 3: symexTarget("hit")
proc h1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(1); 5)
  discard g()
  if s.len != 3 or s[0] != a or s[1] != 3: symexTarget("hit")
proc h2(a: int) =       # the input moves down into the read slot
  if a > 100 or a < -100: return
  var s = @[1, a, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  discard g()
  if s[0] == a and s[0] > 50: symexTarget("hit")
proc h2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[1, a, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  discard g()
  if s[0] != a or s.len != 3: symexTarget("hit")
proc h3(a: int) =       # HRV-79l's p7: HRV-79k's store beside it
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(1); 5)
  s[3] = g()
  if s.len == 3 and s[0] == a and s[2] == 4: symexTarget("hit")
proc h3d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(1); 5)
  s[3] = g()
  if s.len != 3 or s[0] != a: symexTarget("hit")
proc h4(a: int) =       # the closure's own store after the shift
  if a > 100 or a < -100: return
  var s = @[1, a, 3, 4]
  let g = proc (): int = (s.delete(0); s[2] = 9; 5)
  discard g()
  if s[0] == a and s[2] == 9 and a < -50: symexTarget("hit")
proc h4d(a: int) =
  if a > 100 or a < -100: return
  var s = @[1, a, 3, 4]
  let g = proc (): int = (s.delete(0); s[2] = 9; 5)
  discard g()
  if s[0] != a or s[1] != 3 or s[2] != 9: symexTarget("hit")
proc h5(a: int) =       # two exits, each shifting another slot
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    if a > 0: s.delete(0) else: s.delete(1)
    5
  discard g()
  if s[0] == a and s[1] == 3: symexTarget("hit")
proc h5d(a: int) =      # delete(0) leaves 2 in front: only a == 2 could match
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    if a > 0: s.delete(0) else: s.delete(1)
    5
  discard g()
  if a > 5 and s[0] == a: symexTarget("hit")
proc h6(a: int) =       # the shifted seq read at a symbolic index
  if a > 100 or a < -100: return
  var s = @[7, a, 8, 9]
  let g = proc (): int = (s.delete(0); 5)
  discard g()
  let i = (if a > 0: 0 else: 2)
  if s[i] == a and a != 0: symexTarget("hit")
proc h6d(a: int) =
  if a > 100 or a < -100: return
  var s = @[7, a, 8, 9]
  let g = proc (): int = (s.delete(0); 5)
  discard g()
  let i = (if a > 0: 0 else: 2)
  if s[i] == a and a < -10: symexTarget("hit")

proc mkB(): SymexSettings =
  result = pinSettingsConst
  result.budget.queryTimeoutMs = 15_000
const bounded = mkB()

template sat(f: untyped) =
  check pinFind(f, tLabel("hit"), bounded).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit"), bounded).status == sxUnsat

suite "HRV-79n: a shifted capture read at an element equal to the input":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 719
  test "delete(1) in the closure, the input stays in front":
    sat(h1); unsat(h1d)
  test "delete(0) in the closure, the input moves down":
    sat(h2); unsat(h2d)
  test "the element store beside it (HRV-79k's shape)":
    sat(h3); unsat(h3d)
  test "the closure's own store after the shift":
    sat(h4); unsat(h4d)
  test "two exits, each a shift":
    sat(h5); unsat(h5d)
  test "a symbolic index into the shifted seq":
    sat(h6); unsat(h6d)
