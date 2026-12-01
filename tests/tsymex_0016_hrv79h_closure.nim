## RFC-0016 HRV-79h: a closure that writes its capture, applied inside
## another closure's body; and a proc-typed call actual passed to a closure
## that also has `var` formals.
##
## (a) `h(g)`, `g` a closure writing its capture `n`, `h` a closure that
## applies its proc formal. Natively (probed on c and cpp) `g`'s write lands
## in `n`'s env cell during the call, so a read of `n` after the call
## returns sees it, wherever Nim reads it: after the call in `h(g) + n`, and
## in `n + h(g)` too, because the C backend reads a variable operand in the
## call expression, after the call (`nimArgTemps`). A store to `n` in the
## same statement (`n = h(g)`, `n += h(g)`) lands after the call.
##
## The walk applied `g` in `h`'s frame, so its write reached only the env
## cell; the calling frame's statement saw the cell written behind its local
## and declined `ceCaptureByRefUnmodelled` (`written through the closure's
## env and in the frame within one statement`). Now an application carries
## a write to an env cell the calling frame keeps under names of its own to
## those names (`applyClosureGround`, `frameNamesOf`), as an application in
## the building frame writes the local; and a statement whose last effect is
## the store of the local by name keeps the stored value over a cell write
## its right-hand side made (`reconcileCells`, `lastWriteTo`). The second
## also makes the in-frame `n = g()` exact.
##
## (c) `h(o(), l)`, `h` with a `var` formal and `o` a closure-returning
## closure whose exits build different closures: the actual is bound to a
## temporary in its own statements (`closureCallIR`'s `var` branch, as the
## by-value branch's `bindProcCalls`), so the statement that binds it forks
## on the choice before `h` applies it. Before it declined `ceUnsupportedHof`
## (`chosen among`).
##
## Every definite verdict is `pinFind`: the compiled run replays each sat;
## each shape has a refuting twin that must be exact `sxUnsat`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- (a) a writing closure applied inside another closure's body -----------
proc a1(a: int) =       # once, in a condition
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if h(g) == a + 1 and n == a + 1: symexTarget("hit")
proc a1d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if h(g) == a + 1 and n == a: symexTarget("hit")
proc a2(a: int) =       # twice
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k() + k()
  if h(g) == 2 * a + 3 and n == a + 2: symexTarget("hit")
proc a2d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k() + k()
  if h(g) == 2 * a + 3 and n == a + 1: symexTarget("hit")
proc a3(a: int) =       # as a statement of its own
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k() + k()
  let r = h(g)
  if r == 2 * a + 3 and n == a + 2: symexTarget("hit")
proc a3d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k() + k()
  let r = h(g)
  if r == 2 * a + 3 and n == a: symexTarget("hit")
proc a4(a: int) =       # the frame reads n after the call
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if h(g) + n == 2 * a + 2: symexTarget("hit")
proc a4d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if h(g) + n == 2 * a + 1: symexTarget("hit")
proc a5(a: int) =       # n before the call: read in the call expression
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if n + h(g) == 2 * a + 2: symexTarget("hit")
proc a5d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if n + h(g) == 2 * a + 1: symexTarget("hit")
proc a6(a: int) =       # the frame stores n after the call
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n * 3)
  let h = proc (k: proc (): int): int = k()
  n = h(g)
  if n == 3 * a + 3: symexTarget("hit")
proc a6d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n * 3)
  let h = proc (k: proc (): int): int = k()
  n = h(g)
  if (n == a + 1 and a != -1) or n == 3 * a: symexTarget("hit")
proc a7(a: int) =       # the store reads n after the call
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n * 3)
  let h = proc (k: proc (): int): int = k()
  n = h(g) + n
  if n == 4 * a + 4: symexTarget("hit")
proc a7d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n * 3)
  let h = proc (k: proc (): int): int = k()
  n = h(g) + n
  if n == 4 * a + 3: symexTarget("hit")
proc a8(a: int) =       # a compound store
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  n += h(g)
  if n == 2 * a + 2: symexTarget("hit")
proc a8d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  n += h(g)
  if n == 2 * a + 1: symexTarget("hit")
proc a9(a: int) =       # a single application in an `if` guard
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if h(g) > 0:
    n = n * 2
  if n == 2 * a + 2: symexTarget("hit")
proc a9d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = k()
  if h(g) > 0:
    n = n * 2
  if n == a + 1 and a >= 0: symexTarget("hit")
proc a10(a: int) =      # `h` writes its own capture too, then the frame stores
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = (n = n * 2; k())
  n = h(g) + 1
  if n == 2 * a + 2: symexTarget("hit")
proc a10d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  let h = proc (k: proc (): int): int = (n = n * 2; k())
  n = h(g) + 1
  if n == 2 * a + 3: symexTarget("hit")
proc a11(a: int) =      # in the building frame: `n = g()`
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n * 3)
  n = g()
  if n == 3 * a + 3: symexTarget("hit")
proc a11d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n * 3)
  n = g()
  if n == a + 1 and a != -1: symexTarget("hit")

# --- (b) a direct call passing n by `var` beside the closure writing it ---
# Nim hoists the call `k()` out of `x += k()`, so the read of `x[]` follows
# it: exact, not a clash.
proc bump(x: var int; k: proc (): int) = x += k()
proc b1(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  bump(n, g)
  if n == 2 * a + 2: symexTarget("hit")
proc b1d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let g = proc (): int = (inc n; n)
  bump(n, g)
  if n == 2 * a + 1: symexTarget("hit")
# An element store into the captured seq the applied closure also writes,
# `s[0] = h(g)`: exact since HRV-79i (the call, then the store; a closure
# that changes the length still declines, pinned in `hrv79i_elemstore`).
proc b2(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[1] = 9; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 9 and a > 0: symexTarget("hit")
proc b2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[1] = 9; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 0 and a > 0: symexTarget("hit")

# --- (c) a proc-typed call actual beside a `var` formal --------------------
proc c1(a: int) =       # the proc actual before the var actual
  if a > 100 or a < -100: return
  var l = a
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n * 2
    else: result = proc (): int = 3
  let h = proc (k: proc (): int; x: var int) = (x = x + k())
  h(o(), l)
  if l == 3 * a and a != 0: symexTarget("hit")
proc c1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n * 2
    else: result = proc (): int = 3
  let h = proc (k: proc (): int; x: var int) = (x = x + k())
  h(o(), l)
  if l == 3 * a and a < 0: symexTarget("hit")
proc c2(a: int) =       # the proc actual after the var actual
  if a > 100 or a < -100: return
  var l = a
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (x: var int; k: proc (): int): int = (x += k(); x)
  if h(l, o()) == 2 * a + 1 and l == 2 * a + 1: symexTarget("hit")
proc c2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (x: var int; k: proc (): int): int = (x += k(); x)
  if h(l, o()) == 2 * a + 1 and a > 0: symexTarget("hit")
proc c3(a: int) =       # an earlier operand writes what `o` reads
  if a > 100 or a < -100: return
  var l = 0
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let g = proc (): int = (n = -n; n)
  let h = proc (x: var int; y: int; k: proc (): int) = (x = y + k())
  h(l, g(), o())
  if l == 1 - 2 * a and a >= 0: symexTarget("hit")
proc c3d(a: int) =
  if a > 100 or a < -100: return
  var l = 0
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let g = proc (): int = (n = -n; n)
  let h = proc (x: var int; y: int; k: proc (): int) = (x = y + k())
  h(l, g(), o())
  if l == 1 - 2 * a and a < 0: symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79h")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79h: a writing closure applied inside another closure's body":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 658
  test "once, in a condition":
    sat(a1); unsat(a1d)
  test "twice":
    sat(a2); unsat(a2d)
  test "as a statement of its own":
    sat(a3); unsat(a3d)
  test "the frame reads n after the call":
    sat(a4); unsat(a4d)
  test "n before the call is read in the call expression":
    sat(a5); unsat(a5d)
  test "the frame stores n after the call":
    sat(a6); unsat(a6d)
  test "the store reads n after the call":
    sat(a7); unsat(a7d)
  test "a compound store":
    sat(a8); unsat(a8d)
  test "a single application in an if guard":
    sat(a9); unsat(a9d)
  test "the applying closure writes its own capture too":
    sat(a10); unsat(a10d)
  test "in the building frame, n = g()":
    sat(a11); unsat(a11d)

suite "HRV-79h: beside a store the frame makes":
  test "n passed by var to a direct call applying the closure":
    sat(b1); unsat(b1d)
  test "an element store into the captured seq (HRV-79i)":
    sat(b2); unsat(b2d)

suite "HRV-79h: a proc-typed call actual beside a var formal":
  test "the proc actual before the var actual":
    sat(c1); unsat(c1d)
  test "the proc actual after the var actual":
    sat(c2); unsat(c2d)
  test "an earlier operand writes what the choice reads":
    sat(c3); unsat(c3d)
