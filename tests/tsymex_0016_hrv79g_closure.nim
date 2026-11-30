## RFC-0016 HRV-79g: a closure callee that also captures its `var` actual
## by name, and a closure choice passed on within the statement that made it.
##
## (a) `h(f())`, `f` returning the captured local `l` by `var`, and `h` a
## closure that ALSO captures `l`. Natively (probed on c and cpp) the formal
## and the capture are one location, the env cell of `l`: `inc x` is seen
## by a read of `l`, a write to `l` by a read of `x`, and the writes land in
## program order. The walk keeps both of the body's names in that cell
## (`capCells` holds the formal and the capture against one cell), and the
## statement reconcile makes every name of a cell take the side that wrote
## (`reconcileCells`, a cell shared by several names). Before HRV-79g the
## call declined `ceCaptureByRefUnmodelled` (`can also be reached`).
##
## (b) `h(o())`, `o` a closure-returning closure whose exits build
## different closures (a guarded choice, HRV-79e), passed straight on to a
## closure `h` that applies it. The parser binds a proc-typed actual that
## is a call to a temporary in the statements before the call (`let
## <synth> = o()`), so the statement that binds it forks on the choice
## (`settleClosureChoices`) and `h` meets one closure. The operand ordering
## (`parseOrderedArgs`, `orderOperands`) places that statement where Nim
## evaluates `o()`: after an earlier operand that runs, and only on the
## branch of a short-circuit that evaluates it. Before HRV-79g the
## application declined `ceUnsupportedHof` (`chosen among`).
##
## Every definite verdict is `pinFind`: the compiled run replays each sat;
## each shape has a refuting twin that must be exact `sxUnsat`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- (a) the callee captures its var actual by name as well ----------------
proc a1(a: int) =       # the formal written, the capture read
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int = (inc x; l)
  if h(f()) == a + 1 and l == a + 1: symexTarget("hit")
proc a1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int = (inc x; l)
  if h(f()) == a: symexTarget("hit")
proc a2(a: int) =       # the capture written, the formal read
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int = (l = l * 2; x)
  if h(f()) == 2 * a and l == 2 * a and a != 0: symexTarget("hit")
proc a2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int = (l = l * 2; x)
  if h(f()) == a and a != 0: symexTarget("hit")
proc a3(a: int) =       # both written, in program order
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int) = (x += 1; l = l * 3; x += 2)
  h(f())
  if l == 3 * a + 5: symexTarget("hit")
proc a3d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int) = (x += 1; l = l * 3; x += 2)
  h(f())
  if l == 3 * a + 3 or l == 3 * (a + 3): symexTarget("hit")
proc a4(a: int) =       # the variable itself as the actual
  if a > 100 or a < -100: return
  var l = a
  let h = proc (x: var int): int = (l = l * 2; x)
  if h(l) == 2 * a and l == 2 * a and a != 0: symexTarget("hit")
proc a4d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let h = proc (x: var int): int = (l = l * 2; x)
  if h(l) == a and a != 0: symexTarget("hit")
proc a5(a: int) =       # a branch in the callee on the capture
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int =
    if l > 0: x = x * 2
    l + x
  if h(f()) == 4 * a and a > 0: symexTarget("hit")
proc a5d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int =
    if l > 0: x = x * 2
    l + x
  if h(f()) == 3 * a and a > 0: symexTarget("hit")

# --- (b) a closure choice passed on within its statement --------------------
proc b1(a: int) =       # the row's shape
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (k: proc (): int): int = k()
  if h(o()) == a + 1: symexTarget("hit")
proc b1d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (k: proc (): int): int = k()
  if h(o()) == a + 1 and a > 0: symexTarget("hit")
proc b2(a: int) =       # an earlier plain actual
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n * 2
    else: result = proc (): int = 5
  let h = proc (y: int; k: proc (): int): int = y + k()
  if h(a, o()) == 3 * a and a > 0: symexTarget("hit")
proc b2d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n * 2
    else: result = proc (): int = 5
  let h = proc (y: int; k: proc (): int): int = y + k()
  if h(a, o()) == 3 * a and a <= 0 and a != 5: symexTarget("hit")
proc b3(a: int) =       # an earlier operand that writes what `o` reads
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let g = proc (): int = (n = -n; n)
  let h = proc (k: proc (): int): int = k()
  if g() + h(o()) == 1 - 2 * a and a >= 0: symexTarget("hit")
proc b3d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let g = proc (): int = (n = -n; n)
  let h = proc (k: proc (): int): int = k()
  if g() + h(o()) == 1 - 2 * a and a < 0: symexTarget("hit")
proc b4(a: int) =       # on the evaluated side of a short-circuit only
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    inc n
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (k: proc (): int): int = k()
  if a > 5 and h(o()) > 0: discard
  if n == a and a < 0: symexTarget("hit")
proc b4d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    inc n
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (k: proc (): int): int = k()
  if a > 5 and h(o()) > 0: discard
  if n == a + 1 and a < 0: symexTarget("hit")
proc b5(a: int) =       # the chosen closure is applied twice, reading its capture
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n * 3
    else: result = proc (): int = n - 7
  let h = proc (k: proc (): int): int = k() + k()
  if h(o()) == 6 * a and n == a: symexTarget("hit")
proc b5d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n * 3
    else: result = proc (): int = n - 7
  let h = proc (k: proc (): int): int = k() + k()
  if h(o()) == 6 * a and a <= 0: symexTarget("hit")
proc b5w(a: int) =      # the chosen closure writes its capture (exact since HRV-79h)
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = (inc n; n)
    else: result = proc (): int = (n -= 1; n * 2)
  let h = proc (k: proc (): int): int = k() + k()
  if h(o()) == 4 * a - 6 and n == a - 2: symexTarget("hit")
proc b5wd(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = (inc n; n)
    else: result = proc (): int = (n -= 1; n * 2)
  let h = proc (k: proc (): int): int = k() + k()
  if h(o()) == 4 * a - 6 and n == a - 1: symexTarget("hit")


template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79g: the callee captures its var actual by name as well":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 655
  test "the formal written, the capture read":
    sat(a1); unsat(a1d)
  test "the capture written, the formal read":
    sat(a2); unsat(a2d)
  test "both written, in program order":
    sat(a3); unsat(a3d)
  test "the variable itself as the actual":
    sat(a4); unsat(a4d)
  test "a branch in the callee on the capture":
    sat(a5); unsat(a5d)

suite "HRV-79g: a closure choice passed on within its statement":
  test "the row's shape":
    sat(b1); unsat(b1d)
  test "an earlier plain actual":
    sat(b2); unsat(b2d)
  test "an earlier operand that writes what the choice reads":
    sat(b3); unsat(b3d)
  test "on the evaluated side of a short-circuit only":
    sat(b4); unsat(b4d)
  test "the chosen closure reads its capture, applied twice":
    sat(b5); unsat(b5d)
  test "the chosen closure writes its capture (HRV-79h)":
    sat(b5w); unsat(b5wd)
