## RFC-0016 HRV-79e: a closure callee over a `var`-returned capture, and a
## closure-returning closure whose exits build different closures.
##
## (a) `h(f(), g)` with `h` itself a closure. Nim evaluates the actuals left
## to right: `f()` names the env cell of the captured `l` (its whole body is
## `result = l`), and `g` reads or writes that cell. The formal IS the cell
## (probed on c and cpp: `h` incrementing the formal is seen by `g`, `g`'s
## write is seen through the formal, both writes land in order). The walk
## names the location `f()` returns (as a direct call's actual,
## `resolveVarActuals`) and keeps the closure's formal in the calling
## frame's env cell for the call, as a direct callee keeps it (HRV-79c).
## A callee that ALSO captures the variable by name has two names for one
## cell in its own frame, which the walk keeps since HRV-79g (e1).
## Underneath all of it: a closure taking a closure as a parameter declined
## `ceUnsupportedHof` at its construction (its funcSym domain allocated a
## sort for the proc-valued parameter, which has none); it now takes none.
##
## (b) A closure-returning closure whose value exits build different
## closures. Its value is a guarded choice: the closure each exit built,
## under that exit's branch conditions. The statement that receives it
## forks once per closure, the path taking the exit's guard, so every later
## application meets one closure with its own env. A choice used before
## that statement ends (passed on as an argument in it, e2) is bound to a
## temporary first since HRV-79g; a tuple holding different closures is a
## choice per slot since HRV-79f (e3).
##
## Every definite verdict is `pinFind`: the compiled run replays each sat;
## each shape has a refuting twin that must be exact `sxUnsat`. What is not
## modelled stays declined by name (last suite).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- (a) a closure callee over a var-returned capture -----------------------
proc c1(a: int) =       # the callee writes the formal, the closure reads it
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(f(), g) == a + 1 and l == a + 1: symexTarget("hit")
proc c1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(f(), g) == a: symexTarget("hit")
proc c2(a: int) =       # the closure writes, the formal reads
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l += 10
  let h = proc (x: var int; k: proc ()): int = (k(); x)
  if h(f(), g) == a + 10 and l == a + 10: symexTarget("hit")
proc c2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l += 10
  let h = proc (x: var int; k: proc ()): int = (k(); x)
  if h(f(), g) == a: symexTarget("hit")
proc c3(a: int) =       # both write, in order
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l = l * 2
  let h = proc (x: var int; k: proc ()) = (k(); x += 1)
  h(f(), g)
  if l == 2 * a + 1: symexTarget("hit")
proc c3d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l = l * 2
  let h = proc (x: var int; k: proc ()) = (k(); x += 1)
  h(f(), g)
  if l == 2 * (a + 1) and a != -1: symexTarget("hit")
proc c4(a: int) =       # the variable itself as the actual
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(l, g) == a + 1 and l == a + 1: symexTarget("hit")
proc c4d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(l, g) == a: symexTarget("hit")
proc c5(a: int) =       # a branch in the callee, the closure read twice
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int =
    let b = k()
    if x > 0: x = x * 3
    b + k()
  if h(f(), g) == 4 * a and a > 0: symexTarget("hit")
proc c5d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int =
    let b = k()
    if x > 0: x = x * 3
    b + k()
  if h(f(), g) == 2 * a and a > 0: symexTarget("hit")
proc c6(a: int) =       # a closure taking a closure, no `var` formal
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  let h = proc (k: proc (): int): int = (inc l; k())
  if h(g) == a + 1: symexTarget("hit")
proc c6d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  let h = proc (k: proc (): int): int = (inc l; k())
  if h(g) == a: symexTarget("hit")

# --- (b) a closure-returning closure whose exits build different closures ---
proc d1(a: int) =       # two lambdas reading one capture
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let i = o()
  if i() == a + 1: symexTarget("hit")
proc d1d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let i = o()
  if i() == a + 1 and a > 0: symexTarget("hit")
proc d2(a: int) =       # each lambda writes the shared cell
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = (inc n; n)
    else: result = proc (): int = (n -= 1; n * 2)
  let i = o()
  let r = i()
  n += 5
  if r == 2 * a - 2 and i() == 2 * a + 6: symexTarget("hit")
proc d2d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = (inc n; n)
    else: result = proc (): int = (n -= 1; n * 2)
  let i = o()
  let r = i()
  n += 5
  if r == a + 1 and i() == a + 6: symexTarget("hit")
proc d3(a: int) =       # a local of the outer body, one per arm
  if a > 100 or a < -100: return
  let o = proc (b: int): proc (): int =
    var m = b
    if m > 0: result = proc (): int = (inc m; m)
    else: result = proc (): int = (dec m; m)
  let i = o(a)
  discard i()
  if i() == a - 2: symexTarget("hit")
proc d3d(a: int) =
  if a > 100 or a < -100: return
  let o = proc (b: int): proc (): int =
    var m = b
    if m > 0: result = proc (): int = (inc m; m)
    else: result = proc (): int = (dec m; m)
  let i = o(a)
  discard i()
  if i() == a - 2 and a > 0: symexTarget("hit")
proc d4(a: int) =       # three exits, three closures
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 10: return proc (): int = n * 2
    if n > 0: return proc (): int = n * 2
    result = proc (): int = 7
  let i = o()
  if i() == 7 and a == 0: symexTarget("hit")
proc d4d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 10: return proc (): int = n * 2
    if n > 0: return proc (): int = n * 2
    result = proc (): int = 7
  let i = o()
  if i() == 7 and a == 1: symexTarget("hit")
proc d5(a: int) =       # two applications, each its own choice
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    inc n
    if n mod 2 == 0: result = proc (): int = n
    else: result = proc (): int = -n
  let i = o()
  let j = o()
  if i() == -j() and i() > 0: symexTarget("hit")
proc d5d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    inc n
    if n mod 2 == 0: result = proc (): int = n
    else: result = proc (): int = -n
  let i = o()
  let j = o()
  if i() > 0 and j() > 0: symexTarget("hit")
proc d6(a: int) =       # applied in the expression that received it
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  if o()() == a + 1: symexTarget("hit")
proc d6d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  if o()() == a + 1 and a > 0: symexTarget("hit")

# --- still declined, by name -------------------------------------------------
proc e1(a: int) =       # the callee captures the variable by name as well
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int = (inc x; l)
  if h(f()) == a + 1: symexTarget("hit")
proc e2(a: int) =       # a choice passed on in the statement that made it
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (k: proc (): int): int = k()
  if h(o()) == a + 1: symexTarget("hit")
proc e1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let h = proc (x: var int): int = (inc x; l)
  if h(f()) == a: symexTarget("hit")
proc e2d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let h = proc (k: proc (): int): int = k()
  if h(o()) == a + 1 and a > 0: symexTarget("hit")
proc e3(a: int) =       # exits returning tuples holding different closures
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, int) =
    if n > 0: result = (proc (): int = n, 1)
    else: result = (proc (): int = n + 1, 2)
  let t = o()
  if t[0]() == a + 1: symexTarget("hit")
proc e3d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): (proc (): int, int) =
    if n > 0: result = (proc (): int = n, 1)
    else: result = (proc (): int = n + 1, 2)
  let t = o()
  if t[0]() == a + 1 and a > 0: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79e: a closure callee over a var-returned capture":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 645
  test "the callee writes the formal, the closure reads it":
    sat(c1); unsat(c1d)
  test "the closure writes, the formal reads":
    sat(c2); unsat(c2d)
  test "both write, in order":
    sat(c3); unsat(c3d)
  test "the variable itself as the actual":
    sat(c4); unsat(c4d)
  test "a branch in the callee, the closure read twice":
    sat(c5); unsat(c5d)
  test "a closure taking a closure, no var formal":
    sat(c6); unsat(c6d)

suite "HRV-79e: exits building different closures":
  test "two lambdas reading one capture":
    sat(d1); unsat(d1d)
  test "each lambda writes the shared cell":
    sat(d2); unsat(d2d)
  test "a local of the outer body per arm":
    sat(d3); unsat(d3d)
  test "three exits, three closures":
    sat(d4); unsat(d4d)
  test "two applications, each its own choice":
    sat(d5); unsat(d5d)
  test "applied in the expression that received it":
    sat(d6); unsat(d6d)

suite "HRV-79e: the shapes once declined":
  test "the callee captures the variable by name as well (exact since HRV-79g)":
    sat(e1); unsat(e1d)
  test "a choice passed on within the statement that made it (exact since HRV-79g)":
    sat(e2); unsat(e2d)
  test "exits returning tuples holding different closures (exact since HRV-79f)":
    sat(e3); unsat(e3d)
