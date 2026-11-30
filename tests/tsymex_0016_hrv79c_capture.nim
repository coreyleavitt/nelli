## RFC-0016 HRV-79c: a closure built by a closure, and a callee that runs a
## closure over a `var`-returned capture.
##
## Nim lifts a by-reference capture into a heap env. A closure built inside
## another closure's body gets an env whose up-pointer is the outer one, so
## a capture of the outer closure is ONE location for both; a local of the
## outer body that the inner closure captures lives in a fresh env, one per
## application of the outer closure. The walk keeps each by-reference
## capture in an env cell (`capCellName`): the inner closure is built over
## the outer closure's cell (`closureCells`), a cell the body makes is
## carried back to the caller, and a closure-returning closure's value is
## the closure its body built.
##
## A closure returning `var` of a captured local hands its caller the env
## cell itself: `bumpRead(f(), g)` gives the callee's `var` formal the cell
## that `g` reads. The callee keeps the formal in that cell statement by
## statement, as the building frame keeps the local.
##
## Every definite verdict is `pinFind`: the compiled run replays each sat;
## each shape has a refuting twin that must be exact `sxUnsat`. The last
## suite's shapes declined until HRV-79e.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- (a) a closure built by a closure ---------------------------------------
proc mkn(a: int): proc (): proc (): int =   # the inner shares the outer's n
  var n = a
  result = proc (): proc (): int =
    inc n
    result = proc (): int = (inc n; n)
proc a1(a: int) =
  if a > 100 or a < -100: return
  let o = mkn(a)
  let i = o()
  if i() == a + 2: symexTarget("hit")
proc a1d(a: int) =
  if a > 100 or a < -100: return
  let o = mkn(a)
  let i = o()
  if i() == a + 1: symexTarget("hit")
proc mkg(a: int): (proc (): proc (): int, proc (): int) =
  var n = a
  (proc (): proc (): int = (proc (): int = (inc n; n)), proc (): int = n)
proc a2(a: int) =       # the builder's other closure sees the inner's write
  if a > 100 or a < -100: return
  let (o, g) = mkg(a)
  let i = o()
  discard i()
  let j = o()
  discard j()
  if g() == a + 2: symexTarget("hit")
proc a2d(a: int) =
  if a > 100 or a < -100: return
  let (o, g) = mkg(a)
  let i = o()
  discard i()
  let j = o()
  discard j()
  if g() == a + 1: symexTarget("hit")
proc mkm(a: int): proc (): proc (): int =   # a local of the outer body
  result = proc (): proc (): int =
    var m = a
    result = proc (): int = (inc m; m)
proc a3(a: int) =       # one env per application of the outer closure
  if a > 100 or a < -100: return
  let o = mkm(a)
  let i = o()
  discard i()
  let j = o()
  if i() == a + 2 and j() == a + 1: symexTarget("hit")
proc a3d(a: int) =
  if a > 100 or a < -100: return
  let o = mkm(a)
  let i = o()
  discard i()
  let j = o()
  if j() == a + 2: symexTarget("hit")
proc a4(a: int) =       # built in the frame, applied there
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int = (proc (): int = (inc n; n))
  let i = o()
  discard i()
  if n == a + 1 and i() == a + 2: symexTarget("hit")
proc a4d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int = (proc (): int = (inc n; n))
  let i = o()
  discard i()
  if n == a: symexTarget("hit")
proc a5(a: int) =       # an outer-body local, built and applied in the frame
  if a > 100 or a < -100: return
  let o = proc (): proc (): int =
    var m = a
    result = proc (): int = (inc m; m)
  let i = o()
  discard i()
  if i() == a + 2: symexTarget("hit")
proc a5d(a: int) =
  if a > 100 or a < -100: return
  let o = proc (): proc (): int =
    var m = a
    result = proc (): int = (inc m; m)
  let i = o()
  discard i()
  if i() == a + 1: symexTarget("hit")
proc a6(a: int) =       # the inner writes the frame's local
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc () = (proc () = n += 10)
  let i = o()
  i()
  if n == a + 10: symexTarget("hit")
proc a6d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc () = (proc () = n += 10)
  let i = o()
  i()
  if n == a: symexTarget("hit")
proc mk3(a: int): proc (): proc (): proc (): int =   # three levels
  var n = a
  result = proc (): proc (): proc (): int =
    inc n
    result = proc (): proc (): int =
      inc n
      result = proc (): int = (inc n; n)
proc a7(a: int) =
  if a > 100 or a < -100: return
  let o = mk3(a)
  let p = o()
  let i = p()
  if i() == a + 3: symexTarget("hit")
proc a7d(a: int) =
  if a > 100 or a < -100: return
  let o = mk3(a)
  let p = o()
  let i = p()
  if i() == a + 1: symexTarget("hit")

proc a8(a: int) =       # two inner closures from two applications share n
  if a > 100 or a < -100: return
  let o = mkn(a)
  let i = o()
  let j = o()
  if i() == a + 3 and j() == a + 4: symexTarget("hit")
proc a8d(a: int) =
  if a > 100 or a < -100: return
  let o = mkn(a)
  let i = o()
  let j = o()
  discard i()
  if j() == a + 3: symexTarget("hit")
proc mkb(a: int): proc (): proc (): int =   # a branch, one lambda returned
  var n = a
  result = proc (): proc (): int =
    if n > 0: inc n
    result = proc (): int = (inc n; n)
proc a9(a: int) =
  if a > 100 or a < -100: return
  let o = mkb(a)
  let i = o()
  if i() == a + 2: symexTarget("hit")
proc a9d(a: int) =
  if a > 100 or a < -100: return
  let o = mkb(a)
  let i = o()
  if i() == a + 2 and a <= 0: symexTarget("hit")

# --- (b) a callee runs a closure over a `var`-returned capture ---------------
proc bumpRead(x: var int; g: proc (): int): int =
  inc x
  g()
proc b1(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if bumpRead(f(), g) == a + 1 and l == a + 1: symexTarget("hit")
proc b1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if bumpRead(f(), g) == a: symexTarget("hit")
proc writeRead(x: var int; g: proc ()): int =
  g()
  x
proc b2(a: int) =       # the closure writes, the formal reads it
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l += 10
  if writeRead(f(), g) == a + 10 and l == a + 10: symexTarget("hit")
proc b2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l += 10
  if writeRead(f(), g) == a: symexTarget("hit")
proc writeBoth(x: var int; g: proc ()) =
  g()
  x += 1
proc b3(a: int) =       # both write, in order
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l = l * 2
  writeBoth(f(), g)
  if l == 2 * a + 1: symexTarget("hit")
proc b3d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l = l * 2
  writeBoth(f(), g)
  if l == 2 * (a + 1) and a != -1: symexTarget("hit")
proc passOn(x: var int; g: proc (): int): int = bumpRead(x, g)
proc b4(a: int) =       # the formal passed on to a second callee
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if passOn(f(), g) == a + 1: symexTarget("hit")
proc b4d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if passOn(f(), g) == a: symexTarget("hit")
proc b5(a: int) =       # the variable itself as the actual
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  if bumpRead(l, g) == a + 1: symexTarget("hit")
proc b5d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  if bumpRead(l, g) == a: symexTarget("hit")

# --- exact since HRV-79d (e2) and HRV-79e (e1, e3) --------------------------
proc e1(a: int) =       # value exits returning different closures
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let i = o()
  if i() == a + 1: symexTarget("hit")
proc e1d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let o = proc (): proc (): int =
    if n > 0: result = proc (): int = n
    else: result = proc (): int = n + 1
  let i = o()
  if i() == a + 1 and a > 0: symexTarget("hit")
proc addRead(x: var int; g: proc (): int) =
  x += g()
proc e2(a: int) =       # formal and closure both write in one statement
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  addRead(f(), g)
  if l == 2 * a + 2: symexTarget("hit")
proc e2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  addRead(f(), g)
  if l == 2 * a + 1: symexTarget("hit")

proc e3(a: int) =       # the callee is itself a closure
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(f(), g) == a + 1: symexTarget("hit")
proc e3d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  let h = proc (x: var int; k: proc (): int): int = (inc x; k())
  if h(f(), g) == a: symexTarget("hit")


template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79c: a closure built by a closure":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 637
  test "the inner closure shares the outer's capture":
    sat(a1); unsat(a1d)
  test "the builder's other closure sees the inner's write":
    sat(a2); unsat(a2d)
  test "one env per application of the outer closure":
    sat(a3); unsat(a3d)
  test "built and applied in the frame":
    sat(a4); unsat(a4d)
  test "an outer-body local, in the frame":
    sat(a5); unsat(a5d)
  test "the inner writes the frame's local":
    sat(a6); unsat(a6d)
  test "three levels":
    sat(a7); unsat(a7d)
  test "two applications' inner closures share the capture":
    sat(a8); unsat(a8d)
  test "a branch in the outer body, one lambda returned":
    sat(a9); unsat(a9d)

suite "HRV-79c: a callee runs a closure over a var-returned capture":
  test "the callee writes, the closure reads":
    sat(b1); unsat(b1d)
  test "the closure writes, the formal reads":
    sat(b2); unsat(b2d)
  test "both write, in order":
    sat(b3); unsat(b3d)
  test "the formal passed on":
    sat(b4); unsat(b4d)
  test "the variable itself as the actual":
    sat(b5); unsat(b5d)

suite "HRV-79d: the formal and the closure both write in one statement":
  test "the operand runs before the receiver is read (HRV-79d)":
    sat(e2); unsat(e2d)

suite "HRV-79e: exact since HRV-79e (tsymex_0016_hrv79e_closure)":
  test "value exits returning different closures":
    sat(e1); unsat(e1d)
  test "the callee is itself a closure":
    sat(e3); unsat(e3d)
