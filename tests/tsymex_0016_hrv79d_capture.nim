## RFC-0016 HRV-79d: the order of a closure's write and an augmented
## assignment's read, a callee taking the address of a formal kept in a
## capture's env cell, and a closure built by a nested routine called
## directly.
##
## (a) Natively (Nim 2.2.10, c and cpp, probed) the operand of `x op= y` is
## evaluated before the receiver is read: `x += g()` with `g` writing `x`
## adds `g()`'s value to the value `g` wrote, as `x = x + g()` does. A call
## through a proc value as the whole operand is hoisted to a statement of
## its own ahead of the read (`augRhsAppliesProcValue`).
##
## (b) A callee's `var` formal kept in a capture's env cell (HRV-79c) whose
## address the callee takes: the pointer reaches the cell, so a closure the
## callee runs sees a write through it, and the formal sees the closure's.
##
## (c) A nested routine called directly reaches its enclosing variables by
## name; a closure it builds over one is built over an env cell. Natively
## that env is the enclosing routine's, one location with the variable: the
## caller's frame keeps the cell from the return on (and a cell it already
## keeps is the callee's too).
##
## Every definite verdict is `pinFind`: the compiled run replays each sat;
## each shape has a refuting twin that must be exact `sxUnsat`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

# --- (a) the operand of `x op= y` runs before the receiver is read --------
proc addRead(x: var int; g: proc (): int) = x += g()
proc subRead(x: var int; g: proc (): int) = x -= g()
proc mulRead(x: var int; g: proc (): int) = x *= g()
proc a1(a: int) =       # a formal kept in the cell `g` writes
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  addRead(f(), g)
  if l == 2 * a + 2: symexTarget("hit")
proc a1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  addRead(f(), g)
  if l == 2 * a + 1 or l == 2 * a: symexTarget("hit")
proc a2(a: int) =       # in the frame that built `g`
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = (l += 1; l)
  l += g()
  if l == 2 * a + 2: symexTarget("hit")
proc a2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = (l += 1; l)
  l += g()
  if l == 2 * a + 1: symexTarget("hit")
proc a3(a: int) =       # the variable itself as the actual
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = (l += 1; l)
  addRead(l, g)
  if l == 2 * a + 2: symexTarget("hit")
proc a3d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = (l += 1; l)
  addRead(l, g)
  if l == 2 * a + 1: symexTarget("hit")
proc a4(a: int) =       # `-=`: the written value minus itself
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  subRead(f(), g)
  if l == 0 and a > 50: symexTarget("hit")
proc a4d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  subRead(f(), g)
  if l != 0: symexTarget("hit")
proc a5(a: int) =       # `*=`
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  mulRead(f(), g)
  if l == (a + 1) * (a + 1) and a > 3: symexTarget("hit")
proc a5d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = (l += 1; l)
  mulRead(f(), g)
  if l == a * (a + 1) and a != -1 and a != 0: symexTarget("hit")
proc a6(a: int) =       # `g` overwrites the receiver
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = (l = 100; 1)
  l += g()
  if l == 101: symexTarget("hit")
proc a6d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = (l = 100; 1)
  l += g()
  if l != 101: symexTarget("hit")

# --- (b) the address of a formal kept in a capture's cell --------------------
proc viaAddr(x: var int; g: proc (): int): int =
  let p = addr x
  p[] += 1
  g()
proc addrRead(x: var int; g: proc ()): int =
  let p = addr x
  g()
  p[]
proc b1(a: int) =       # a write through the pointer, the closure reads
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if viaAddr(f(), g) == a + 1 and l == a + 1: symexTarget("hit")
proc b1d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc (): int = l
  if viaAddr(f(), g) == a: symexTarget("hit")
proc b2(a: int) =       # the closure writes, a read through the pointer
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l += 10
  if addrRead(f(), g) == a + 10 and l == a + 10: symexTarget("hit")
proc b2d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let f = proc (): var int = l
  let g = proc () = l += 10
  if addrRead(f(), g) == a: symexTarget("hit")
proc b3(a: int) =       # the variable itself as the actual
  if a > 100 or a < -100: return
  var l = a
  let g = proc () = l += 10
  if addrRead(l, g) == a + 10: symexTarget("hit")
proc b3d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc () = l += 10
  if addrRead(l, g) == a: symexTarget("hit")
proc b4(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  if viaAddr(l, g) == a + 1 and l == a + 1: symexTarget("hit")
proc b4d(a: int) =
  if a > 100 or a < -100: return
  var l = a
  let g = proc (): int = l
  if viaAddr(l, g) == a: symexTarget("hit")

# --- (c) a closure built by a nested routine called directly ---------------
proc c1(a: int) =       # applied in the frame, the frame reads its local
  if a > 100 or a < -100: return
  var n = a
  proc mk(): proc (): int = (proc (): int = (inc n; n))
  let i = mk()
  discard i()
  if n == a + 1: symexTarget("hit")
proc c1d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  proc mk(): proc (): int = (proc (): int = (inc n; n))
  let i = mk()
  discard i()
  if n == a: symexTarget("hit")
proc c2(a: int) =       # the frame writes the local, the closure reads it
  if a > 100 or a < -100: return
  var n = a
  proc mk(): proc (): int = (n += 5; (proc (): int = n))
  let i = mk()
  n += 1
  if i() == a + 6: symexTarget("hit")
proc c2d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  proc mk(): proc (): int = (n += 5; (proc (): int = n))
  let i = mk()
  n += 1
  if i() == a + 5: symexTarget("hit")
proc c3(a: int) =       # a frame closure and the nested-built one share n
  if a > 100 or a < -100: return
  var n = a
  let r = proc (): int = n
  proc mk(): proc () = (proc () = n += 3)
  let w = mk()
  w()
  if r() == a + 3: symexTarget("hit")
proc c3d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  let r = proc (): int = n
  proc mk(): proc () = (proc () = n += 3)
  let w = mk()
  w()
  if r() == a: symexTarget("hit")
proc c4(a: int) =       # two levels of nested routine
  if a > 100 or a < -100: return
  var n = a
  proc mk2(): proc () = (proc () = n += 2)
  proc mk(): proc () = mk2()
  let w = mk()
  w()
  w()
  if n == a + 4: symexTarget("hit")
proc c4d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  proc mk2(): proc () = (proc () = n += 2)
  proc mk(): proc () = mk2()
  let w = mk()
  w()
  w()
  if n == a + 2: symexTarget("hit")
proc c5(a: int) =       # the nested routine writes after building
  if a > 100 or a < -100: return
  var n = a
  proc mk(): proc (): int =
    result = proc (): int = n
    n = n * 2
  let i = mk()
  if i() == 2 * a and n == 2 * a: symexTarget("hit")
proc c5d(a: int) =
  if a > 100 or a < -100: return
  var n = a
  proc mk(): proc (): int =
    result = proc (): int = n
    n = n * 2
  let i = mk()
  if i() == a and a != 0: symexTarget("hit")

# --- (d) PRC-52g's specialised callee reaching the captures by name ---------
# The callee writes the lambda's captures by the caller's names. These are
# the shapes that could leave a captured name unbound in the calling frame.
proc setG[F](f: F; a: int) = f() = a
proc d1(a: int) =       # a proc-local global
  var x {.global.} = 0
  x = 0
  setG(proc (): var int = x, a)
  if x == 5: symexTarget("hit")
proc d1d(a: int) =
  var x {.global.} = 0
  x = 0
  setG(proc (): var int = x, a)
  if x == 5 and a != 5: symexTarget("hit")
proc d2(a: int) =       # a shadowing local in a block
  var x = 1
  block:
    var x = 0
    setG(proc (): var int = x, a)
    if x == 5: symexTarget("hit")
proc d2d(a: int) =
  var x = 1
  block:
    var x = 0
    setG(proc (): var int = x, a)
  if x != 1: symexTarget("hit")
proc d3(a: int) =       # a tuple-unpacked local
  var (x, y) = (0, 1)
  setG(proc (): var int = x, a)
  if x == 5 and y == 1: symexTarget("hit")
proc d3d(a: int) =
  var (x, y) = (0, 1)
  setG(proc (): var int = x, a)
  if x == 5 and a != 5: symexTarget("hit")
proc d4(a: int) =       # the caller is a nested routine
  var x = 0
  proc inner(v: int) = setG(proc (): var int = x, v)
  inner(a)
  if x == 5: symexTarget("hit")
proc d4d(a: int) =
  var x = 0
  proc inner(v: int) = setG(proc (): var int = x, v)
  inner(a)
  if x == 5 and a != 5: symexTarget("hit")
proc d5(a: int) =       # the caller is a closure body
  var x = 0
  let c = proc (v: int) = setG(proc (): var int = x, v)
  c(a)
  if x == 5: symexTarget("hit")
proc d5d(a: int) =
  var x = 0
  let c = proc (v: int) = setG(proc (): var int = x, v)
  c(a)
  if x == 5 and a != 5: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79d: the operand of x op= y runs before the receiver is read":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 642
  test "a formal kept in the cell the closure writes":
    sat(a1); unsat(a1d)
  test "in the frame that built the closure":
    sat(a2); unsat(a2d)
  test "the variable itself as the actual":
    sat(a3); unsat(a3d)
  test "-= and *=":
    sat(a4); unsat(a4d); sat(a5); unsat(a5d)
  test "the closure overwrites the receiver":
    sat(a6); unsat(a6d)

suite "HRV-79d: the address of a formal kept in a capture's cell":
  test "a write through the pointer, the closure reads":
    sat(b1); unsat(b1d)
  test "the closure writes, a read through the pointer":
    sat(b2); unsat(b2d)
  test "the variable itself as the actual":
    sat(b3); unsat(b3d); sat(b4); unsat(b4d)

suite "HRV-79d: a closure built by a nested routine called directly":
  test "applied in the frame, the frame reads its local":
    sat(c1); unsat(c1d)
  test "the frame writes, the closure reads":
    sat(c2); unsat(c2d)
  test "a frame closure and the nested-built closure share the variable":
    sat(c3); unsat(c3d)
  test "two levels of nested routine":
    sat(c4); unsat(c4d)
  test "the nested routine writes after building":
    sat(c5); unsat(c5d)

suite "HRV-79d: a PRC-52g callee reaches every capture in the caller's frame":
  test "a proc-local global":
    sat(d1); unsat(d1d)
  test "a shadowing local in a block":
    sat(d2); unsat(d2d)
  test "a tuple-unpacked local":
    sat(d3); unsat(d3d)
  test "the caller is a nested routine":
    sat(d4); unsat(d4d)
  test "the caller is a closure body":
    sat(d5); unsat(d5d)
