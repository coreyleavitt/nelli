## RFC-0016 PRC-52g: a proc-typed parameter returning `var T` whose actual is
## a lambda that captures.
##
## Natively (Nim 2.2.10, c and cpp): a lambda over a caller's local carries an
## environment, and a formal of a WRITTEN proc type returning `var` cannot
## take one (the C backend rejects the call, "incompatible type for
## argument"; the C++ backend rejects a written such type at all, INT-95).
## The shape that compiles on both is a generic formal (`f: F`), whose type
## is the lambda's own; a written closure formal compiles on c when the
## lambda reads only a module-level var (no environment).
##
## The callee is specialised to the lambda (`procActualBinds`, key
## `#procarg:<formal>=lambda@<site>`), every use of the formal spelled as the
## lambda, and reaches the lambda's captures by the caller's names, as a
## nested routine reaches its enclosing variables (`ProcSig.captures`). The
## closure itself is not built at the call: nothing reads it. So `f() = a`
## writes the caller's `x`, which the caller then reads.
##
## Every definite verdict is `pinFind`: the compiled run replays each sat;
## each shape has a refuting twin that must be exact `sxUnsat`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  O = object
    a: array[3, int]
    y: int
  RF = proc (): var int                     # a closure type, written

var gv = 0

proc setG[F](f: F; a: int) = f() = a        # the formal's type is inferred
proc bumpG[F](f: F; a: int) = inc f(), a
proc setOG[F](f: F; a: int): int =
  var o = O()
  f(o) = a
  o.a[1]
proc setRead[F](f: F; a: int): int =        # the callee reads through it again
  f() = a
  result = f() + 1
proc setSh[F](f: F; a: int): int =          # the callee's own `x`
  var x = 100
  f() = a
  x
proc setTwice[F](f, g: F; a: int) =         # two lambdas, two captures
  f() = a
  g() = a
when not defined(cpp):
  # a written `proc (): var T` type does not compile natively on cpp (INT-95):
  # the program is not built there at all
  proc setW(f: RF; a: int) = f() = a        # a written closure type
proc setBr[F](f: F; a: int): int =
  var o = O()
  f(o) = a
  o.y
proc setP[F](f: F; p: var int; a: int) =    # the capture also by address
  f() = a
  p = p + 1

# --- a lambda over a caller's local, generic formal ---
proc g1(a: int) =
  var x = 0
  setG(proc (): var int = x, a)
  if x == 5: symexTarget("hit")
proc g1d(a: int) =
  var x = 0
  setG(proc (): var int = x, a)
  if x == 5 and a != 5: symexTarget("hit")
proc g2(a: int) =
  if a > 100 or a < -100: return
  var x = 2
  bumpG(proc (): var int = x, a)
  if x == 7: symexTarget("hit")
proc g2d(a: int) =
  if a > 100 or a < -100: return
  var x = 2
  bumpG(proc (): var int = x, a)
  if x == 7 and a != 5: symexTarget("hit")
# --- the capture indexes the returned path: a local, then a parameter ---
proc g3(a, k: int) =
  if k < 0 or k > 2: return
  let r = setOG(proc (o: var O): var int = o.a[k], a)
  if r == 4: symexTarget("hit")
proc g3d(a, k: int) =
  if k < 0 or k > 2: return
  let r = setOG(proc (o: var O): var int = o.a[k], a)
  if r == 4 and k != 1: symexTarget("hit")
proc g3l(a: int) =
  var k = 0
  if a > 3: k = 1
  let r = setOG(proc (o: var O): var int = o.a[k], a)
  if r == 4: symexTarget("hit")
proc g3ld(a: int) =
  var k = 0
  if a > 3: k = 1
  let r = setOG(proc (o: var O): var int = o.a[k], a)
  if r == 3: symexTarget("hit")
# --- the callee reads through the formal after writing ---
proc g4(a: int) =
  if a > 100 or a < -100: return
  var x = 0
  let r = setRead(proc (): var int = x, a)
  if r == 6 and x == 5: symexTarget("hit")
proc g4d(a: int) =
  if a > 100 or a < -100: return
  var x = 0
  let r = setRead(proc (): var int = x, a)
  if r != x + 1: symexTarget("hit")
# --- a callee local spelled as the capture stays its own ---
proc g5(a: int) =
  var x = 0
  let r = setSh(proc (): var int = x, a)
  if x == 5 and r == 100: symexTarget("hit")
proc g5d(a: int) =
  var x = 0
  let r = setSh(proc (): var int = x, a)
  if r != 100 or x != a: symexTarget("hit")
# --- two lambdas over two locals ---
proc g6(a: int) =
  if a > 100 or a < -100: return
  var x = 0
  var y = 0
  setTwice(proc (): var int = x, proc (): var int = y, a)
  if x == 5 and y == 5: symexTarget("hit")
proc g6d(a: int) =
  if a > 100 or a < -100: return
  var x = 0
  var y = 0
  setTwice(proc (): var int = x, proc (): var int = y, a)
  if y != x: symexTarget("hit")
# --- a capture another closure of the frame also holds ---
proc g7(a: int) =
  var x = 0
  let rd = proc (): int = x
  setG(proc (): var int = x, a)
  if rd() == 5: symexTarget("hit")
proc g7d(a: int) =
  var x = 0
  let rd = proc (): int = x
  setG(proc (): var int = x, a)
  if rd() != a: symexTarget("hit")
# --- a lambda over a module-level var, written closure type (no env) ---
when not defined(cpp):
  proc w1(a: int) =
    gv = 0
    setW(proc (): var int = gv, a)
    if gv == 5: symexTarget("hit")
  proc w1d(a: int) =
    gv = 0
    setW(proc (): var int = gv, a)
    if gv == 5 and a != 5: symexTarget("hit")
# --- kept declined ---
proc d1(a: int) =                           # a branching returned path (PRC-36)
  var k = 1
  if a > 3: k = 0
  let r = setBr(proc (o: var O): var int =
    if k > 0: return o.y
    return o.a[0], a)
  if r == 2: symexTarget("hit")
proc d2(a: int) =                           # x also passed by address
  if a > 100 or a < -100: return
  var x = 0
  setP(proc (): var int = x, x, a)
  if x == 6: symexTarget("hit")
proc d2d(a: int) =
  if a > 100 or a < -100: return
  var x = 0
  setP(proc (): var int = x, x, a)
  if x != a + 1: symexTarget("hit")

let varRetCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-52g":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 639
  test "a lambda over a caller's local, generic formal":
    check pinFind(g1, tLabel("hit")).status == sxSat
    check pinFind(g1d, tLabel("hit")).status == sxUnsat
    check pinFind(g2, tLabel("hit")).status == sxSat
    check pinFind(g2d, tLabel("hit")).status == sxUnsat
  test "a capture in the returned path's index":
    check pinFind(g3, tLabel("hit")).status == sxSat
    check pinFind(g3d, tLabel("hit")).status == sxUnsat
    check pinFind(g3l, tLabel("hit")).status == sxSat
    check pinFind(g3ld, tLabel("hit")).status == sxUnsat
  test "the callee reads through the formal after writing":
    check pinFind(g4, tLabel("hit")).status == sxSat
    check pinFind(g4d, tLabel("hit")).status == sxUnsat
  test "a callee local spelled as the capture":
    check pinFind(g5, tLabel("hit")).status == sxSat
    check pinFind(g5d, tLabel("hit")).status == sxUnsat
  test "two lambdas over two locals":
    check pinFind(g6, tLabel("hit")).status == sxSat
    check pinFind(g6d, tLabel("hit")).status == sxUnsat
  test "another closure of the frame sees the write":
    check pinFind(g7, tLabel("hit")).status == sxSat
    check pinFind(g7d, tLabel("hit")).status == sxUnsat
  when not defined(cpp):
    test "a lambda over a module-level var, written closure type":
      check pinFind(w1, tLabel("hit")).status == sxSat
      check pinFind(w1d, tLabel("hit")).status == sxUnsat
  test "kept declined, by name":
    pinDecline(d1, varRetCell, feUnsupportedOp,
               needle = "not the one assignment `result = <path>`")
    pinDecline(d2, varRetCell, feUnsupportedOp,
               needle = "also reached through another argument")
    pinDecline(d2d, varRetCell, feUnsupportedOp,
               needle = "also reached through another argument")
