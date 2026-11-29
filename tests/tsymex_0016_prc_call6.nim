## RFC-0016 PRC-CALL part 6 (PRC-52b): a call returning `var T` whose result is
## a module-level variable (`proc gvar(): var int = gv`), directly and through
## a proc value, and a call through a proc value that may hold several
## routines.
##
## A returned `var` aliases the location it names. A routine whose result is a
## global names one fixed location, so `inc(gvar())`, `bump(gvar())`,
## `gvar() = v` and `gobj().x = v` are the same statement on that global
## (`varRetShape` took only paths rooted at a `var` formal). A `let` proc value
## that can only name one routine is respelled as the direct call
## (`devirtProcLets`), so the proc-value spellings are the direct ones. A proc
## value that may hold several routines (a reassigned `var`) or a closure
## returns a location that depends on the routine held: declined by name here,
## exact since RFC-0016 PRC-52c (`tsymex_0016_prc_call7`).
## Every definite verdict is pinned against the compiled program's own run.
## (The proc-value spellings are c only: the cpp backend emits an
## uninitialised reference temporary for the native program itself.)
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  O = object
    x, y: int
  VF = proc (): var int
  PF = proc (x: var int): var int
  OF = proc (o: var O): var int

var gv: int
var go: O
proc gvar(): var int = gv
proc gfld(): var int = go.x
proc gobj(): var O = go
proc pick(x: var int): var int = x
proc fx(o: var O): var int = o.x
proc fy(o: var O): var int = o.y
proc bump(x: var int) = inc x

# --- direct calls ------------------------------------------------------------
proc d1(a: int) =
  gv = a
  inc(gvar())
  if gv == 4: symexTarget("hit")
proc d1d(a: int) =
  if a > 100 or a < -100: return
  gv = a
  inc(gvar())
  if gv == a: symexTarget("hit")
proc d2(a: int) =
  gv = 0
  gvar() = a
  if gv == 4: symexTarget("hit")
proc d3(a: int) =
  gv = a
  bump(gvar())
  if gv == 4: symexTarget("hit")
proc d4(a: int) =
  go = O(x: 1, y: 2)
  gfld() = a
  if go.x == 4 and go.y == 2: symexTarget("hit")
proc d4d(a: int) =
  go = O(x: 1, y: 2)
  gfld() = a
  if go.y != 2: symexTarget("hit")
proc d5(a: int) =
  go = O(x: 0, y: 0)
  gobj().y = a
  if go.y == 4 and go.x == 0: symexTarget("hit")
proc d6(a: int) =       # a call in the value too: the order is not modelled
  gv = a
  gvar() = gvar() + 1
  if gv == 4: symexTarget("hit")
proc d7(a: int) =       # two writes through the same location
  gv = 1
  gvar() = a
  inc(gvar())
  if gv == 5: symexTarget("hit")

# --- a `let` proc value that names one routine (c only) ----------------------
when not defined(cpp):
  proc g1(a: int) =
    let f: VF = gvar
    gv = a
    inc(f())
    if gv == 4: symexTarget("hit")
  proc g2(a: int) =
    let f: VF = gvar
    gv = 0
    f() = a
    if gv == 4: symexTarget("hit")
  proc g3(a: int) =
    let f: VF = gvar
    gv = a
    bump(f())
    if gv == 4: symexTarget("hit")
  proc g4(a: int) =
    let f: VF = gfld
    go = O(x: 1, y: 2)
    f() = a
    if go.x == 4 and go.y == 2: symexTarget("hit")
  proc g5(a: int) =
    let f: VF = gvar
    gv = a
    let r = f()
    if r == 3: symexTarget("hit")
  # the formal's location, through a proc value (already exact before)
  proc q1(a: int) =
    let f: PF = pick
    var l = a
    inc(f(l))
    if l == 4: symexTarget("hit")
  proc q2(a: int) =
    let f: PF = pick
    var l = a
    f(l) = 9
    if l == 9 and a == 1: symexTarget("hit")
  proc q3(a: int) =
    let f: PF = pick
    var l = a
    bump(f(l))
    if l == 4: symexTarget("hit")
  proc q4(a: int) =
    let f: OF = fx
    var o = O(x: a, y: 1)
    f(o) = 5
    if o.x == 5 and a == 2: symexTarget("hit")
  # a proc value that may hold either routine: the location depends on which
  proc m1(a: int) =
    var f: OF = fx
    if a > 0: f = fy
    var o = O(x: 0, y: 0)
    f(o) = 5
    if o.y == 5: symexTarget("hit")
  proc m2(a: int) =
    var f: OF = fx
    if a > 0: f = fy
    var o = O(x: 0, y: 0)
    inc(f(o))
    if o.y == 1: symexTarget("hit")
  proc m3(a: int) =
    var f: OF = fx
    if a > 0: f = fy
    var o = O(x: 0, y: 0)
    bump(f(o))
    if o.y == 1: symexTarget("hit")
  proc m4(a: int) =       # a closure over a local
    var l = a
    let f = proc (): var int = l
    inc(f())
    if l == 4: symexTarget("hit")

let varRetCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-52b":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 555

  test "a routine returning a global var, called directly":
    check pinFind(d1, tLabel("hit")).status == sxSat
    check pinFind(d1d, tLabel("hit")).status == sxUnsat
    check pinFind(d2, tLabel("hit")).status == sxSat
    check pinFind(d3, tLabel("hit")).status == sxSat
    check pinFind(d4, tLabel("hit")).status == sxSat
    check pinFind(d4d, tLabel("hit")).status == sxUnsat
    check pinFind(d5, tLabel("hit")).status == sxSat
    check pinFind(d7, tLabel("hit")).status == sxSat

  test "a call in the value after a var-returning target declines by name":
    pinDecline(d6, varRetCell, feEvalOrderUnmodelled)

  when not defined(cpp):
    test "a let proc value naming one routine is the direct call":
      check pinFind(g1, tLabel("hit")).status == sxSat
      check pinFind(g2, tLabel("hit")).status == sxSat
      check pinFind(g3, tLabel("hit")).status == sxSat
      check pinFind(g4, tLabel("hit")).status == sxSat
      check pinFind(g5, tLabel("hit")).status == sxSat
      check pinFind(q1, tLabel("hit")).status == sxSat
      check pinFind(q2, tLabel("hit")).status == sxSat
      check pinFind(q3, tLabel("hit")).status == sxSat
      check pinFind(q4, tLabel("hit")).status == sxSat

    test "a proc value that may hold several routines, or a closure, is exact":
      # RFC-0016 PRC-52c moved these from a named decline to exact; the
      # definite verdicts against the compiled run are in
      # `tsymex_0016_prc_call7`.
      check pinFind(m1, tLabel("hit")).status == sxSat
      check pinFind(m2, tLabel("hit")).status == sxSat
      check pinFind(m3, tLabel("hit")).status == sxSat
      check pinFind(m4, tLabel("hit")).status == sxSat
