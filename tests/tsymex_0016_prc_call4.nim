## RFC-0016 PRC-CALL part 4 (PRC-13b, PRC-52).
##
## PRC-13b: a call through a variable of a NAMED proc type (`type Cl = proc
## (x: int): int`, with or without `{.nimcall.}`) that is not a plain alias of
## one routine (`var f: Cl = dbl; if a > 0: f = inc1; f(a)`). The variable's
## `getTypeInst` is the type's name, not the `nnkProcTy`, so the call was no
## closure call and declined `feUnsupportedOp` ("callee `f`"); an unnamed proc
## type already dispatched. Each path now runs the routine the variable holds.
##
## PRC-52 (probed, NOT closed): `inc(t["a"])`, `t.mgetOrPut(k, d) += v`,
## `inc(t.mgetOrPut(k, d))` and `t["a"] += v` are already exact (S8bc, S8at);
## a Table slot handed to a user routine's `var` formal (`bump(t["a"])`,
## `bump(t.mgetOrPut("a", 0))`) and a call through a proc value returning
## `var T` still decline `feUnsupportedOp`, pinned here.
## Every definite verdict is pinned against the compiled program's own run.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  Cl = proc (x: int): int
  Fn = proc (x: int): int {.nimcall.}

proc dbl(x: int): int = x * 2
proc inc1(x: int): int = x + 1

# --- PRC-13b ----------------------------------------------------------------
proc f1(a: int) =       # reassigned on a branch
  var f: Cl = dbl
  if a > 0: f = inc1
  if f(a) == 3: symexTarget("hit")
proc f1d(a: int) =
  var f: Cl = dbl
  if a > 0: f = inc1
  if a > -100 and a < 100 and f(a) == 3 and f(1) == 4: symexTarget("hit")
proc f2(a: int) =       # nimcall named type
  var f: Fn = dbl
  if a > 0: f = inc1
  if f(a) == 4: symexTarget("hit")
proc f3(a: int) =       # declared, then assigned
  var f: Cl
  f = dbl
  if f(a) == 6: symexTarget("hit")
proc f4(a: int) =       # called twice, in a statement
  var f: Cl = dbl
  if a > 0: f = inc1
  var s = 0
  s = f(a) + f(1)
  if s == 4: symexTarget("hit")
proc f5(a: int) =       # called as a statement
  var f: Cl = dbl
  if a > 0: f = inc1
  discard f(a)
  symexTarget("hit")
proc f6(a: int) =       # a closure over a local
  let k = a
  let f: Cl = proc (x: int): int = x + k
  if f(a) == 6: symexTarget("hit")
proc f7(a: int) =       # the nil holder: a call raises
  var f: Cl
  if a > 0: f = inc1
  if f(a) == 3: symexTarget("hit")
proc f8(f: Cl; a: int) =  # an open callee set: a parameter
  if f(a) == 3: symexTarget("hit")

# --- PRC-52 -----------------------------------------------------------------
proc bump(x: var int) = inc x
proc setTo(x: var int; v: int) = x = v
proc grow(s: var seq[int]) = s.add 1
var gi: int
proc nextK(): string =
  inc gi
  "a"

proc s1(a: int) =       # t[k] as a var actual
  var t = {"a": a}.toTable
  bump(t["a"])
  if t["a"] == 4: symexTarget("hit")
proc s1d(a: int) =
  var t = {"a": a}.toTable
  bump(t["a"])
  if t["a"] == a: symexTarget("hit")
proc s2(a: int) =       # an assignment through the formal
  var t = {"a": a}.toTable
  setTo(t["a"], 7)
  if t["a"] == 7 and a == 2: symexTarget("hit")
proc s3(a: int) =       # a missing key: KeyError, as natively
  var t = {"a": a}.toTable
  bump(t["b"])
  symexTarget("hit")
proc s4(a: int) =       # a variable key
  var t = {1: 10, 2: 20}.toTable
  bump(t[a])
  if t[1] == 11 and a == 1: symexTarget("hit")
proc s5(a: int) =       # the other slot is untouched
  var t = {"a": a, "b": 5}.toTable
  bump(t["a"])
  if t["b"] == 5 and t["a"] == 6: symexTarget("hit")
proc s5d(a: int) =
  var t = {"a": a, "b": 5}.toTable
  bump(t["a"])
  if t["b"] == 6: symexTarget("hit")
proc s6(a: int) =       # a copy is not the slot
  var t = {"a": a}.toTable
  let u = t
  bump(t["a"])
  if u["a"] == 3 and t["a"] == 4: symexTarget("hit")
proc s7(a: int) =       # a method-style call
  var t = {"a": a}.toTable
  t["a"].bump()
  if t["a"] == 4: symexTarget("hit")
proc s8(a: int) =       # a value that is a seq
  var t = {"a": @[a]}.toTable
  grow(t["a"])
  if t["a"].len == 2 and a == 3: symexTarget("hit")
proc s9(a: int) =       # the key call runs once
  var t = {"a": a}.toTable
  gi = 0
  bump(t[nextK()])
  if gi == 1 and t["a"] == 4: symexTarget("hit")
proc s9d(a: int) =
  var t = {"a": a}.toTable
  gi = 0
  bump(t[nextK()])
  if gi == 2: symexTarget("hit")
proc m1(a: int) =       # mgetOrPut absent: inserts the default, then bumps
  var t = initTable[string, int]()
  bump(t.mgetOrPut("a", a))
  if t["a"] == 4 and t.len == 1: symexTarget("hit")
proc m2(a: int) =       # present: the default is not used
  var t = {"a": a}.toTable
  bump(t.mgetOrPut("a", 100))
  if t["a"] == 4 and t.len == 1: symexTarget("hit")
proc m2d(a: int) =
  var t = {"a": a}.toTable
  bump(t.mgetOrPut("a", 100))
  if t["a"] == 101: symexTarget("hit")
proc m3(a: int) =       # an assignment through the formal
  var t = initTable[string, int]()
  setTo(t.mgetOrPut("b", 0), a)
  if t["b"] == 3 and t.len == 1: symexTarget("hit")
proc m4(a: int) =       # a seq value
  var t = initTable[string, seq[int]]()
  grow(t.mgetOrPut("a", @[a]))
  if t["a"].len == 2 and a == 3: symexTarget("hit")
proc m5(a: int) =       # the key call runs once
  var t = initTable[string, int]()
  gi = 0
  bump(t.mgetOrPut(nextK(), a))
  if gi == 1 and t["a"] == 4: symexTarget("hit")
proc rab(x: var int; t: var Table[string, int]; k: string): int =
  t[k] = 50
  x
proc al1(a: int) =      # the slot and its table both reach the callee
  var t = {"a": a}.toTable
  let r = rab(t["a"], t, "a")
  if r == 50: symexTarget("hit")
# a call through a proc value returning `var` (c only: the cpp backend emits an
# uninitialised reference temporary for the native program itself)
when not defined(cpp):
  var gv: int
  proc gvar(): var int = gv
  type VF = proc (): var int
  proc p1(a: int) =
    let f: VF = gvar
    gv = a
    inc(f())
    if gv == 4: symexTarget("hit")
  proc p2(a: int) =
    let f: VF = gvar
    gv = a
    bump(f())
    if gv == 4: symexTarget("hit")
# already exact: the stdlib spellings the existing element arms take
proc e1(a: int) =
  var t = {"a": 1}.toTable
  inc(t["a"])
  if t["a"] == a + 1 and a == 1: symexTarget("hit")
proc e2(a: int) =
  var t = initTable[string, int]()
  t.mgetOrPut("a", 0) += a
  if t["a"] == 3: symexTarget("hit")
proc e3(a: int) =
  var t = initTable[string, int]()
  t["a"] = a
  t["a"] += 2
  if t["a"] == 5: symexTarget("hit")
proc e4(a: int) =
  var t = initTable[string, int]()
  t["a"] = 1
  inc(t.mgetOrPut("b", a))
  if t["b"] == 4: symexTarget("hit")
proc e5(a: int) =
  var t = initTable[string, seq[int]]()
  t.mgetOrPut("a", @[]).add(a)
  if t["a"].len == 1 and a == 3: symexTarget("hit")
proc e6(a: int) =
  var t = initTable[string, int]()
  inc(t["a"])
  symexTarget("hit")

let procCell = cellKey(axTypeClass, "proc")
let varRetCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-13b":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 551

  test "a named proc type variable, reassigned, called":
    check pinFind(f1, tLabel("hit")).status == sxSat
    check pinFind(f1d, tLabel("hit")).status == sxUnsat
    check pinFind(f2, tLabel("hit")).status == sxSat
    check pinFind(f3, tLabel("hit")).status == sxSat
    check pinFind(f4, tLabel("hit")).status == sxSat
    check pinFind(f5, tLabel("hit")).status == sxSat
    check pinFind(f6, tLabel("hit")).status == sxSat

  test "a nil holder raises; a parameter's callee set is open":
    check pinFind(f7, tRaisedExn("NilAccessDefect")).status == sxRaised
    pinDecline(f8, procCell, ceUnsupportedHof)

suite "PRC-52":
  test "the stdlib slot spellings the element arms already take are exact":
    check pinFind(e1, tLabel("hit")).status == sxSat
    check pinFind(e2, tLabel("hit")).status == sxSat
    check pinFind(e3, tLabel("hit")).status == sxSat
    check pinFind(e4, tLabel("hit")).status == sxSat
    check pinFind(e5, tLabel("hit")).status == sxSat
    check pinFind(e6, tRaisedExn("KeyError")).status == sxRaised

  test "a Table slot as a user routine's var actual declines by name":
    for r in [symexFind(s1, tLabel("hit")), symexFind(s2, tLabel("hit")),
              symexFind(s4, tLabel("hit")), symexFind(s7, tLabel("hit")),
              symexFind(s8, tLabel("hit")), symexFind(m1, tLabel("hit")),
              symexFind(m3, tLabel("hit")), symexFind(m4, tLabel("hit")),
              symexFind(al1, tLabel("hit"))]:
      check not r.trusted
      check r.errors.named(feUnsupportedOp)

  when not defined(cpp):
    test "a var-returning call through a proc value declines by name":
      pinDecline(p1, varRetCell, feUnsupportedOp)
      pinDecline(p2, varRetCell, feUnsupportedOp)
