## RFC-0016 PRC-CALL part 1 (PRC-28, PRC-36). A `var` actual whose index is a
## call with a side effect (`inc(gs[nextI()])`, `swap(gs[nextI()], x)`): Nim
## takes the address once, so the call runs once and the read and the write
## reach the one element. Before this slice each declined (`feUnsupportedOp`,
## "not modelled"): the declines were sound, the exact models are these.
## Every definite verdict is pinned against the compiled program's own run.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

var gs: seq[int] = @[10, 20, 30]
var gi: int
var gv: int

proc nextI(): int =
  result = gi
  inc gi
proc reset() =
  gs = @[10, 20, 30]
  gi = 0

# --- inc / dec ---------------------------------------------------------------
proc i1(n: int) =     # the call runs once, the element at its result moves
  reset()
  inc(gs[nextI()])
  if gs[0] == 11 and gs[1] == 20 and gi == 1: symexTarget("hit")
proc i1d(n: int) =    # a second evaluation would have written gs[1]
  reset()
  inc(gs[nextI()])
  if gs[1] == 21 or gi == 2: symexTarget("hit")
proc i2(n: int) =
  reset()
  inc(gs[nextI()], n)
  if gs[0] == 13 and n == 3: symexTarget("hit")
proc i2d(n: int) =
  reset()
  dec(gs[nextI()], n)
  if gs[0] == 7 and gi == 1 and n == 3: symexTarget("hit")
proc i3(n: int) =     # the second call: the index is the second result
  reset()
  discard nextI()
  inc(gs[nextI()], n)
  if gs[1] == 25 and gs[0] == 10 and gi == 2: symexTarget("hit")
proc i4(n: int) =     # an out-of-range result raises IndexDefect
  reset()
  gi = n
  inc(gs[nextI()])
  symexTarget("hit")

# --- swap --------------------------------------------------------------------
proc s1(n: int) =
  reset()
  var x = n
  swap(gs[nextI()], x)
  if gs[0] == n and x == 10 and gi == 1 and gs[1] == 20: symexTarget("hit")
proc s1d(n: int) =
  reset()
  var x = n
  swap(gs[nextI()], x)
  if gs[1] != 20 or gi != 1: symexTarget("hit")
proc s2(n: int) =     # both operands call: left to right
  reset()
  swap(gs[nextI()], gs[nextI()])
  if gs[0] == 20 and gs[1] == 10 and gs[2] == 30 and gi == 2 and n == 0:
    symexTarget("hit")
proc s3(n: int) =
  reset()
  var x = n
  swap(x, gs[nextI()])
  if gs[0] == n and x == 10 and gi == 1: symexTarget("hit")

# --- a by-value global through a proc value ----------------------------------
proc rd(g: int; y: int): int = g + y
proc g1(n: int) =
  gv = 5
  let f: proc (g: int; y: int): int = rd
  if f(gv, n) == 12: symexTarget("hit")
proc g1d(n: int) =
  gv = 5
  let f: proc (g: int; y: int): int = rd
  if n > -100 and n < 100 and f(gv, n) == 12 and n != 7: symexTarget("hit")
proc wr(g: int): int =
  gv = 99
  g
proc g2(n: int) =     # the callee writes the global it was passed by value
  gv = 5
  let f: proc (g: int): int = wr
  if f(gv) == 5 and gv == 99 and n == 1: symexTarget("hit")
proc g2d(n: int) =
  gv = 5
  let f: proc (g: int): int = wr
  if f(gv) == 99: symexTarget("hit")

suite "PRC-CALL 1: a var actual whose index calls":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 541

  test "inc and dec evaluate the index call once":
    check pinFind(i1, tLabel("hit")).status == sxSat
    check pinFind(i1d, tLabel("hit")).status == sxUnsat
    check pinFind(i2, tLabel("hit")).status == sxSat
    check pinFind(i2d, tLabel("hit")).status == sxSat
    check pinFind(i3, tLabel("hit")).status == sxSat

  test "an index past the end raises":
    check pinFind(i4, tRaisedExn("IndexDefect")).status == sxRaised

  test "swap evaluates each index call once, left to right":
    check pinFind(s1, tLabel("hit")).status == sxSat
    check pinFind(s1d, tLabel("hit")).status == sxUnsat
    check pinFind(s2, tLabel("hit")).status == sxSat
    check pinFind(s3, tLabel("hit")).status == sxSat

  test "a by-value global through a proc value is exact":
    check pinFind(g1, tLabel("hit")).status == sxSat
    check pinFind(g1d, tLabel("hit")).status == sxUnsat
    check pinFind(g2, tLabel("hit")).status == sxSat
    check pinFind(g2d, tLabel("hit")).status == sxUnsat

proc o1(n: int) =     # Nim reads gIdx after the second operand's call
  reset()
  gi = 0
  swap(gs[gi], gs[nextI() + 1])
  symexTarget("hit")

suite "PRC-CALL 1: the order Nim reads an operand in":
  test "a second operand's call that may write the first's index declines":
    let r = symexFind(o1, tLabel("hit"))
    check not r.trusted
    check r.errors.named(feEvalOrderUnmodelled)
    check "may write what" in show(r.errors)

# --- PRC-36: a `var`-returning routine used as an actual ---------------------
# The callee's returned path over its `var` formals, the actuals substituted,
# each other formal bound once in order. Each shape is a program Nim runs.
proc vr(x: var int): var int = x
proc vs(s: var seq[int]; i: int): var int = s[i]
proc vsn(s: var seq[int]; i: int): var int = s[i + 1]
proc bump(x: var int) = inc x
proc setTo(x: var int; v: int) = x = v
proc nop(x: var int) = discard


proc v1(n: int) =     # a plain int through a var-returning identity
  var x = n
  bump(vr(x))
  if x == n + 1 and n == 4: symexTarget("hit")
proc v1d(n: int) =
  var x = n
  if n > -100 and n < 100:
    bump(vr(x))
    if x == n: symexTarget("hit")
proc v2(n: int) =     # a seq element at a literal index
  reset()
  bump(vs(gs, 1))
  if gs[1] == 21 and gs[0] == 10 and n == 0: symexTarget("hit")
proc v2d(n: int) =
  reset()
  bump(vs(gs, 1))
  if gs[1] == 20: symexTarget("hit")
proc v3(n: int) =     # a symbolic index
  var s = @[1, 2, 3]
  if n >= 0 and n < 3:
    setTo(vs(s, n), 9)
    if s[2] == 9 and s[0] == 1 and s[1] == 2: symexTarget("hit")
proc v3d(n: int) =
  var s = @[1, 2, 3]
  if n >= 0 and n < 3:
    setTo(vs(s, n), 9)
    if s[0] == 9 and s[2] == 9: symexTarget("hit")
proc v4(n: int) =     # the index call runs once
  reset()
  bump(vs(gs, nextI()))
  if gs[0] == 11 and gi == 1 and n == 0: symexTarget("hit")
proc v4d(n: int) =
  reset()
  bump(vs(gs, nextI()))
  if gs[1] == 21 or gi == 2: symexTarget("hit")
proc v5(n: int) =     # an index past the end raises at the call
  reset()
  gi = n
  nop(vs(gs, gi))
  symexTarget("hit")
proc v6(n: int) =     # the callee indexes at i + 1
  reset()
  if n >= 0 and n < 2:
    bump(vsn(gs, n))
    if gs[2] == 31 and n == 1: symexTarget("hit")
proc v7(n: int) =     # inc and dec on the returned location
  reset()
  inc(vs(gs, 0), n)
  dec(vs(gs, 1))
  if gs[0] == 13 and gs[1] == 19 and n == 3: symexTarget("hit")
proc v7d(n: int) =
  var x = n
  inc(vr(x))
  if x == n + 1 and n == 6: symexTarget("hit")
proc v8(n: int) =     # swap of two returned locations
  reset()
  swap(vs(gs, 0), vs(gs, 2))
  if gs[0] == 30 and gs[2] == 10 and n == 0: symexTarget("hit")
proc v9(n: int) =     # a symbolic second index may equal the first
  reset()
  if n >= 0 and n < 3:
    swap(vs(gs, 0), vs(gs, n))
    if n == 0 and gs[0] == 10: symexTarget("hit")
    if n == 2 and gs[0] == 30 and gs[2] == 10: symexTarget("hit")
proc v10(n: int) =    # an assignment to the returned location
  reset()
  vs(gs, 1) = n
  if gs[1] == 5 and n == 5: symexTarget("hit")

# declines by name
proc vg(i: int): var int = gs[i]
proc vl(i: int): var int =
  var loc {.global.} = 0
  loc
proc vm(s: var seq[int]; i: int): var int =
  if i > 0: result = s[0] else: result = s[1]
proc vw(s: var seq[int]; i: int): var int =
  inc gi
  s[i]
proc vgi(s: var seq[int]): var int = s[gi]
proc vcall(s: var seq[int]; i: int): var int = vs(s, nextI() + i)
proc d1(n: int) =
  reset()
  bump(vg(1))
  symexTarget("hit")
proc d2(n: int) =
  bump(vl(1))
  symexTarget("hit")
proc d3(n: int) =
  reset()
  bump(vm(gs, n))
  symexTarget("hit")
proc d4(n: int) =
  reset()
  bump(vw(gs, 1))
  symexTarget("hit")
proc d5(n: int) =
  reset()
  bump(vgi(gs))
  symexTarget("hit")
proc d6(n: int) =
  reset()
  bump(vcall(gs, 0))
  symexTarget("hit")

proc two(a: var int; s: var seq[int]) =
  s[0] = 7
  a = a + 1
proc pair(a: int; b: var int) = b = b + a
proc d7(n: int) =     # the location and the seq it is in, passed together
  reset()
  two(vs(gs, 0), gs)
  if gs[0] == 8 and n == 0: symexTarget("hit")
proc d7d(n: int) =
  reset()
  two(vs(gs, 0), gs)
  if gs[0] == 11: symexTarget("hit")
proc d8(n: int) =     # an earlier actual with an effect
  reset()
  pair(nextI(), vs(gs, 0))
  symexTarget("hit")

suite "PRC-36":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 542

  test "a var-returning identity as a var actual":
    check pinFind(v1, tLabel("hit")).status == sxSat
    check pinFind(v1d, tLabel("hit")).status == sxUnsat

  test "a seq element at a literal and a symbolic index":
    check pinFind(v2, tLabel("hit")).status == sxSat
    check pinFind(v2d, tLabel("hit")).status == sxUnsat
    check pinFind(v3, tLabel("hit")).status == sxSat
    check pinFind(v3d, tLabel("hit")).status == sxUnsat
    check pinFind(v6, tLabel("hit")).status == sxSat

  test "the index call runs once; the callee's check runs at the call":
    check pinFind(v4, tLabel("hit")).status == sxSat
    check pinFind(v4d, tLabel("hit")).status == sxUnsat
    check pinFind(v5, tRaisedExn("IndexDefect")).status == sxRaised

  test "inc, dec, assignment and swap on the returned location":
    check pinFind(v7, tLabel("hit")).status == sxSat
    check pinFind(v7d, tLabel("hit")).status == sxSat
    check pinFind(v8, tLabel("hit")).status == sxSat
    check pinFind(v9, tLabel("hit")).status == sxSat
    check pinFind(v10, tLabel("hit")).status == sxSat

  test "a body that returns anything but a path over its var formals declines":
    # `d1` (`vg`, a global's element) is exact since RFC-0016 PRC-52b: a path
    # rooted at a module-level variable is the caller's own name for it.
    check pinFind(d1, tLabel("hit")).status == sxSat
    for r in [symexFind(d2, tLabel("hit")),
              symexFind(d3, tLabel("hit")), symexFind(d4, tLabel("hit")),
              symexFind(d5, tLabel("hit")), symexFind(d6, tLabel("hit"))]:
      check not r.trusted
      check r.errors.named(feUnsupportedOp)

  test "the location with the seq it is in (as `gs[0]` would be), and an earlier effect":
    check pinFind(d7, tLabel("hit")).status == sxSat
    check pinFind(d7d, tLabel("hit")).status == sxUnsat
    let r8 = symexFind(d8, tLabel("hit"))
    check not r8.trusted
    check r8.errors.named(feEvalOrderUnmodelled)
