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
    check parseInt(symexWalkerVersion) >= 543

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
