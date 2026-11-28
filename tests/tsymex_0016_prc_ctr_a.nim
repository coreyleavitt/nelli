## RFC-0016 PRC-CTR (W-37): `min`/`max(openArray)`, and `low`/`high` of a seq
## or array value. Each shape goes through `symexFind` and its definite
## verdict is pinned against the compiled program's own run (`pinFind`).
## `min`/`max(openArray)` are walked by the compiler's body (`x[i] < result`
## over `1 .. high(x)`), so a float element follows `<` (a NaN never replaces the running
## result, and a leading NaN is never replaced), and an empty openArray raises IndexDefect at
## `x[0]`.
import std/[unittest, strutils, math]
import nelli
import nelli/symex
import ./s8cu_helpers

proc minI(s: seq[int]) =
  if s.len > 0 and min(s) == 3: symexTarget("hit")
proc minIDead(s: seq[int]) =
  if s.len == 3 and min(s) == 3 and s[0] < 3: symexTarget("hit")
proc minIDeadSym(s: seq[int]) =
  if s.len > 0 and min(s) == 3 and s[0] < 3: symexTarget("hit")
proc minIOrder(s: seq[int]) =
  if s.len == 3 and min(s) == s[2] and s[2] < s[0] and s[2] < s[1]:
    symexTarget("hit")
proc maxI(s: seq[int]) =
  if s.len > 0 and max(s) == 3: symexTarget("hit")
proc maxIDead(s: seq[int]) =
  if s.len == 3 and max(s) == 3 and s[0] > 3: symexTarget("hit")
proc minIEmpty(s: seq[int]) =
  if s.len == 0 and min(s) == 0: symexTarget("hit")
proc maxIEmpty(s: seq[int]) =
  if s.len == 0 and max(s) == 0: symexTarget("hit")
proc minIRaise(s: seq[int]) =
  discard min(s)
proc minLit(a: int) =
  if min(@[a, 2, 5]) == 1: symexTarget("hit")
proc minF(s: seq[float]) =
  if s.len > 0 and min(s) == 3.0: symexTarget("hit")
proc maxF(s: seq[float]) =
  if s.len > 0 and max(s) == 3.0: symexTarget("hit")
proc minFNan(a: float) =
  if min(@[a, 2.0]) == 2.0 and a != a: symexTarget("hit")
proc minFNanFirst(a: float) =
  if min(@[2.0, a]) == 2.0 and a != a: symexTarget("hit")
proc maxFNan(a: float) =
  if max(@[a, 2.0]) == 2.0 and a != a: symexTarget("hit")
proc maxFNanFirst(a: float) =
  if max(@[2.0, a]) == 2.0 and a != a: symexTarget("hit")
proc maxFZero(a: float) =
  if a < 0.0 and 1.0 / max(@[a, 0.0]) < 0.0: symexTarget("hit")
proc maxFZeroPos(a: float) =
  if a < 0.0 and 1.0 / max(@[a, 0.0]) > 0.0: symexTarget("hit")
proc minC(s: seq[char]) =
  if s.len > 0 and min(s) == 'c': symexTarget("hit")
proc maxC(s: seq[char]) =
  if s.len > 0 and max(s) == 'c' and s[0] < 'c': symexTarget("hit")
proc minArr(a: int) =
  let x = [a, 2, 5]
  if min(x) == 1: symexTarget("hit")
proc maxArr(a: int) =
  let x = [a, 2, 5]
  if max(x) == 9: symexTarget("hit")
proc maxArrDead(a: int) =
  let x = [a, 2, 5]
  if max(x) == 9 and a != 9: symexTarget("hit")
proc minArrF(a: float) =
  let x = [a, 2.0]
  if min(x) == 1.0: symexTarget("hit")
proc minArrBased(a: int) =
  var x: array[3..5, int]
  x[3] = a; x[4] = 2; x[5] = 5
  if min(x) == 1: symexTarget("hit")

proc lowS(s: seq[int]) =
  if low(s) == 0 and s.len == 0: symexTarget("hit")
proc highEmpty(s: seq[int]) =
  if high(s) == -1 and s.len == 0: symexTarget("hit")
proc highEmptyDead(s: seq[int]) =
  if high(s) == -1 and s.len != 0: symexTarget("hit")
proc highThree(s: seq[int]) =
  if high(s) == 2 and s.len == 3: symexTarget("hit")
proc highThreeDead(s: seq[int]) =
  if high(s) == 2 and s.len != 3: symexTarget("hit")
proc highStrSeq(s: seq[string]) =
  if high(s) == 1: symexTarget("hit")
proc highLit(a: int) =
  if high(@[a, 2, 3]) == 2 and low(@[a]) == 0: symexTarget("hit")
proc lowArr(a: int) =
  var x: array[3..7, int]
  x[3] = a
  if low(x) == 3 and high(x) == 7 and x[3] == 4: symexTarget("hit")
proc lowArrDead(a: int) =
  var x: array[3..7, int]
  if low(x) == 0 or high(x) == 4: symexTarget("hit")
proc highArr0(a: int) =
  var x: array[4, int]
  if high(x) == 3 and low(x) == 0 and a == 1: symexTarget("hit")


suite "PRC-CTR: min/max(openArray), low/high of a seq or array":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 524

  test "min and max of an int seq":
    check pinFind(minI, tLabel("hit")).status == sxSat
    check pinFind(minIDead, tLabel("hit")).status == sxUnsat
    check pinFind(minIOrder, tLabel("hit")).status == sxSat
    check pinFind(maxI, tLabel("hit")).status == sxSat
    check pinFind(maxIDead, tLabel("hit")).status == sxUnsat
    # a symbolic length unrolls the loop to the budget: sat is still exact,
    # unsat is a named decline
    pinDecline(minIDeadSym, cellKey(axStdlibBody, "system.min"),
               beBudgetExhausted)

  test "an empty seq raises IndexDefect at x[0]":
    check pinFind(minIRaise, tRaisedExn("IndexDefect")).status ==
      sxRaised
    check pinFind(minIEmpty, tLabel("hit")).status == sxRaised
    check pinFind(maxIEmpty, tLabel("hit")).status == sxRaised

  test "min of a seq literal":
    check pinFind(minLit, tLabel("hit")).status == sxSat

  test "float elements follow `<`, not IEEE minNum (NaN)":
    check pinFind(minF, tLabel("hit")).status == sxSat
    check pinFind(maxF, tLabel("hit")).status == sxSat
    check pinFind(minFNan, tLabel("hit")).status == sxUnsat
    # the sign of the zero that came back through the call (W-37b)
    check pinFind(maxFZero, tLabel("hit")).status == sxUnsat
    check pinFind(maxFZeroPos, tLabel("hit")).status == sxSat
    check pinFind(minFNanFirst, tLabel("hit")).status == sxSat
    check pinFind(maxFNan, tLabel("hit")).status == sxUnsat
    check pinFind(maxFNanFirst, tLabel("hit")).status == sxSat

  test "char elements":
    check pinFind(minC, tLabel("hit")).status == sxSat
    check pinFind(maxC, tLabel("hit")).status == sxSat

  test "an array argument":
    check pinFind(minArr, tLabel("hit")).status == sxSat
    check pinFind(maxArr, tLabel("hit")).status == sxSat
    check pinFind(maxArrDead, tLabel("hit")).status == sxUnsat
    check pinFind(minArrF, tLabel("hit")).status == sxSat
    check pinFind(minArrBased, tLabel("hit")).status == sxSat

  test "low and high of a seq":
    check pinFind(lowS, tLabel("hit")).status == sxSat
    check pinFind(highEmpty, tLabel("hit")).status == sxSat
    check pinFind(highEmptyDead, tLabel("hit")).status == sxUnsat
    check pinFind(highThree, tLabel("hit")).status == sxSat
    check pinFind(highThreeDead, tLabel("hit")).status == sxUnsat
    check pinFind(highStrSeq, tLabel("hit")).status == sxSat
    check pinFind(highLit, tLabel("hit")).status == sxSat

  test "low and high of an array are its static bounds":
    check pinFind(lowArr, tLabel("hit")).status == sxSat
    check pinFind(lowArrDead, tLabel("hit")).status == sxUnsat
    check pinFind(highArr0, tLabel("hit")).status == sxSat
