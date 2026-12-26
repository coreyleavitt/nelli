## RFC-0016 WIN-F6. The tail walk follows a `while` loop whose run is exactly
## `maxLoopUnwind` iterations to its exit. `intToStr(a, 6)` of a one-digit `a`
## pads exactly 5 times, the unwind bound, and the exit is the guard's sixth
## evaluation. Z3 4.13.4 draws a one-digit witness (-2) for the generic pad
## pin in `tsymex_0016_prc_ctr_b`, Z3 5.1 a two-digit one (-24), so only 5.1
## verified the tail. Here the witness is fixed by the program, so the pins
## do not depend on which model a version draws.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc padExact(a: int) =
  if a == -2 and intToStr(a, 6).len == 7: symexTarget("hit")
proc padExactDead(a: int) =
  if a == -2 and intToStr(a, 6).len == 6: symexTarget("hit")
proc padWide(a: int) =
  if a == -24 and intToStr(a, 6).len == 7: symexTarget("hit")
proc padWideDead(a: int) =
  if a == -24 and intToStr(a, 6).len == 6: symexTarget("hit")

let idom = sampled([low(int) + 1, -24, -7, -2, 0, 1, 7, high(int)])
let itsCell = cellKey(axStdlibBody, "strutils.intToStr")

suite "WIN-F6: a loop run of exactly the unwind bound exits":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1014
  test "a pad of exactly maxLoopUnwind (one digit, minchars 6) is exact":
    check pinExact(padExact, itsCell, domain = idom).status == sxSat
    check pinExact(padExactDead, itsCell, domain = idom).status == sxUnsat
  test "a pad inside the bound (two digits) is exact":
    check pinExact(padWide, itsCell, domain = idom).status == sxSat
    check pinExact(padWideDead, itsCell, domain = idom).status == sxUnsat
