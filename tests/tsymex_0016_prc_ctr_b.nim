## RFC-0016 PRC-CTR (W-38): `&` with a char operand (`s & 'c'`, `'c' & s`,
## `'a' & 'b'`), `s.add('c')` outside loops, and `strutils.intToStr` with and
## without `minchars`. Each shape goes through `symexFind` and its definite
## verdict is pinned against the compiled program's own run.
import std/[unittest, strutils]
import nelli
import nelli/symex
from nelli/smt/errorkind import UbKind
import ./s8cu_helpers

proc catRC(c: char) =
  if "ab" & c == "abz": symexTarget("hit")
proc catRCDead(c: char) =
  if "ab" & c == "abz" and c != 'z': symexTarget("hit")
proc catLC(c: char) =
  if c & "ab" == "zab": symexTarget("hit")
proc catLCDead(c: char) =
  if c & "ab" == "zab" and c == 'a': symexTarget("hit")
proc catCC(c: char) =
  if c & 'b' == "zb": symexTarget("hit")
proc catRS(s: string) =
  if s & 'c' == "abc": symexTarget("hit")
proc catRSLen(s: string) =
  if (s & 'c').len == 3 and s.len != 2: symexTarget("hit")
proc catRSLen2(s: string) =
  if (s & 'c').len == 3 and s.len == 2: symexTarget("hit")
proc catLS(s: string) =
  if 'c' & s == "cab": symexTarget("hit")
proc catLSEmpty(s: string) =
  if 'c' & s == "c" and s.len != 0: symexTarget("hit")
proc catChain(s: string) =
  if 'x' & s & 'y' == "xaby": symexTarget("hit")
proc catHigh(s: string) =
  if (s & '\xff')[s.len] == '\xff' and s.len == 1: symexTarget("hit")
proc addRC(c: char) =
  var s = "ab"
  s.add(c)
  if s == "abz": symexTarget("hit")
proc addRCDead(c: char) =
  var s = "ab"
  s.add(c)
  if s == "abz" and c != 'z': symexTarget("hit")
proc addRS(s0: string) =
  var s = s0
  s.add('c')
  if s == "abc": symexTarget("hit")
proc addRSLen(s0: string) =
  var s = s0
  s.add('c')
  if s.len == 1 and s0.len != 0: symexTarget("hit")
proc addTwice(s0: string, c: char) =
  var s = s0
  s.add(c)
  s.add(c)
  if s == "abbb" and c != 'b': symexTarget("hit")

proc its(a: int) =
  if a != low(int) and intToStr(a) == "42": symexTarget("hit")
proc itsNeg(a: int) =
  if a != low(int) and intToStr(a) == "-7": symexTarget("hit")
proc itsZero(a: int) =
  if a != low(int) and intToStr(a) == "0": symexTarget("hit")
proc itsDead(a: int) =
  if a != low(int) and intToStr(a) == "42" and a != 42: symexTarget("hit")
proc itsMin(a: int) =
  if a != low(int) and intToStr(a, 4) == "0042": symexTarget("hit")
proc itsMinNeg(a: int) =
  if a != low(int) and intToStr(a, 4) == "-0042": symexTarget("hit")
proc itsMinWide(a: int) =
  if a != low(int) and intToStr(a, 2) == "12345": symexTarget("hit")
proc itsMinDead(a: int) =
  if a != low(int) and intToStr(a, 4) == "0042" and a == 4: symexTarget("hit")
proc itsLen(a: int) =
  if a != low(int) and intToStr(a, 5).len == 6 and a < 0: symexTarget("hit")
proc itsLenWide(a: int) =
  if a != low(int) and intToStr(a, 6).len == 7 and a < 0: symexTarget("hit")
proc itsLenWideDead(a: int) =
  if a != low(int) and intToStr(a, 6).len == 6 and a < 0: symexTarget("hit")
proc itsLenDead(a: int) =
  if a != low(int) and intToStr(a, 5).len == 5 and a < 0: symexTarget("hit")
proc itsOverflow(a: int) =
  discard intToStr(a)

let idom = sampled([low(int), low(int) + 1, -7, -42, 0, 1, 4, 7, 42, 12345,
                    high(int)])
let itsCell = cellKey(axStdlibBody, "strutils.intToStr")

suite "PRC-CTR: & with a char, add(char), intToStr":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 524

  test "string & char":
    check pinFind(catRC, tLabel("hit")).status == sxSat
    check pinFind(catRCDead, tLabel("hit")).status == sxUnsat
    check pinFind(catRS, tLabel("hit")).status == sxSat
    check pinFind(catRSLen, tLabel("hit")).status == sxUnsat
    check pinFind(catRSLen2, tLabel("hit")).status == sxSat

  test "char & string":
    check pinFind(catLC, tLabel("hit")).status == sxSat
    check pinFind(catLCDead, tLabel("hit")).status == sxUnsat
    check pinFind(catLS, tLabel("hit")).status == sxSat
    check pinFind(catLSEmpty, tLabel("hit")).status == sxUnsat

  test "char & char and chains":
    check pinFind(catCC, tLabel("hit")).status == sxSat
    check pinFind(catChain, tLabel("hit")).status == sxSat
    check pinFind(catHigh, tLabel("hit")).status == sxSat

  test "s.add(c) outside a loop":
    check pinFind(addRC, tLabel("hit")).status == sxSat
    check pinFind(addRCDead, tLabel("hit")).status == sxUnsat
    check pinFind(addRS, tLabel("hit")).status == sxSat
    check pinFind(addRSLen, tLabel("hit")).status == sxUnsat
    check pinFind(addTwice, tLabel("hit")).status == sxUnsat

  test "intToStr without minchars":
    check pinExact(its, itsCell, domain = idom).status == sxSat
    check pinExact(itsNeg, itsCell, domain = idom).status == sxSat
    check pinExact(itsZero, itsCell, domain = idom).status == sxSat
    check pinExact(itsDead, itsCell, domain = idom).status == sxUnsat

  test "intToStr with minchars":
    check pinExact(itsMin, itsCell, domain = idom).status == sxSat
    check pinExact(itsMinNeg, itsCell, domain = idom).status == sxSat
    check pinExact(itsMinWide, itsCell, domain = idom).status == sxSat
    check pinExact(itsMinDead, itsCell, domain = idom).status == sxUnsat
    check pinExact(itsLen, itsCell, domain = idom).status == sxSat
    check pinExact(itsLenDead, itsCell, domain = idom).status == sxUnsat

  test "a pad reaching the loop unwind bound is exact":
    # `minchars - len($abs(x))` is at most 5 for minchars 6 (the digits are at
    # least one), which is the unwind bound, so the pad loop's exit is proved
    # and no tail is left unverified. INT-124b (13a89d53, walker 885) folds
    # integer terms over numerals, which closes the loop's bound check; before
    # it this was a sat marked `ubTailUnverified`. The witness replays natively.
    check pinExact(itsLenWide, itsCell, domain = idom).status == sxSat
    check pinExact(itsLenWideDead, itsCell, domain = idom).status == sxUnsat

  test "intToStr of low(int) overflows in abs":
    check pinFind(itsOverflow, tRaisedExn("OverflowDefect")).status == sxRaised
