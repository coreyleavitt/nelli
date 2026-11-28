## RFC-0016 PRC-STDROWS (W-36b), part a: the constructs the stdlib bodies
## reach. A `case` range label (`of 'a' .. 'f'`, `of 1 .. 5`) matched by its
## bounds (it declined `nnkRange`), and the string slice assignment `s[a ..
## b] = t` (system's `[]=`, indices.nim:88): an equal-length write, a splice
## that grows or shrinks, an insertion, an IndexDefect for a write outside
## the string, and a named decline for a splice outside it. Each definite
## verdict is pinned against the compiled program's own run.
import std/[unittest, strutils]
import nelli
import nelli/symex
from nelli/smt/errorkind import UbKind
import ./s8cu_helpers

proc cr1(c: char) =
  case c
  of 'a' .. 'f': (if c == 'c': symexTarget("hit"))
  else: discard
proc cr2(c: char) =
  case c
  of 'a' .. 'f': (if c == 'g': symexTarget("hit"))
  else: discard
proc cr3(c: char) =
  case c
  of 'a' .. 'f': discard
  else: (if c == 'c': symexTarget("hit"))
proc cr4(n: int) =
  case n
  of 1 .. 5, 10 .. 12: (if n == 11: symexTarget("hit"))
  else: discard
proc cr5(n: int) =
  case n
  of 1 .. 5, 10 .. 12: (if n == 7: symexTarget("hit"))
  else: discard
proc cr6(s: string) =
  if s.len > 0:
    case s[0]
    of '0' .. '9': (if s[0] == '7': symexTarget("hit"))
    else: discard
proc cr7(s: string) =
  if s.len > 0:
    case s[0]
    of '0' .. '9': (if s[0] == 'a': symexTarget("hit"))
    else: discard
proc cr8(n: int): int =
  # a case expression
  result = case n
    of 1 .. 3: 10
    of 4 .. 6: 20
    else: 30
proc cr8t(n: int) =
  if cr8(n) == 20 and n != 5: symexTarget("hit")
proc cr8d(n: int) =
  if cr8(n) == 20 and n > 6: symexTarget("hit")

proc sl1(n: int) =
  var s = "abcdef"
  s[1 .. 2] = "XY"
  if s == "aXYdef" and n == 1: symexTarget("hit")
proc sl1d(n: int) =
  var s = "abcdef"
  s[1 .. 2] = "XY"
  if s == "abcdef" and n == 1: symexTarget("hit")
proc sl2(n: int) =
  var s = "abcdef"
  s[1 .. 2] = "XYZ"
  if s == "aXYZdef" and n == 1: symexTarget("hit")
proc sl3(t: string) =
  var s = "abcdef"
  s[1 .. ^2] = t
  if s == "aXYZf": symexTarget("hit")
proc sl3d(t: string) =
  var s = "abcdef"
  s[1 .. ^2] = t
  if s == "aXYZf" and t != "XYZ": symexTarget("hit")
proc sl4(n: int) =
  var s = "abcdef"
  s[1 .. 4] = "X"
  if s == "aXf" and n == 1: symexTarget("hit")
proc sl5(n: int) =
  var s = "abcdef"
  s[2 .. 1] = "XY"
  if s == "abXYcdef" and n == 1: symexTarget("hit")
proc sl6(n: int) =
  var s = "abcdef"
  s[2 ..< 4] = "XY"
  if s == "abXYef" and n == 1: symexTarget("hit")
proc sl7(n: int) =
  var s = "abcdef"
  s[5 .. 4] = ""
  if s == "abcdef" and n == 1: symexTarget("hit")
proc sl8(n: int) =
  var s = "abc"
  s[5 .. 6] = "XY"
  if n == 1: symexTarget("hit")
proc sl9(c: char) =
  var s = "abcd"
  s[1 .. 2] = "X" & c
  if s == "aXzd": symexTarget("hit")
proc sl9d(c: char) =
  var s = "abcd"
  s[1 .. 2] = "X" & c
  if s == "aXzd" and c != 'z': symexTarget("hit")
proc sl10(n: int) =
  var s = "abc"
  s[1 .. 2] = s
  if n == 1: symexTarget("hit")
proc sl11(n: int) =
  var s = "abc"
  s[4 .. 5] = "XY"
  if n == 1: symexTarget("hit")


suite "PRC-STDROWS a: case range labels and string slice assignment":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 531

  test "a char range label":
    check pinFind(cr1, tLabel("hit")).status == sxSat
    check pinFind(cr2, tLabel("hit")).status == sxUnsat
    check pinFind(cr3, tLabel("hit")).status == sxUnsat

  test "an int range label":
    check pinFind(cr4, tLabel("hit")).status == sxSat
    check pinFind(cr5, tLabel("hit")).status == sxUnsat

  test "a range label on a byte read":
    check pinFind(cr6, tLabel("hit")).status == sxSat
    check pinFind(cr7, tLabel("hit")).status == sxUnsat

  test "a range label in a case expression":
    check pinFind(cr8t, tLabel("hit")).status == sxSat
    check pinFind(cr8d, tLabel("hit")).status == sxUnsat

  test "an equal-length slice assignment":
    check pinFind(sl1, tLabel("hit")).status == sxSat
    check pinFind(sl1d, tLabel("hit")).status == sxUnsat

  test "a growing, shrinking and inserting splice":
    check pinFind(sl2, tLabel("hit")).status == sxSat
    check pinFind(sl4, tLabel("hit")).status == sxSat
    check pinFind(sl5, tLabel("hit")).status == sxSat
    check pinFind(sl6, tLabel("hit")).status == sxSat
    check pinFind(sl7, tLabel("hit")).status == sxSat

  test "a `^k` bound and a symbolic value":
    check pinFind(sl3, tLabel("hit")).status == sxSat
    check pinFind(sl3d, tLabel("hit")).status == sxUnsat
    check pinFind(sl9, tLabel("hit")).status == sxSat
    check pinFind(sl9d, tLabel("hit")).status == sxUnsat

  test "a string assigned to a slice of itself declines by name":
    let r = symexFind(sl10, tLabel("hit"))
    check not r.trusted
    check r.errors.named(feUnsupportedOp)
    check "a slice of itself" in show(r.errors)

  test "an equal-length write outside the string raises IndexDefect":
    check pinFind(sl8, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(sl11, tRaisedExn("IndexDefect")).status == sxRaised

  test "a splice outside the string declines by name":
    proc spl(n: int) =
      var s = "abc"
      s[5 .. 6] = "XYZ"
      if n == 1: symexTarget("hit")
    let r = symexFind(spl, tLabel("hit"))
    check not r.trusted
    check r.errors.named(feUnsupportedOp)
    check "a splice slice assignment" in show(r.errors)
