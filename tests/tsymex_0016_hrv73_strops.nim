## RFC-0016 HRV-73: `strutils.toOct(x, len)` with a literal `len` (the same
## fixed-width slice `toHex`/`toBin` take, three bits a digit), and the regex
## `find` / `contains` / `match` shapes of the row as they stand at walker 615
## (`nre`'s calls took the `std/re` arm and were a false `sxRaised(RangeDefect)`;
## they are walked as routines now and decline):
## `findRe` is modelled (PCRE parser, `lowerRegexEntry`), so only a feature
## with no exact Z3 reading declines (a backreference, a lookahead), by name.
## Each definite verdict is `pinFind` (native replay on c and cpp) with a
## reachable twin and a refuting twin.
import std/[unittest, strutils, sequtils, options]
from std/re import nil
import std/nre
import nelli
import nelli/symex
import ./s8cu_helpers

# toOct
proc o1(x: uint8) =
  if toOct(x.int64, 3) == "377": symexTarget("hit")
proc o1d(x: uint8) =
  if toOct(x.int64, 3) == "377" and x < 255: symexTarget("hit")
proc o2(x: int64) =
  if toOct(x, 4) == "1234": symexTarget("hit")
proc o2d(x: int64) =
  if toOct(x, 4) == "1234" and (x and 7) != 4: symexTarget("hit")
proc o3(x: int8) =
  if toOct(x, 3) == "777": symexTarget("hit")
proc o3d(x: int8) =
  if toOct(x, 3) == "777" and x > 0: symexTarget("hit")
proc o4(x: uint16) =
  if toOct(x.int64, 8) == "00177777": symexTarget("hit")
proc o4d(x: uint16) =
  if toOct(x.int64, 8) == "00177777" and x != 65535: symexTarget("hit")
proc o5(x: int32) =
  if toOct(x, 11) == "00000000010" and x == 8: symexTarget("hit")
proc o6(x: int64) =
  if toOct(x, 2).len == 2 and toOct(x, 2) == "00" and x == 64:
    symexTarget("hit")
proc h1(x: uint8) =
  if toHex(x, 4) == "00FF": symexTarget("hit")
proc h1d(x: uint8) =
  if toHex(x, 4) == "00FF" and x == 7: symexTarget("hit")
proc b1(x: int64) =
  if toBin(x, 4) == "1010": symexTarget("hit")
proc b1d(x: int64) =
  if toBin(x, 4) == "1010" and (x and 1) == 1: symexTarget("hit")

# regex find / contains / match
proc f1(s: string) =
  if s.len == 3 and re.find(s, re.re("b+")) == 1: symexTarget("hit")
proc f1d(s: string) =
  if s.len == 3 and re.find(s, re.re("b+")) == 1 and s[1] != 'b': symexTarget("hit")
proc f2(s: string) =
  if re.find(s, re.re("a|b")) == 2: symexTarget("hit")
proc f2d(s: string) =
  if re.find(s, re.re("a|b")) == 2 and s.len < 3: symexTarget("hit")
proc f3(s: string) =
  if re.find(s, re.re("^b")) == 0: symexTarget("hit")
proc f3d(s: string) =
  if re.find(s, re.re("^b")) == 1: symexTarget("hit")
proc f4(s: string) =
  if re.contains(s, re.re("ab*c")) and s.len == 2: symexTarget("hit")
proc f4d(s: string) =
  if re.contains(s, re.re("ab*c")) and s.len == 1: symexTarget("hit")
proc f5(s: string) =
  if re.match(s, re.re("a+b?")) and s.len == 2: symexTarget("hit")
proc f5d(s: string) =
  if re.match(s, re.re("a+b?")) and s.len == 2 and s[0] == 'b': symexTarget("hit")
proc f8(s: string) =
  if re.find(s, re.re("a"), 1) == 0: symexTarget("hit")
proc f9(s: string) =
  if re.find(s, re.re("a"), 1) == 3: symexTarget("hit")
proc f9d(s: string) =
  if re.find(s, re.re("a"), 1) == 3 and s.len < 4: symexTarget("hit")
proc f10(s: string) =
  if s.len == 2 and re.find(s, re.re("x")) == -1: symexTarget("hit")
proc f10d(s: string) =
  if s.len == 2 and re.find(s, re.re("x")) == -1 and s[0] == 'x': symexTarget("hit")
# declined by name
proc d1(s: string) =
  if re.find(s, re.re(r"(a)\1")) == 0: symexTarget("hit")
proc d2(s: string) =
  if re.find(s, re.re("(?=a)b")) == 0: symexTarget("hit")

# nre
proc n1(s: string) =
  if s.len == 3 and s.find(nre.re"b+").isSome and s[0] == 'a': symexTarget("hit")
proc n1d(s: string) =
  if s.len == 3 and s.find(nre.re"b+").isSome and s == "aaa": symexTarget("hit")
proc n2(s: string) =
  if s.len == 2 and s.contains(nre.re"ab*c"): symexTarget("hit")
proc n3(s: string) =
  if s.len == 2 and s.match(nre.re"a+b?").isSome: symexTarget("hit")
proc n4(s: string) =
  if s.len == 3 and s.find(nre.re"b+").get.matchBounds.a == 1:
    symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

suite "HRV-73: toOct and the fixed-width radix slice":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 615
  test "toOct of an unsigned byte":
    sat(o1); unsat(o1d)
  test "toOct of an int64, an int8, a uint16":
    sat(o2); unsat(o2d); sat(o3); unsat(o3d); sat(o4); unsat(o4d)
  test "toOct narrower and wider than the value":
    sat(o5); sat(o6)
  test "toHex and toBin with a literal len":
    sat(h1); unsat(h1d); sat(b1); unsat(b1d)

suite "HRV-73: regex find / contains / match":
  test "find":
    sat(f1); unsat(f1d); sat(f2); unsat(f2d); sat(f3); unsat(f3d)
  test "contains and match":
    sat(f4); unsat(f4d); sat(f5); unsat(f5d)
  test "find from a start, and absent":
    unsat(f8); sat(f9); unsat(f9d); sat(f10); unsat(f10d)
  test "a backreference and a lookahead decline by name":
    declined(d1, seZ3StringIncomplete)
    declined(d2, seZ3StringIncomplete)
  test "nre (a false sxRaised before; exact since HRV-73e)":
    # RFC-0016 HRV-73e: `isSome(find)`, `contains` and `isSome(match)` read
    # as std/re's; a `RegexMatch` value (`get.matchBounds`) is still walked
    # as a routine and declines.
    sat(n1); unsat(n1d); sat(n2); sat(n3)
    check pinFind(n4, tLabel("hit")).status == sxUnknown
