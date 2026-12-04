## RFC-0016 HRV-73f: the remainder of HRV-73e.
##
## (1) `nre`'s `start` and `endpos`. Native (lib/impure/nre.nim, Nim 2.2.10,
## `matchImpl`, probed): `strlen` is `str.len` for the default `endpos`
## (`int.high`) and `endpos + 1` otherwise; `doAssert(strlen <= str.len)`
## (`AssertionDefect`); `cint(strlen)` and `cint(start)` raise `RangeDefect`
## outside int32; `pcre_exec` on `str[0 ..< strlen]` from `start`: a
## negative `strlen` (PCRE_ERROR_BADLENGTH) or a `start` outside
## `0 .. strlen` (PCRE_ERROR_BADOFFSET) is `RegexInternalError`. The match
## itself is std/re's from `start` on the prefix.
##
## (2) The `(*NAME)` verbs `nre.re` moves into compile flags (`extractOptions`):
## `(*ANCHORED)` is `match`'s anchoring; `(*NO_STUDY)` changes no verdict;
## `(*U)` is `UTF8 or UCP`; `(*DOLLAR_ENDONLY)`, `(*NO_AUTO_CAPTURE)` and
## `(*NEVER_UTF)` change nothing where the pattern has no `$`, no `\` or
## `(?`, no `(*UTF`; `(*FIRSTLINE)` and `(*JAVASCRIPT_COMPAT)` decline by
## name, as does any of the three where it could matter.
##
## (3) A `RegexMatch` value: `find(..).get.matchBounds` (`.a`, `.b`, whole)
## and `.get.match`; `get` of a miss is `UnpackDefect`.
##
## (4) Soundness: a UTF-mode pattern under nre raises `InvalidUnicodeError`
## on a subject that is not valid UTF-8 where std/re misses; that path now
## declines (it read as the miss).
##
## (5) A literal radix `len` up to `maxRadixLen` (16400, from 4112) is
## exact: measured in raw Z3 (5.1.0), a 16384-byte constant pad decides a
## length, a byte, a pad-byte refutation and a literal equality in 0.1 to
## 8 s (at 65536 bytes 16 to 17 s). A symbolic `len` above `maxRadixSymLen`
## still declines on its path (a `0*` regex pad with a length fact and a
## binary decomposition of the pad into constant runs were `unknown` at
## 30 s, as the `substr` of a constant run was), as does `parseFloat`
## (HRV-73g has the measurements).
##
## Each definite verdict is `pinFind` (native replay on c and cpp) with a
## reachable twin and a refuting twin.
import std/[unittest, strutils, options]
import std/nre
import nelli
import nelli/symex
import ./s8cu_helpers

# (1) start and endpos
proc s1(s: string) =
  if s.len == 3 and s.find(re"b", 1).isSome and s[0] == 'b' and s[1] != 'b':
    symexTarget("hit")
proc s1d(s: string) =
  if s.len == 2 and s.find(re"b", 1).isSome and s[1] != 'b': symexTarget("hit")
proc s2(s: string, k: int) =
  if k < 0 or k > s.len: return
  if s.len == 2 and s.find(re"b", k).isSome and s[0] != 'b': symexTarget("hit")
proc s2d(s: string, k: int) =
  if k < 0 or k > s.len: return
  if s.len == 2 and s.find(re"b", k).isSome and k == 1 and s[1] != 'b':
    symexTarget("hit")
proc s3(s: string, k: int) =
  if s.len == 2: discard s.find(re"b", k).isSome
proc s3d(s: string, k: int) =
  if k < 0 or k > s.len: return
  if s.len == 2: discard s.find(re"b", k).isSome
# nre's `RegexInternalError` is `of RegexError`, nre's, `of CatchableError`:
# not a `ValueError` (std/re's `RegexError` is one)
proc x1(s: string, k: int) =
  if k < 3 or k > 10: return
  try:
    if s.len == 2: discard s.find(re"b", k).isSome
  except ValueError:
    symexTarget("hit")
proc x2(s: string, k: int) =
  if k < 3 or k > 10: return
  try:
    if s.len == 2: discard s.find(re"b", k).isSome
  except RegexError:
    symexTarget("hit")
# a user `ref object of` exception caught by its own name and its parent's
type
  H73fBase = ref object of CatchableError
  H73fErr = ref object of H73fBase
proc y1(k: int) =
  try:
    if k == 3: raise H73fErr(msg: "e")
  except H73fErr:
    symexTarget("hit")
proc y2(k: int) =
  try:
    if k == 3: raise H73fErr(msg: "e")
  except H73fBase:
    if k == 3: symexTarget("hit")
proc y2d(k: int) =
  try:
    if k == 3: raise H73fErr(msg: "e")
  except H73fBase:
    if k != 3: symexTarget("hit")
proc e1(s: string) =
  if s.len == 3 and s.find(re"b", 0, 1).isSome and s[0] != 'b': symexTarget("hit")
proc e1d(s: string) =
  if s.len == 3 and s.find(re"b", 0, 1).isSome and s[0] != 'b' and s[1] != 'b':
    symexTarget("hit")
proc e2(s: string) =
  if s.len == 3 and s.find(re"b$", 0, 1).isSome and s[2] != 'b': symexTarget("hit")
proc e2d(s: string) =
  # `$` also matches before a final newline of the prefix (`"b\n"`)
  if s.len == 3 and s.find(re"b$", 0, 1).isSome and s[1] != 'b' and s[0] != 'b':
    symexTarget("hit")
proc e3(s: string, n: int) =
  if s.len == 2: discard s.find(re"b", 0, n).isSome
proc e3d(s: string, n: int) =
  # no raise at all: `strlen` in 0 .. 2 (below -1 is the RangeDefect or the
  # PCRE error, which a raise target would report instead)
  if n < -1 or n >= s.len: return
  if s.len == 2: discard s.find(re"b", 0, n).isSome
proc e4(s: string, n: int) =
  if n >= s.len: return
  if s.len == 2: discard s.find(re"b", 0, n).isSome
proc e4d(s: string, n: int) =
  if n < -1 or n >= s.len: return
  if s.len == 2: discard s.find(re"b", 0, n).isSome
proc e5(s: string, n: int) =
  if n < -1 or n >= s.len: return
  if s.len == 2 and s.find(re"b", 0, n).isSome and n != 1: symexTarget("hit")
proc e5d(s: string, n: int) =
  if n < -1 or n >= s.len: return
  if s.len == 2 and s.find(re"b", 0, n).isSome and s[0] != 'b' and n != 1:
    symexTarget("hit")
proc m1(s: string) =
  if s.len == 3 and s.match(re"b", 1).isSome and s[0] == 'a': symexTarget("hit")
proc m1d(s: string) =
  if s.len == 3 and s.match(re"b", 1).isSome and s[1] != 'b': symexTarget("hit")
proc m2(s: string) =
  if s.len == 4 and s.match(re"ab", 1, 2).isSome and s[3] == 'x': symexTarget("hit")
proc m2d(s: string) =
  if s.len == 4 and s.match(re"ab", 1, 1).isSome: symexTarget("hit")
proc c1(s: string) =
  if s.len == 4 and s.contains(re"b", 2, 2) and s[1] == 'b' and s[3] == 'b':
    symexTarget("hit")
proc c1d(s: string) =
  if s.len == 4 and s.contains(re"b", 2, 2) and s[2] != 'b': symexTarget("hit")

# (2) the option verbs
proc v1(s: string) =
  if s.len == 2 and s.contains(re"(*ANCHORED)b") and s[1] == 'a': symexTarget("hit")
proc v1d(s: string) =
  if s.len == 2 and s.contains(re"(*ANCHORED)b") and s[0] != 'b': symexTarget("hit")
proc v2(s: string) =
  if s.len == 2 and s.contains(re"(*NO_STUDY)b") and s[0] == 'a': symexTarget("hit")
proc v2d(s: string) =
  if s.len == 2 and s.contains(re"(*NO_STUDY)b") and s[0] != 'b' and s[1] != 'b':
    symexTarget("hit")
proc v3(s: string) =
  if s.len == 2 and s.contains(re"(*DOLLAR_ENDONLY)ab"): symexTarget("hit")
proc v3d(s: string) =
  if s.len == 2 and s.contains(re"(*DOLLAR_ENDONLY)ab") and s != "ab":
    symexTarget("hit")
proc v4(s: string) =
  if s.len == 2 and s.contains(re"(*NO_AUTO_CAPTURE)(b)c"): symexTarget("hit")
proc v4d(s: string) =
  if s.len == 2 and s.contains(re"(*NO_AUTO_CAPTURE)(b)c") and s != "bc":
    symexTarget("hit")
proc v5(s: string) =
  if s.len == 2 and s.contains(re"(*NEVER_UTF)b.") and s[1] == 'z': symexTarget("hit")
proc v5d(s: string) =
  if s.len == 2 and s.contains(re"(*NEVER_UTF)b.") and s[0] != 'b': symexTarget("hit")
proc v6(s: string) =
  if s.len == 3 and s.find(re"(*ANCHORED)b+", 1).get.matchBounds.b == 2 and
     s[0] == 'a':
    symexTarget("hit")
proc v6d(s: string) =
  # a miss is `get`'s UnpackDefect natively: the twin starts from a hit
  if s.len == 3 and s[1] == 'b' and
     s.find(re"(*ANCHORED)b+", 1).get.matchBounds.b == 2 and s[2] != 'b':
    symexTarget("hit")
proc vd1(s: string) =
  if s.len == 2 and s.contains(re"(*DOLLAR_ENDONLY)b$"): symexTarget("hit")
proc vd2(s: string) =
  if s.len == 3 and s.contains(re"(*NO_AUTO_CAPTURE)(?:b)c"): symexTarget("hit")
proc vd3(s: string) =
  if s.len == 2 and s.contains(re"(*FIRSTLINE)b"): symexTarget("hit")
proc vd4(s: string) =
  if s.len == 2 and s.contains(re"(*JAVASCRIPT_COMPAT)b"): symexTarget("hit")

# (3) a RegexMatch value
proc b1(s: string) =
  if s.len == 3 and s.find(re"b+").get.matchBounds.a == 1: symexTarget("hit")
proc b1d(s: string) =
  if s.len == 3 and s.contains(re"b") and
     s.find(re"b+").get.matchBounds.a == 1 and s[1] != 'b':
    symexTarget("hit")
proc b2(s: string) =
  if s.len == 3 and s.find(re"b+").get.matchBounds.b == 2 and s[0] == 'a':
    symexTarget("hit")
proc b2d(s: string) =
  if s.len == 3 and s.contains(re"b") and
     s.find(re"b+").get.matchBounds.b == 2 and s[2] != 'b':
    symexTarget("hit")
proc b3(s: string) =
  if s.len == 3 and s.find(re"b+").get.match == "bb" and s[0] == 'b':
    symexTarget("hit")
proc b3d(s: string) =
  if s.len == 3 and s.contains(re"b") and s.find(re"b+").get.match == "bb" and
     s == "bbb":
    symexTarget("hit")
proc b4(s: string) =
  if s.len == 2: discard s.find(re"x").get.matchBounds.a
proc b4d(s: string) =
  if s.len == 2 and s.contains(re"x"): discard s.find(re"x").get.matchBounds.a
proc b5(s: string) =
  let r = s.find(re"b", 1).get.matchBounds
  if s.len == 3 and r.a == 2: symexTarget("hit")
proc b5d(s: string) =
  if s.len == 3 and s.contains(re"b", 1):
    let r = s.find(re"b", 1).get.matchBounds
    if r.a == 2 and s[1] == 'b': symexTarget("hit")
proc b6(s: string) =
  if s.len == 4 and s.match(re"a+").get.matchBounds.b == 2: symexTarget("hit")
proc b6d(s: string) =
  if s.len == 4 and s[0] == 'a' and s.match(re"a+").get.matchBounds.b == 2 and
     s[2] != 'a':
    symexTarget("hit")
proc b7(s: string) =
  if s.len == 2 and s.find(re"x*").get.matchBounds.b == -1: symexTarget("hit")
proc b7d(s: string) =
  if s.len == 2 and s.find(re"x*").get.matchBounds.b == -1 and s[0] == 'x':
    symexTarget("hit")
proc bd1(s: string) =
  if s.len == 2 and s.find(re"(b)").get.captures[0] == "b": symexTarget("hit")

# (4) UTF mode under nre
proc u1(s: string) =
  if s.len == 1 and not s.contains(re"(*UTF8)a") and s[0] == '\xff':
    symexTarget("hit")
proc u2(s: string) =
  if s.len == 1 and s.contains(re"(*UTF8)a"): symexTarget("hit")
proc u2d(s: string) =
  # a valid subject first: no path holds an invalid one at the call
  if s.len == 1 and s[0] in {'b'..'z'} and s.contains(re"(*UTF8)a"):
    symexTarget("hit")
proc u3(s: string) =
  if s.len == 1 and s.contains(re"(*U)a") and s[0] == '\xff': symexTarget("hit")

# (5) a literal radix len above the old bound; the declines that stay
const z = repeat('0', 4998) & "FF"
proc r1(x: int64) =
  if toHex(x, 5000).len == 5000 and toHex(x, 5000)[4999] == 'F' and
     toHex(x, 5000)[0] == '0':
    symexTarget("hit")
proc r1d(x: int64) =
  if toHex(x, 5000)[4999] == 'F' and x == 0: symexTarget("hit")
proc r2(x: int64) =
  if toHex(x, 5000) == z: symexTarget("hit")
proc r2d(x: int64) =
  if toHex(x, 5000) == z and x != 255: symexTarget("hit")
proc r3(x: int64) =
  # a negative operand pads with 'F' (`toHex` of a signed value)
  if toHex(x, 5000)[10] == 'F' and x < 0 and x > -256: symexTarget("hit")
proc r3d(x: int64) =
  if toHex(x, 5000)[10] == 'F' and x >= 0: symexTarget("hit")
proc rd1(x: int64) =
  if toHex(x, 20000).len == 20000: symexTarget("hit")
proc rd2(x: int64, n: int) =
  if n > 300 and n < 400 and toHex(x, n).len == n: symexTarget("hit")
proc pf1(s: string) =
  if parseFloat(s) == 1.5: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

suite "HRV-73f":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 718
  test "native: nre start and endpos":
    check "abab".find(re"b", 1).get.matchBounds == 1 .. 1
    check "abab".find(re"b", 2).get.matchBounds == 3 .. 3
    check "abab".find(re"b", 4).isNone
    expect RegexInternalError:
      discard "abab".find(re"b", 5)
    expect RegexInternalError:
      discard "abab".find(re"b", -1)
    check "abab".find(re"b", 0, 1).isSome
    check "abab".find(re"b", 0, 0).isNone
    check "abab".find(re"b", 0, -1).isNone
    expect AssertionDefect:
      discard "abab".find(re"b", 0, 4)
    expect RegexInternalError:
      discard "abab".find(re"b", 0, -2)
    expect RegexInternalError:
      discard "abab".find(re"b", 2, 0)
    check "abab".find(re"b$", 0, 1).get.matchBounds == 1 .. 1
    check "abab".match(re"ab", 2).isSome
    check "abab".match(re"ab", 1).isNone
    check "abab".match(re"ab", 2, 2).isNone
    check "abab".contains(re"b", 2, 2) == false
    check "abab".contains(re"b", 3, 3)
  test "native: the option verbs and a RegexMatch":
    check "abab".contains(re"(*ANCHORED)b") == false
    check "abab".find(re"(*ANCHORED)b", 1).get.matchBounds == 1 .. 1
    check "ab\n".contains(re"b$")
    check "ab\n".contains(re"(*DOLLAR_ENDONLY)b$") == false
    check "ab".contains(re"(*NO_AUTO_CAPTURE)(b)")
    expect SyntaxError:
      discard "ab".contains(re"(*NO_AUTO_CAPTURE)(b)\1")
    check "aaa".find(re"(*U)a+").get.matchBounds == 0 .. 2
    check "abb".find(re"b+").get.matchBounds == 1 .. 2
    check "abb".find(re"b+").get.match == "bb"
    check "ab".find(re"x*").get.matchBounds == 0 .. -1
    expect UnpackDefect:
      discard "ab".find(re"x").get.matchBounds
    expect InvalidUnicodeError:
      discard "\xff".contains(re"(*UTF8)a")
    check "a".contains(re"(*UTF8)a")
  test "nre start":
    sat(s1); unsat(s1d); sat(s2); unsat(s2d)
  test "a start outside 0 .. strlen raises RegexInternalError":
    check pinFind(s3, tRaisedExn("RegexInternalError")).status == sxRaised
    check pinFind(s3d, tRaisedExn("RegexInternalError")).status == sxUnsat
  test "native: RegexInternalError is no ValueError":
    expect RegexInternalError:
      x1("ab", 3)
    check native(x2("ab", 3)) == "hit"
  test "RegexInternalError's ancestry":
    # `except ValueError` does not catch it, `except RegexError` does
    check pinFind(x1, tRaisedExn("RegexInternalError")).status == sxRaised
    unsat(x1)
    check pinFind(x2, tRaisedExn("RegexInternalError")).status == sxUnsat
    sat(x2)
  test "a ref-object exception is caught by its own name and its parent's":
    check native(y1(3)) == "hit"
    check native(y2(3)) == "hit"
    sat(y1); sat(y2); unsat(y2d)
    check pinFind(y1, tRaisedExn("H73fErr")).status == sxUnsat
  test "nre endpos":
    sat(e1); unsat(e1d); sat(e2); unsat(e2d); sat(e5); unsat(e5d)
  test "an endpos past the end is the doAssert, a negative strlen the PCRE error":
    check pinFind(e3, tRaisedExn("AssertionDefect")).status == sxRaised
    check pinFind(e3d, tRaisedExn("AssertionDefect")).status == sxUnsat
    check pinFind(e4, tRaisedExn("RegexInternalError")).status == sxRaised
    check pinFind(e4d, tRaisedExn("RegexInternalError")).status == sxUnsat
  test "nre match and contains with start and endpos":
    sat(m1); unsat(m1d); sat(m2); unsat(m2d); sat(c1); unsat(c1d)
  test "the option verbs":
    sat(v1); unsat(v1d); sat(v2); unsat(v2d); sat(v3); unsat(v3d)
    sat(v4); unsat(v4d); sat(v5); unsat(v5d); sat(v6); unsat(v6d)
  test "option verbs declined by name":
    declined(vd1, seUnsupportedStringOp)
    declined(vd2, seUnsupportedStringOp)
    declined(vd3, seUnsupportedStringOp)
    declined(vd4, seUnsupportedStringOp)
  test "a RegexMatch value":
    sat(b1); unsat(b1d); sat(b2); unsat(b2d); sat(b3); unsat(b3d)
    sat(b5); unsat(b5d); sat(b6); unsat(b6d); sat(b7); unsat(b7d)
  test "get of a miss raises UnpackDefect":
    check pinFind(b4, tRaisedExn("UnpackDefect")).status == sxRaised
    check pinFind(b4d, tRaisedExn("UnpackDefect")).status == sxUnsat
  test "captures stay declined":
    declined(bd1, feUnsupportedOp)
  test "a UTF-mode pattern under nre: no miss on an invalid subject":
    declined(u1, seUnsupportedRegex)
    sat(u2); unsat(u2d)
    declined(u3, seUnsupportedRegex)
  test "native: a literal radix len of 5000":
    check toHex(255'i64, 5000).len == 5000
    check toHex(255'i64, 5000)[4999] == 'F'
    check toHex(255'i64, 5000)[0] == '0'
    check toHex(-1'i64, 5000)[10] == 'F'
    check toHex(255'i64, 5000) == z
  test "a literal radix len up to maxRadixLen":
    sat(r1); unsat(r1d); sat(r2); unsat(r2d); sat(r3); unsat(r3d)
  test "declined by name: a literal len past maxRadixLen, a symbolic one past maxRadixSymLen, parseFloat":
    declined(rd1, seUnsupportedStringOp)
    declined(rd2, feUnsupportedOp)
    declined(pf1, seUnsupportedStringOp)
