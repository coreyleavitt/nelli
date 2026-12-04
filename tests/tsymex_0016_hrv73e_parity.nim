## RFC-0016 HRV-73e: the remainder of HRV-73d.
##
## (1) A symbolic radix `len` in a `while` guard. Native (strutils, Nim
## 2.2.10): `toHex(x, len)` reads `x`, converts `len` to `Positive`
## (`RangeDefect` below 1) and renders; inside `a and b` the call runs only
## when `a` holds. The walker binds the operand and the `len`, raises and
## declines in that operand's own preamble, which the guard lowering runs
## under the operands before it (it declined `<name>_dynamic_len` before).
##
## (2) `nre`'s `contains(s, re"p")` and `isSome`/`isNone` of `find(s,
## re"p")` and `match(s, re"p")`. Native (lib/impure/nre.nim, Nim 2.2.10):
## `matchImpl` is one `pcre_exec` (with `PCRE_ANCHORED` for `match`) on the
## pattern `re` compiles with no flags and studies as std/re does, so a
## match or a miss is std/re's `contains` / `match`; where PCRE stops at one
## of its own limits nre raises `RegexInternalError` (std/re returns the
## code), so such a path declines. RFC-0016 HRV-73f: a `start`/`endpos`
## argument and a leading `(*NAME)` nre moves into a compile flag are read
## too (`tsymex_0016_hrv73f_parity`); `nd1` and `nd2` are exact.
##
## Each definite verdict is `pinFind` (native replay on c and cpp) with a
## reachable twin and a refuting twin.
import std/[unittest, strutils, options]
import std/nre
import nelli
import nelli/symex
import ./s8cu_helpers

# (1) a symbolic radix len in a while guard
proc g1(x: uint8, n: int) =
  var i = 0
  while i < 3 and toHex(x, n) == "FF": inc i
  if i == 3: symexTarget("hit")
proc g1d(x: uint8, n: int) =
  # below 1 the call raises `RangeDefect` (`g4`); above `maxRadixSymLen`
  # the path declines (`g6`)
  if n < 1 or n > 100: return
  var i = 0
  while i < 3 and toHex(x, n) == "1FF": inc i
  if i == 3: symexTarget("hit")
proc g2(x: uint8, n: int) =
  var i = 0
  while toHex(x, n).len == 4 and i < 2: inc i
  if i == 2 and x == 7: symexTarget("hit")
proc g2d(x: uint8, n: int) =
  # below 1 the call raises `RangeDefect` (`g4`); above `maxRadixSymLen`
  # the path declines (`g6`)
  if n < 1 or n > 100: return
  var i = 0
  while toHex(x, n).len == 4 and i < 2: inc i
  if i == 2 and n != 4: symexTarget("hit")
proc g3(x: int16, n: int) =
  var i = 0
  while i < 1 and toBin(x, n) == "1": inc i
  if i == 1: symexTarget("hit")
proc g3d(x: int16, n: int) =
  # below 1 the call raises `RangeDefect` (`g4`); above `maxRadixSymLen`
  # the path declines (`g6`)
  if n < 1 or n > 100: return
  var i = 0
  while i < 1 and toBin(x, n) == "1": inc i
  if i == 1 and (x and 1) == 0: symexTarget("hit")
proc g4(x: int16, n: int) =
  var i = 0
  while i < 2 and toOct(x, n).len == 3: inc i
proc g5(x: int16, n: int) =
  var i = 0
  while i < 0 and toOct(x, n).len == 3: inc i
proc g6(x: int64, n: int) =
  var i = 0
  while i < 1 and n > 300 and n < 400 and toHex(x, n).len == n: inc i
  if i == 1: symexTarget("hit")

# (2) nre
proc n1(s: string) =
  if s.len == 3 and s.find(re"b+").isSome and s[0] == 'a': symexTarget("hit")
proc n1d(s: string) =
  if s.len == 2 and s.find(re"b+").isSome and s[0] != 'b' and s[1] != 'b':
    symexTarget("hit")
proc n2(s: string) =
  if s.len == 2 and s.contains(re"ab*c"): symexTarget("hit")
proc n2d(s: string) =
  if s.len == 2 and s.contains(re"ab*c") and s != "ac": symexTarget("hit")
proc n3(s: string) =
  if s.len == 4 and s.match(re"a+b?").isSome and s[3] == 'x':
    symexTarget("hit")
proc n3d(s: string) =
  if s.match(re"a+b?").isSome and s.len > 0 and s[0] != 'a':
    symexTarget("hit")
proc n4(s: string) =
  if s.len == 1 and s.find(re"[0-9]").isNone and s[0] == 'x':
    symexTarget("hit")
proc n4d(s: string) =
  if s.len == 1 and s.find(re"[0-9]").isNone and s[0] == '5':
    symexTarget("hit")
proc n5d(s: string) =
  if s.len == 2 and s.match(re"ab").isNone and s == "ab": symexTarget("hit")
proc nd1(s: string) =
  if s.len == 2 and s.find(re"b", 1).isSome: symexTarget("hit")
proc nd2(s: string) =
  if s.len == 2 and s.contains(re"(*ANCHORED)b"): symexTarget("hit")
const a30 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
proc nd3(s: string) =
  # natively `RegexInternalError` (PCRE_ERROR_MATCHLIMIT, as the s8cf_limits
  # pins for std/re), never a miss: the model's miss is on a declined path
  if s == a30 and not s.contains(re"(a|a)*[bc]"): symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

suite "HRV-73e":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 705
  test "native: a radix len in a guard":
    proc loop(lim, n: int): int =
      while result < lim and toHex(255'u8, n) == "FF": inc result
    check loop(3, 2) == 3
    check loop(0, 0) == 0
    expect RangeDefect:
      discard loop(1, 0)
  test "a symbolic radix len in a while guard":
    sat(g1); unsat(g1d); sat(g2); unsat(g2d); sat(g3); unsat(g3d)
  test "the Positive check raises only where the call runs":
    check pinFind(g4, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(g5, tRaisedExn("RangeDefect")).status == sxUnsat
  test "native: nre reads as std/re's contains and match":
    check "abb".find(re"b+").isSome
    check "ab".contains(re"ab*c") == false
    check "ac".contains(re"ab*c")
    check "aaax".match(re"a+b?").isSome
    check "xa".match(re"a+b?").isNone
    check "x".find(re"[0-9]").isNone
    check "bb".contains(re"(*ANCHORED)a") == false
    expect RegexInternalError:
      discard a30.contains(re"(a|a)*[bc]")
  test "nre find, match and contains":
    sat(n1); unsat(n1d); sat(n2); unsat(n2d); sat(n3); unsat(n3d)
    sat(n4); unsat(n4d); unsat(n5d)
  test "nre declines by name":
    # RFC-0016 HRV-73f: a `start` and a leading `(*ANCHORED)` are exact.
    sat(nd1); sat(nd2)
    declined(nd3, seUnsupportedRegex)
  test "a guard len above the pad bound declines on its path":
    declined(g6, feUnsupportedOp)
