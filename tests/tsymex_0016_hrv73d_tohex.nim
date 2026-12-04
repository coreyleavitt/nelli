## RFC-0016 HRV-73d: `toHex(s: string)` is exact.
##
## Native (strutils, Nim 2.2.10): `result = newString(s.len * 2)`, byte `i`
## of `s` written as `HexChars[n shr 4]` at `2i` and `HexChars[n and 0xF]`
## at `2i + 1`, `HexChars = "0123456789ABCDEF"`.
##
## Model: the value is `seq.foldl` over `s` of `acc ++ hex(c shr 4) ++
## hex(c and 15)` (an exact definition, a pure term), registered as `s`'s
## hex rendering, so the questions a refutation turns on are decided
## without unfolding the fold: its length is `2 * len(s)`, its byte `i` is
## the hex digit of a nibble of `s[i div 2]` (a bit-vector formula, any `i`),
## its equality with a literal is `s` equal to the literal's decoding (false
## for an odd length or a byte outside `0-9A-F`), and two renderings are
## equal when their sources are. Measured on Z3 alone (scratchpad probes):
## the fold with only the length fact decided `toHex(s) == "41" and s !=
## "A"` (unsat, 0.1 s) but left a byte refutation `toHex(s)[1] == 'G'` and
## a prefix refutation `unknown` at 20 s; an unrolled per-byte term was
## `unknown` on all of them (HRV-73c measured the same).
##
## Each definite verdict is `pinFind` (native replay on c and cpp) with a
## reachable twin and a refuting twin.
##
## Kept declined by name: `parseFloat`, a radix `len` above the pad bounds
## (HRV-73f). `nre`'s calls and a symbolic radix `len` in a `while` guard
## are exact since HRV-73e (`d2`-`d4`).
import std/[unittest, strutils, options]
import std/nre
import nelli
import nelli/symex
import ./s8cu_helpers

# equality with a literal
proc x1(s: string) =
  if toHex(s) == "41": symexTarget("hit")
proc x1d(s: string) =
  if toHex(s) == "41" and s != "A": symexTarget("hit")
proc x2(s: string) =
  if toHex(s) == "00FF": symexTarget("hit")
proc x2d(s: string) =
  if toHex(s) == "00FF" and s[1] != '\255': symexTarget("hit")
proc x3(s: string) =
  if toHex(s) != "41" and s.len == 1: symexTarget("hit")
proc x3d(s: string) =
  if toHex(s) != "41" and s == "A": symexTarget("hit")
# no byte string renders as an odd length or a lower-case digit
proc x4d(s: string) =
  if toHex(s) == "414": symexTarget("hit")
proc x5d(s: string) =
  if toHex(s) == "4a": symexTarget("hit")
# the length
proc l1(s: string) =
  if toHex(s).len == 6: symexTarget("hit")
proc l1d(s: string) =
  if toHex(s).len == 6 and s.len != 3: symexTarget("hit")
proc l2d(s: string) =
  if toHex(s).len == 5: symexTarget("hit")
# a byte, at a literal index and a symbolic one
proc b1(s: string) =
  if s.len >= 3 and toHex(s)[5] == 'C': symexTarget("hit")
proc b1d(s: string) =
  if s.len >= 3 and toHex(s)[5] == 'G': symexTarget("hit")
proc b2(s: string) =
  if s.len >= 1 and s[0] == 'A' and toHex(s)[0] == '4': symexTarget("hit")
proc b2d(s: string) =
  if s.len >= 1 and s[0] == 'A' and toHex(s)[0] != '4': symexTarget("hit")
proc b3(s: string; i: int) =
  if s.len < 4 and i >= 0 and i < 2 * s.len and toHex(s)[i] == 'E':
    symexTarget("hit")
proc b3d(s: string; i: int) =
  if s.len < 4 and i >= 0 and i < 2 * s.len and toHex(s)[i] == 'e':
    symexTarget("hit")
proc b4(s: string) =
  let h = toHex(s)
  if h.len == 4 and h[2] == 'F' and h[3] == 'F': symexTarget("hit")
proc b4d(s: string) =
  let h = toHex(s)
  if h.len == 4 and h[2] == 'F' and h[3] == 'F' and s[1] != '\255':
    symexTarget("hit")
# an index past the end raises
proc r1(s: string) =
  if s.len == 1:
    let c = toHex(s)[2]
    if c == '0': symexTarget("hit")
# two renderings
proc t1(a, b: string) =
  if toHex(a) == toHex(b) and a.len == 2: symexTarget("hit")
proc t1d(a, b: string) =
  if toHex(a) == toHex(b) and a != b: symexTarget("hit")
# in a concatenation and a search (the fold, its length asserted where reached)
proc c1(s: string) =
  if "0x" & toHex(s) == "0x7F80": symexTarget("hit")
proc c1d(s: string) =
  if "0x" & toHex(s) == "0x7F80" and s != "\x7F\x80": symexTarget("hit")
proc c2(s: string) =
  if toHex(s).contains("FF00"): symexTarget("hit")

# declined by name (HRV-73e)
proc d1(s: string) =
  if parseFloat(s) == 1.5: symexTarget("hit")
proc d2(s: string) =
  if s.len == 3 and s.find(re"b+").isSome and s[0] == 'a': symexTarget("hit")
proc d3(s: string) =
  if s.len == 2 and s.contains(re"ab*c"): symexTarget("hit")
proc d4(x: uint8, n: int) =
  var i = 0
  while i < 3 and toHex(x, n) == "FF": inc i
  if i == 3: symexTarget("hit")
proc d5(x: int64) =
  if toHex(x, 5000).len == 5000: symexTarget("hit")
proc d6(x: int64, n: int) =
  if n > 300 and n < 400 and toHex(x, n).len == n: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

suite "HRV-73d: toHex of a byte string":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 689
  test "native semantics of toHex(s)":
    check toHex("A") == "41"
    check toHex("\0\255") == "00FF"
    check toHex("") == ""
    check toHex("\x7F\x80") == "7F80"
    check toHex("\xAB\xCD\xEF").len == 6
  test "equality with a literal":
    sat(x1); unsat(x1d); sat(x2); unsat(x2d); sat(x3); unsat(x3d)
    unsat(x4d); unsat(x5d)
  test "the length":
    sat(l1); unsat(l1d); unsat(l2d)
  test "a byte":
    sat(b1); unsat(b1d); sat(b2); unsat(b2d); sat(b3); unsat(b3d)
    sat(b4); unsat(b4d)
  test "an index past the end raises":
    check pinFind(r1, tRaisedExn("IndexDefect")).status == sxRaised
  test "two renderings":
    sat(t1); unsat(t1d)
  test "a concatenation and a search":
    sat(c1); unsat(c1d); sat(c2)
  test "declined by name (HRV-73e)":
    declined(d1, seUnsupportedStringOp)
    # RFC-0016 HRV-73e: the `nre` calls and a guard radix len are exact
    # (`tsymex_0016_hrv73e_parity`).
    sat(d2); sat(d3); sat(d4)
    # RFC-0016 HRV-73f: a literal len up to `maxRadixLen` (16400) is exact
    # (`tsymex_0016_hrv73f_parity`); a symbolic one above `maxRadixSymLen`
    # still declines on its path.
    sat(d5)
    declined(d6, feUnsupportedOp)
