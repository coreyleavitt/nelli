## RFC-0016 HRV-73b: `toHex` / `toBin` / `toOct` read their operand as the
## native 64-bit value (strutils, probed on c and cpp): a signed operand is
## sign extended (`toBin`/`toOct` take a BiggestInt; `toHex` casts
## `BiggestInt(x)`), digit k is `(u shr (bits*k)) and mask`, and past the 64
## bits a `toBin`/`toOct` digit is '0' while a `toHex` digit of a negative
## signed operand is 'F'. So a signed operand read past its width, more than
## 64 digits and a symbolic `len` lower (walker 647); a symbolic `len` under
## 1 raises `RangeDefect` at its `Positive` conversion.
## Each definite verdict is `pinFind` (native replay on c and cpp) with a
## reachable twin and a refuting twin. Kept declined by name (HRV-73c):
## `parseFloat`; HRV-73d modelled `toHex(s: string)` (`d1` decides). HRV-73c made a symbolic `len` of
## another width exact (`d3`) and a pad byte refutable (`s6d`).
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

const ones64 = "00" & repeat('1', 64)

# (b) a signed operand read past its width
proc w1(x: int64) =
  if toOct(x, 22) == "1777777777777777777777": symexTarget("hit")
proc w1d(x: int64) =
  if toOct(x, 22) == "1777777777777777777777" and x != -1: symexTarget("hit")
proc w2(x: int8) =
  if toHex(x, 6) == "FFFFFE": symexTarget("hit")
proc w2d(x: int8) =
  if toHex(x, 6) == "FFFFFE" and x > -2: symexTarget("hit")
proc w3(x: int8) =
  if toBin(x, 12) == "111111111110": symexTarget("hit")
proc w3d(x: int8) =
  if toBin(x, 12) == "111111111110" and x != -2: symexTarget("hit")
proc w4(x: int16) =
  if toOct(x, 8) == "00077777": symexTarget("hit")
proc w4d(x: int16) =
  if toOct(x, 8) == "00077777" and x < 0: symexTarget("hit")
proc w5(x: int16) =
  if toHex(x, 8) == "FFFF8000": symexTarget("hit")
proc w5d(x: int16) =
  if toHex(x, 8) == "FFFF8000" and x != int16.low: symexTarget("hit")

# (c) more than 64 digits
proc c1(x: int64) =
  if toBin(x, 66) == ones64: symexTarget("hit")
proc c1d(x: int64) =
  if toBin(x, 66) == ones64 and x != -1: symexTarget("hit")
proc c2(x: int64) =
  if toHex(x, 20) == "FFFFFFFFFFFFFFFFFFF8": symexTarget("hit")
proc c2d(x: int64) =
  if toHex(x, 20) == "FFFFFFFFFFFFFFFFFFF8" and x >= 0: symexTarget("hit")
proc c3(x: uint64) =
  if toHex(x, 20) == "0000FFFFFFFFFFFFFFF0": symexTarget("hit")
proc c3d(x: uint64) =
  if toHex(x, 20) == "0000FFFFFFFFFFFFFFF0" and x != 0xFFFF_FFFF_FFFF_FFF0'u64:
    symexTarget("hit")
proc c4(x: int64) =
  if toOct(x, 25) == "0001777777777777777777770": symexTarget("hit")
proc c4d(x: int64) =
  if toOct(x, 25) == "0001777777777777777777770" and x > 0: symexTarget("hit")
proc c5(x: int64) =
  let s = toHex(x, 100)
  if s.len == 100 and s[0] == 'F' and s[99] == 'E': symexTarget("hit")
proc c5d(x: int64) =
  let s = toHex(x, 100)
  if s.len == 100 and s[0] == 'F' and x >= 0: symexTarget("hit")

# (a) a symbolic len (`1 <= n <= 100` keeps the `Positive` conversion's raise
# and the allocation bound off the path; `r1` pins that raise)
proc s1(x: uint8, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FF": symexTarget("hit")
proc s1d(x: uint8, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FF" and n != 2: symexTarget("hit")
proc s2(x: int32, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FFFFE": symexTarget("hit")
proc s2d(x: int32, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FFFFE" and n != 5: symexTarget("hit")
proc s3(x: int64, n: int) =
  if n >= 1 and n <= 100 and toOct(x, n) == "0001777777777777777777776": symexTarget("hit")
proc s3d(x: int64, n: int) =
  if n >= 1 and n <= 100 and toOct(x, n) == "0001777777777777777777776" and n < 25:
    symexTarget("hit")
proc s4(x: int64, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FFFFFFFFFFFFFFFFFF": symexTarget("hit")
proc s4d(x: int64, n: int) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FFFFFFFFFFFFFFFFFF" and x != -1: symexTarget("hit")
proc s5(x: int64, n: int) =
  if n >= 1 and n <= 100:
    let s = toHex(x, n)
    if s.len == n and n == 3 and s == "FFE": symexTarget("hit")
proc s5d(x: int64, n: int) =
  if n >= 1 and n <= 100:
    let s = toBin(x, n)
    if s.len != n: symexTarget("hit")
proc s6(x: int64, n: int) =
  if n >= 1 and n <= 100:
    let s = toBin(x, n)
    if n == 70 and s.len == 70 and s[6] == '1': symexTarget("hit")
proc s6d(x: int64, n: int) =
  if n >= 1 and n <= 100:
    let s = toBin(x, n)
    if n == 70 and s[5] == '1': symexTarget("hit")
proc r1(x: int64, n: int) =
  let s = toHex(x, n)
  if s.len == n: symexTarget("hit")
proc r1d(x: int64, n: int) =
  if n > -5 and n < 100:
    let s = toHex(x, n + 5)
    if s.len == n + 5: symexTarget("hit")

# declined by name
proc d1(s: string) =
  if toHex(s) == "41": symexTarget("hit")
proc d2(s: string) =
  if parseFloat(s) == 1.5: symexTarget("hit")
proc d3(x: uint8, n: int32) =
  if toHex(x, n) == "FF": symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

suite "HRV-73b: radix formats past the operand's width and length":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 647
  test "a signed operand read past its width":
    sat(w1); unsat(w1d); sat(w2); unsat(w2d); sat(w3); unsat(w3d)
    sat(w4); unsat(w4d); sat(w5); unsat(w5d)
  test "more than 64 digits":
    sat(c1); unsat(c1d); sat(c2); unsat(c2d); sat(c3); unsat(c3d)
    sat(c4); unsat(c4d); sat(c5); unsat(c5d)
  test "a symbolic len":
    sat(s1); unsat(s1d); sat(s2); unsat(s2d); sat(s3); unsat(s3d)
    sat(s4); unsat(s4d)
  test "a symbolic len: the length, and zeros past 64 bits":
    sat(s5); unsat(s5d); sat(s6)
    # HRV-73c: the refuting twin over a pad byte (`s[5]` of a symbolic
    # `n == 70`) was `sxUnknown` at walker 647; the pad is a pure term now.
    unsat(s6d)
  test "a symbolic len below 1 raises at its Positive conversion":
    check pinFind(r1, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(r1d, tRaisedExn("RangeDefect")).status == sxUnsat
  test "declined by name":
    # HRV-73d: `toHex(s: string)` is modelled (`tsymex_0016_hrv73d_tohex`).
    sat(d1)
    declined(d2, seUnsupportedStringOp)
    # HRV-73c: an `int32` len lowers like an `int` one.
    sat(d3)
