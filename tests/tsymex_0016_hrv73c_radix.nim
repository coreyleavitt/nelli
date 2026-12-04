## RFC-0016 HRV-73c: the remainder of HRV-73b.
##  (a) `toHex(s: string)` stayed declined here; HRV-73d models it (`h1`
##      is `sxSat` now, `tsymex_0016_hrv73d_tohex` has the twins).
##      Measured: an unrolled per-byte pure term (`ite(i < len(s), hi ++ lo,
##      "")`, 16 or 128 bytes, digits by `substr` of the hex alphabet or by
##      `fromCode`) decides the reachable twins `sxSat`, but every refuting
##      twin (`toHex(s) == "41" and s != "A"`) was `sxUnknown` after minutes,
##      and the 128-byte form hit the 900 s kill.
##  (b) a symbolic radix `len` typed `int32`/`int16`/`uint32` is widened to
##      `int` and lowers like an `int` one; the `Positive` conversion raises
##      `RangeDefect` below 1.
##  (c) the pad of a symbolic `len` is a pure term (a `substr` of a 256-byte
##      constant run), not a fresh string tied by path facts (INT-144), so a
##      pad byte refutes: `toBin(x, n)[5] == '1'` under `n == 70` was
##      `sxUnknown`, it is `sxUnsat` now. A symbolic `len` above 272
##      (`maxRadixSymLen`) declines on its path (`d6`): a 4096-byte run made
##      `n1d` and `p2` run past 900 s.
## Each definite verdict is `pinFind` (native replay on c and cpp) with a
## reachable twin and a refuting twin. Kept declined by name (HRV-73d):
## `parseFloat`, `nre`, and a symbolic `len` in a short-circuit guard.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

# (a) toHex(s): declined at HRV-73c (an unrolled per-byte pure term
# decided the sat twins only); modelled by HRV-73d
proc h1(s: string) =
  if toHex(s) == "41": symexTarget("hit")

# (b) a symbolic len of another width
proc n1(x: uint8, n: int32) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FF": symexTarget("hit")
proc n1d(x: uint8, n: int32) =
  if n >= 1 and n <= 100 and toHex(x, n) == "FF" and n != 2: symexTarget("hit")
proc n2(x: int16, n: int16) =
  if n >= 1 and n <= 100 and toBin(x, n) == "1111111111111110": symexTarget("hit")
proc n2d(x: int16, n: int16) =
  if n >= 1 and n <= 100 and toBin(x, n) == "1111111111111110" and n < 16:
    symexTarget("hit")
proc n3(x: int64, n: uint32) =
  if n >= 1 and n <= 100 and toOct(x, n) == "0001777777777777777777776": symexTarget("hit")
proc n3d(x: int64, n: uint32) =
  if n >= 1 and n <= 100 and toOct(x, n) == "0001777777777777777777776" and n < 25:
    symexTarget("hit")
proc n4(x: int64, n: int32) =
  let s = toHex(x, n)
  if s.len == n: symexTarget("hit")
proc n4r(x: int64, n: int32) =
  if n > 0 and n < 100:
    let s = toHex(x, n)
    if s.len != n: symexTarget("hit")
proc r1(x: int64, n: int32) =
  let s = toHex(x, n)
  if s.len == n: symexTarget("hit")
proc r2(x: int64, n: uint32) =
  let s = toBin(x, n)
  if s.len > 0: symexTarget("hit")
proc r1d(x: int64, n: int32) =
  if n > -5 and n < 100:
    let s = toHex(x, n + 5)
    if s.len == n + 5: symexTarget("hit")

# (c) a pad byte, pure
proc p1(x: int64, n: int) =
  if n >= 1 and n <= 100:
    let s = toBin(x, n)
    if n == 70 and s[5] == '1': symexTarget("hit")
proc p2(x: int64, n: int) =
  if n >= 1 and n <= 100 and x < 0 and n == 30 and toHex(x, n)[2] == 'F':
    symexTarget("hit")
proc p2d(x: int64, n: int) =
  if n >= 1 and n <= 100 and x < 0 and n == 30 and toHex(x, n)[2] == '0':
    symexTarget("hit")
proc p3(x: int64, n: int) =
  if n >= 1 and n <= 100 and x >= 0 and n == 30 and toHex(x, n)[2] == '0':
    symexTarget("hit")
proc p3d(x: int64, n: int) =
  if n >= 1 and n <= 100 and x >= 0 and n == 30 and toHex(x, n)[2] == 'F':
    symexTarget("hit")
proc p4(x: int64) =
  if toBin(x, 4000)[10] == '0' and toBin(x, 4000).len == 4000: symexTarget("hit")
proc p4d(x: int64) =
  if toBin(x, 4000)[10] == '1': symexTarget("hit")

# declined by name
proc d2(s: string) =
  if parseFloat(s) == 1.5: symexTarget("hit")
proc d4(x: int64) =
  if toHex(x, 5000).len == 5000: symexTarget("hit")
proc d6(x: int64, n: int) =
  if n > 300 and n < 400 and toHex(x, n).len == n: symexTarget("hit")
proc d5(x: uint8, n: int) =
  var i = 0
  while i < 3 and toHex(x, n) == "FF": inc i
  if i == 3: symexTarget("hit")
proc d5d(x: uint8, n: int) =
  # bounded to 1..100: below 1 natively raises, above 272 declines
  if n >= 1 and n <= 100:
    var i = 0
    while i < 3 and toHex(x, n) == "FG": inc i
    if i == 3: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declined(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(k)

suite "HRV-73c: toHex of a string, other-width radix lens, a pure pad":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 660
  test "native semantics of toHex(s)":
    check toHex("A") == "41"
    check toHex("\0\255") == "00FF"
    check toHex("") == ""
    check toHex("\x7F\x80") == "7F80"
  test "a symbolic len of another width":
    sat(n1); unsat(n1d); sat(n2); unsat(n2d); sat(n3); unsat(n3d)
    sat(n4); unsat(n4r)
  test "a symbolic len of another width below 1 raises":
    check pinFind(r1, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(r2, tRaisedExn("RangeDefect")).status == sxRaised
    check pinFind(r1d, tRaisedExn("RangeDefect")).status == sxUnsat
  test "toHex(s) decides (HRV-73d)":
    # HRV-73d: a fold registered as the source's hex rendering
    # (`tsymex_0016_hrv73d_tohex`); declined `seUnsupportedStringOp` before.
    check pinFind(h1, tLabel("hit")).status == sxSat
  test "a pad byte is refuted":
    unsat(p1); sat(p2); unsat(p2d); sat(p3); unsat(p3d); sat(p4); unsat(p4d)
  test "a symbolic len in a while guard decides (HRV-73e)":
    # HRV-73e: the radix arm binds its operand and len in the guard's own
    # preamble (`tsymex_0016_hrv73e_parity` g1-g5); declined before.
    sat(d5); unsat(d5d)
  test "declined by name":
    declined(d2, seUnsupportedStringOp)
    # RFC-0016 HRV-73f: a literal len up to `maxRadixLen` (16400) is exact.
    sat(d4)
    # a symbolic len above `maxRadixSymLen` (272) declines on its path
    declined(d6, feUnsupportedOp)
