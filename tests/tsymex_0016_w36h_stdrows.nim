## RFC-0016 W-36h: the remainder of W-36g.
## (1) a slice bound that is a `var` local, a field or a call result (a
## bit-vector) crosses to the Int string/sequence index through the signed
## view `sbv2int`, which is the bound's value exactly (two's complement), as
## a `toOpenArray` view's bound already does (RFC-0005 S8bu); it declined.
## (2) `formatFloat` whose format or precision is a variable is the case
## split over its literal values (each the literal call's exact text); it
## declined.
## Every verdict is pinned natively (`pinFind`) with a refuting twin; what
## stays declined (W-36i) is pinned by name with its census kind.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36h: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 680

# ---- a slice bound that is a var, a field or a call ------------------------
# natively `s = "abcd"; s[2 .. 2] = "xy"` is `abxyd`
proc vb1(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 2:
    var k = a
    k += 1
    s[k .. k] = "xy"
    if s == "abxyd": symexTarget("hit")
proc vb1d(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 2:
    var k = a
    k += 1
    s[k .. k] = "xy"
    if s == "abxy": symexTarget("hit")
proc vb2(a: int) =
  var s = "abcd"
  if a >= -2 and a <= 2:
    let k = abs(a)
    s[k .. k] = "xy"
    if s == "abxyd" and a < 0: symexTarget("hit")
proc vb2d(a: int) =
  var s = "abcd"
  if a >= -2 and a <= 2:
    let k = abs(a)
    s[k .. k] = "xy"
    if s == "abcd": symexTarget("hit")

type Rng = object
  lo, hi: int

# natively `"abcdef"[1 .. 2] = "Z"` is `aZdef`
proc vb3(a: int) =
  var s = "abcdef"
  if a >= 0 and a <= 1:
    let r = Rng(lo: a, hi: a + 1)
    s[r.lo .. r.hi] = "Z"
    if s == "aZdef": symexTarget("hit")
proc vb3d(a: int) =
  var s = "abcdef"
  if a >= 0 and a <= 1:
    let r = Rng(lo: a, hi: a + 1)
    s[r.lo .. r.hi] = "Z"
    if s.len != 5: symexTarget("hit")
# a seq slice assignment with var bounds: `@[1,2,3,4][0 .. 2] = @[0]` is `@[0, 4]`
proc vb4(a: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and a <= 1:
    var lo = a
    var hi = lo
    hi += 2
    s[lo .. hi] = @[0]
    if s.len == 2 and s[1] == 4 and s[0] == 0: symexTarget("hit")
proc vb4d(a: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and a <= 1:
    var lo = a
    var hi = lo
    hi += 2
    s[lo .. hi] = @[0]
    if s.len != 2: symexTarget("hit")
# a slice read with a var bound: `"abcd"[2 .. 3]` is `cd`
proc vb5(a: int) =
  let s = "abcd"
  if a >= 0 and a <= 2:
    var k = a
    k += 1
    let t = s[k .. 3]
    if t == "cd": symexTarget("hit")
proc vb5d(a: int) =
  let s = "abcd"
  if a >= 0 and a <= 2:
    var k = a
    k += 1
    let t = s[k .. 3]
    if t == "bcd" and a != 0: symexTarget("hit")

suite "W-36h: a slice bound that is a var, a field or a call":
  test "a var local":
    check pinFind(vb1, tLabel("hit")).status == sxSat
    check pinFind(vb1d, tLabel("hit")).status == sxUnsat
  test "a call result":
    check pinFind(vb2, tLabel("hit")).status == sxSat
    check pinFind(vb2d, tLabel("hit")).status == sxUnsat
  test "a field":
    check pinFind(vb3, tLabel("hit")).status == sxSat
    check pinFind(vb3d, tLabel("hit")).status == sxUnsat
  test "a seq slice assignment with var bounds":
    check pinFind(vb4, tLabel("hit")).status == sxSat
    check pinFind(vb4d, tLabel("hit")).status == sxUnsat
  test "a slice read with a var bound":
    check pinFind(vb5, tLabel("hit")).status == sxSat
    check pinFind(vb5d, tLabel("hit")).status == sxUnsat

# ---- formatFloat with a variable format or precision --------------------------
# natively 0.5 is `0.50` at ffDecimal 2 and at ffDefault 2 (`%#.2g`),
# `5.00e-01` at ffScientific 2; `0`, `0.5`, `0.50`, `0.500` at ffDecimal 0..3
proc fm1(x: float; m: FloatFormatMode) =
  if x == 0.5 and m == ffDecimal and formatFloat(x, m, 2) == "0.50":
    symexTarget("hit")
proc fm2(x: float; m: FloatFormatMode) =
  if x == 0.5 and formatFloat(x, m, 2) == "5.00e-01":
    symexTarget("hit")
proc fm2d(x: float; m: FloatFormatMode) =
  if x == 0.5 and formatFloat(x, m, 2) == "0.5":
    symexTarget("hit")
proc fp1(x: float; p: range[-1..32]) =
  if x == 0.5 and p == 2 and formatFloat(x, ffDecimal, p) == "0.50":
    symexTarget("hit")
proc fp2(x: float; p: range[-1..32]) =
  if x == 0.5 and formatFloat(x, ffDecimal, p) == "0.500":
    symexTarget("hit")
proc fp2d(x: float; p: range[-1..32]) =
  if x == 0.5 and p >= 0 and p <= 3 and
     formatFloat(x, ffDecimal, p) == "0.5000":
    symexTarget("hit")

suite "W-36h: formatFloat with a variable format or precision":
  test "a variable format":
    check pinFind(fm1, tLabel("hit")).status == sxSat
    check pinFind(fm2, tLabel("hit")).status == sxSat
    check pinFind(fm2d, tLabel("hit")).status == sxUnsat
  test "a variable precision":
    check pinFind(fp1, tLabel("hit")).status == sxSat
    check pinFind(fp2, tLabel("hit")).status == sxSat
    check pinFind(fp2d, tLabel("hit")).status == sxUnsat

# ---- an out-of-range precision; what stays declined (W-36i), by name ------------
# an `int` precision past -1 .. 32 raises RangeDefect at the conversion to
# formatFloat's `range[-1..32]` parameter, natively and in the walk
proc fp3(x: float; p: int) =
  if x == 0.5 and p == 40 and formatFloat(x, ffDecimal, p).len == 42:
    symexTarget("hit")
# `isSorted` and `sort` over an unbounded symbolic length: a refutation needs
# every length, and the walked loop meets the unwind bound
proc us1(s: seq[int]) =
  if s.len >= 2 and isSorted(s) and s[0] > s[1]: symexTarget("hit")
proc us2(s: seq[int]) =
  var t = s
  t.sort()
  if t.len >= 2 and t[0] > t[1]: symexTarget("hit")

suite "W-36h: a raise, and declines by name (W-36i)":
  test "a precision outside -1 .. 32 raises at the conversion":
    check pinFind(fp3, tLabel("hit")).status == sxRaised
  test "isSorted and sort over an unbounded symbolic length":
    for f in [symexFind(us1, tLabel("hit")), symexFind(us2, tLabel("hit"))]:
      check not f.trusted
      check f.status == sxUnknown
      check f.errors.named(beBudgetExhausted)
