## RFC-0016 W-36g: the remainder of W-36f that fits.
## (1) a string `cmp` comparator handed to `isSorted` is read by its sign
## (the walked `cmp(..) * order > 0`), as `sort`/`sorted` already read it.
## (2) a slice-assignment bound that is a local `let`/`var` whose
## initialiser is arithmetic over entry `int` params is promoted to an Int
## by following its definition (ADR-0027's lift, W-36e's shape widened).
## Every verdict is pinned natively (`pinFind`) with a refuting twin; what
## stays declined is pinned by name with its census kind.
import std/[unittest, strutils, algorithm]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-36g: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 702

# ---- isSorted with a string comparator -------------------------------------
# natively `isSorted(@["a", "b", "c"], cmp)` is true, with "d" in the middle
# false; Descending with `cmp(q, p)` flips both
proc is1(x: string) =
  if isSorted(@["a", x, "c"], proc (p, q: string): int = cmp(p, q)) and
     x.len == 1: symexTarget("hit")
proc is1d(x: string) =
  if isSorted(@["a", x, "c"], proc (p, q: string): int = cmp(p, q)) and
     x == "d": symexTarget("hit")
proc is2(x: string) =
  if isSorted(@["c", x, "a"], proc (p, q: string): int = cmp(q, p)) and
     x.len == 1: symexTarget("hit")
proc is2d(x: string) =
  if isSorted(@["c", x, "a"], proc (p, q: string): int = cmp(q, p)) and
     x == "d": symexTarget("hit")
proc is3(x: string) =
  if isSorted(@["c", x, "a"], proc (p, q: string): int = cmp(p, q),
              Descending) and x.len == 1: symexTarget("hit")
proc is3d(x: string) =
  if isSorted(@["a", x, "c"], proc (p, q: string): int = cmp(p, q),
              Descending) and x.len == 1: symexTarget("hit")

suite "W-36g: isSorted with a string comparator":
  test "ascending, flipped comparator, Descending":
    check pinFind(is1, tLabel("hit")).status == sxSat
    check pinFind(is1d, tLabel("hit")).status == sxUnsat
    check pinFind(is2, tLabel("hit")).status == sxSat
    check pinFind(is2d, tLabel("hit")).status == sxUnsat
    check pinFind(is3, tLabel("hit")).status == sxSat
    check pinFind(is3d, tLabel("hit")).status == sxUnsat

# ---- a slice-assignment bound that is a local over entry params -------------
# natively `s = "abcd"; s[2 .. 2] = "xy"` is `abxyd`; `s[k .. k + 1] = "z"`
# with k = 1 is `azd`
proc sb1(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 2:
    let k = a + 1
    s[k .. k] = "xy"
    if s == "abxyd": symexTarget("hit")
proc sb1d(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 2:
    let k = a + 1
    s[k .. k] = "xy"
    if s == "abxy": symexTarget("hit")
proc sb2(a, b: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and b >= 0 and a <= 1 and b <= 1:
    let lo = a + b
    let hi = lo + 1
    s[lo .. hi] = @[0]
    if s.len == 3 and s[2] == 4 and a == 1: symexTarget("hit")
proc sb2d(a, b: int) =
  var s = @[1, 2, 3, 4]
  if a >= 0 and b >= 0 and a <= 1 and b <= 1:
    let lo = a + b
    let hi = lo + 1
    s[lo .. hi] = @[0]
    if s.len != 3: symexTarget("hit")
# a local chained through a local, with a literal and a product
proc sb3(a: int) =
  var s = "abcdef"
  if a >= 0 and a <= 1:
    let k = 2 * a
    let m = k + 1
    s[k .. m] = "Z"
    if s == "Zcdef" and a == 0: symexTarget("hit")
proc sb3d(a: int) =
  var s = "abcdef"
  if a >= 0 and a <= 1:
    let k = 2 * a
    let m = k + 1
    s[k .. m] = "Z"
    if s == "abcdef": symexTarget("hit")

suite "W-36g: a slice bound that is a local over entry params":
  test "exact":
    check pinFind(sb1, tLabel("hit")).status == sxSat
    check pinFind(sb1d, tLabel("hit")).status == sxUnsat
    check pinFind(sb2, tLabel("hit")).status == sxSat
    check pinFind(sb2d, tLabel("hit")).status == sxUnsat
    check pinFind(sb3, tLabel("hit")).status == sxSat
    check pinFind(sb3d, tLabel("hit")).status == sxUnsat

# ---- what stays declined: a bound that is not a `let` over entry params -------
proc sd1(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 2:
    var k = a
    k += 1
    s[k .. k] = "xy"
    if s == "abxyd": symexTarget("hit")
proc sd2(a: int) =
  var s = "abcd"
  if a >= 0 and a <= 2:
    let k = abs(a)
    s[k .. k] = "xy"
    if s == "abxyd": symexTarget("hit")

suite "W-36g: declines by name":
  test "a var local and a call result as a slice bound":
    # a run-tainting seUnsupportedStringOp (k9c census names the kind)
    for f in [symexFind(sd1, tLabel("hit")), symexFind(sd2, tLabel("hit"))]:
      check not f.trusted
      check f.status == sxUnknown
      var found = false
      for e in f.errors:
        if e.kind == seUnsupportedStringOp and taintsRun(e) and
           "slice bound lowered" in e.msg: found = true
      check found
