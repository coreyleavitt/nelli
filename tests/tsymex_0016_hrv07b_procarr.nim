## RFC-0016 HRV-07b: what HRV-07 left declined. A symbolic index into a
## literal array or seq of top-level routines (`fs[i](n)`), unrolled at parse
## time into an `if` over the literal indices whose out-of-range arm raises
## `IndexDefect`; a multi-case object constructor with a symbolic
## discriminator, forked per tag across the cartesian product of its `case`
## parts under `maxVariantConstructorForks`. Each exact shape is `pinFind`ed
## (native replay on c and cpp) with a sat twin and a refuting twin; the shapes
## that stay declined are pinned by their named kind.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv07b_procarr")

type
  K = enum kA, kB, kC
  E2 = enum e0, e1
  Big = enum b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29
  MV = object
    case k: K
    of kA: a: int
    of kB: b: int
    of kC: discard
    case j: K
    of kA: c: int
    of kB: d: int
    of kC: discard
  MP = object
    ## a plain field beside two `case` parts
    n: int
    case k: bool
    of true: x: int
    of false: y: int
    case j: bool
    of true: p: int
    of false: q: int
  ME = object
    ## an `else` arm covers `kB` and `kC` on the second axis
    case k: K
    of kA: a: int
    of kB, kC: b: int
    case j: K
    of kA: c: int
    else: d: int
  MBig = object
    ## 30 x 3 tags: over the budget
    case k: Big
    of b0: a: int
    else: b: int
    case j: K
    of kA: c: int
    of kB: d: int
    of kC: discard
  MQ = object
    ## two symbolic axes of two tags each: 4 forks, within the budget
    case k: E2
    of e0: a: int
    of e1: b: int
    case j: E2
    of e0: c: int
    of e1: d: int
  M3 = object
    case k: K
    of kA: a: int
    of kB: b: int
    of kC: discard
    case j: K
    of kA: c: int
    of kB: d: int
    of kC: discard

proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc f2(x: int): int = x - 3

var gHit = 0
proc s0() = gHit = 1
proc s1() = gHit = 2

# 1. an array of proc values, symbolic index
proc a1(i, n: int) =
  let fs = [f0, f1, f2]
  if i >= 0 and i < 3 and fs[i](n) == 10: symexTarget("hit")
proc a1d(i, n: int) =
  let fs = [f0, f1, f2]
  if n > -100 and n < 100 and i >= 0 and i < 3 and fs[i](n) == 10 and
     i == 5: symexTarget("hit")
proc a1e(i, n: int) =
  ## the arm picks the routine: f2 gives 10 only for n == 13
  let fs = [f0, f1, f2]
  if i >= 0 and i < 3 and fs[i](n) == 10 and i == 2 and n == 13:
    symexTarget("hit")
proc a1f(i, n: int) =
  let fs = [f0, f1, f2]
  if n > -100 and n < 100 and i >= 0 and i < 3 and fs[i](n) == 10 and
     i == 2 and n == 12:
    symexTarget("hit")
proc a2(i, n: int) =
  ## unguarded: an out-of-range index raises IndexDefect, as native does
  let fs = [f0, f1, f2]
  if n > -100 and n < 100 and fs[i](n) == 10 and i == 5: symexTarget("hit")
proc a2s(i, n: int) =
  let fs = [f0, f1, f2]
  if n > -100 and n < 100 and fs[i](n) == 10: symexTarget("hit")
proc a2c(i, n: int) =
  let fs = [f0, f1, f2]
  if n < -100 or n > 100: return
  try:
    discard fs[i](n)
  except IndexDefect:
    if i == 7: symexTarget("hit")
proc a2cd(i, n: int) =
  let fs = [f0, f1, f2]
  if n < -100 or n > 100: return
  try:
    discard fs[i](n)
  except IndexDefect:
    if i == 1: symexTarget("hit")
proc a2n(i, n: int) =
  ## a negative index raises too
  let fs = [f0, f1, f2]
  if n < -100 or n > 100: return
  try:
    discard fs[i](n)
  except IndexDefect:
    if i == -1: symexTarget("hit")

# 2. a seq of proc values
proc q1(i, n: int) =
  let fs = @[f0, f1, f2]
  if i >= 0 and i < 3 and fs[i](n) == 10: symexTarget("hit")
proc q1d(i, n: int) =
  let fs = @[f0, f1, f2]
  if n > -100 and n < 100 and i >= 0 and i < 3 and fs[i](n) == 10 and
     i == 5: symexTarget("hit")
proc q2(i, n: int) =
  let fs = @[f0, f1]
  if n < -100 or n > 100: return
  try:
    discard fs[i](n)
  except IndexDefect:
    if i == 2: symexTarget("hit")
proc q2d(i, n: int) =
  let fs = @[f0, f1]
  if n < -100 or n > 100: return
  try:
    discard fs[i](n)
  except IndexDefect:
    if i == 1: symexTarget("hit")
proc q3(i: int) =
  ## a seq resized by `add` (exact since HRV-07e)
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and fs[i](1) == 2: symexTarget("hit")
proc q3d(i: int) =
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and fs[i](1) == 2 and i == 2: symexTarget("hit")
proc q4(i: int) =
  ## a seq resized by `setLen` (exact since HRV-07f)
  var fs = @[f0, f1]
  fs.setLen(1)
  if i >= 0 and i < 1 and fs[i](1) == 2: symexTarget("hit")
proc q4d(i: int) =
  var fs = @[f0, f1]
  fs.setLen(1)
  if i >= 0 and i < fs.len and fs[i](1) == 2 and i != 0: symexTarget("hit")

# the statement form, through a global
proc t1(i: int) =
  gHit = 0
  let ss = [s0, s1]
  if i >= 0 and i < 2:
    ss[i]()
    if gHit == 2: symexTarget("hit")
proc t1d(i: int) =
  gHit = 0
  let ss = [s0, s1]
  if i >= 0 and i < 2:
    ss[i]()
    if gHit == 2 and i == 0: symexTarget("hit")

# 3. a multi-case constructor with a symbolic discriminator
proc m1(k: K) =
  var v = M3(k: k, j: kC)
  if v.k == kC and v.j == kC: symexTarget("hit")
proc m1d(k: K) =
  var v = M3(k: k, j: kC)
  if v.k == kC and v.j == kA: symexTarget("hit")
proc m2(k, j: E2) =
  var v = MQ(k: k, j: j)
  if v.k == e1 and v.j == e0: symexTarget("hit")
proc m2d(k, j: E2) =
  var v = MQ(k: k, j: j)
  if v.k == e1 and v.j == e0 and k == e0: symexTarget("hit")
proc m2e(k, j: E2) =
  var v = MQ(k: k, j: j)
  if v.k == e1 and v.j == e0 and k != e0: symexTarget("hit")
proc m3(n: int) =
  let k = if n > 0: kA else: kB
  var v = M3(k: k, j: kA)
  if v.k == kB and v.j == kA and n < 0: symexTarget("hit")
proc m3d(n: int) =
  let k = if n > 0: kA else: kB
  var v = M3(k: k, j: kA)
  if v.k == kB and n > 0: symexTarget("hit")
proc m4(b, c: bool) =
  var v = MP(n: 3, k: b, j: c)
  if v.k and not v.j and v.n == 3: symexTarget("hit")
proc m4d(b, c: bool) =
  var v = MP(n: 3, k: b, j: c)
  if v.k and not v.j and v.n == 4: symexTarget("hit")
proc m4e(b, c: bool) =
  var v = MP(n: 3, k: b, j: c)
  if v.k and not v.j and not b: symexTarget("hit")
proc m5(j: K) =
  var v = ME(k: kC, j: j)
  if v.k == kC and v.j == kC: symexTarget("hit")
proc m5d(j: K) =
  var v = ME(k: kC, j: j)
  if v.k == kC and v.j == kC and j == kA: symexTarget("hit")
proc m8(k, j: K) =
  ## 3 x 3 tags: over the budget, one value since HRV-07c
  var v = M3(k: k, j: j)
  if v.k == kB and v.j == kA: symexTarget("hit")
proc m6(k: K) =
  ## the arm fields of a literal axis are read back
  var v = M3(k: k, j: kC)
  if v.k == kA and v.a == 0: symexTarget("hit")
proc m7(k: Big) =
  ## 30 tags on one axis: over the fork budget, one value since HRV-07c
  var v = MBig(k: k, j: kC)
  if v.k == b20: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template raised(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxRaised

suite "HRV-07b: a symbolic index into an array of routines":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 607

  test "an array, symbolic index (was feUnsupportedOp)":
    sat(a1); unsat(a1d); sat(a1e); unsat(a1f)

  test "an out-of-range index raises IndexDefect (sxRaised against native)":
    raised(a2)
    sat(a2s)
    sat(a2c); unsat(a2cd); sat(a2n)

  test "a seq literal, never resized (was ceUnsupportedHof)":
    sat(q1); unsat(q1d); sat(q2); unsat(q2d)

  test "a seq resized by add (HRV-07e) or by setLen (HRV-07f) is exact":
    sat(q3); unsat(q3d)
    sat(q4); unsat(q4d)

  test "a void call through the array":
    sat(t1); unsat(t1d)

suite "HRV-07b: a multi-case constructor with a symbolic discriminator":
  test "one symbolic axis, one literal":
    sat(m1); unsat(m1d); sat(m6)

  test "two symbolic axes":
    sat(m2); unsat(m2d); sat(m2e)

  test "a discriminator selected by an if-expression":
    sat(m3); unsat(m3d)

  test "bool axes with a plain field":
    sat(m4); unsat(m4d); unsat(m4e)

  test "an else-covered axis":
    sat(m5); unsat(m5d)

  test "past the fork budget is one value (HRV-07c; twins in hrv07c_variant)":
    sat(m7)
    sat(m8)
