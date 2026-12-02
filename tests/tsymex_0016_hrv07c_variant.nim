## RFC-0016 HRV-07c: what HRV-07b left declined. A variant constructor whose
## symbolic discriminator's tag set (or, for a multi-case object, the product
## of its parts' tag sets) exceeds `maxVariantConstructorForks` is built as
## ONE value: the discriminator stays symbolic and every arm carries the
## fields it would have as the active arm, so no tag is enumerated and nothing
## forks. The same build takes a multi-case object whose `case` part nests
## another. Each exact shape is `pinFind`ed (native replay on c and cpp) with
## a sat twin and a refuting twin.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv07c_variant")

type
  K = enum kA, kB, kC
  Big = enum b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29
  VBig = object
    ## one `case` part, 30 tags, an `else` arm
    n: int
    case k: Big
    of b0: a: int
    else: b: int
  M3 = object
    ## 3 x 3 tags: past the fork budget
    case k: K
    of kA: a: int
    of kB: b: int
    of kC: discard
    case j: K
    of kA: c: int
    of kB: d: int
    of kC: discard
  MBig = object
    ## 30 x 3 tags
    case k: Big
    of b0: a: int
    else: b: int
    case j: K
    of kA: c: int
    of kB: d: int
    of kC: discard
  AxA = enum aX, aY
  AxB = enum bP, bQ
  MN = object
    ## the second `case` part nests a third
    case axis1: AxA
    of aX: a1: int
    of aY: a2: int
    case axis2: AxB
    of bP:
      case inner: AxA
      of aX: c1: int
      of aY: c2: int
    of bQ: b2: int

# 1. one `case` part past the fork budget (was beBudgetExhaustedUnmodelled)
proc v1(k: Big) =
  var v = VBig(k: k, n: 4)
  if v.k == b20 and v.n == 4: symexTarget("hit")
proc v1d(k: Big) =
  var v = VBig(k: k, n: 4)
  if v.k == b20 and k != b20: symexTarget("hit")
proc v2(k: Big) =
  ## an `else`-arm field is its zero
  var v = VBig(k: k, n: 4)
  if k == b25 and v.b == 0: symexTarget("hit")
proc v2d(k: Big) =
  var v = VBig(k: k, n: 4)
  if k == b25 and v.b != 0: symexTarget("hit")
proc v3(k: Big) =
  ## a field of an arm the discriminator does not select is FieldDefect
  var v = VBig(k: k, n: 4)
  try:
    if v.b == 0: discard
  except FieldDefect:
    if k == b0: symexTarget("hit")
proc v3d(k: Big) =
  var v = VBig(k: k, n: 4)
  try:
    if v.b == 0: discard
  except FieldDefect:
    if k == b5: symexTarget("hit")

# 2. a multi-case constructor past the fork budget
proc m8(k, j: K) =
  var v = M3(k: k, j: j)
  if v.k == kB and v.j == kA: symexTarget("hit")
proc m8d(k, j: K) =
  var v = M3(k: k, j: j)
  if v.k == kB and v.j == kA and j != kA: symexTarget("hit")
proc m8f(k, j: K) =
  var v = M3(k: k, j: j)
  if v.k == kB and v.j == kC and v.b == 0: symexTarget("hit")
proc m8fd(k, j: K) =
  var v = M3(k: k, j: j)
  if v.k == kB and v.j == kC and v.b != 0: symexTarget("hit")
proc m7(k: Big) =
  var v = MBig(k: k, j: kC)
  if v.k == b20 and v.j == kC: symexTarget("hit")
proc m7d(k: Big) =
  var v = MBig(k: k, j: kC)
  if v.k == b20 and k == b3: symexTarget("hit")
proc m9(k, j: K; x: int) =
  ## an arm field named under a `case` that proves its branch
  case k
  of kA:
    var v = M3(k: k, a: x, j: j)
    if v.a == 7 and v.j == kC: symexTarget("hit")
  else: discard
proc m9d(k, j: K; x: int) =
  case k
  of kA:
    var v = M3(k: k, a: x, j: j)
    if v.a == 7 and x != 7: symexTarget("hit")
  else: discard

# 3. a nested `case` part with a symbolic discriminator (was
# feUnsupportedExprKind)
proc n1(k: AxA; x: int) =
  let t = MN(axis1: k, axis2: bQ, b2: x)
  if t.b2 == 42 and t.axis1 == aY: symexTarget("hit")
proc n1d(k: AxA; x: int) =
  let t = MN(axis1: k, axis2: bQ, b2: x)
  if t.b2 == 42 and (x != 42 or t.axis1 != k): symexTarget("hit")
proc n2(k, m: AxA) =
  ## the nested discriminator symbolic too
  let t = MN(axis1: k, axis2: bP, inner: m)
  if t.inner == aY and t.c2 == 0: symexTarget("hit")
proc n2d(k, m: AxA) =
  let t = MN(axis1: k, axis2: bP, inner: m)
  if t.inner == aY and m == aX: symexTarget("hit")
proc n3(k: AxA) =
  ## an unnamed nested discriminator is its zero
  let t = MN(axis1: k, axis2: bP)
  if t.inner == aX and t.c1 == 0: symexTarget("hit")
proc n3d(k: AxA) =
  let t = MN(axis1: k, axis2: bP)
  if t.inner == aY: symexTarget("hit")
proc n4(k: AxA; b: AxB) =
  ## both top parts symbolic over a nested one
  let t = MN(axis1: k, axis2: b)
  if t.axis2 == bP and t.inner == aX and t.axis1 == aY: symexTarget("hit")
proc n4d(k: AxA; b: AxB) =
  let t = MN(axis1: k, axis2: b)
  if t.axis2 == bP and b == bQ: symexTarget("hit")

# 4. a call through an array of routines the HRV-07b unroll did not take
proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc f2(x: int): int = x - 3
proc fz(x: int): int = 100

proc p1(i, n: int) =
  ## an array indexed from 2
  let fs: array[2..4, proc (x: int): int {.nimcall.}] = [f0, f1, f2]
  if n > -100 and n < 100 and i >= 2 and i <= 4 and fs[i](n) == 10 and
     i == 4: symexTarget("hit")
proc p1d(i, n: int) =
  let fs: array[2..4, proc (x: int): int {.nimcall.}] = [f0, f1, f2]
  if n > -100 and n < 100 and i >= 2 and i <= 4 and fs[i](n) == 10 and
     i == 4 and n != 13: symexTarget("hit")
proc p2(i, n: int) =
  ## below the first index raises IndexDefect
  let fs: array[2..4, proc (x: int): int {.nimcall.}] = [f0, f1, f2]
  if n < -100 or n > 100: return
  try:
    discard fs[i](n)
  except IndexDefect:
    if i == 1: symexTarget("hit")
proc p2d(i, n: int) =
  let fs: array[2..4, proc (x: int): int {.nimcall.}] = [f0, f1, f2]
  if n < -100 or n > 100: return
  try:
    discard fs[i](n)
  except IndexDefect:
    if i == 2: symexTarget("hit")
proc p3(k: K; n: int) =
  ## an enum-indexed array
  let fs: array[K, proc (x: int): int {.nimcall.}] = [f0, f1, f2]
  if n > -100 and n < 100 and fs[k](n) == 10 and k == kB: symexTarget("hit")
proc p3d(k: K; n: int) =
  let fs: array[K, proc (x: int): int {.nimcall.}] = [f0, f1, f2]
  if n > -100 and n < 100 and fs[k](n) == 10 and k == kB and n != 5:
    symexTarget("hit")
proc p4(i: int8; n: int) =
  ## an int8 index
  let fs = [f0, f1, f2]
  if n > -100 and n < 100 and i >= 0 and i < 3 and fs[i](n) == 10 and
     i == 0: symexTarget("hit")
proc p4d(i: int8; n: int) =
  let fs = [f0, f1, f2]
  if n > -100 and n < 100 and i >= 0 and i < 3 and fs[i](n) == 10 and
     i == 0 and n != 9: symexTarget("hit")
proc p5(i, n: int) =
  ## 20 elements of two routines: one arm per routine
  let fs = [f0, fz, f0, fz, f0, fz, f0, fz, f0, fz,
            f0, fz, f0, fz, f0, fz, f0, fz, f0, f1]
  if n > -100 and n < 100 and i >= 0 and i < 20 and fs[i](n) == 10 and
     i == 19: symexTarget("hit")
proc p5d(i, n: int) =
  let fs = [f0, fz, f0, fz, f0, fz, f0, fz, f0, fz,
            f0, fz, f0, fz, f0, fz, f0, fz, f0, f1]
  if n > -100 and n < 50 and i >= 0 and i < 20 and fs[i](n) == 100 and
     i mod 2 == 0: symexTarget("hit")
proc p6(i, n: int) =
  ## a capturing element (exact since HRV-07d)
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  if i >= 0 and i < 2 and fs[i](1) == 2: symexTarget("hit")
proc p6d(i, n: int) =
  if n < -100 or n > 100: return
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  if i == 0 and fs[i](1) == 2 and n != 1: symexTarget("hit")
proc q3(i: int) =
  ## a resized seq (exact since HRV-07e)
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and fs[i](1) == 2: symexTarget("hit")
proc q3d(i: int) =
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and fs[i](1) == 2 and fs[i](3) != f1(3) and
     fs[i](3) != f2(3) and fs[i](3) != f0(3): symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-07c: a variant constructor past the fork budget is one value":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 659

  test "one case part, 30 tags (was beBudgetExhaustedUnmodelled)":
    sat(v1); unsat(v1d); sat(v2); unsat(v2d)

  test "an unselected arm's field raises FieldDefect":
    sat(v3); unsat(v3d)

  test "a 3 x 3 multi-case constructor (was beBudgetExhaustedUnmodelled)":
    sat(m8); unsat(m8d); sat(m8f); unsat(m8fd)

  test "a 30 x literal multi-case constructor":
    sat(m7); unsat(m7d)

  test "an arm field named under a narrowing case":
    sat(m9); unsat(m9d)

suite "HRV-07c: a nested case part with a symbolic discriminator":
  test "a literal nested branch (was feUnsupportedExprKind)":
    sat(n1); unsat(n1d)

  test "a symbolic nested discriminator":
    sat(n2); unsat(n2d)

  test "an unnamed nested discriminator is its zero":
    sat(n3); unsat(n3d)

  test "two symbolic top parts over a nested one":
    sat(n4); unsat(n4d)

suite "HRV-07c: a call through an array of routines":
  test "an array indexed from 2 (was feUnsupportedOp)":
    sat(p1); unsat(p1d); sat(p2); unsat(p2d)

  test "an enum-indexed array":
    sat(p3); unsat(p3d)

  test "an int8 index":
    sat(p4); unsat(p4d)

  test "20 elements over two routines: one arm per routine":
    sat(p5); unsat(p5d)

  test "a capturing element is exact (HRV-07d), a resized seq stays declined":
    sat(p6); unsat(p6d)
    sat(q3); unsat(q3d)
