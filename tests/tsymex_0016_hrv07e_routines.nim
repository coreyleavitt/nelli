## RFC-0016 HRV-07e: the remainder of HRV-07d. A call through an array of
## routines one element of which is an inline lambda; a single-case
## constructor with a symbolic discriminator that names an arm field under a
## `case` narrowing it to more tags than `maxVariantConstructorForks`; a `var`
## seq of routines written before the call. Each exact shape is `pinFind`ed
## (native replay on c and cpp) with a sat twin and a refuting twin; the
## shapes kept declined are named (HRV-07f).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv07e_routines")

proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc f2(x: int): int = x - 7

# 1. an inline lambda element (was feUnsupportedOp)
proc l1(i, n: int) =
  ## a capturing inline lambda beside a routine
  if n < -100 or n > 100: return
  let fs = [proc (x: int): int = x + n, f1]
  if i >= 0 and i < 2 and fs[i](5) == 12 and i == 0: symexTarget("hit")
proc l1d(i, n: int) =
  if n < -100 or n > 100: return
  let fs = [proc (x: int): int = x + n, f1]
  if i >= 0 and i < 2 and fs[i](5) == 12 and i == 0 and n != 7:
    symexTarget("hit")
proc l2(i, n: int) =
  ## a capture-free inline lambda in a seq literal
  let fs = @[f0, proc (x: int): int = x * 3]
  if n > -50 and n < 50 and i >= 0 and i < 2 and fs[i](n) == 12 and
     i == 1: symexTarget("hit")
proc l2d(i, n: int) =
  let fs = @[f0, proc (x: int): int = x * 3]
  if n > -50 and n < 50 and i >= 0 and i < 2 and fs[i](n) == 12 and
     i == 1 and n != 4: symexTarget("hit")
proc l3(i, n: int) =
  ## the lambda reads a `var` written after the array is built
  if n < -100 or n > 100: return
  var acc = n
  let fs = [proc (x: int): int = x + acc, f1]
  acc = 50
  if i >= 0 and i < 2 and fs[i](1) == 51 and i == 0: symexTarget("hit")
proc l3d(i, n: int) =
  if n < -100 or n > 100: return
  var acc = n
  let fs = [proc (x: int): int = x + acc, f1]
  acc = 50
  if i >= 0 and i < 2 and fs[i](1) == n + 1 and i == 0 and n != 50:
    symexTarget("hit")

# 2. an arm-field constructor narrowed to more tags than the fork budget
type
  W10 = enum w0, w1, w2, w3, w4, w5, w6, w7, w8, w9
  Wa = object
    ## one arm over ten tags
    case kind: W10
    of w0, w1, w2, w3, w4, w5, w6, w7, w8, w9: ax: int
  Wb = object
    ## a plain field, an arm over nine tags, another arm
    n: int
    case kind: W10
    of w0, w1, w2, w3, w4, w5, w6, w7, w8: ab: int
    of w9: b9: int
  We = object
    ## an `else` arm covering nine tags
    case kind: W10
    of w0: a0: int
    else: e: int

proc a1(k: W10; x: int) =
  case k
  of w0, w1, w2, w3, w4, w5, w6, w7, w8, w9:
    let t = Wa(kind: k, ax: x)
    if t.ax == 42 and t.kind == w7: symexTarget("hit")
proc a1d(k: W10; x: int) =
  case k
  of w0, w1, w2, w3, w4, w5, w6, w7, w8, w9:
    let t = Wa(kind: k, ax: x)
    if t.ax == 42 and (x != 42 or t.kind != k): symexTarget("hit")
proc a2(k: W10; x: int) =
  case k
  of w0, w1, w2, w3, w4, w5, w6, w7, w8:
    let t = Wb(n: 3, kind: k, ab: x)
    if t.ab == 9 and t.n == 3 and t.kind == w8: symexTarget("hit")
  of w9: discard
proc a2d(k: W10; x: int) =
  case k
  of w0, w1, w2, w3, w4, w5, w6, w7, w8:
    let t = Wb(n: 3, kind: k, ab: x)
    if t.ab == 9 and t.kind == w9: symexTarget("hit")
  of w9: discard
proc a3(k: W10; x: int) =
  ## the other arm's field is FieldDefect
  case k
  of w0, w1, w2, w3, w4, w5, w6, w7, w8:
    let t = Wb(kind: k, ab: x)
    try:
      if t.b9 == 0: discard
    except FieldDefect:
      if x == 11 and k == w4: symexTarget("hit")
  of w9: discard
proc a3d(k: W10; x: int) =
  case k
  of w0, w1, w2, w3, w4, w5, w6, w7, w8:
    let t = Wb(kind: k, ab: x)
    try:
      if t.ab == 0: discard
    except FieldDefect:
      symexTarget("hit")
  of w9: discard
proc a4(k: W10; x: int) =
  ## an else-covered tag set
  case k
  of w1, w2, w3, w4, w5, w6, w7, w8, w9:
    let t = We(kind: k, e: x)
    if t.e == 3 and t.kind == w9: symexTarget("hit")
  of w0: discard
proc a4d(k: W10; x: int) =
  case k
  of w1, w2, w3, w4, w5, w6, w7, w8, w9:
    let t = We(kind: k, e: x)
    if t.e == 3 and (t.kind == w0 or x != 3): symexTarget("hit")
  of w0: discard

# 3. a `var` seq of routines (was ceUnsupportedHof)
proc v1(i: int) =
  ## the HRV-07c `q3` shape: resized by `add`
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and fs[i](1) == -6: symexTarget("hit")
proc v1d(i: int) =
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and fs[i](1) == -6 and i != 2: symexTarget("hit")
proc v2(i: int; b: bool) =
  ## an `add` under a branch, the length read
  var fs = @[f0]
  if b: fs.add f1
  if i >= 0 and i < fs.len and fs[i](5) == 10: symexTarget("hit")
proc v2d(i: int; b: bool) =
  var fs = @[f0]
  if b: fs.add f1
  if i >= 0 and i < fs.len and fs[i](5) == 10 and not b: symexTarget("hit")
proc v3(i, j: int) =
  ## an element replaced at a symbolic index
  var fs = @[f0, f0, f0]
  if j >= 0 and j < 3:
    fs[j] = f2
    if i >= 0 and i <= fs.high and fs[i](10) == 3 and i == 1:
      symexTarget("hit")
proc v3d(i, j: int) =
  var fs = @[f0, f0, f0]
  if j >= 0 and j < 3:
    fs[j] = f2
    if i >= 0 and i <= fs.high and fs[i](10) == 3 and i != j:
      symexTarget("hit")
proc v4(i: int) =
  ## an index past the length raises IndexDefect (before the arguments)
  var fs = @[f0]
  fs.add f1
  try:
    discard fs[i](1)
  except IndexDefect:
    if i == 2: symexTarget("hit")
proc v4d(i: int) =
  var fs = @[f0]
  fs.add f1
  try:
    discard fs[i](1)
  except IndexDefect:
    if i == 1: symexTarget("hit")
proc v5(i, n: int) =
  ## a local closure added
  if n < -100 or n > 100: return
  let g = proc (x: int): int = x + n
  var fs = @[g]
  fs.add f1
  if i >= 0 and i < 2 and fs[i](3) == 10 and i == 0: symexTarget("hit")
proc v5d(i, n: int) =
  if n < -100 or n > 100: return
  let g = proc (x: int): int = x + n
  var fs = @[g]
  fs.add f1
  if i >= 0 and i < 2 and fs[i](3) == 10 and i == 0 and n != 7:
    symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-07e: an inline lambda element of an array of routines":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 684

  test "a capturing inline lambda beside a routine (was feUnsupportedOp)":
    sat(l1); unsat(l1d)

  test "a capture-free inline lambda in a seq literal":
    sat(l2); unsat(l2d)

  test "the lambda reads a var written after the array":
    sat(l3); unsat(l3d)

suite "HRV-07e: an arm-field constructor past the fork budget":
  test "one arm over ten tags (was feUnsupportedExprKind)":
    sat(a1); unsat(a1d)

  test "a plain field beside an arm over nine tags":
    sat(a2); unsat(a2d)

  test "the other arm's field is FieldDefect":
    sat(a3); unsat(a3d)

  test "an else arm over nine tags":
    sat(a4); unsat(a4d)

suite "HRV-07e: a var seq of routines":
  test "resized by add (was ceUnsupportedHof)":
    sat(v1); unsat(v1d)

  test "an add under a branch, the length read":
    sat(v2); unsat(v2d)

  test "an element replaced at a symbolic index":
    sat(v3); unsat(v3d)

  test "an index past the length raises IndexDefect":
    sat(v4); unsat(v4d)

  test "a local closure added":
    sat(v5); unsat(v5d)
