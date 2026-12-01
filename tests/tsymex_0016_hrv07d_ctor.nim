## RFC-0016 HRV-07d: a single-case variant constructor with a symbolic
## discriminator that names an arm field (`V(kind: k, ax: x)` inside
## `case k of aX:`; Nim accepts it only where a `case` proves the branch).
## The construction forks per tag of the narrowed set, each fork the literal
## constructor (the named fields on the active arm). Each exact shape is
## `pinFind`ed (native replay on c and cpp) with a sat twin and a refuting
## twin; the shapes kept declined are named.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  Ax = enum aX, aY
  Tri = enum tA, tB, tC
  Va = object
    n: int
    case kind: Ax
    of aX: ax: int
    of aY: ay: int
  Vs = object
    ## one arm holds two tags
    case kind: Tri
    of tA, tB: ab: int
    of tC: c: int
  Ve = object
    ## an `else` arm
    case kind: Tri
    of tA: a: int
    else: e: int

# 1. one tag narrowed
proc g1(k: Ax; x: int) =
  case k
  of aX:
    let t = Va(kind: k, ax: x)
    if t.ax == 42: symexTarget("hit")
  of aY: discard
proc g1d(k: Ax; x: int) =
  case k
  of aX:
    let t = Va(kind: k, ax: x)
    if t.ax == 42 and x != 42: symexTarget("hit")
  of aY: discard
proc g2(k: Ax; x: int) =
  ## a plain field beside the arm field
  case k
  of aY:
    let t = Va(n: 5, kind: k, ay: x)
    if t.ay == 7 and t.n == 5 and t.kind == aY: symexTarget("hit")
  of aX: discard
proc g2d(k: Ax; x: int) =
  case k
  of aY:
    let t = Va(n: 5, kind: k, ay: x)
    if t.ay == 7 and t.n != 5: symexTarget("hit")
  of aX: discard

# 2. an arm holding two tags
proc g3(k: Tri; x: int) =
  case k
  of tA, tB:
    let t = Vs(kind: k, ab: x)
    if t.ab == 9 and t.kind == tB: symexTarget("hit")
  of tC: discard
proc g3d(k: Tri; x: int) =
  case k
  of tA, tB:
    let t = Vs(kind: k, ab: x)
    if t.ab == 9 and t.kind != k: symexTarget("hit")
  of tC: discard
proc g3e(k: Tri; x: int) =
  ## the tag outside the narrowed set is not reachable
  case k
  of tA, tB:
    let t = Vs(kind: k, ab: x)
    if t.kind == tC: symexTarget("hit")
  of tC: discard

# 3. an else-covered tag
proc g4(k: Tri; x: int) =
  case k
  of tB, tC:
    let t = Ve(kind: k, e: x)
    if t.e == 3 and t.kind == tC: symexTarget("hit")
  of tA: discard
proc g4d(k: Tri; x: int) =
  case k
  of tB, tC:
    let t = Ve(kind: k, e: x)
    if t.e == 3 and t.kind == tA: symexTarget("hit")
  of tA: discard

# 4. a read of the other arm is FieldDefect
proc g5(k: Ax; x: int) =
  case k
  of aX:
    let t = Va(kind: k, ax: x)
    try:
      if t.ay == 0: discard
    except FieldDefect:
      if x == 11: symexTarget("hit")
  of aY: discard
proc g5d(k: Ax; x: int) =
  case k
  of aX:
    let t = Va(kind: k, ax: x)
    try:
      if t.ay == 0: discard
    except FieldDefect:
      if k == aY: symexTarget("hit")
  of aY: discard


# 5. a call through an array holding a closure (was feUnsupportedOp)
proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc c1(i, n: int) =
  ## a capturing lambda beside a routine
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  if i >= 0 and i < 2 and fs[i](5) == 12 and i == 0: symexTarget("hit")
proc c1d(i, n: int) =
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  if i >= 0 and i < 2 and fs[i](5) == 12 and i == 0 and n != 7:
    symexTarget("hit")
proc c1e(i, n: int) =
  ## the other element is the routine
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  if i >= 0 and i < 2 and fs[i](5) == 10 and i == 1: symexTarget("hit")
proc c1f(i, n: int) =
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  if i >= 0 and i < 2 and fs[i](5) == 10 and i == 0 and n != 5:
    symexTarget("hit")
proc c2(i, n: int) =
  ## a lambda that captures nothing
  let g = proc (x: int): int = x * 3
  let fs = [f0, g, f1]
  if n > -50 and n < 50 and i >= 0 and i < 3 and fs[i](n) == 12 and
     i == 1: symexTarget("hit")
proc c2d(i, n: int) =
  let g = proc (x: int): int = x * 3
  let fs = [f0, g, f1]
  if n > -50 and n < 50 and i >= 0 and i < 3 and fs[i](n) == 12 and
     i == 1 and n != 4: symexTarget("hit")
proc c3(i, n: int) =
  ## a nested routine over a `var` written after the array is built
  var acc = n
  proc h(x: int): int = x + acc
  let fs = [h, f1]
  acc = 100
  if i >= 0 and i < 2 and fs[i](1) == 101 and i == 0: symexTarget("hit")
proc c3d(i, n: int) =
  var acc = n
  proc h(x: int): int = x + acc
  let fs = [h, f1]
  acc = 100
  if i >= 0 and i < 2 and fs[i](1) == n + 2 and i == 0 and n != 99:
    symexTarget("hit")
proc c4(i, n: int) =
  ## an index outside the array raises IndexDefect
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  try:
    discard fs[i](1)
  except IndexDefect:
    if i == 5: symexTarget("hit")
proc c4d(i, n: int) =
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  try:
    discard fs[i](1)
  except IndexDefect:
    if i == 1: symexTarget("hit")
proc d1(i, n: int) =
  ## an inline lambda element stays declined
  let fs = [proc (x: int): int = x + n, f1]
  if i >= 0 and i < 2 and fs[i](1) == 2: symexTarget("hit")
proc d2(i, n: int) =
  ## the array named inside a closure stays declined
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 2 and r() == 2: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

template declines(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    echo "DECLINE ", astToStr(f), " ", r.status, " ", r.errors.mapIt($it.kind)
    check r.status == sxUnknown

suite "HRV-07d: a symbolic-discriminator constructor naming an arm field":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 690

  test "one tag narrowed by a case (was feUnsupportedExprKind)":
    sat(g1); unsat(g1d)

  test "a plain field beside the arm field":
    sat(g2); unsat(g2d)

  test "an arm holding two tags":
    sat(g3); unsat(g3d); unsat(g3e)

  test "an else-covered tag":
    sat(g4); unsat(g4d)

  test "the other arm's field is FieldDefect":
    sat(g5); unsat(g5d)

suite "HRV-07d: a call through an array holding a closure":
  test "a capturing lambda beside a routine":
    sat(c1); unsat(c1d); sat(c1e); unsat(c1f)

  test "a lambda that captures nothing":
    sat(c2); unsat(c2d)

  test "a nested routine over a var written after the array":
    sat(c3); unsat(c3d)

  test "an index outside the array raises IndexDefect":
    sat(c4); unsat(c4d)

  test "an inline lambda, and an array named in a closure, stay declined":
    declines(d1); declines(d2)
