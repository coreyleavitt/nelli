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

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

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
