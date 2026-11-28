## RFC-0016 ALIAS-VAR (W-35c): `seqAliasRisk` reads every field an object
## can hold: a variant part (nested, every branch), a nested `when`, an
## inherited parent's fields, and a generic instance's instantiated fields.
## Nim's system seq `==` answers true by payload address, so an aliased
## `x == x` of an object holding a seq of floats is true natively where the
## element loop says false. Every shape goes through `symexFind`, pinned
## against the compiled program's own run.
import std/[unittest, strutils, math]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Plain = object
    f: seq[float]
  PlainInt = object
    f: seq[int]
  Var = object
    case k: bool
    of true: f: seq[float]
    of false: n: int
  VarElse = object
    case k: bool
    of true: n: int
    else: f: seq[float]
  VarInt = object
    case k: bool
    of true: n: int
    of false: m: int
  Base = object of RootObj
    f: seq[float]
  Child = object of Base
    n: int
  GrandChild = object of Child
    m: int
  IntBase = object of RootObj
    n: int
  IntChild = object of IntBase
    m: int
  WhenObj = object
    n: int
    when true:
      f: seq[float]
  Gen[T] = object
    f: seq[T]

# `system.==` on a record is `fields`-based and Nim rejects `fields` over a
# `case` object, so a variant object is compared by its own `==`, which reads
# the branch field with a seq `==` of its own.
proc `==`(a, b: Var): bool = a.k == b.k and (not a.k or a.f == b.f)
proc `==`(a, b: VarElse): bool = a.k == b.k and (a.k or a.f == b.f)

proc `==`(a, b: VarInt): bool = a.k == b.k and a.n == b.n

proc plainSelf(a: float) =
  let x = Plain(f: @[a])
  if not (x == x): symexTarget("hit")
proc varSelf(a: float) =
  let x = (Var(k: true, f: @[a]), 1)
  if not (x == x): symexTarget("hit")
proc varElseSelf(a: float) =
  let x = (VarElse(k: false, f: @[a]), 1)
  if not (x == x): symexTarget("hit")
proc varAlias(a: float) =
  let x = (Var(k: true, f: @[a]), 1)
  let y = x
  if not (x == y): symexTarget("hit")
proc parentSelf(a: float) =
  let x = Child(f: @[a], n: 1)
  if not (x == x): symexTarget("hit")
proc grandSelf(a: float) =
  let x = GrandChild(f: @[a], n: 1, m: 2)
  if not (x == x): symexTarget("hit")
proc whenSelf(a: float) =
  let x = WhenObj(n: 1, f: @[a])
  if not (x == x): symexTarget("hit")
proc genSelf(a: float) =
  let x = Gen[float](f: @[a])
  if not (x == x): symexTarget("hit")
proc varIntSelf(a: int) =
  let x = (VarInt(k: true, n: a), 1)
  if not (x == x): symexTarget("hit")
proc intParentSelf(a: int) =
  let x = IntChild(n: a, m: 1)
  if not (x == x): symexTarget("hit")
proc varSharedComp(a: float) =
  let s = @[a]
  if not ((Var(k: true, f: s), 1) == (Var(k: true, f: s), 1)): symexTarget("hit")

proc childFresh(a: float) =
  let x = Child(f: @[a], n: 1)
  if not (x == Child(f: @[a], n: 1)): symexTarget("hit")
proc plainIntSelf(a: int) =
  let x = PlainInt(f: @[a])
  if not (x == x): symexTarget("hit")

let eqCell = cellKey(axStdlibBody, "system.==")
let fdom = sampled([NaN, 0.0, 1.0])
let idom = sampled([0, 1, 4])

suite "ALIAS-VAR: seqAliasRisk reads every field of an object":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 526
  test "plain field control declines":
    pinDecline(plainSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "varSelf declines":
    pinDecline(varSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "varElseSelf declines":
    pinDecline(varElseSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "varAlias declines":
    pinDecline(varAlias, eqCell, feUnsupportedOp, needle = "payload")
  test "parentSelf declines":
    pinDecline(parentSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "grandSelf declines":
    pinDecline(grandSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "whenSelf declines":
    pinDecline(whenSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "genSelf declines":
    pinDecline(genSelf, eqCell, feUnsupportedOp, needle = "payload")
  test "varSharedComp declines":
    pinDecline(varSharedComp, eqCell, feUnsupportedOp, needle = "payload")
  test "a variant of ints is exact":
    check pinExact(varIntSelf, eqCell, domain = idom).status == sxUnsat
  test "an int parent is exact":
    check pinExact(intParentSelf, eqCell, domain = idom).status == sxUnsat
  test "a fresh child operand shares with nothing: exact":
    check pinExact(childFresh, eqCell, domain = fdom).status == sxSat
  test "a plain seq of int field is exact":
    check pinExact(plainIntSelf, eqCell, domain = idom).status == sxUnsat
