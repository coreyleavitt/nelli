## RFC-0016 REC-OBJ (W-71, W-72). Two record shapes found by ALIAS-VAR.
## A: an object whose `case` part sits inside a branch of another `case` part
## stopped the build of the whole file ("field `x` not present in any arm").
## The arm model held each branch's plain fields only; REC-OBJ made the type
## unsupported (every use declined by name), and PRC-NESTVAR (W-71b) models
## the nested part as a parent-guarded axis, so the shapes below are exact
## (the full set is in `tsymex_0016_prc_nestvar`). B: system's `==` on a generic
## instance (`Gen[int]`, `ntyGenericInst`, not `ntyObject`) skipped the record
## route and reached `eqBV` with a record value; it now walks as over a
## non-generic object. Every shape goes through `symexFind`, pinned against
## the compiled program's own run.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  K = enum ka, kb
  J = enum ja, jb
  Nested = object
    case k: K
    of ka:
      case j: J
      of ja: x: int
      of jb: y: float
    of kb: z: int
  Flat = object
    case k: K
    of ka: x: int
    of kb: z: int
  Gen[T] = object
    f: seq[T]
  Gen2[T] = object
    a: T
    b: int
  Plain = object
    a: int
    b: int

proc nestedReadX(a: int) =
  let v = Nested(k: ka, j: ja, x: a)
  if v.x == 3: symexTarget("hit")
proc nestedReadJ(a: int) =
  let v = Nested(k: ka, j: ja, x: a)
  if v.j == jb: symexTarget("hit")
proc nestedReadZ(a: int) =
  let v = Nested(k: kb, z: a)
  if v.z == 3: symexTarget("hit")
proc nestedWriteX(a: int) =
  var v = Nested(k: ka, j: ja, x: 0)
  v.x = a
  if v.x == 3: symexTarget("hit")
proc nestedParam(v: Nested) =
  if v.k == kb: symexTarget("hit")
proc flatRead(a: int) =
  let v = Flat(k: ka, x: a)
  if v.x == 3: symexTarget("hit")

proc genEq(a: int) =
  let p = Gen[int](f: @[a])
  let q = Gen[int](f: @[3])
  if p == q: symexTarget("hit")
proc genEqSame(a: int) =
  let p = Gen[int](f: @[a])
  let q = Gen[int](f: @[a])
  if p == q: symexTarget("hit")
proc genNe(a: int) =
  let p = Gen[int](f: @[a])
  let q = Gen[int](f: @[3])
  if p != q: symexTarget("hit")
proc gen2Eq(a: int) =
  let p = Gen2[int](a: a, b: 1)
  let q = Gen2[int](a: 3, b: 1)
  if p == q: symexTarget("hit")
proc gen2EqB(a: int) =
  let p = Gen2[int](a: 3, b: a)
  let q = Gen2[int](a: 3, b: 1)
  if p == q: symexTarget("hit")
proc gen2Str(a: int) =
  let p = Gen2[string](a: "x", b: a)
  let q = Gen2[string](a: "x", b: 1)
  if p == q: symexTarget("hit")
proc plainEq(a: int) =
  let p = Plain(a: a, b: 1)
  let q = Plain(a: 3, b: 1)
  if p == q: symexTarget("hit")

let eqCell = cellKey(axStdlibBody, "system.==")
let objCell = cellKey(axTypeClass, "object")
let giCell = cellKey(axTypeClass, "genericInst")
let idom = sampled([0, 1, 3, 4])

suite "REC-OBJ: nested case objects and generic record ==":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 529
  test "nested variant: a read of a nested field is exact":
    check pinExact(nestedReadX, objCell, domain = idom).status == sxSat
  test "nested variant: a read of the nested discriminator is exact":
    check pinExact(nestedReadJ, objCell, domain = idom).status == sxUnsat
  test "nested variant: an outer-branch field is exact":
    check pinExact(nestedReadZ, objCell, domain = idom).status == sxSat
  test "nested variant: a write is exact":
    check pinExact(nestedWriteX, objCell, domain = idom).status == sxSat
  test "nested variant: a parameter is exact":
    check pinExact(nestedParam, objCell, domain = boundaryOf(Nested)).status == sxSat
  test "a one-level variant is still exact":
    check pinExact(flatRead, objCell, domain = idom).status == sxSat
  test "Gen[int] == is exact (sat)":
    check pinExact(genEq, giCell, domain = idom).status == sxSat
  test "Gen[int] == of equal operands is exact":
    check pinExact(genEqSame, giCell, domain = idom).status == sxSat
  test "Gen[int] != is exact":
    check pinExact(genNe, giCell, domain = idom).status == sxSat
  test "Gen2[int] == on the generic field is exact":
    check pinExact(gen2Eq, giCell, domain = idom).status == sxSat
  test "Gen2[int] == on the int field is exact":
    check pinExact(gen2EqB, giCell, domain = idom).status == sxSat
  test "Gen2[string] == is exact":
    check pinExact(gen2Str, giCell, domain = idom).status == sxSat
  test "a non-generic object == is exact (control)":
    check pinExact(plainEq, eqCell, domain = idom).status == sxSat
