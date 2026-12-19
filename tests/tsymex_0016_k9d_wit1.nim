## RFC-0016 K9d-wit1: a `ptr` witness whose pointee is a container or an
## `UncheckedArray` holds a real, allocated pointee.
##
## Red at c02bdf65: `resolvesByRef` refused every `ptr` to a container or an
## `UncheckedArray`, so the witness of a non-nil path rendered `nil` and the
## native replay missed a target the walker had reached (`ptr seq[int]` with
## `p[].len == 2`, `ptr UncheckedArray[int]` with `x != nil`). Now the cell is
## allocated and filled as a `ref` to the same container is.
import std/[unittest, strutils, tables, sets]
import nelli/symex
import nelli/smt/canonicalize
from ./s8cu_helpers import pinExact, sampled
import nelli/smt/admission

type
  WObj = object
    k: int
    xs: seq[int]

proc wSeq(p: ptr seq[int]) =
  if p != nil and p[].len == 2 and p[][1] == 7: symexTarget("w_seq")

proc wArr(p: ptr array[3, int]) =
  if p != nil and p[][2] == 5: symexTarget("w_arr")

proc wStr(p: ptr string) =
  if p != nil and p[] == "ab": symexTarget("w_str")

proc wObj(p: ptr WObj) =
  if p != nil and p[].xs.len == 1 and p[].k == 3: symexTarget("w_obj")

proc wUnchecked(x: ptr UncheckedArray[float]) =
  if x != nil: symexTarget("w_unc")

proc wUncheckedInt(x: ptr UncheckedArray[int]) =
  if x != nil: symexTarget("w_uncint")

proc wUncheckedIdx(x: ptr UncheckedArray[int]) =
  if x != nil and x[3] == 7: symexTarget("w_uncidx")

proc hasKind(errs: seq[SymexErrorInfo], k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

var gSeq7: seq[int] = @[1, 7]
var gSeq0: seq[int]
var gArr5: array[3, int] = [0, 0, 5]
var gArr0: array[3, int]
var gStrAb = "ab"
var gStr0 = ""
var gObj1 = WObj(k: 3, xs: @[1])
var gObj0 = WObj()
var gBufF: array[4, float]
var gBufI: array[4, int] = [0, 0, 0, 7]

suite "K9d-wit1: a ptr witness holds a real pointee":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 980

  test "ptr seq[int]":
    let r = pinExact(wSeq, cellKey(faCallShape, "k9d_wit1/seq"),
                     tLabel("w_seq"),
                     sampled([cast[ptr seq[int]](nil), addr gSeq0, addr gSeq7]))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][].len == 2
    check r.witness[0][][1] == 7

  test "ptr array":
    let r = pinExact(wArr, cellKey(faCallShape, "k9d_wit1/arr"),
                     tLabel("w_arr"),
                     sampled([cast[ptr array[3, int]](nil), addr gArr0, addr gArr5]))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][][2] == 5

  test "ptr string":
    let r = pinExact(wStr, cellKey(faCallShape, "k9d_wit1/str"),
                     tLabel("w_str"),
                     sampled([cast[ptr string](nil), addr gStr0, addr gStrAb]))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][] == "ab"

  test "ptr object holding a seq":
    let r = pinExact(wObj, cellKey(faCallShape, "k9d_wit1/obj"),
                     tLabel("w_obj"),
                     sampled([cast[ptr WObj](nil), addr gObj0, addr gObj1]))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][].xs.len == 1

  test "ptr UncheckedArray of float and of int":
    let r = pinExact(wUnchecked, cellKey(faCallShape, "k9d_wit1/unc"),
                     tLabel("w_unc"),
                     sampled([cast[ptr UncheckedArray[float]](nil),
                              cast[ptr UncheckedArray[float]](addr gBufF[0])]))
    check r.status == sxSat
    check r.witness[0] != nil
    let q = pinExact(wUncheckedInt, cellKey(faCallShape, "k9d_wit1/uncint"),
                     tLabel("w_uncint"),
                     sampled([cast[ptr UncheckedArray[int]](nil),
                              cast[ptr UncheckedArray[int]](addr gBufI[0])]))
    check q.status == sxSat
    check q.witness[0] != nil

  test "ptr UncheckedArray indexed is not trusted":
    ## The walker has no element model of an `UncheckedArray`: a path that
    ## reads `x[3] == 7` is `sxUnknown` with the decline named, never a
    ## trusted sat whose buffer carries invented contents.
    let r = symexFind(wUncheckedIdx, tLabel("w_uncidx"))
    check r.status == sxUnknown
    check r.errors.hasKind(feUnsupportedExprKind)
