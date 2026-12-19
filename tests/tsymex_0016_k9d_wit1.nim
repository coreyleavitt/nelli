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
import ./s8cu_helpers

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

template reproduces(call: untyped; label: string): bool =
  block:
    symexCaptureBegin()
    call
    label in symexCaptureEnd()

suite "K9d-wit1: a ptr witness holds a real pointee":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 980

  test "ptr seq[int]":
    let r = symexFind(wSeq, tLabel("w_seq"))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][].len == 2
    check r.witness[0][1] == 7
    check reproduces(wSeq(r.witness[0]), "w_seq")

  test "ptr array":
    let r = symexFind(wArr, tLabel("w_arr"))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][][2] == 5
    check reproduces(wArr(r.witness[0]), "w_arr")

  test "ptr string":
    let r = symexFind(wStr, tLabel("w_str"))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][] == "ab"
    check reproduces(wStr(r.witness[0]), "w_str")

  test "ptr object holding a seq":
    let r = symexFind(wObj, tLabel("w_obj"))
    check r.status == sxSat
    check r.witness[0] != nil
    check r.witness[0][].xs.len == 1
    check reproduces(wObj(r.witness[0]), "w_obj")

  test "ptr UncheckedArray of float and of int":
    let r = symexFind(wUnchecked, tLabel("w_unc"))
    check r.status == sxSat
    check r.witness[0] != nil
    check reproduces(wUnchecked(r.witness[0]), "w_unc")
    let q = symexFind(wUncheckedInt, tLabel("w_uncint"))
    check q.status == sxSat
    check q.witness[0] != nil
    check reproduces(wUncheckedInt(q.witness[0]), "w_uncint")
