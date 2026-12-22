## RFC-0016 INT-137 -- an omitted variant field of a Table or HashSet type
## takes Nim's zero value, which is the empty container the walker models for
## `initTable()` / `initHashSet()`. A read of the field's `.len` (or an
## operation on it) declined `feUnsupportedExprKind` ("iekSeqLen: unsupported
## receiver kind tuple value"): the zero reached the len arm as the raw
## object layout, not as an `svTable` / `svSet`. The verdicts are exact and
## confirmed against native by `pinExact`.
import std/[unittest, tables, sets, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  VT = object
    case k: bool
    of true:
      n: int
      w: Table[int, int]
    of false: m: int
  VS = object
    case k: bool
    of true:
      n: int
      w: HashSet[int]
    of false: m: int
  VO = object
    case k: bool
    of true:
      n: int
      w: OrderedTable[int, int]
    of false: m: int
  VC = object
    case k: bool
    of true:
      n: int
      w: CountTable[int]
    of false: m: int
  VX = object
    case k: bool
    of true:
      n: int
      w: OrderedSet[int]
    of false: m: int

let cell = cellKey(axTypeClass, "variant/omittedField/Table")
let cellS = cellKey(axTypeClass, "variant/omittedField/HashSet")
let doms = sampled([-1, 0, 3])

proc tabLenZero(t: int) =
  let v = VT(k: true, n: t)
  if v.n + v.w.len == t: symexTarget("hit")
proc tabLenNonZero(t: int) =
  let v = VT(k: true, n: t)
  if v.n + v.w.len != t: symexTarget("hit")
proc tabContains(t: int) =
  let v = VT(k: true, n: t)
  if t == 3 and v.w.contains(t): symexTarget("hit")
proc tabLookupMiss(t: int) =
  let v = VT(k: true, n: t)
  if t == 3 and v.w.getOrDefault(t, 7) == 7: symexTarget("hit")
proc setLenZero(t: int) =
  let v = VS(k: true, n: t)
  if v.n + v.w.len == t: symexTarget("hit")
proc setLenNonZero(t: int) =
  let v = VS(k: true, n: t)
  if v.n + v.w.len != t: symexTarget("hit")
proc setInclLen(t: int) =
  var v = VS(k: true, n: t)
  v.w.incl t
  if v.w.len == 1: symexTarget("hit")
proc setInclLenWrong(t: int) =
  var v = VS(k: true, n: t)
  v.w.incl t
  if v.w.len != 1: symexTarget("hit")
proc setContains(t: int) =
  let v = VS(k: true, n: t)
  if t == 3 and (t in v.w): symexTarget("hit")
proc ordLenZero(t: int) =
  let v = VO(k: true, n: t)
  if v.n + v.w.len == t: symexTarget("hit")
proc ordLenNonZero(t: int) =
  let v = VO(k: true, n: t)
  if v.n + v.w.len != t: symexTarget("hit")
proc cntLenZero(t: int) =
  let v = VC(k: true, n: t)
  if v.n + v.w.len == t: symexTarget("hit")
proc cntLenNonZero(t: int) =
  let v = VC(k: true, n: t)
  if v.n + v.w.len != t: symexTarget("hit")
proc oSetLenZero(t: int) =
  let v = VX(k: true, n: t)
  if v.n + v.w.len == t: symexTarget("hit")
proc oSetLenNonZero(t: int) =
  let v = VX(k: true, n: t)
  if v.n + v.w.len != t: symexTarget("hit")
proc defTabLen(t: int) =
  let w = default(Table[int, int])
  if t + w.len == t: symexTarget("hit")
proc defTabLenNon(t: int) =
  let w = default(Table[int, int])
  if t + w.len != t: symexTarget("hit")
proc defSetLen(t: int) =
  let w = default(HashSet[int])
  if t + w.len == t: symexTarget("hit")
proc defSetLenNon(t: int) =
  let w = default(HashSet[int])
  if t + w.len != t: symexTarget("hit")

suite "INT-137 omitted collection fields":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 994
  test "Table: the omitted field is empty":
    check pinExact(tabLenZero, cell, tLabel("hit"), doms).status == sxSat
    check pinExact(tabLenNonZero, cell, tLabel("hit"), doms).status == sxUnsat
  test "Table: contains and lookup on the zero Table":
    check pinExact(tabContains, cell, tLabel("hit"), doms).status == sxUnsat
    check pinExact(tabLookupMiss, cell, tLabel("hit"), doms).status == sxSat
  test "HashSet: the omitted field is empty":
    check pinExact(setLenZero, cellS, tLabel("hit"), doms).status == sxSat
    check pinExact(setLenNonZero, cellS, tLabel("hit"), doms).status == sxUnsat
  test "HashSet: incl then len, contains":
    check pinExact(setInclLen, cellS, tLabel("hit"), doms).status == sxSat
    check pinExact(setInclLenWrong, cellS, tLabel("hit"), doms).status == sxUnsat
    check pinExact(setContains, cellS, tLabel("hit"), doms).status == sxUnsat
  test "OrderedTable, CountTable, OrderedSet: the omitted field is empty":
    check pinExact(ordLenZero, cellS, tLabel("hit"), doms).status == sxSat
    check pinExact(ordLenNonZero, cellS, tLabel("hit"), doms).status == sxUnsat
    check pinExact(cntLenZero, cellS, tLabel("hit"), doms).status == sxSat
    check pinExact(cntLenNonZero, cellS, tLabel("hit"), doms).status == sxUnsat
    check pinExact(oSetLenZero, cellS, tLabel("hit"), doms).status == sxSat
    check pinExact(oSetLenNonZero, cellS, tLabel("hit"), doms).status == sxUnsat
  test "default(T) of a Table and a HashSet is empty":
    check pinExact(defTabLen, cell, tLabel("hit"), doms).status == sxSat
    check pinExact(defTabLenNon, cell, tLabel("hit"), doms).status == sxUnsat
    check pinExact(defSetLen, cellS, tLabel("hit"), doms).status == sxSat
    check pinExact(defSetLenNon, cellS, tLabel("hit"), doms).status == sxUnsat
