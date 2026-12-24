## RFC-0016 PRC-38j -- `addr v` of a `ref`-typed variable. The variable's slot
## holds a heap reference term; `addr v` is a pointer to that slot
## (`walkAddrCell`, RFC-0005 S8ax, now keeps an address cell of a `ref` local as
## it does of a value local), so a read through the pointer reads the slot and
## a write through it rebinds the variable. Every verdict is native-checked and
## has a refuting twin.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers
import nelli/smt/types

type
  CodeErr = object of CatchableError
    code: int

proc readCodeP(p: ptr (ref CodeErr)): int = p[].code
proc setOther(p: ptr (ref CodeErr)) =
  p[] = (ref CodeErr)(msg: "o", code: 9)
proc setOtherIf(p: ptr (ref CodeErr); c: bool) =
  if c: p[] = (ref CodeErr)(msg: "o", code: 9)
proc setNil(p: ptr (ref CodeErr)) = p[] = nil
proc setThenRaise(p: ptr (ref CodeErr)) =
  p[] = (ref CodeErr)(msg: "o", code: 9)
  raise newException(ValueError, "x")

# -- a read through the pointer --------------------------------------------
proc addrPlain(x: int) =
  let r = (ref CodeErr)(msg: "m", code: 7)
  var q = r
  if readCodeP(addr q) == 7:
    symexTarget("t")

proc addrPlainIs8(x: int) =
  let r = (ref CodeErr)(msg: "m", code: 7)
  var q = r
  if readCodeP(addr q) == 8:
    symexTarget("t")

proc addrSeven(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    if readCodeP(addr e) == 7:
      symexTarget("t")

proc addrSevenIs8(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    if readCodeP(addr e) == 8:
      symexTarget("t")

proc addrFree(x: int) =                 # code = x: sat at x == 8
  var q = (ref CodeErr)(msg: "m", code: x)
  if readCodeP(addr q) == 8:
    symexTarget("t")

# -- a write through the pointer rebinds the variable -----------------------
proc rebound(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  setOther(addr q)
  if q.code == 9:
    symexTarget("t")

proc reboundStale(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  setOther(addr q)
  if q.code == 7:
    symexTarget("t")

proc reboundE(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    setOther(addr e)
    if e.code == 9:
      symexTarget("t")

proc reboundEStale(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    setOther(addr e)
    if e.code == 7:
      symexTarget("t")

proc reboundCond(x: int) =              # rebound only when x > 0
  var q = (ref CodeErr)(msg: "m", code: 7)
  setOtherIf(addr q, x > 0)
  if q.code == 9:
    symexTarget("t")

proc reboundCondKept(x: int) =          # x <= 0 keeps the first object
  var q = (ref CodeErr)(msg: "m", code: 7)
  setOtherIf(addr q, x > 0)
  if q.code == 7 and x <= 0:
    symexTarget("t")

proc reboundCondKeptBad(x: int) =       # x > 0 rebound, so code is not 7
  var q = (ref CodeErr)(msg: "m", code: 7)
  setOtherIf(addr q, x > 0)
  if q.code == 7 and x > 0:
    symexTarget("t")

proc reboundNil(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  setNil(addr q)
  if q.isNil:
    symexTarget("t")

proc reboundNotNil(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  setNil(addr q)
  if not q.isNil:
    symexTarget("t")

proc otherUntouched(x: int) =           # the original object is not changed
  let r = (ref CodeErr)(msg: "m", code: 7)
  var q = r
  setOther(addr q)
  if r.code == 7 and q.code == 9:
    symexTarget("t")

proc otherUntouchedIs9(x: int) =
  let r = (ref CodeErr)(msg: "m", code: 7)
  var q = r
  setOther(addr q)
  if r.code == 9:
    symexTarget("t")

# -- a write by name after the address was taken is seen through it ----------
proc byNameThenPtr(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  let p = addr q
  q = (ref CodeErr)(msg: "n", code: 5)
  if readCodeP(p) == 5:
    symexTarget("t")

proc byNameThenPtrStale(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  let p = addr q
  q = (ref CodeErr)(msg: "n", code: 5)
  if readCodeP(p) == 7:
    symexTarget("t")

# -- a write through the pointer by a call that then raises ------------------
proc raisedAfterWrite(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  try:
    setThenRaise(addr q)
  except ValueError:
    if q.code == 9:
      symexTarget("t")

proc raisedAfterWriteStale(x: int) =
  var q = (ref CodeErr)(msg: "m", code: 7)
  try:
    setThenRaise(addr q)
  except ValueError:
    if q.code == 7:
      symexTarget("t")

suite "PRC-38j addr of a ref-typed variable":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1018

  test "native":
    check "t" in nativeRun(addrPlain(1)).hits
    check "t" notin nativeRun(addrPlainIs8(1)).hits
    check "t" in nativeRun(addrSeven(1)).hits
    check "t" notin nativeRun(addrSevenIs8(1)).hits
    check "t" in nativeRun(addrFree(8)).hits
    check "t" notin nativeRun(addrFree(7)).hits
    check "t" in nativeRun(rebound(1)).hits
    check "t" notin nativeRun(reboundStale(1)).hits
    check "t" in nativeRun(reboundE(1)).hits
    check "t" notin nativeRun(reboundEStale(1)).hits
    check "t" in nativeRun(reboundCond(1)).hits
    check "t" notin nativeRun(reboundCond(0)).hits
    check "t" notin nativeRun(reboundCondKept(1)).hits
    check "t" in nativeRun(reboundCondKept(0)).hits
    check "t" notin nativeRun(reboundCondKeptBad(1)).hits
    check "t" in nativeRun(reboundNil(1)).hits
    check "t" notin nativeRun(reboundNotNil(1)).hits
    check "t" in nativeRun(byNameThenPtr(1)).hits
    check "t" notin nativeRun(byNameThenPtrStale(1)).hits
    check "t" in nativeRun(raisedAfterWrite(1)).hits
    check "t" notin nativeRun(raisedAfterWriteStale(1)).hits
    check "t" in nativeRun(otherUntouched(1)).hits
    check "t" notin nativeRun(otherUntouchedIs9(1)).hits

  test "a read through the pointer":
    check pinFind(addrPlain, tLabel("t")).status == sxSat
    check pinFind(addrPlainIs8, tLabel("t")).status == sxUnsat
    check pinFind(addrSeven, tLabel("t")).status == sxSat
    check pinFind(addrSevenIs8, tLabel("t")).status == sxUnsat
    check pinFind(addrFree, tLabel("t")).status == sxSat

  test "a write through the pointer rebinds the variable":
    check pinFind(rebound, tLabel("t")).status == sxSat
    check pinFind(reboundStale, tLabel("t")).status == sxUnsat
    check pinFind(reboundE, tLabel("t")).status == sxSat
    check pinFind(reboundEStale, tLabel("t")).status == sxUnsat
    check pinFind(reboundCond, tLabel("t")).status == sxSat
    check pinFind(reboundCondKept, tLabel("t")).status == sxSat
    check pinFind(reboundCondKeptBad, tLabel("t")).status == sxUnsat
    check pinFind(reboundNil, tLabel("t")).status == sxSat
    check pinFind(reboundNotNil, tLabel("t")).status == sxUnsat

  test "the rebound variable leaves the original object alone":
    check pinFind(otherUntouched, tLabel("t")).status == sxSat
    check pinFind(otherUntouchedIs9, tLabel("t")).status == sxUnsat

  test "a write by name, and a write before a raise, are seen":
    check pinFind(byNameThenPtr, tLabel("t")).status == sxSat
    check pinFind(byNameThenPtrStale, tLabel("t")).status == sxUnsat
    check pinFind(raisedAfterWrite, tLabel("t")).status == sxSat
    check pinFind(raisedAfterWriteStale, tLabel("t")).status == sxUnsat
