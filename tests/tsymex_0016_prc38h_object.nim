## RFC-0016 PRC-38h -- the handler's `as e` IS the object the raise carried.
## A raise of an exception type with fields of its own carries the object it
## built (`Path.raiseCell`, per path), the handler's prologue binds `e` to it
## (`iekGetCurrentExnCell`), so `e.code`, a cast of `e` to its dynamic type and
## `addr e` are ordinary heap operations. Every verdict is native-checked, and
## each has a refuting twin: reading `code` off a cell that did not carry the
## raised object's fields would be free, a false `sxSat` for a wrong code.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers
import nelli/smt/types

proc hasKind(errs: seq[SymexErrorInfo], k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

type
  CodeErr = object of CatchableError
    code: int

proc codeHelper(x: ref CatchableError): bool = x of CodeErr
proc getCode(x: ref CodeErr): int = x.code
proc readCodeP(p: ptr (ref CodeErr)): int = p[].code

# -- a read of e.code in the arm ------------------------------------------
proc fieldRead(x: int) =                # code = x: sat at x == 8
  try:
    raise (ref CodeErr)(msg: "m", code: x)
  except CodeErr as e:
    if e.code == 8:
      symexTarget("t")

proc fieldSeven(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    if e.code == 7:
      symexTarget("t")

proc fieldSevenIs8(x: int) =            # refuting: the raised code is 7
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    if e.code == 8:
      symexTarget("t")

proc fieldZeroIs8(x: int) =             # refuting: newException leaves code 0
  try:
    raise newException(CodeErr, "m")
  except CodeErr as e:
    if e.code == 8:
      symexTarget("t")

proc fieldZero(x: int) =
  try:
    raise newException(CodeErr, "m")
  except CodeErr as e:
    if e.code == 0:
      symexTarget("t")

# -- through a callee -------------------------------------------------------
proc calleeSeven(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    if getCode(e) == 7:
      symexTarget("t")

proc calleeSevenIs8(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    if getCode(e) == 8:
      symexTarget("t")

# -- a cast of the binding -----------------------------------------------
proc castSeven(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CatchableError as e:
    if codeHelper(e) and ((ref CodeErr)(e)).code == 7:
      symexTarget("t")

proc castSevenIs8(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CatchableError as e:
    if codeHelper(e) and ((ref CodeErr)(e)).code == 8:
      symexTarget("t")

proc castLet(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CatchableError as e:
    let c = (ref CodeErr)(e)
    if c.code == 7:
      symexTarget("t")

proc castLetIs8(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CatchableError as e:
    let c = (ref CodeErr)(e)
    if c.code == 8:
      symexTarget("t")

# -- the address of e: declined by name (PRC-38j) --------------------------
proc addrPlain(x: int) =                # the same decline with no exception
  let r = (ref CodeErr)(msg: "m", code: 7)
  var q = r
  if readCodeP(addr q) == 7:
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

# -- re-raise of e keeps the object ------------------------------------------
proc reraiseSeven(x: int) =
  try:
    try:
      raise (ref CodeErr)(msg: "m", code: 7)
    except CodeErr as e:
      if getCode(e) == 7:
        raise e
  except CodeErr as e2:
    if e2.code == 7:
      symexTarget("t")

proc reraiseSevenIs8(x: int) =
  try:
    try:
      raise (ref CodeErr)(msg: "m", code: 7)
    except CodeErr as e:
      if getCode(e) == 7:
        raise e
  except CodeErr as e2:
    if e2.code == 8:
      symexTarget("t")

# -- a finally between the raise and the handler ---------------------------
proc finallySeven(x: int) =
  var n = 0
  try:
    try:
      raise (ref CodeErr)(msg: "m", code: 7)
    finally:
      n = n + 1
  except CodeErr as e:
    if e.code == 7 and n == 1:
      symexTarget("t")

proc finallySevenIs8(x: int) =
  var n = 0
  try:
    try:
      raise (ref CodeErr)(msg: "m", code: 7)
    finally:
      n = n + 1
  except CodeErr as e:
    if e.code == 8:
      symexTarget("t")

# -- the carry is per path -----------------------------------------------------
proc forkSeven(x: int) =
  try:
    if x > 0:
      raise (ref CodeErr)(msg: "a", code: 7)
    else:
      raise (ref CodeErr)(msg: "b", code: 3)
  except CodeErr as e:
    if e.code == 7 and x > 0:
      symexTarget("t")

proc forkMixed(x: int) =                # refuting: code 7 only when x > 0
  try:
    if x > 0:
      raise (ref CodeErr)(msg: "a", code: 7)
    else:
      raise (ref CodeErr)(msg: "b", code: 3)
  except CodeErr as e:
    if e.code == 7 and x <= 0:
      symexTarget("t")

# -- a nested try: the inner handler's object does not reach the outer ----------
proc nestedOwn(x: int) =
  try:
    try:
      raise (ref CodeErr)(msg: "a", code: 9)
    except CodeErr:
      discard
    raise (ref CodeErr)(msg: "b", code: 7)
  except CodeErr as e:
    if e.code == 7:
      symexTarget("t")

proc nestedStale(x: int) =              # refuting: the outer one is 7, not 9
  try:
    try:
      raise (ref CodeErr)(msg: "a", code: 9)
    except CodeErr:
      discard
    raise (ref CodeErr)(msg: "b", code: 7)
  except CodeErr as e:
    if e.code == 9:
      symexTarget("t")

proc nestedLeak(x: int) =               # refuting: a ValueError is no CodeErr
  try:
    try:
      raise (ref CodeErr)(msg: "a", code: 9)
    except CodeErr:
      discard
    raise newException(ValueError, "v")
  except CatchableError as e:
    if codeHelper(e):
      symexTarget("t")

proc nestedNoLeak(x: int) =
  try:
    try:
      raise (ref CodeErr)(msg: "a", code: 9)
    except CodeErr:
      discard
    raise newException(ValueError, "v")
  except CatchableError as e:
    if not codeHelper(e):
      symexTarget("t")

suite "PRC-38h the handler's as-e is the raised object":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1017

  test "native":
    check "t" in nativeRun(fieldRead(8)).hits
    check "t" notin nativeRun(fieldRead(7)).hits
    check "t" in nativeRun(fieldSeven(1)).hits
    check "t" notin nativeRun(fieldSevenIs8(1)).hits
    check "t" notin nativeRun(fieldZeroIs8(1)).hits
    check "t" in nativeRun(fieldZero(1)).hits
    check "t" in nativeRun(calleeSeven(1)).hits
    check "t" notin nativeRun(calleeSevenIs8(1)).hits
    check "t" in nativeRun(castSeven(1)).hits
    check "t" notin nativeRun(castSevenIs8(1)).hits
    check "t" in nativeRun(castLet(1)).hits
    check "t" notin nativeRun(castLetIs8(1)).hits
    check "t" in nativeRun(addrSeven(1)).hits
    check "t" notin nativeRun(addrSevenIs8(1)).hits
    check "t" in nativeRun(addrPlain(1)).hits
    check "t" in nativeRun(reraiseSeven(1)).hits
    check "t" notin nativeRun(reraiseSevenIs8(1)).hits
    check "t" in nativeRun(finallySeven(1)).hits
    check "t" notin nativeRun(finallySevenIs8(1)).hits
    check "t" in nativeRun(forkSeven(1)).hits
    check "t" notin nativeRun(forkSeven(0)).hits
    check "t" notin nativeRun(forkMixed(1)).hits
    check "t" notin nativeRun(forkMixed(0)).hits
    check "t" in nativeRun(nestedOwn(1)).hits
    check "t" notin nativeRun(nestedStale(1)).hits
    check "t" notin nativeRun(nestedLeak(1)).hits
    check "t" in nativeRun(nestedNoLeak(1)).hits

  test "e.code in the arm":
    check pinFind(fieldRead, tLabel("t")).status == sxSat
    check pinFind(fieldSeven, tLabel("t")).status == sxSat
    check pinFind(fieldSevenIs8, tLabel("t")).status == sxUnsat
    check pinFind(fieldZero, tLabel("t")).status == sxSat
    check pinFind(fieldZeroIs8, tLabel("t")).status == sxUnsat

  test "through a callee":
    check pinFind(calleeSeven, tLabel("t")).status == sxSat
    check pinFind(calleeSevenIs8, tLabel("t")).status == sxUnsat

  test "a cast of the binding":
    check pinFind(castSeven, tLabel("t")).status == sxSat
    check pinFind(castSevenIs8, tLabel("t")).status == sxUnsat
    check pinFind(castLet, tLabel("t")).status == sxSat
    check pinFind(castLetIs8, tLabel("t")).status == sxUnsat

  test "PRC-38j: the address of a ref local, e included, is declined by name":
    # The walk keeps no address cell of a `ref` variable (`walkAddrCell`, S8ax):
    # a plain `var q = r` declines the same way, so it is no property of the
    # raised object. Never a verdict: the refuting twin is as declined.
    for f in [pinFind(addrSeven, tLabel("t")),
              pinFind(addrSevenIs8, tLabel("t")),
              pinFind(addrPlain, tLabel("t"))]:
      check f.status == sxUnknown
      check f.errors.hasKind(feUnsupportedOp)

  test "a re-raise of e keeps the object":
    check pinFind(reraiseSeven, tLabel("t")).status == sxSat
    check pinFind(reraiseSevenIs8, tLabel("t")).status == sxUnsat

  test "a finally between the raise and the handler keeps the object":
    check pinFind(finallySeven, tLabel("t")).status == sxSat
    check pinFind(finallySevenIs8, tLabel("t")).status == sxUnsat

  test "the object is carried per path":
    check pinFind(forkSeven, tLabel("t")).status == sxSat
    check pinFind(forkMixed, tLabel("t")).status == sxUnsat

  test "an inner handler's object does not reach the outer":
    check pinFind(nestedOwn, tLabel("t")).status == sxSat
    check pinFind(nestedStale, tLabel("t")).status == sxUnsat
    check pinFind(nestedLeak, tLabel("t")).status == sxUnsat
    check pinFind(nestedNoLeak, tLabel("t")).status == sxSat
