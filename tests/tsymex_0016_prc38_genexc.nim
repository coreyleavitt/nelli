## RFC-0016 PRC-38 -- an exact generic exception model. A generic exception
## object type is a distinct type per instantiation: `except G[int]` does not
## catch a `G[string]`, and both are caught by `except B` (G's declared base)
## and by any ancestor of `B`. Each shape has a sat twin and a refuting twin,
## judged by the native replay.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  B = object of CatchableError
  G[T] = object of B
  GG[T] = object of G[T]      # a generic base chain
  GD[T] = object of Defect    # a generic Defect

# ---- the matching instantiation is caught ---------------------------------
proc catchSame(x: int) =
  try:
    raise newException(G[int], "m")
  except G[int]:
    symexTarget("hit")

proc missOther(x: int) =
  try:
    raise newException(G[string], "m")
  except G[int]:
    symexTarget("hit")

# ---- a different instantiation: not by G[int], but by B -------------------
proc otherThenBase(x: int) =
  try:
    raise newException(G[string], "m")
  except G[int]:
    discard
  except B:
    symexTarget("hit")

proc baseFirstOther(x: int) =
  try:
    raise newException(G[string], "m")
  except G[int]:
    symexTarget("hit")
  except B:
    discard

# ---- CatchableError catches; ValueError does not --------------------------
proc catchableCatches(x: int) =
  try:
    raise newException(G[ValueError], "m")
  except CatchableError:
    symexTarget("hit")

proc valueErrorMisses(x: int) =
  try:
    raise newException(G[ValueError], "m")
  except ValueError:
    symexTarget("hit")
  except CatchableError:
    discard

# ---- a generic base chain --------------------------------------------------
proc chainUp(x: int) =
  try:
    raise newException(GG[int], "m")
  except G[int]:
    symexTarget("hit")

proc chainUpBase(x: int) =
  try:
    raise newException(GG[int], "m")
  except B:
    symexTarget("hit")

proc chainDown(x: int) =       # an ancestor does not satisfy a descendant
  try:
    raise newException(G[int], "m")
  except GG[int]:
    symexTarget("hit")
  except B:
    discard

proc chainOtherArg(x: int) =   # the base is G[T] for THIS T
  try:
    raise newException(GG[int], "m")
  except G[string]:
    symexTarget("hit")
  except B:
    discard

# ---- an except type list ---------------------------------------------------
proc listHas(x: int) =
  try:
    raise newException(G[string], "m")
  except ValueError, G[string]:
    symexTarget("hit")

proc listLacks(x: int) =
  try:
    raise newException(G[string], "m")
  except ValueError, G[int]:
    symexTarget("hit")
  except B:
    discard

# ---- Defect versus CatchableError ------------------------------------------
proc defectCaught(x: int) =
  try:
    raise newException(GD[int], "m")
  except Defect:
    symexTarget("hit")

proc defectNotCatchable(x: int) =
  try:
    raise newException(GD[int], "m")
  except CatchableError:
    symexTarget("hit")
  except Defect:
    discard

# ---- `of` on getCurrentException -------------------------------------------
proc ofSame(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError:
    if getCurrentException() of G[int]:
      symexTarget("hit")

proc ofOther(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError:
    if getCurrentException() of G[int]:
      symexTarget("hit")

proc ofBaseB(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError:
    if getCurrentException() of B:
      symexTarget("hit")

proc ofCatchable(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError:
    if getCurrentException() of CatchableError:
      symexTarget("hit")

proc ofValueError(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError:
    if getCurrentException() of ValueError:
      symexTarget("hit")

proc ofChainUp(x: int) =          # a descendant instantiation is a G[int]
  try:
    raise newException(GG[int], "m")
  except CatchableError:
    if getCurrentException() of G[int]:
      symexTarget("hit")

proc ofChainDown(x: int) =        # an ancestor is not a descendant
  try:
    raise newException(G[int], "m")
  except CatchableError:
    if getCurrentException() of GG[int]:
      symexTarget("hit")

proc ofNotInHandler(x: int) =     # natively nil: `of` is false
  if getCurrentException() of G[int]:
    symexTarget("hit")

proc ofBoundSame(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if e of G[int]:
      symexTarget("hit")

proc ofBoundOther(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError as e:
    if e of G[int]:
      symexTarget("hit")

template sat(fn: untyped; nm: string) =
  check pinExact(fn, cellKey(faGeneric, "prc38/" & nm)).status == sxSat

template unsat(fn: untyped; nm: string) =
  check pinExact(fn, cellKey(faGeneric, "prc38/" & nm)).status == sxUnsat

suite "PRC-38 generic exception model":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 995

  test "the matching instantiation is caught":
    sat(catchSame, "same-sat")
    unsat(missOther, "same-unsat")

  test "a different instantiation: not by G[int], by its base B":
    sat(otherThenBase, "base-sat")
    unsat(baseFirstOther, "base-unsat")

  test "CatchableError catches, ValueError does not":
    sat(catchableCatches, "catchable-sat")
    unsat(valueErrorMisses, "catchable-unsat")

  test "a generic base chain":
    sat(chainUp, "chain-sat")
    sat(chainUpBase, "chain-base-sat")
    unsat(chainDown, "chain-down-unsat")
    unsat(chainOtherArg, "chain-arg-unsat")

  test "an except type list":
    sat(listHas, "list-sat")
    unsat(listLacks, "list-unsat")

  test "Defect is not CatchableError":
    sat(defectCaught, "defect-sat")
    unsat(defectNotCatchable, "defect-unsat")

  test "of on getCurrentException (PRC-38b)":
    # Native: the same-instantiation twin reaches the label, the other not.
    check "hit" in nativeRun(ofSame(0)).hits
    check "hit" notin nativeRun(ofOther(0)).hits
    sat(ofSame, "of-sat")
    unsat(ofOther, "of-unsat")

  test "of on getCurrentException: base, ancestor, chain (PRC-38b)":
    check "hit" in nativeRun(ofBaseB(0)).hits
    check "hit" in nativeRun(ofCatchable(0)).hits
    check "hit" notin nativeRun(ofValueError(0)).hits
    check "hit" in nativeRun(ofChainUp(0)).hits
    check "hit" notin nativeRun(ofChainDown(0)).hits
    sat(ofBaseB, "of-base-sat")
    sat(ofCatchable, "of-catchable-sat")
    unsat(ofValueError, "of-valueerror-unsat")
    sat(ofChainUp, "of-chain-sat")
    unsat(ofChainDown, "of-chain-unsat")

  test "of on getCurrentException outside a handler: declined by name":
    # Native: getCurrentException() is nil there, so `of` is false. The
    # walk declines as `getCurrentException()` does (`eeNotInHandler`).
    check "hit" notin nativeRun(ofNotInHandler(0)).hits
    pinDecline(ofNotInHandler, cellKey(faGeneric, "prc38/of-nohandler"),
               eeNotInHandler)

  test "of on a bound `except ... as e` exception: declined by name (PRC-38c)":
    # Native: the same-instantiation twin reaches the label, the other does
    # not. The bound exception is a ref value the walk does not tie to the
    # in-flight record, so the test declines (`heUnresolvedRef`); lifted by
    # PRC-38c.
    check "hit" in nativeRun(ofBoundSame(0)).hits
    check "hit" notin nativeRun(ofBoundOther(0)).hits
    pinDecline(ofBoundSame, cellKey(faGeneric, "prc38/ofb-sat"), heUnresolvedRef)
    pinDecline(ofBoundOther, cellKey(faGeneric, "prc38/ofb-unsat"), heUnresolvedRef)
