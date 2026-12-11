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

template sat(fn: untyped; nm: string) =
  check pinExact(fn, cellKey(faGeneric, "prc38/" & nm)).status == sxSat

template unsat(fn: untyped; nm: string) =
  check pinExact(fn, cellKey(faGeneric, "prc38/" & nm)).status == sxUnsat

suite "PRC-38 generic exception model":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 774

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

  test "of on getCurrentException: declined by name (PRC-38b)":
    # `getCurrentException() of G[int]` is not modelled: the exception is
    # an unresolved ref (`heUnresolvedRef`). Native: the same-instantiation
    # twin reaches the label and the other does not.
    check "hit" in nativeRun(ofSame(0)).hits
    check "hit" notin nativeRun(ofOther(0)).hits
    pinDecline(ofSame, cellKey(faGeneric, "prc38/of-sat"), heUnresolvedRef)
    pinDecline(ofOther, cellKey(faGeneric, "prc38/of-unsat"), heUnresolvedRef)
