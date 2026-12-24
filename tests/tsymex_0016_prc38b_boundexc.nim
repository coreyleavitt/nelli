## RFC-0016 PRC-38b -- `getCurrentException() of T` where the in-flight
## exception's type is a BOUND, not the exact dynamic type. An opaque call
## that may raise `CatchableError` raises, natively, any subtype of it; a
## `raise e` of a value whose static type is `CatchableError` raises its
## dynamic type. The walk raises the bound; a test against a strict subtype
## must be decided over the subtypes the program names (`raiseSplit` splits
## on every `of` target as on every `try` arm), and never answered false
## where the object may be that subtype.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers
import std/[options, tables]
import nelli/smt/types
import nelli/smt/exn_hierarchy
import nelli/smt/runtime_exceptions

proc hasKind(errs: seq[SymexErrorInfo], k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

type
  B = object of CatchableError
  G[T] = object of B
  SubA = object of ValueError
  SubB = object of ValueError

proc opqVE(a: int) {.symexOpaque, raises: [CatchableError].} =
  if a > -1000: raise newException(ValueError, "v")

proc opqG(a: int) {.symexOpaque, raises: [B].} =
  if a > -1000: raise newException(G[int], "m")

proc opqSubA(a: int) {.symexOpaque, raises: [ValueError].} =
  if a > -1000: raise newException(SubA, "m")

proc opqOfValueError(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqVE(x)
  except CatchableError:
    if getCurrentException() of ValueError:
      symexTarget("t")

proc opqOfKeyError(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqVE(x)
  except CatchableError:
    if getCurrentException() of KeyError:
      symexTarget("t")

proc opqOfIOError(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqVE(x)
  except CatchableError:
    if getCurrentException() of IOError:
      symexTarget("t")

proc opqOfGInt(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqG(x)
  except B:
    if getCurrentException() of G[int]:
      symexTarget("t")

proc opqOfGString(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqG(x)
  except B:
    if getCurrentException() of G[string]:
      symexTarget("t")

proc opqOfSubA(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqSubA(x)
  except ValueError:
    if getCurrentException() of SubA:
      symexTarget("t")

proc opqOfSubB(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqSubA(x)
  except ValueError:
    if getCurrentException() of SubB:
      symexTarget("t")

proc raiseIt(e: ref CatchableError) =
  raise e

proc paramOfValueError(x: int) =
  try:
    raiseIt(newException(ValueError, "v"))
  except CatchableError:
    if getCurrentException() of ValueError:
      symexTarget("t")

proc letOfValueError(x: int) =
  let e: ref CatchableError = newException(ValueError, "v")
  try:
    raise e
  except CatchableError:
    if getCurrentException() of ValueError:
      symexTarget("t")

proc letOfKeyError(x: int) =
  let e: ref CatchableError = newException(ValueError, "v")
  try:
    raise e
  except CatchableError:
    if getCurrentException() of KeyError:
      symexTarget("t")

proc reraiseOfSubA(x: int) =    # a re-raise keeps the bound
  symexAssume(x > 0 and x < 10)
  try:
    try:
      opqSubA(x)
    except ValueError:
      raise
  except ValueError:
    if getCurrentException() of SubA:
      symexTarget("t")

proc finallyOfSubA(x: int) =    # a `finally` re-routing the raise keeps it
  symexAssume(x > 0 and x < 10)
  try:
    try:
      opqSubA(x)
    finally:
      discard
  except ValueError:
    if getCurrentException() of SubA:
      symexTarget("t")

suite "PRC-38b a bound in-flight exception":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 995

  test "native":
    check "t" in nativeRun(opqOfValueError(1)).hits
    check "t" notin nativeRun(opqOfKeyError(1)).hits
    check "t" notin nativeRun(opqOfIOError(1)).hits
    check "t" in nativeRun(opqOfGInt(1)).hits
    check "t" notin nativeRun(opqOfGString(1)).hits
    check "t" in nativeRun(opqOfSubA(1)).hits
    check "t" notin nativeRun(opqOfSubB(1)).hits
    check "t" in nativeRun(letOfValueError(1)).hits
    check "t" notin nativeRun(letOfKeyError(1)).hits
    check "t" in nativeRun(paramOfValueError(1)).hits
    check "t" in nativeRun(reraiseOfSubA(1)).hits
    check "t" in nativeRun(finallyOfSubA(1)).hits

  # An opaque call's raise is known by its declared type only: the object may
  # be of a subtype, so `of ValueError` over a `CatchableError` raise is
  # reachable (it was a false sxUnsat). The refuting twins name a subtype the
  # raise is split on: its fork's hit is a candidate the replay refutes, so
  # the verdict is sxUnknown (feReplayRefuted), never sxSat.
  test "opaque raise of CatchableError, of ValueError":
    let r = pinFind(opqOfValueError, tLabel("t"))
    check r.status == sxSat
    for fn in [pinFind(opqOfKeyError, tLabel("t")),
               pinFind(opqOfIOError, tLabel("t"))]:
      check fn.status == sxUnknown
      check fn.errors.hasKind(feReplayRefuted)

  test "opaque generic raise":
    let r = pinFind(opqOfGInt, tLabel("t"))
    check r.status == sxSat
    let u = pinFind(opqOfGString, tLabel("t"))
    check u.status == sxUnknown
    check u.errors.hasKind(feReplayRefuted)

  test "opaque raise of a user subtype":
    let r = pinFind(opqOfSubA, tLabel("t"))
    check r.status == sxSat
    let u = pinFind(opqOfSubB, tLabel("t"))
    check u.status == sxUnknown
    check u.errors.hasKind(feReplayRefuted)

  test "the bound survives a re-raise and a finally":
    let r = pinFind(reraiseOfSubA, tLabel("t"))
    check r.status == sxSat
    let f = pinFind(finallyOfSubA, tLabel("t"))
    check f.status == sxSat

  test "raise e of a local holding a ValueError":
    let r = pinFind(letOfValueError, tLabel("t"))
    check r.status == sxSat
    check pinFind(letOfKeyError, tLabel("t")).status == sxUnsat

  test "raise e of a parameter of static type CatchableError: declined":
    # The dynamic type is not the static one; no static type names it
    # (`eeUnknownExnType`), so the walk is never answered false.
    let u = pinFind(paramOfValueError, tLabel("t"))
    check u.status == sxUnknown
    check u.errors.hasKind(eeUnknownExnType)

suite "PRC-38b the in-flight test over a bound record":
  # The parse records every `of T` target, so a program the walk reaches is
  # always split on its tests; this is the walk's own guard for a bound
  # record and a strict subtype it was not split on (a test the split did
  # not see declines, `heUnresolvedRef`, instead of answering false).
  const none0 = newSeq[string]()
  let tbl = exnTypeTable
  let uh = initTable[string, string]()

  test "a bound record is not told from a subtype it was not split on":
    check inFlightIsA("CatchableError", "ValueError", true, none0, tbl, uh).isNone
    check inFlightIsA("ValueError", "KeyError", true, none0, tbl, uh).isNone

  test "a split subtype, an ancestor and the type itself are decided":
    check inFlightIsA("CatchableError", "ValueError", true, @["ValueError"],
                      tbl, uh) == some(false)
    check inFlightIsA("ValueError", "CatchableError", true, none0, tbl, uh) ==
      some(true)
    check inFlightIsA("ValueError", "ValueError", true, none0, tbl, uh) ==
      some(true)
    check inFlightIsA("ValueError", "IOError", true, none0, tbl, uh) ==
      some(false)

  test "an exact record is decided":
    check inFlightIsA("CatchableError", "ValueError", false, none0, tbl, uh) ==
      some(false)
