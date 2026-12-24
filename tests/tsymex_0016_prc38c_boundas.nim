## RFC-0016 PRC-38c -- `e of T` over an `except ... as e` binding, decided
## over the same in-flight record `getCurrentException() of T` is (PRC-38b):
## the arm holds what it caught in a slot (`ExceptHandler.bindSlot`, as for
## `raise e`), the `of` reads that record's raised type id through
## `inFlightIsA`, and its target joins `raiseSplit`'s targets. An exact
## record is decided; a bound record (an opaque call's declared type) tested
## against a strict subtype is split, and its refuting twin is the replay's
## `sxUnknown`/`feReplayRefuted`, never `sxSat`.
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
  B = object of CatchableError
  G[T] = object of B
  GG[T] = object of G[T]
  SubA = object of ValueError
  SubB = object of ValueError

proc opqVE(a: int) {.symexOpaque, raises: [CatchableError].} =
  if a > -1000: raise newException(ValueError, "v")

proc opqG(a: int) {.symexOpaque, raises: [B].} =
  if a > -1000: raise newException(G[int], "m")

proc opqSubA(a: int) {.symexOpaque, raises: [ValueError].} =
  if a > -1000: raise newException(SubA, "m")

# ---- a literal raise: the record is exact ---------------------------------
proc litSame(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if e of G[int]:
      symexTarget("t")

proc litOther(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError as e:
    if e of G[int]:
      symexTarget("t")

proc litBase(x: int) =        # an ancestor and a descendant test
  try:
    raise newException(GG[int], "m")
  except B as e:
    if e of G[int] and e of GG[int] and e of CatchableError:
      symexTarget("t")

proc litNotDesc(x: int) =     # a raised G[int] is not a GG[int]
  try:
    raise newException(G[int], "m")
  except B as e:
    if e of GG[int]:
      symexTarget("t")

# ---- the binding is not the in-flight exception ---------------------------
proc nestedSame(x: int) =     # inside the inner arm `e` is still the outer
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    try:
      raise newException(ValueError, "v")
    except ValueError:
      if e of G[int]:
        symexTarget("t")

proc nestedOther(x: int) =    # the in-flight is G[int] only through `e`
  try:
    raise newException(ValueError, "v")
  except CatchableError as e:
    try:
      raise newException(G[int], "m")
    except B:
      if e of G[int]:
        symexTarget("t")

# ---- an opaque raise: the record is a bound -------------------------------
proc opqVEOf(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqVE(x)
  except CatchableError as e:
    if e of ValueError:
      symexTarget("t")

proc opqVEOfKeyError(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqVE(x)
  except CatchableError as e:
    if e of KeyError:
      symexTarget("t")

proc opqGOf(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqG(x)
  except B as e:
    if e of G[int]:
      symexTarget("t")

proc opqGOfString(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqG(x)
  except B as e:
    if e of G[string]:
      symexTarget("t")

proc opqSubAOf(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqSubA(x)
  except ValueError as e:
    if e of SubA:
      symexTarget("t")

proc opqSubAOfB(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqSubA(x)
  except ValueError as e:
    if e of SubB:
      symexTarget("t")

# ---- an alias of the binding: not tied to the record, declined by name ----
proc aliasLet(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let f = e
    if f of G[int]:
      symexTarget("t")

proc aliasReassigned(x: int) =  # `e` itself cannot be assigned to
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    var f = e
    f = newException(ValueError, "v")
    if f of G[int]:
      symexTarget("t")

suite "PRC-38c e of T over an `as e` binding":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 996

  test "native":
    check "t" in nativeRun(litSame(1)).hits
    check "t" notin nativeRun(litOther(1)).hits
    check "t" in nativeRun(litBase(1)).hits
    check "t" notin nativeRun(litNotDesc(1)).hits
    check "t" in nativeRun(opqVEOf(1)).hits
    check "t" notin nativeRun(opqVEOfKeyError(1)).hits
    check "t" in nativeRun(opqGOf(1)).hits
    check "t" notin nativeRun(opqGOfString(1)).hits
    check "t" in nativeRun(opqSubAOf(1)).hits
    check "t" notin nativeRun(opqSubAOfB(1)).hits
    check "t" in nativeRun(aliasLet(1)).hits
    check "t" notin nativeRun(aliasReassigned(1)).hits
    when not defined(cpp):   # C++ crashes leaving a nested arm
      check "t" in nativeRun(nestedSame(1)).hits
      check "t" notin nativeRun(nestedOther(1)).hits

  test "a literal raise: exact":
    let r = pinFind(litSame, tLabel("t"))
    check r.status == sxSat
    check pinFind(litOther, tLabel("t")).status == sxUnsat
    let b = pinFind(litBase, tLabel("t"))
    check b.status == sxSat
    check pinFind(litNotDesc, tLabel("t")).status == sxUnsat

  test "the binding keeps what it caught across a nested arm":
    when not defined(cpp):
      let r = pinFind(nestedSame, tLabel("t"))
      check r.status == sxSat
      check pinFind(nestedOther, tLabel("t")).status == sxUnsat
    else:
      # C++ declines every exit of an arm nested in an arm (HRV-21c).
      check pinFind(nestedSame, tLabel("t")).status in {sxSat, sxUnknown}

  test "an opaque raise: the bound is split on the tested subtype":
    let r = pinFind(opqVEOf, tLabel("t"))
    check r.status == sxSat
    let u = pinFind(opqVEOfKeyError, tLabel("t"))
    check u.status == sxUnknown
    check u.errors.hasKind(feReplayRefuted)

  test "an opaque generic raise":
    let r = pinFind(opqGOf, tLabel("t"))
    check r.status == sxSat
    let u = pinFind(opqGOfString, tLabel("t"))
    check u.status == sxUnknown
    check u.errors.hasKind(feReplayRefuted)

  test "an opaque raise of a user subtype":
    let r = pinFind(opqSubAOf, tLabel("t"))
    check r.status == sxSat
    let u = pinFind(opqSubAOfB, tLabel("t"))
    check u.status == sxUnknown
    check u.errors.hasKind(feReplayRefuted)

  test "an alias of the binding is declined by name (PRC-38d)":
    # `e` is no local the walk binds, so a read of it other than `e of T`,
    # `raise e` or `e.msg` is unbound: `let f = e` reads it
    # (`feGlobalReadUnmodelled`, the symptom PRC-38b measured for `e of T`),
    # and a `var f = e` copy is a ref the walk does not resolve.
    let a = pinFind(aliasLet, tLabel("t"))
    check a.status == sxUnknown
    check a.errors.hasKind(feGlobalReadUnmodelled)
    let b = pinFind(aliasReassigned, tLabel("t"))
    check b.status == sxUnknown
    check b.errors.hasKind(feGlobalReadUnmodelled) or
          b.errors.hasKind(heUnresolvedRef)
