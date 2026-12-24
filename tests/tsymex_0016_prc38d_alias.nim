## RFC-0016 PRC-38d -- an alias of an `except ... as e` binding tested with
## `of`. `let f = e` is the caught object,
## so `f of T` is decided over the record the arm holds for `e` (PRC-38c),
## the same `inFlightIsA` and split targets. A `var f = e` (written later or
## not), `e` passed to a routine, and an alias used any other way hold
## no record the walk follows and are declined by name, never answered on the
## old record.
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

proc opqVE(a: int) {.symexOpaque, raises: [CatchableError].} =
  if a > -1000: raise newException(ValueError, "v")

proc opqG(a: int) {.symexOpaque, raises: [B].} =
  if a > -1000: raise newException(G[int], "m")

# ---- `let f = e`: the caught object ---------------------------------------
proc letSame(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let f = e
    if f of G[int]:
      symexTarget("t")

proc letOther(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError as e:
    let f = e
    if f of G[int]:
      symexTarget("t")

proc letBoth(x: int) =         # the alias and the binding agree
  try:
    raise newException(GG[int], "m")
  except B as e:
    let f = e
    if f of G[int] and e of GG[int] and f of CatchableError:
      symexTarget("t")

proc letNotDesc(x: int) =
  try:
    raise newException(G[int], "m")
  except B as e:
    let f = e
    if f of GG[int]:
      symexTarget("t")

proc varNever(x: int) =        # a `var` never written again is the same
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    var f = e
    if f of G[int]:
      symexTarget("t")

proc letNested(x: int) =       # inside the inner arm `f` is still the outer
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let f = e
    try:
      raise newException(ValueError, "v")
    except ValueError:
      if f of G[int]:
        symexTarget("t")

proc letNestedOther(x: int) =
  try:
    raise newException(ValueError, "v")
  except CatchableError as e:
    let f = e
    try:
      raise newException(G[int], "m")
    except B:
      if f of G[int]:
        symexTarget("t")

# ---- an opaque raise: the record is a bound -------------------------------
proc opqLet(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqVE(x)
  except CatchableError as e:
    let f = e
    if f of ValueError:
      symexTarget("t")

proc opqLetKeyError(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqVE(x)
  except CatchableError as e:
    let f = e
    if f of KeyError:
      symexTarget("t")

proc opqGLet(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqG(x)
  except B as e:
    let f = e
    if f of G[int]:
      symexTarget("t")

proc opqGLetString(x: int) =
  symexAssume(x > 0 and x < 10)
  try:
    opqG(x)
  except B as e:
    let f = e
    if f of G[string]:
      symexTarget("t")

# ---- declined by name -----------------------------------------------------
proc varReassigned(x: int) =   # `f` holds the NEW object
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    var f = e
    f = newException(ValueError, "v")
    if f of G[int]:
      symexTarget("t")

proc varReassignedSat(x: int) =
  try:
    raise newException(ValueError, "v")
  except CatchableError as e:
    var f = e
    f = newException(G[int], "m")
    if f of G[int]:
      symexTarget("t")

proc ofHelper(x: ref CatchableError): bool = x of G[int]

proc passed(x: int) =          # `e` handed to a routine
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if ofHelper(e):
      symexTarget("t")

proc aliasRaised(x: int) =     # the alias is used beyond `of`
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let f = e
    if f of G[int]:
      raise f

proc aliasReraise(x: int) =
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      let f = e
      if f of G[int]:
        raise f
  except G[int]:
    symexTarget("t")

proc aliasChain(x: int) =      # an alias of an alias
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let f = e
    let g = f
    if g of G[int]:
      symexTarget("t")

suite "PRC-38d an alias of an `as e` binding tested with `of`":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 998

  test "native":
    check "t" in nativeRun(letSame(1)).hits
    check "t" notin nativeRun(letOther(1)).hits
    check "t" in nativeRun(letBoth(1)).hits
    check "t" notin nativeRun(letNotDesc(1)).hits
    check "t" in nativeRun(varNever(1)).hits
    check "t" in nativeRun(opqLet(1)).hits
    check "t" notin nativeRun(opqLetKeyError(1)).hits
    check "t" in nativeRun(opqGLet(1)).hits
    check "t" notin nativeRun(opqGLetString(1)).hits
    check "t" notin nativeRun(varReassigned(1)).hits
    check "t" in nativeRun(varReassignedSat(1)).hits
    check "t" in nativeRun(passed(1)).hits
    check "t" in nativeRun(aliasChain(1)).hits
    when not defined(cpp):   # C++ crashes leaving a nested arm
      check "t" in nativeRun(letNested(1)).hits
      check "t" notin nativeRun(letNestedOther(1)).hits

  test "a literal raise: exact":
    let r = pinFind(letSame, tLabel("t"))
    check r.status == sxSat
    check pinFind(letOther, tLabel("t")).status == sxUnsat
    let b = pinFind(letBoth, tLabel("t"))
    check b.status == sxSat
    check pinFind(letNotDesc, tLabel("t")).status == sxUnsat

  test "the alias keeps what the binding caught across a nested arm":
    when not defined(cpp):
      let r = pinFind(letNested, tLabel("t"))
      check r.status == sxSat
      check pinFind(letNestedOther, tLabel("t")).status == sxUnsat
    else:
      check pinFind(letNested, tLabel("t")).status in {sxSat, sxUnknown}

  test "an opaque raise: the bound is split on the tested subtype":
    let r = pinFind(opqLet, tLabel("t"))
    check r.status == sxSat
    let u = pinFind(opqLetKeyError, tLabel("t"))
    check u.status == sxUnknown
    check u.errors.hasKind(feReplayRefuted)
    let g = pinFind(opqGLet, tLabel("t"))
    check g.status == sxSat
    let gu = pinFind(opqGLetString, tLabel("t"))
    check gu.status == sxUnknown
    check gu.errors.hasKind(feReplayRefuted)

  test "a reassigned var copy is declined, never answered on the old record":
    let a = pinFind(varReassigned, tLabel("t"))
    check a.status == sxUnknown
    let b = pinFind(varReassignedSat, tLabel("t"))
    check b.status == sxUnknown

  test "a never-written var copy is declined (PRC-38e)":
    # `assignedAfterInit` reads the `of` infix as a call handed `f`, so a
    # `var` is conservatively written; the copy is not an alias.
    check pinFind(varNever, tLabel("t")).status == sxUnknown

  test "e passed to a routine, an alias used beyond of, a chain: declined":
    check pinFind(passed, tLabel("t")).status == sxUnknown
    check pinFind(aliasRaised, tLabel("t")).status == sxUnknown
    check pinFind(aliasReraise, tLabel("t")).status == sxUnknown
    check pinFind(aliasChain, tLabel("t")).status == sxUnknown
