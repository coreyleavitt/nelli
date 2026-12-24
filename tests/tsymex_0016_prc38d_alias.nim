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

proc varNeverOther(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError as e:
    var f = e
    if f of G[int]:
      symexTarget("t")

proc varNeverRaised(x: int) =  # a `var` copy raised again
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      var f = e
      if f of G[int]:
        raise f
  except G[int]:
    symexTarget("t")

proc aliasRaisedOther(x: int) =  # `raise f` is `e`: GG[int] does not catch G[int]
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      let f = e
      if f of G[int]:
        raise f
  except GG[int]:
    symexTarget("t")

proc aliasRaisedBare(x: int) =  # no `of`: the copy is only raised
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      let f = e
      raise f
  except G[int]:
    symexTarget("t")

proc aliasMsg(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let f = e
    if f.msg == "m":
      symexTarget("t")

proc aliasMsgOther(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let f = e
    if f.msg == "z":
      symexTarget("t")

proc aliasChainOther(x: int) =
  try:
    raise newException(G[string], "m")
  except CatchableError as e:
    let f = e
    let g = f
    if g of G[int]:
      symexTarget("t")

proc aliasChainRaised(x: int) =  # a copy of a copy, raised
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      let f = e
      var g = f
      raise g
  except G[int]:
    symexTarget("t")

proc passed(x: int) =          # `e` handed to a routine
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if ofHelper(e):
      symexTarget("t")

# ---- PRC-38f twins: the shapes the escape materialization must decide ----
proc varReassignedMerge(x: int) =  # at the merge `f` is either object
  try:
    raise newException(ValueError, "v")
  except CatchableError as e:
    var f = e
    if x > 0:
      f = newException(G[int], "m")
    if f of G[int]:
      symexTarget("t")

proc varReassignedMergeOther(x: int) =  # neither object is a G[int]
  try:
    raise newException(ValueError, "v")
  except CatchableError as e:
    var f = e
    if x > 0:
      f = newException(KeyError, "k")
    if f of G[int]:
      symexTarget("t")

proc ofHelperDesc(x: ref CatchableError): bool = x of GG[int]

proc passedOther(x: int) =     # the routine tests a type off the object's
  try:
    raise newException(G[string], "m")
  except CatchableError as e:
    if ofHelper(e):
      symexTarget("t")

proc passedNotDesc(x: int) =   # the routine tests a descendant of the caught
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if ofHelperDesc(e):
      symexTarget("t")

proc ofHelperMsg(x: ref CatchableError): bool = x.msg == "m"
proc ofHelperMsgOther(x: ref CatchableError): bool = x.msg == "z"

proc passedMsg(x: int) =       # the routine reads the caught message
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if ofHelperMsg(e):
      symexTarget("t")

proc passedMsgOther(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if ofHelperMsgOther(e):
      symexTarget("t")

proc opqEscaped(x: int) =      # PRC-38g: an abstract raise's residual
  symexAssume(x > 0 and x < 10)
  try:
    opqG(x)
  except B as e:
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
    check parseInt(symexWalkerVersion) >= 1002
    check parseInt(symexWalkerVersion) >= 1006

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
    check "t" notin nativeRun(varNeverOther(1)).hits
    check "t" in nativeRun(varNeverRaised(1)).hits
    check "t" in nativeRun(aliasReraise(1)).hits
    check "t" notin nativeRun(aliasRaisedOther(1)).hits
    check "t" in nativeRun(aliasRaisedBare(1)).hits
    check "t" in nativeRun(aliasMsg(1)).hits
    check "t" notin nativeRun(aliasMsgOther(1)).hits
    check "t" notin nativeRun(aliasChainOther(1)).hits
    check "t" in nativeRun(aliasChainRaised(1)).hits
    # PRC-38f twins
    check "t" in nativeRun(varReassignedMerge(1)).hits
    check "t" notin nativeRun(varReassignedMerge(0)).hits
    check "t" notin nativeRun(varReassignedMergeOther(1)).hits
    check "t" notin nativeRun(passedOther(1)).hits
    check "t" notin nativeRun(passedNotDesc(1)).hits
    check "t" in nativeRun(passedMsg(1)).hits
    check "t" notin nativeRun(passedMsgOther(1)).hits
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

  test "a reassigned var copy is the new object (PRC-38f)":
    # The binding escapes the record model, so it is a heap object tagged
    # from the arm's record; the reassigned copy is whichever object it holds.
    let a = pinFind(varReassigned, tLabel("t"))
    check a.status == sxUnsat
    let b = pinFind(varReassignedSat, tLabel("t"))
    check b.status == sxSat
    # At the merge `f` is either object (natively `x > 0` hits).
    let m = pinFind(varReassignedMerge, tLabel("t"))
    check m.status == sxSat
    let mo = pinFind(varReassignedMergeOther, tLabel("t"))
    check mo.status == sxUnsat

  test "a never-written var copy is the binding (PRC-38e)":
    let s1 = pinFind(varNever, tLabel("t"))
    check s1.status == sxSat
    check pinFind(varNeverOther, tLabel("t")).status == sxUnsat
    let s2 = pinFind(varNeverRaised, tLabel("t"))
    check s2.status == sxSat

  test "a copy used beyond of has the binding's treatment (PRC-38e)":
    let s3 = pinFind(aliasReraise, tLabel("t"))
    check s3.status == sxSat
    check pinFind(aliasRaisedOther, tLabel("t")).status == sxUnsat
    let s4 = pinFind(aliasRaisedBare, tLabel("t"))
    check s4.status == sxSat
    let s5 = pinFind(aliasMsg, tLabel("t"))
    check s5.status == sxSat
    check pinFind(aliasMsgOther, tLabel("t")).status == sxUnsat
    let s6 = pinFind(aliasChain, tLabel("t"))
    check s6.status == sxSat
    check pinFind(aliasChainOther, tLabel("t")).status == sxUnsat
    let s7 = pinFind(aliasChainRaised, tLabel("t"))
    check s7.status == sxSat

  test "e passed to a routine is the caught object (PRC-38f)":
    let p = pinFind(passed, tLabel("t"))
    check p.status == sxSat
    check pinFind(passedOther, tLabel("t")).status == sxUnsat
    check pinFind(passedNotDesc, tLabel("t")).status == sxUnsat

  test "e passed to a routine that reads its message (PRC-38f)":
    let p = pinFind(passedMsg, tLabel("t"))
    check p.status == sxSat
    check pinFind(passedMsgOther, tLabel("t")).status == sxUnsat

  test "an escaping binding over an abstract raise's residual: declined (PRC-38g)":
    let o = pinFind(opqEscaped, tLabel("t"))
    check o.status == sxUnknown
    check o.errors.hasKind(heUnresolvedRef)
