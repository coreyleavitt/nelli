## RFC-0016 PRC-38g -- an escaping `except ... as e` arm (PRC-38f: `e` is a
## heap object tagged from the arm's record) that also re-raises `e`, reads
## `e.msg` itself, or reads a user field of it. Once materialized `e` IS the
## cell for every use in the arm: the re-raise reads the cell's tags and its
## message, `e.msg` is a field read of the cell. Natively checked.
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

proc ofHelper(x: ref CatchableError): bool = x of G[int]

# `e` is passed on (it escapes) and then raised again.
proc reraiseType(x: int) =
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      if ofHelper(e):
        raise e
  except G[int]:
    symexTarget("t")

proc reraiseTypeOther(x: int) =   # GG[int] does not catch a G[int]
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      if ofHelper(e):
        raise e
  except GG[int]:
    symexTarget("t")

proc reraiseMsg(x: int) =         # the message survives the re-raise
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      if ofHelper(e):
        raise e
  except CatchableError as e2:
    if e2.msg == "m":
      symexTarget("t")

proc reraiseMsgOther(x: int) =
  try:
    try:
      raise newException(G[int], "m")
    except CatchableError as e:
      if ofHelper(e):
        raise e
  except CatchableError as e2:
    if e2.msg == "z":
      symexTarget("t")

proc msgPassed(x: int) =          # `e.msg` read in the arm, `e` passed on
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if ofHelper(e) and e.msg == "m":
      symexTarget("t")

proc msgPassedOther(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    if ofHelper(e) and e.msg == "z":
      symexTarget("t")

type CodeErr = object of CatchableError
  code: int

proc codeHelper(x: ref CatchableError): bool = x of CodeErr

# PRC-38h: the raised object is the cell, so a user field and a cast of `e`
# are decided (twins in tsymex_0016_prc38h_object); `addr e` is PRC-38j.
proc userField(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CatchableError as e:
    if codeHelper(e) and ((ref CodeErr)(e)).code == 7:
      symexTarget("t")

proc userFieldTyped(x: int) =
  try:
    raise (ref CodeErr)(msg: "m", code: 7)
  except CodeErr as e:
    if codeHelper(e) and e.code == 7:
      symexTarget("t")

proc addrOfE(x: int) =
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let p = addr e
    if p[] of G[int]:
      symexTarget("t")

proc addrOfEOther(x: int) =         # GG[int] does not catch a G[int]
  try:
    raise newException(G[int], "m")
  except CatchableError as e:
    let p = addr e
    if p[] of GG[int]:
      symexTarget("t")

suite "PRC-38g an escaping as-e arm that raises e or reads e.msg":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1017

  test "native":
    check "t" in nativeRun(reraiseType(1)).hits
    check "t" notin nativeRun(reraiseTypeOther(1)).hits
    check "t" in nativeRun(reraiseMsg(1)).hits
    check "t" notin nativeRun(reraiseMsgOther(1)).hits
    check "t" in nativeRun(msgPassed(1)).hits
    check "t" notin nativeRun(msgPassedOther(1)).hits

  test "re-raise of a materialized binding keeps its type and message":
    check pinFind(reraiseType, tLabel("t")).status == sxSat
    check pinFind(reraiseTypeOther, tLabel("t")).status == sxUnsat
    check pinFind(reraiseMsg, tLabel("t")).status == sxSat
    check pinFind(reraiseMsgOther, tLabel("t")).status == sxUnsat

  test "e.msg read in the arm beside a passed e":
    check pinFind(msgPassed, tLabel("t")).status == sxSat
    check pinFind(msgPassedOther, tLabel("t")).status == sxUnsat

  test "native: user field and addr":
    check "t" in nativeRun(userField(1)).hits
    check "t" in nativeRun(userFieldTyped(1)).hits
    check "t" in nativeRun(addrOfE(1)).hits
    check "t" notin nativeRun(addrOfEOther(1)).hits

  test "PRC-38h: a user field and a cast of e, PRC-38j: addr e, are the native verdict":
    # Declined before PRC-38h (the cell held the tags and `msg` only).
    check pinFind(userFieldTyped, tLabel("t")).status == sxSat
    check pinFind(userField, tLabel("t")).status == sxSat
    # The address of `e` (PRC-38j) is a pointer to the slot that holds it.
    check pinFind(addrOfE, tLabel("t")).status == sxSat
    check pinFind(addrOfEOther, tLabel("t")).status == sxUnsat
