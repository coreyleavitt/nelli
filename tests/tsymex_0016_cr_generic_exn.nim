## RFC-0016 CR-A -- a generic exception type is identified by its full
## instantiation, not by its last type argument. `G[ValueError]` used to get
## the id `ValueError`, so `except ValueError` "caught" a `G[ValueError]` that
## escapes natively, and the walker returned a trusted `sxSat`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type G[T] = object of CatchableError

proc escapesPlain(x: int) =
  try:
    raise newException(G[ValueError], "m")
  except ValueError:
    symexTarget("inarm")
  symexTarget("hit")

proc escapesPlainArm(x: int) =
  try:
    raise newException(G[ValueError], "m")
  except ValueError:
    symexTarget("hit")

proc caughtExact(x: int) =
  try:
    raise newException(G[ValueError], "m")
  except G[ValueError]:
    symexTarget("hit")

proc caughtBase(x: int) =
  try:
    raise newException(G[ValueError], "m")
  except CatchableError:
    symexTarget("hit")

proc genInt(x: int) =
  try:
    raise newException(G[int], "m")
  except ValueError:
    symexTarget("inarm")
  symexTarget("hit")

suite "CR-A generic exception identity":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 774

  test "native: G[ValueError] escapes except ValueError":
    let a = nativeRun(escapesPlain(0))
    check a.raised == "G"
    check "inarm" notin a.hits
    check "hit" notin a.hits
    let b = nativeRun(escapesPlainArm(0))
    check b.raised == "G"
    check "hit" notin b.hits

  test "native: G[ValueError] caught by its own type and by its base":
    check "hit" in nativeRun(caughtExact(0)).hits
    check "hit" in nativeRun(caughtBase(0)).hits

  test "native: G[int] escapes except ValueError":
    let a = nativeRun(genInt(0))
    check a.raised == "G"
    check "hit" notin a.hits and "inarm" notin a.hits

  test "walker: the escaping cases are exact (PRC-38)":
    check pinExact(escapesPlain, cellKey(faGeneric, "cra/escape-after")).status == sxUnsat
    check pinExact(escapesPlain, cellKey(faGeneric, "cra/escape-inarm"),
                   target = tLabel("inarm")).status == sxUnsat
    check pinExact(escapesPlainArm, cellKey(faGeneric, "cra/escape-arm")).status == sxUnsat
    check pinExact(genInt, cellKey(faGeneric, "cra/int")).status == sxUnsat

  test "walker: the caught cases are exact (PRC-38)":
    check pinExact(caughtExact, cellKey(faGeneric, "cra/caught-exact")).status == sxSat
    check pinExact(caughtBase, cellKey(faGeneric, "cra/caught-base")).status == sxSat
