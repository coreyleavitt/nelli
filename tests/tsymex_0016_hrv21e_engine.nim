## RFC-0016 HRV-21e -- the remainder of HRV-21d: two crashes and a false
## `sxSat`.
##
## Native ground truth (Nim 2.2.10, c and cpp): every shape below is run by
## `pinFind`'s replay, so each `sxSat`/`sxRaised` verdict is the native one.
##
## Fixed (walker 739, placeholder; base 704):
##  * A routine holding a `symexFind` did not compile when searched: the
##    global-route scan (`routeScan`, `symexGlobalRoutes`) walked the nested
##    expansion, i.e. the whole engine, and ran the compile-time VM out of
##    iterations (`nim check`); under `nim c` the compiler died with a
##    SIGSEGV. The scan now stops at the expansion, as the parse does (it
##    ends every path there, declined by name).
##  * `system.Exception`'s field list holds a `when`, which made the record
##    uninterpreted and ended every exception type's inheritance chain: each
##    exception type keyed its own `Ref_` sort, so a `ref ValueError` local
##    holding a `ref HCErr` and then read (`e.msg`) was an ill-sorted term
##    (a walker fault), and `msg` was in no exception type's fields, so
##    `e.msg` of a constructed exception read a free string: a FALSE `sxSat`
##    (`newException(ValueError, "x").msg.len == 2` was "reachable"). The
##    record is now read from the type the compiler built: the message is
##    the constructor's, and every exception type shares one sort and its
##    run-type tags (so `e of T` is exact).
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  HCErr = object of ValueError
  HC2 = object of HCErr

# ---- (1) a search inside the routine searched --------------------------------
proc innerSut(x: int) =
  if x == 42: symexTarget("inner")

proc nestingSut(x: int) =
  if x == 7: symexTarget("before")
  let r = symexFind(innerSut, tLabel("inner"))
  if x == 9 and r.status == sxSat: symexTarget("after")

# ---- (2) the message of a constructed exception -------------------------------
proc msgLocal(n: int) =
  let e = newException(ValueError, "x")
  if e.msg.len == 1 and n == 3: symexTarget("one")
  if e.msg.len == 2: symexTarget("two")

proc msgVar(n: int) =
  var e = newException(ValueError, "x")
  if e.msg == "x" and n == 4: symexTarget("same")
  if e.msg != "x": symexTarget("other")

# ---- (3) a field read once two exception types reach the local -------------
proc msgAfter(n: int) =
  var e = newException(ValueError, "x")
  if n == 2: e = newException(HCErr, "yy")
  if e.msg.len == 2: raise e

proc msgUpcast(n: int) =
  var e: ref ValueError = newException(HCErr, "yy")
  if e.msg.len == 2 and n == 1: raise e

proc ofAfter(n: int) =
  var e = newException(ValueError, "x")
  if n == 5: e = newException(HC2, "z")
  if e of HCErr: symexTarget("sub")

suite "RFC-0016 HRV-21e: a search inside the routine searched":
  test "what the routine reaches before it is exact (sat, replayed)":
    check pinFind(nestingSut, tLabel("before")).status == sxSat

  test "what follows it is declined by name":
    let r = symexFind(nestingSut, tLabel("after"))
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedOp)

suite "RFC-0016 HRV-21e: the message of a constructed exception":
  test "its length (sat)":
    check pinFind(msgLocal, tLabel("one")).status == sxSat

  test "another length (refuted; a false sat before)":
    check pinFind(msgLocal, tLabel("two")).status == sxUnsat

  test "its text (sat)":
    check pinFind(msgVar, tLabel("same")).status == sxSat

  test "another text (refuted)":
    check pinFind(msgVar, tLabel("other")).status == sxUnsat

suite "RFC-0016 HRV-21e: a field read once two exception types reach a local":
  test "the rewritten type is raised (sat)":
    check pinFind(msgAfter, tRaisedExn("HCErr")).status == sxRaised

  test "the declared type is not (refuted)":
    check pinFind(msgAfter, tRaisedExn("ValueError")).status == sxUnsat

  test "a subtype held by a supertype local (sat)":
    check pinFind(msgUpcast, tRaisedExn("HCErr")).status == sxRaised

  test "a subtype held by a supertype local (refuted)":
    check pinFind(msgUpcast, tRaisedExn("ValueError")).status == sxUnsat

  test "`of` reads the run-type tag (sat)":
    check pinFind(ofAfter, tLabel("sub")).status == sxSat

suite "RFC-0016 HRV-21e: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 739
