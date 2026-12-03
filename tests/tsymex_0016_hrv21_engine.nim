## RFC-0016 HRV-21 -- engine paths that declined or over-degraded to
## `sxUnknown` with no model, re-verified at walker 611 and closed where there
## is an exact model.
##
## Fixed (walker 613): `raise e` where `e` is
##  * a `var` local initialised by `newException(T, ..)` and never written
##    again in its routine (the `let` form was exact since W1-a): raises `T`;
##  * the `as e` binding of the innermost enclosing `except` handler and never
##    written: the bare re-raise of what the handler caught (its dynamic type,
##    a subtype of the handler's).
## Exact at 611 before this row (stale in the harvest): a hierarchy through an
## `except` type (HRV-74, `typeIdOf` resolves the `nnkType` branch to its
## symbol before `collectUserExnAncestors`), and a `!=` or compound `while`
## guard with `continue` over a concrete bound (HRV-87, #155, #157).
## HRV-21b (walker 715) made exact what this file kept declined: a `var`
## reassigned after its initialisation or swapped (a per-path type tag), and a
## `raise e` of a handler binding from a nested handler (held by value);
## `tsymex_0016_hrv21b_engine` pins the rest of each.
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  HAErr = object of CatchableError
  HBErr = object of HAErr
  HCErr = object of ValueError

# ---- raise of a `var` local ---------------------------------------------------
proc hvVar(n: int) =
  var e = newException(ValueError, "x")
  if n == 3: raise e

proc hvVarSub(n: int) =
  var e = (ref HBErr)(msg: "m")
  e.msg = "changed"          # a write through the ref keeps its type
  if n == 3: raise e

proc hvVarReassigned(n: int) =
  var e = newException(ValueError, "x")
  if n == 1: e = newException(HCErr, "y")
  if n == 3: raise e

proc hvVarSwapped(n: int) =
  var e = newException(ValueError, "x")
  var f: ref ValueError = newException(HCErr, "y")
  swap(e, f)
  if n == 3: raise e

# ---- raise of the handler's own binding ---------------------------------------
proc hvRethrow(n: int) =
  try:
    if n == 4: raise newException(HBErr, "a")
  except HAErr as e:
    raise e

proc hvRethrowNoRaise(n: int) =
  try:
    if n == 4: raise newException(HBErr, "a")
  except HAErr as e:
    if n == 5: raise e

proc hvRethrowCaught(n: int) =
  try:
    try:
      if n == 4: raise newException(HBErr, "a")
    except HAErr as e:
      raise e
  except HBErr:
    symexTarget("outer")

proc hvRethrowNested(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(IOError, "b")
    except IOError:
      raise e

# ---- hierarchy through an except type (HRV-74) --------------------------------
proc hvHierCaught(n: int) =
  try:
    if n == 5: raise newException(HBErr, "a")
  except HAErr:
    symexTarget("caughtA")

proc hvHierUncaught(n: int) =
  try:
    if n == 5: raise newException(HAErr, "a")
  except HBErr:
    symexTarget("caughtB")

# ---- while guard with `continue` (HRV-87) -------------------------------------
proc hvWhileNe(n: int) =
  var i = 0
  var c = 0
  while i != 3:
    inc i
    if i == 1: continue
    inc c
  if c == 2 and n == 1: symexTarget("w")

proc hvWhileNeRef(n: int) =
  var i = 0
  var c = 0
  while i != 3:
    inc i
    if i == 1: continue
    inc c
  if c == 3 and n == 1: symexTarget("w")

proc hvWhileComp(n: int) =
  var i = 0
  var c = 0
  while i < 4 and i != 9:
    inc i
    if i == 1: continue
    inc c
  if c == 3 and n == 1: symexTarget("w")

proc hvWhileCompRef(n: int) =
  var i = 0
  var c = 0
  while i < 4 and i != 9:
    inc i
    if i == 1: continue
    inc c
  if c == 4 and n == 1: symexTarget("w")

suite "RFC-0016 HRV-21: raise of a var local":
  test "a var bound to newException raises its type (sat)":
    check pinFind(hvVar, tRaisedExn("ValueError")).status == sxRaised

  test "a var bound to newException raises its type (refuted)":
    check pinFind(hvVar, tRaisedExn("IOError")).status == sxUnsat

  test "a ref subtype var, its msg written, raises the subtype (sat)":
    check pinFind(hvVarSub, tRaisedExn("HBErr")).status == sxRaised

  test "a ref subtype var raises only the subtype (refuted)":
    check pinFind(hvVarSub, tRaisedExn("ValueError")).status == sxUnsat

  test "a var reassigned after its initialisation (sat, HRV-21b)":
    check pinFind(hvVarReassigned, tRaisedExn("ValueError")).status == sxRaised

  test "a var reassigned after its initialisation (refuted, HRV-21b)":
    check pinFind(hvVarReassigned, tRaisedExn("HCErr")).status == sxUnsat

  test "a var swapped with another (sat, HRV-21b)":
    check pinFind(hvVarSwapped, tRaisedExn("HCErr")).status == sxRaised

  test "a var swapped with another (refuted, HRV-21b)":
    check pinFind(hvVarSwapped, tRaisedExn("ValueError")).status == sxUnsat

suite "RFC-0016 HRV-21: raise of the handler's binding":
  test "the re-raise escapes with the dynamic type (sat)":
    check pinFind(hvRethrow, tRaisedExn("HBErr")).status == sxRaised

  test "the re-raise escapes with the dynamic type (refuted)":
    check pinFind(hvRethrow, tRaisedExn("ValueError")).status == sxUnsat

  test "a guarded re-raise is not reached when its guard is false (refuted)":
    check pinFind(hvRethrowNoRaise, tRaisedExn("HBErr")).status == sxUnsat

  test "the re-raised exception reaches an outer handler of its subtype (sat)":
    check pinFind(hvRethrowCaught, tLabel("outer")).status == sxSat

  test "the re-raised exception is caught, so nothing escapes (refuted)":
    check pinFind(hvRethrowCaught, tRaisedExn("HBErr")).status == sxUnsat

  test "a raise of an outer binding from a nested handler (sat, HRV-21b)":
    ## C++: the outer `e` dangles once the inner `except` caught (a SIGSEGV
    ## natively), so there it declines by name.
    when defined(cpp):
      let r = symexFind(hvRethrowNested, tRaisedExn("ValueError"))
      check r.status == sxUnknown
      check r.errors.named(eeUnknownExnType)
    else:
      check pinFind(hvRethrowNested, tRaisedExn("ValueError")).status ==
        sxRaised

  test "a raise of an outer binding from a nested handler (refuted, HRV-21b)":
    when not defined(cpp):
      check pinFind(hvRethrowNested, tRaisedExn("IOError")).status == sxUnsat

suite "RFC-0016 HRV-21: a hierarchy through an except type (HRV-74)":
  test "a subtype raise is caught by its parent's handler (sat)":
    check pinFind(hvHierCaught, tLabel("caughtA")).status == sxSat

  test "a parent raise is not caught by its child's handler (refuted)":
    check pinFind(hvHierUncaught, tLabel("caughtB")).status == sxUnsat

suite "RFC-0016 HRV-21: a while guard with continue (HRV-87)":
  test "`!=` guard with continue (sat)":
    check pinFind(hvWhileNe, tLabel("w")).status == sxSat

  test "`!=` guard with continue (refuted)":
    check pinFind(hvWhileNeRef, tLabel("w")).status == sxUnsat

  test "compound guard with continue (sat)":
    check pinFind(hvWhileComp, tLabel("w")).status == sxSat

  test "compound guard with continue (refuted)":
    check pinFind(hvWhileCompRef, tLabel("w")).status == sxUnsat

suite "RFC-0016 HRV-21: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 613
