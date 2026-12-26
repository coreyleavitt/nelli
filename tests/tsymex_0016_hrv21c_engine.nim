## RFC-0016 HRV-21c -- the remainder of HRV-21b.
##
## Fixed (walker 703, renumbered from 729):
##  * `raise e` of a rewritten `var` local follows a write through a `let`
##    alias of its address (`let p = addr e; p[] = ...`), and a `var`
##    argument whose routine only reads it (no write, no copy) no longer
##    turns the raise into a decline. A cast stays declined: natively a
##    whole-object write through any alias (`a[] = h[]`) copies the type
##    header, so an alias the scan cannot follow can change the type.
##  * On the C++ backend (Nim 2.2.10) leaving an `except` arm that is nested
##    in another `except` arm of the same routine is a SIGSEGV natively
##    (measured: a normal exit, a new raise, `raise e` of the outer binding,
##    with or without a binding at all). The walk now declines each exit of
##    such an inner arm by name; a path on which the inner `try` catches
##    nothing is exact on both backends. Before, C++ took the C verdict (a
##    false one) for an arm without a raised binding, and declined every path
##    of an arm whose binding was raised.
## HRV-21f (walker 901, a placeholder): `raise e` of a local a callee, an
## address passed on or a nested routine wrote reads the run-type tags the
## object's cell holds (`rcVarWrite`, `rcClosure`, `rcTwoSubtypes`): exact,
## replayed natively; a cell no allocation the parse has seen names declines
## (`rcLate`), never refutes. An address passed on (`rcAddrPassed`) is exact
## since PRC-38j (`addr` of a `ref` local keeps a cell); the cast
## (`rcCastRead`) stays declined (HRV-21g).
## Every verdict that runs natively is pinned with `pinFind` and a refuting
## twin; a C++ shape that crashes natively is checked by `symexFind` alone.
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  HCErr = object of ValueError
  HC2 = object of ValueError

# ---- (1) a rewritten `var` local --------------------------------------------
proc rcAddr(n: int) =
  var e = newException(ValueError, "x")
  let p = addr e
  if n == 2: p[] = newException(HCErr, "y")
  if n >= 1: raise e

proc rcAddrRead(n: int) =
  var e = newException(ValueError, "x")
  let p = addr e
  # The read comes before the rewrite: a field read of the local once two
  # exception types reach it was a walker sort fault (exact since HRV-21e).
  if p[].msg.len > 5: return
  if n == 2: e = newException(HCErr, "y")
  if n >= 1: raise e

proc rcCastRead(n: int) =
  # A cast is an alias the scan cannot follow: `cast[ref T](q)[] = h[]`
  # through it copies `h`'s type header into `e`'s object (native, c and cpp).
  var e = newException(ValueError, "x")
  if n == 2: e = newException(HCErr, "y")
  let q = cast[pointer](e)
  if q == nil: return
  if n >= 1: raise e

proc copyIt(x: var ref ValueError): int =
  let f = x
  f.msg.len

proc readIt(x: var ref ValueError): int = x.msg.len

proc rcVarRead(n: int) =
  var e = newException(ValueError, "x")
  if readIt(e) > 5: return
  if n == 2: e = newException(HCErr, "y")
  if n >= 1: raise e

proc setIt(x: var ref ValueError) = x = newException(HCErr, "y")
proc setPtr(p: ptr ref ValueError) = p[] = newException(HCErr, "y")

proc rcVarCopied(n: int) =
  var e = newException(ValueError, "x")
  if n == 2: e = newException(HCErr, "y")
  if copyIt(e) > 5: return
  if n >= 1: raise e

proc rcVarWrite(n: int) =
  var e = newException(ValueError, "x")
  if n == 2: setIt(e)
  if n >= 1: raise e

proc rcAddrPassed(n: int) =
  var e = newException(ValueError, "x")
  let p = addr e
  if n == 2: setPtr(p)
  if n >= 1: raise e

proc setEither(x: var ref ValueError; k: int) =
  if k == 1: x = newException(HCErr, "a")
  else: x = newException(HC2, "b")

proc rcTwoSubtypes(n: int) =
  var e = newException(ValueError, "x")
  if n >= 1: setEither(e, n)
  raise e

proc setHC2(x: var ref ValueError) = x = newException(HC2, "b")

proc rcOnlyHC2(n: int) =
  var e = newException(ValueError, "x")
  if n == 5: setHC2(e)
  if n >= 1: raise e

proc rcClosure(n: int) =
  var e = newException(ValueError, "x")
  proc rewrite() = e = newException(HCErr, "y")
  if n == 2: rewrite()
  if n >= 2: raise e

# The raised type is constructed only in a routine whose body is parsed after
# the raising one (a forward declaration): no allocation the parse has seen
# names it, so the raise must decline (`eeUnknownExnType`), never refute.
type HCLate = object of ValueError

proc setLate(x: var ref ValueError)

proc rcLate(n: int) =
  var e = newException(ValueError, "x")
  if n == 2: setLate(e)
  if n >= 1: raise e

proc setLate(x: var ref ValueError) = x = newException(HCLate, "late")

# ---- (3) an `except` arm nested in another one ------------------------------
proc ncCaught(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError:
    try:
      raise newException(IOError, "b")
    except IOError:
      discard
    if n == 4: symexTarget("after")

proc ncBindRaised(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(IOError, "b")
    except IOError:
      discard
    raise e

proc ncNotCaught(n: int) =
  try:
    if n == 4 or n == 5: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      if n == 5: raise newException(IOError, "b")
    except IOError:
      discard
    raise e

proc ncInside(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError:
    try:
      raise newException(IOError, "b")
    except IOError:
      symexTarget("inside")

proc ncEscapes(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(KeyError, "b")
    except IOError:
      discard
    raise e

proc swallow() =
  try: raise newException(IOError, "b")
  except IOError: discard

proc ncCallee(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    swallow()
    raise e

template cppDeclines(fn: typed; target: untyped; want: SymexStatusKind) =
  ## Exact against the native run on C; on C++ (where leaving the inner arm
  ## crashes natively, so `pinFind` cannot run it) a decline by name.
  when defined(cpp):
    let r = symexFind(fn, target)
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedOp)
  else:
    check pinFind(fn, target).status == want

suite "RFC-0016 HRV-21c: raise of a rewritten var local":
  test "a write through an address alias (sat)":
    check pinFind(rcAddr, tRaisedExn("HCErr")).status == sxRaised

  test "a write through an address alias: the declared type (sat)":
    check pinFind(rcAddr, tRaisedExn("ValueError")).status == sxRaised

  test "a write through an address alias: no other type (refuted)":
    check pinFind(rcAddr, tRaisedExn("IOError")).status == sxUnsat

  test "an address read only (sat)":
    check pinFind(rcAddrRead, tRaisedExn("HCErr")).status == sxRaised

  test "an address read only (refuted)":
    check pinFind(rcAddrRead, tRaisedExn("IOError")).status == sxUnsat

  test "a cast stays declined by name":
    # HRV-21d: the cast of the reference to another kind of address ends
    # the path at its own statement (`feUnsupportedOp`).
    let r = symexFind(rcCastRead, tRaisedExn("HCErr"))
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedOp)

  test "a var argument the callee copies, after the rewrite (sat)":
    # HRV-21d admits the copy; the callee reads `msg` once two exception
    # types reach the local, a walker sort fault until HRV-21e.
    check pinFind(rcVarCopied, tRaisedExn("HCErr")).status == sxRaised

  test "a var argument the callee copies, after the rewrite (refuted)":
    check pinFind(rcVarCopied, tRaisedExn("IOError")).status == sxUnsat

  test "a var argument only read (sat)":
    check pinFind(rcVarRead, tRaisedExn("HCErr")).status == sxRaised

  test "a var argument only read: the declared type (sat)":
    check pinFind(rcVarRead, tRaisedExn("ValueError")).status == sxRaised

  test "a var argument only read (refuted)":
    check pinFind(rcVarRead, tRaisedExn("IOError")).status == sxUnsat

  test "a var argument written by the callee (sat)":
    # HRV-21f: the raise reads the run-type tags the cell holds.
    check pinFind(rcVarWrite, tRaisedExn("HCErr")).status == sxRaised

  test "a var argument written by the callee: the declared type (sat)":
    check pinFind(rcVarWrite, tRaisedExn("ValueError")).status == sxRaised

  test "a var argument written by the callee (refuted)":
    check pinFind(rcVarWrite, tRaisedExn("IOError")).status == sxUnsat

  test "an address passed on (sat)":
    # RFC-0016 PRC-38j: `let p = addr e` of a `ref` local keeps an address
    # cell, so the callee's write through `p` rebinds `e` and the raise reads
    # the cell's run-type tags: exact (it declined `feUnsupportedOp` before).
    check pinFind(rcAddrPassed, tRaisedExn("HCErr")).status == sxRaised

  test "an address passed on (refuted)":
    check pinFind(rcAddrPassed, tRaisedExn("IOError")).status == sxUnsat

  test "an address passed on: the declared type (sat)":
    check pinFind(rcAddrPassed, tRaisedExn("ValueError")).status == sxRaised

  test "a write in a nested routine (sat)":
    check pinFind(rcClosure, tRaisedExn("HCErr")).status == sxRaised

  test "a write in a nested routine: the declared type (sat)":
    check pinFind(rcClosure, tRaisedExn("ValueError")).status == sxRaised

  test "a write in a nested routine (refuted)":
    check pinFind(rcClosure, tRaisedExn("IOError")).status == sxUnsat

  test "a callee that writes one of two subtypes on different paths (sat)":
    check pinFind(rcTwoSubtypes, tRaisedExn("HCErr")).status == sxRaised
    check pinFind(rcTwoSubtypes, tRaisedExn("HC2")).status == sxRaised
    check pinFind(rcTwoSubtypes, tRaisedExn("ValueError")).status == sxRaised

  test "a callee that writes one of two subtypes (refuted)":
    check pinFind(rcTwoSubtypes, tRaisedExn("IOError")).status == sxUnsat

  test "a callee that writes one subtype never raises the other (refuted)":
    # n == 5 raises HC2 only on the path that writes it: no path raises
    # HCErr there, so a target needing both facts is unreachable.
    check pinFind(rcOnlyHC2, tRaisedExn("HCErr")).status == sxUnsat
    check pinFind(rcOnlyHC2, tRaisedExn("HC2")).status == sxRaised

  test "a type constructed only in a later-parsed callee is never refuted":
    # HRV-21f soundness: the raised cell may hold a type no candidate names;
    # that is the unknown-type decline (or the exact verdict), not UNSAT.
    let late = symexFind(rcLate, tRaisedExn("HCLate"))
    check late.status in {sxRaised, sxUnknown}
    if late.status == sxUnknown:
      check late.errors.named(eeUnknownExnType)
    let other = symexFind(rcLate, tRaisedExn("IOError"))
    check other.status in {sxUnsat, sxUnknown}
    if other.status == sxUnknown:
      check other.errors.named(eeUnknownExnType)
    check symexFind(rcLate, tRaisedExn("ValueError")).status == sxRaised

suite "RFC-0016 HRV-21c: an except arm nested in another (C++ crash)":
  test "leaving the inner arm (sat on C; C++ declines)":
    cppDeclines(ncCaught, tLabel("after"), sxSat)

  test "raise of the outer binding after it (sat on C; C++ declines)":
    cppDeclines(ncBindRaised, tRaisedExn("ValueError"), sxRaised)

  test "raise of the outer binding after it (refuted on C; C++ declines)":
    cppDeclines(ncBindRaised, tRaisedExn("IOError"), sxUnsat)

  test "a path on which the inner try catches nothing is exact (sat)":
    # n == 4 leaves the inner `try` without a raise: `raise e` raises the
    # outer exception on both backends (n == 5 is the C++ crash path).
    check pinFind(ncNotCaught, tRaisedExn("ValueError")).status == sxRaised

  test "no IOError escapes (refuted on C; C++ declines the n == 5 path)":
    # A refutation covers n == 5, where the inner arm catches and is left:
    # natively a C++ crash, declined by name; the n == 4 twin above is exact.
    cppDeclines(ncNotCaught, tRaisedExn("IOError"), sxUnsat)

  test "inside the inner arm, before it is left (sat on both)":
    when defined(cpp):
      check pinFind(ncInside, tLabel("inside")).status == sxSat
    else:
      check pinFind(ncInside, tLabel("inside")).status == sxSat

  test "an inner raise no arm catches: the binding is never raised (sat)":
    check pinFind(ncEscapes, tRaisedExn("KeyError")).status == sxRaised

  test "an inner raise no arm catches (refuted)":
    check pinFind(ncEscapes, tRaisedExn("ValueError")).status == sxUnsat

  test "a callee's own handler is not nested in the arm (sat)":
    check pinFind(ncCallee, tRaisedExn("ValueError")).status == sxRaised

  test "a callee's own handler is not nested in the arm (refuted)":
    check pinFind(ncCallee, tRaisedExn("IOError")).status == sxUnsat

suite "RFC-0016 HRV-21c: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 703
