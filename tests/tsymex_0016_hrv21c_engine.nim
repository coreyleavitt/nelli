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
## Every verdict that runs natively is pinned with `pinFind` and a refuting
## twin; a C++ shape that crashes natively is checked by `symexFind` alone.
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type HCErr = object of ValueError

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

proc rcClosure(n: int) =
  var e = newException(ValueError, "x")
  proc rewrite() = e = newException(HCErr, "y")
  if n == 2: rewrite()
  if n >= 2: raise e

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

  test "a var argument written by the callee stays declined by name":
    let r = symexFind(rcVarWrite, tRaisedExn("HCErr"))
    check r.status == sxUnknown
    check r.errors.named(eeUnknownExnType)

  test "an address passed on stays declined by name":
    let r = symexFind(rcAddrPassed, tRaisedExn("HCErr"))
    check r.status == sxUnknown
    check r.errors.named(eeUnknownExnType)

  test "a write in a nested routine stays declined by name":
    let r = symexFind(rcClosure, tRaisedExn("HCErr"))
    check r.status == sxUnknown
    check r.errors.named(eeUnknownExnType)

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
      check symexFind(ncInside, tLabel("inside")).status == sxSat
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
