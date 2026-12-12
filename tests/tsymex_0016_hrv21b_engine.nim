## RFC-0016 HRV-21b -- the engine declines HRV-21 kept by name.
##
## Fixed (walker 691, renumbered from 715 at landing):
##  * `raise e` of a `var` local written after its declaration raises the
##    type its last write on the path named. Each modelled write (the
##    declaration, `e = newException(T, ..)`, `e = f`, `swap(e, f)`) sets an
##    integer tag local, and the raise is a choice over the tag, so a branch,
##    a loop or a swap is followed path by path. A `var` argument, an address,
##    a cast still declines. A `var` argument, an address passed on and a use
##    in a nested routine are exact since HRV-21f (the heap-held tags).
##  * `raise e` of an enclosing handler's `as e` raises the exception that
##    handler caught, held by value for its arm: from a nested handler (it
##    declined) and from a `finally` in the arm (it re-raised the in-flight
##    exception, which Nim does not).
##  * On the C++ backend leaving an `except` arm nested in another is a
##    SIGSEGV natively (Nim 2.2.10), so there each exit of the inner arm
##    declines by name (`bindPin`, `feUnsupportedOp` since HRV-21c, which
##    made the decline path by path); a `finally` keeps it on both backends.
## Every verdict is pinned natively (`pinFind`), with a refuting twin.
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type
  HAErr = object of CatchableError
  HBErr = object of HAErr
  HCErr = object of ValueError

# ---- (1) a rewritten `var` local ----------------------------------------------
proc rvBranch(n: int) =
  var e = newException(ValueError, "x")
  if n == 1: e = newException(HCErr, "y")
  if n >= 1: raise e

proc rvAlways(n: int) =
  var e = newException(ValueError, "x")
  e = newException(HCErr, "y")
  if n == 3: raise e

proc rvSwap(n: int) =
  var e = newException(ValueError, "x")
  var f: ref ValueError = newException(HCErr, "y")
  swap(e, f)
  if n == 3: raise e

proc rvSwapBack(n: int) =
  var e = newException(ValueError, "x")
  var f: ref ValueError = newException(HCErr, "y")
  swap(e, f)
  if n > 4: swap(e, f)
  if n >= 3: raise e

proc rvCopy(n: int) =
  var e = newException(ValueError, "x")
  let f: ref ValueError = newException(HCErr, "y")
  if n > 5: e = f
  if n >= 3: raise e

proc rvCopyVar(n: int) =
  var e = newException(ValueError, "x")
  var f: ref ValueError = newException(KeyError, "k")
  if n == 2: f = newException(HCErr, "y")
  e = f
  if n >= 1: raise e

proc rvLoop(n: int) =
  var e = newException(ValueError, "x")
  var i = 0
  while i < n and i < 3:
    e = newException(HCErr, "y")
    inc i
  if n >= 0: raise e

proc rvLoopAlways(n: int) =
  var e = newException(ValueError, "x")
  for i in 0 .. 2:
    e = newException(HCErr, "y")
  if n == 3: raise e

proc rvSub(n: int) =
  var e: ref HAErr = newException(HAErr, "a")
  if n > 0: e = newException(HBErr, "b")
  try:
    if n > -5: raise e
  except HBErr:
    symexTarget("caughtB")

proc setIt(x: var ref ValueError) = x = newException(HCErr, "y")

proc rvVarArg(n: int) =
  var e = newException(ValueError, "x")
  setIt(e)
  if n == 3: raise e

proc rvAddr(n: int) =
  var e = newException(ValueError, "x")
  let p = addr e
  p[] = newException(HCErr, "y")
  if n == 3: raise e

proc rvClosure(n: int) =
  var e = newException(ValueError, "x")
  proc rewrite() = e = newException(HCErr, "y")
  if n == 2: rewrite()
  if n >= 2: raise e

# ---- (2) a handler's binding raised from a nested handler or a finally --------
proc hbNested(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(IOError, "b")
    except IOError:
      raise e

proc hbNestedSub(n: int) =
  try:
    if n == 4: raise newException(HCErr, "a")
    if n == 5: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(IOError, "b")
    except IOError:
      raise e

proc hbAfterInner(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(IOError, "b")
    except IOError:
      discard
    raise e

proc hbFinally(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(IOError, "b")
    finally:
      raise e

proc hbTwoLevels(n: int) =
  try:
    if n == 4: raise newException(ValueError, "a")
  except ValueError as e:
    try:
      raise newException(IOError, "b")
    except IOError as f:
      try:
        raise newException(KeyError, "c")
      except KeyError:
        if n == 4: raise f
        raise e

proc hbCaughtOutside(n: int) =
  try:
    try:
      if n == 4: raise newException(HCErr, "a")
    except ValueError as e:
      try:
        raise newException(IOError, "b")
      except IOError:
        raise e
  except HCErr:
    symexTarget("outer")

template bindPin(fn: typed; target: untyped; want: SymexStatusKind) =
  ## Exact against the native run on C; on C++ (where leaving an inner
  ## `except` arm crashes natively, HRV-21c) a decline by name.
  when defined(cpp):
    let r = symexFind(fn, target)
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedOp)
  else:
    check pinFind(fn, target).status == want

suite "RFC-0016 HRV-21b: raise of a rewritten var local":
  test "a write in a branch: the reassigned type (sat)":
    check pinFind(rvBranch, tRaisedExn("HCErr")).status == sxRaised

  test "a write in a branch: the declared type on the other path (sat)":
    check pinFind(rvBranch, tRaisedExn("ValueError")).status == sxRaised

  test "a write in a branch: no other type (refuted)":
    check pinFind(rvBranch, tRaisedExn("IOError")).status == sxUnsat

  test "an unconditional write replaces the declared type (sat)":
    check pinFind(rvAlways, tRaisedExn("HCErr")).status == sxRaised

  test "an unconditional write replaces the declared type (refuted)":
    check pinFind(rvAlways, tRaisedExn("ValueError")).status == sxUnsat

  test "a swap raises the other local's type (sat)":
    check pinFind(rvSwap, tRaisedExn("HCErr")).status == sxRaised

  test "a swap raises the other local's type (refuted)":
    check pinFind(rvSwap, tRaisedExn("ValueError")).status == sxUnsat

  test "a second swap on one path swaps back (sat)":
    check pinFind(rvSwapBack, tRaisedExn("ValueError")).status == sxRaised

  test "a second swap on one path swaps back (refuted: no third type)":
    check pinFind(rvSwapBack, tRaisedExn("KeyError")).status == sxUnsat

  test "a copy of a let raises the let's type (sat)":
    check pinFind(rvCopy, tRaisedExn("HCErr")).status == sxRaised

  test "a copy of a rewritten var carries its tag (sat)":
    check pinFind(rvCopyVar, tRaisedExn("HCErr")).status == sxRaised

  test "a copy of a rewritten var carries its tag (refuted)":
    check pinFind(rvCopyVar, tRaisedExn("ValueError")).status == sxUnsat

  test "a write in a loop (sat, after it ran)":
    check pinFind(rvLoop, tRaisedExn("HCErr")).status == sxRaised

  test "a write in a loop (sat, when it did not run)":
    check pinFind(rvLoop, tRaisedExn("ValueError")).status == sxRaised

  test "a loop that always writes replaces the type (refuted)":
    check pinFind(rvLoopAlways, tRaisedExn("ValueError")).status == sxUnsat

  test "the reassigned subtype is caught by its handler (sat)":
    check pinFind(rvSub, tLabel("caughtB")).status == sxSat

  test "the declared parent type escapes the subtype's handler (sat)":
    check pinFind(rvSub, tRaisedExn("HAErr")).status == sxRaised

  test "a var argument (sat; HRV-21f, was declined)":
    check pinFind(rvVarArg, tRaisedExn("HCErr")).status == sxRaised

  test "a var argument the callee rewrote (refuted; HRV-21f)":
    check pinFind(rvVarArg, tRaisedExn("ValueError")).status == sxUnsat

  test "a write through an address alias (sat; HRV-21c, was declined)":
    let r = pinFind(rvAddr, tRaisedExn("HCErr"))
    if r.status != sxRaised: echo r.errors.show
    check r.status == sxRaised

  test "a write through an address alias (refuted; HRV-21c)":
    check pinFind(rvAddr, tRaisedExn("ValueError")).status == sxUnsat

  test "a write in a nested routine (sat; HRV-21f, was declined)":
    check pinFind(rvClosure, tRaisedExn("HCErr")).status == sxRaised

  test "a write in a nested routine: the declared type (sat; HRV-21f)":
    check pinFind(rvClosure, tRaisedExn("ValueError")).status == sxRaised

  test "a write in a nested routine (refuted; HRV-21f)":
    check pinFind(rvClosure, tRaisedExn("IOError")).status == sxUnsat

suite "RFC-0016 HRV-21b: raise of an enclosing handler's binding":
  test "from a nested handler: the outer exception (sat)":
    bindPin(hbNested, tRaisedExn("ValueError"), sxRaised)

  test "from a nested handler: not the inner one (refuted)":
    bindPin(hbNested, tRaisedExn("IOError"), sxUnsat)

  test "from a nested handler: the caught subtype (sat)":
    bindPin(hbNestedSub, tRaisedExn("HCErr"), sxRaised)

  test "from a nested handler: the caught subtype only (refuted)":
    bindPin(hbNestedSub, tRaisedExn("IOError"), sxUnsat)

  test "after an inner handler caught: the binding (sat; C++ declines)":
    bindPin(hbAfterInner, tRaisedExn("ValueError"), sxRaised)

  test "after an inner handler caught: not the inner one (refuted; C++ declines)":
    bindPin(hbAfterInner, tRaisedExn("IOError"), sxUnsat)

  test "from a finally in the arm: the binding (sat)":
    check pinFind(hbFinally, tRaisedExn("ValueError")).status == sxRaised

  test "from a finally in the arm: not the in-flight exception (refuted)":
    check pinFind(hbFinally, tRaisedExn("IOError")).status == sxUnsat

  test "two levels: the middle binding (sat)":
    bindPin(hbTwoLevels, tRaisedExn("IOError"), sxRaised)

  test "two levels: never the innermost exception (refuted)":
    bindPin(hbTwoLevels, tRaisedExn("KeyError"), sxUnsat)

  test "the raised binding reaches an outer handler of its type (sat)":
    bindPin(hbCaughtOutside, tLabel("outer"), sxSat)

  test "the raised binding is caught, so nothing escapes (refuted)":
    bindPin(hbCaughtOutside, tRaisedExn("HCErr"), sxUnsat)

suite "RFC-0016 HRV-21b: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 691
