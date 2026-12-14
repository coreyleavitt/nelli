## RFC-0016 HRV-13e item 1: `raise newException(T, s)` with a symbolic `s`
## carries its message exactly. The raise lowers `s` on its path, the handler
## (or a `finally`'s raised walk) binds the in-flight record's string to it,
## and only an explicit raise sets it: an implicit defect, or a re-routed
## finally, never reads an earlier raise's message.
import std/[unittest, strutils, parseutils]
import nelli
import nelli/symex
import nelli/engine/types
import ./s8cu_helpers

var gMsg = "g"
proc setG(x: int) = gMsg = $x

# ---- the HRV-13b global message, now exact ----------------------------------
proc hEq(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() == "": symexTarget("hit")
proc eEq(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError as e:
    if e.msg == "": symexTarget("hit")
proc hIs3(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() == "3": symexTarget("hit")
proc hIs4(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() == "4": symexTarget("hit")
proc eIs3(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError as e:
    if e.msg == "3": symexTarget("hit")
proc eIs4(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError as e:
    if e.msg == "4": symexTarget("hit")

# ---- a parameter message ----------------------------------------------------
proc pAbc(s: string) =
  try:
    if s.len > 2: raise newException(ValueError, s)
  except ValueError:
    if getCurrentExceptionMsg() == "abc": symexTarget("hit")
proc pAb(s: string) =   # unreachable: the raise needs len > 2
  try:
    if s.len > 2: raise newException(ValueError, s)
  except ValueError:
    if getCurrentExceptionMsg() == "ab": symexTarget("hit")
proc pNe(s: string) =   # the message is s
  try:
    if s.len > 2: raise newException(ValueError, s)
  except ValueError:
    if getCurrentExceptionMsg() != s: symexTarget("hit")
proc pEq(s: string) =
  try:
    if s.len > 2: raise newException(ValueError, s)
  except ValueError:
    if getCurrentExceptionMsg() == s: symexTarget("hit")
proc eNe(s: string) =
  try:
    if s.len > 2: raise newException(ValueError, s)
  except ValueError as e:
    if e.msg != s: symexTarget("hit")
proc eEqS(s: string) =
  try:
    if s.len > 2: raise newException(ValueError, s)
  except ValueError as e:
    if e.msg == s: symexTarget("hit")
proc pConcat(s: string) =   # a & of a symbolic string and a literal
  try:
    if s.len > 1: raise newException(ValueError, s & "!")
  except ValueError:
    if getCurrentExceptionMsg().len == s.len + 1 and
       getCurrentExceptionMsg().endsWith("!"): symexTarget("hit")
proc pConcatNo(s: string) =
  try:
    if s.len > 1: raise newException(ValueError, s & "!")
  except ValueError:
    if getCurrentExceptionMsg().len == s.len: symexTarget("hit")

# ---- a re-raise, a nested try -----------------------------------------------
proc rEq(s: string) =
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except ValueError:
      raise
  except ValueError:
    if getCurrentExceptionMsg() == s: symexTarget("hit")
proc rNe(s: string) =
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except ValueError:
      raise
  except ValueError:
    if getCurrentExceptionMsg() != s: symexTarget("hit")
proc rAsE(s: string) =   # `raise e` of the binding
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except ValueError as e:
      raise e
  except ValueError:
    if getCurrentExceptionMsg() != s: symexTarget("hit")
proc nEq(s: string) =   # an inner arm that does not match: the outer reads it
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except KeyError:
      discard
  except ValueError:
    if getCurrentExceptionMsg() == s: symexTarget("hit")
proc nNe(s: string) =
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except KeyError:
      discard
  except ValueError:
    if getCurrentExceptionMsg() != s: symexTarget("hit")
proc nInnerEq(s: string, t: string) =   # two raises: each handler its own
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except ValueError:
      if t.len > 2: raise newException(KeyError, t)
  except KeyError:
    if getCurrentExceptionMsg() == t: symexTarget("hit")
proc nInnerNe(s: string, t: string) =
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except ValueError:
      if t.len > 2: raise newException(KeyError, t)
  except KeyError:
    if getCurrentExceptionMsg() != t: symexTarget("hit")

# ---- a finally ---------------------------------------------------------------
proc fReroute(s: string) =   # the finally falls through: the raise goes on
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    finally:
      discard
  except ValueError:
    if getCurrentExceptionMsg() == s: symexTarget("hit")
proc fRerouteNe(s: string) =
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    finally:
      discard
  except ValueError:
    if getCurrentExceptionMsg() != s: symexTarget("hit")
proc fInside(s: string) =   # the finally's own read of the in-flight exception
  var seen = ""
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    finally:
      seen = getCurrentExceptionMsg()
  except ValueError:
    if seen == s: symexTarget("hit")
proc fInsideNe(s: string) =
  var seen = ""
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    finally:
      seen = getCurrentExceptionMsg()
  except ValueError:
    if seen != s: symexTarget("hit")

# ---- an implicit defect after an explicit raise: never the old message ------
# (An IndexDefect raised inside a `finally` that a ValueError is passing
# through ends the process silently on the C backend, rc=1, and is caught on
# C++: no pin here, the backends differ natively.)
proc dStale(s: string, i: int) =
  var a = [1, 2, 3]
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except ValueError:
      if a[i] == 7: discard
  except IndexDefect:
    if getCurrentExceptionMsg() != s: symexTarget("hit")
proc dStaleE(s: string, i: int) =
  var a = [1, 2, 3]
  try:
    try:
      if s.len > 2: raise newException(ValueError, s)
    except ValueError:
      if a[i] == 7: discard
  except IndexDefect as e:
    if e.msg != s: symexTarget("hit")
template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

template declined(f: untyped) =
  block:
    let r = symexFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(eeNotInHandler)

suite "HRV-13e: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 931

suite "HRV-13e: a global message":
  test "never empty, by getCurrentExceptionMsg and by e.msg":
    unsat(hEq); unsat(eEq)
  test "the message is $x":
    sat(hIs3); unsat(hIs4)
    sat(eIs3); unsat(eIs4)

suite "HRV-13e: a parameter message":
  test "getCurrentExceptionMsg":
    sat(pAbc); unsat(pAb); unsat(pNe); sat(pEq)
  test "e.msg":
    unsat(eNe); sat(eEqS)
  test "a concatenation":
    sat(pConcat); unsat(pConcatNo)

suite "HRV-13e: re-raise, nesting":
  test "a bare re-raise and raise e carry it":
    sat(rEq); unsat(rNe); unsat(rAsE)
  test "an unmatched inner arm":
    sat(nEq); unsat(nNe)
  test "two raises: each handler reads its own":
    sat(nInnerEq); unsat(nInnerNe)

suite "HRV-13e: finally":
  test "the re-routed raise keeps it":
    sat(fReroute); unsat(fRerouteNe)
  test "a finally's own read stays the named decline (its normal exit)":
    declined(fInside); declined(fInsideNe)

suite "HRV-13e: an implicit defect never inherits it":
  test "IndexDefect in the arm of an explicit raise":
    sat(dStale); sat(dStaleE)
