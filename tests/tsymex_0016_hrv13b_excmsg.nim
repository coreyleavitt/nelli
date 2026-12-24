## RFC-0016 HRV-13b parts 7 and 8: a message the walk does not hold is a free
## string, never `""`; `e.msg` of a handler's `as e` is that same message.
##
## Before: `getCurrentExceptionMsg()` read `currentInFlightMsg.get("")`, so a
## handler comparing an unheld message to `""` saw true (a trusted sat for a
## target natively unreachable) and `!= ""` false (a trusted unsat for a
## target natively reached).
import std/[unittest, strutils, options, parseutils]
import nelli
import nelli/symex
import nelli/engine/types
import ./s8cu_helpers

var gMsg = "g"
proc setG(x: int) = gMsg = $x

# ---- unheld message, getCurrentExceptionMsg() -------------------------------
# natively reached with x == 3 (the message is `$3`, never empty)
proc hNe(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() != "": symexTarget("hit")
# natively unreachable: the message is `$x`, never empty
proc hEq(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() == "": symexTarget("hit")
# unreachable whatever the message is
proc hEqX4(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() == "" and x == 4: symexTarget("hit")
# two reads of one exception agree
proc hTwoReads(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() != getCurrentExceptionMsg(): symexTarget("hit")
proc hTwoReadsEq(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError:
    if getCurrentExceptionMsg() == getCurrentExceptionMsg(): symexTarget("hit")
# a held message is unchanged
proc hHeldEmpty(x: int) =
  try:
    if x == 3: raise newException(ValueError, "k")
  except ValueError:
    if getCurrentExceptionMsg() == "": symexTarget("hit")
proc hHeldNe(x: int) =
  try:
    if x == 3: raise newException(ValueError, "k")
  except ValueError:
    if getCurrentExceptionMsg() != "": symexTarget("hit")
# an unheld message on a finally's raised exit
proc hFinNe(x: int) =
  try:
    try:
      setG(x)
      if x == 3: raise newException(ValueError, gMsg)
    finally:
      if getCurrentExceptionMsg() != "": symexTarget("hit")
  except ValueError:
    discard

# ---- e.msg (part 8) ---------------------------------------------------------
proc eHeld(x: int) =
  try:
    if x == 3: raise newException(ValueError, "k")
  except ValueError as e:
    if e.msg == "k": symexTarget("hit")
proc eHeldNo(x: int) =
  try:
    if x == 3: raise newException(ValueError, "k")
  except ValueError as e:
    if e.msg == "j": symexTarget("hit")
proc eNe(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError as e:
    if e.msg != "": symexTarget("hit")
proc eEq(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError as e:
    if e.msg == "": symexTarget("hit")
proc eEqX4(x: int) =
  try:
    setG(x)
    if x == 3: raise newException(ValueError, gMsg)
  except ValueError as e:
    if e.msg == "" and x == 4: symexTarget("hit")
proc eLet(x: int) =
  try:
    if x == 3: raise newException(ValueError, "ab")
  except ValueError as e:
    let m = e.msg & "c"
    if m == "abc": symexTarget("hit")
proc eLetNo(x: int) =
  try:
    if x == 3: raise newException(ValueError, "ab")
  except ValueError as e:
    let m = e.msg & "c"
    if m == "ab": symexTarget("hit")
# a write to e.msg: the binding is a cell (PRC-38f), the write is read back
proc eWritten(x: int) =
  try:
    if x == 3: raise newException(ValueError, "ab")
  except ValueError as e:
    e.msg = "zz"
    if e.msg == "ab": symexTarget("hit")
# a nested handler: the outer `e` is not the in-flight exception there, and
# is read as the cell it is
proc eNested(x: int) =
  try:
    if x == 3: raise newException(ValueError, "outer")
  except ValueError as e:
    try:
      raise newException(KeyError, "inner")
    except KeyError:
      if e.msg == "outer": symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
## Never a trusted verdict that the replay would refute: not unsat, and not
## a trusted sat (an unheld message cannot be driven by a witness).
template notWrong(f: untyped) =
  let r = pinFind(f, tLabel("hit"))
  check r.status != sxUnsat
  check not (r.status == sxSat and r.trusted)

# a defect's message is not one the walk holds: a candidate that reads it as a
# literal is refuted by the replay, and the run declines by name
proc hDefect(x: int) =
  var a = [1, 2, 3]
  try:
    if x >= 3 and x < 9: discard a[x]
  except IndexDefect:
    if getCurrentExceptionMsg() == "boom": symexTarget("hit")

suite "HRV-13b: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 641

suite "HRV-13b 7: an unheld message is a free string":
  test "a defect's message declines by feExnMsgUnheld":
    pinDecline(hDefect, cellKey(axConstruct, "k9c/feExnMsgUnheld"),
               feExnMsgUnheld)
  test "!= \"\" on an unheld message is reachable (was a trusted unsat)":
    sat(hNe)
  test "== \"\" on the message is unsat (HRV-13e: held, `$x` is never empty)":
    unsat(hEq)
  test "refuting twin: unreachable whatever the message is":
    unsat(hEqX4)
  test "two reads of one exception agree":
    unsat(hTwoReads)
    sat(hTwoReadsEq)
  test "a held message is unchanged":
    unsat(hHeldEmpty)
    sat(hHeldNe)
  test "a finally's normal exit reads outside a handler: a named decline":
    block:
      let r = symexFind(hFinNe, tLabel("hit"))
      check r.status == sxUnknown
      check r.errors.named(eeNotInHandler)

suite "HRV-13b 8: e.msg is the in-flight message":
  test "held":
    sat(eHeld); unsat(eHeldNo)
  test "unheld":
    sat(eNe); unsat(eEq); unsat(eEqX4)
  test "a let of e.msg":
    sat(eLet); unsat(eLetNo)
  test "a write to e.msg is read back (PRC-38f: the binding is a cell; was a decline)":
    # Natively `e.msg == "zz"` after the write, so `== "ab"` is unreachable.
    unsat(eWritten)
  test "a nested handler reads the outer e (PRC-38f; was a decline)":
    # Natively the outer `e` still holds "outer" inside the inner handler.
    sat(eNested)

