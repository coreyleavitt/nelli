## RFC-0016 PRC-STR-b (W-34): the `$` shapes that decline by name. A string
## or char holding a byte `addQuoted` escapes, a nested seq (the
## call-depth budget), a `set[char]` (more than 32 members: one `addQuoted` each outruns the work
## cap, and on cpp the 900 s bound) and a symbolic-length seq (the solver answers unknown).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import ./s8cu_helpers

proc seqEsc(a: int) =
  let s = @["x", "b\"q"]
  if $s == "@[\"x\", \"b\\\"q\"]" and a == 1: symexTarget("hit")
proc nest(a: int) =
  let s = @[@[a], @[2, 3]]
  if $s == "@[@[1], @[2, 3]]": symexTarget("hit")
proc setC(a: char) =
  let s = {a, 'b'}
  if $s == "{'a', 'b'}": symexTarget("hit")
proc symLen(a: seq[int]) =
  if a.len <= 2 and $a == "@[1, 2]": symexTarget("hit")

let dollarCell = cellKey(axStdlibBody, "dollars.$")
let quoteCell = cellKey(axStdlibBody, "system.addQuoted")

suite "PRC-STR-b: $ declines":
  test "a string holding a byte addQuoted escapes":
    pinDecline(seqEsc, quoteCell, feUnsupportedOp, needle = "addQuoted")
  test "a nested seq exhausts the call-depth budget":
    pinDecline(nest, dollarCell, beBudgetExhaustedUnmodelled)
  test "a set of more than 32 members declines at the call":
    pinDecline(setC, dollarCell, feUnsupportedOp, needle = "32 members")
  test "a symbolic-length seq: the solver answers unknown":
    pinDecline(symLen, dollarCell, beSolverUndef)
