## RFC-0016 PRC-STRVIEW (W-42). A character of a string passed as a `var`
## char beside the string itself, `f(s[i], s)`: the formal and the string are
## one memory, as a seq's element and its seq are (RFC-0005 S8cn). A write
## through the char is seen as `s[i]`, a write of `s[i]` is seen through the
## char, and a resize of the string while the char is held is a named decline.
## A `var string` element of a `seq[string]` beside its seq was already
## decided (the seq machinery follows string elements); pinned here too.
## Every shape goes through `symexFind`, pinned against the compiled program.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

let strCell = cellKey(axTypeClass, "string")

# -- a char of a string, beside the string --
# A string literal's bytes are read-only: natively a `var char` into a
# literal-backed string is a SIGSEGV, so each program owns its string.
proc mk(): string =
  result = newStringOfCap(8)
  result.add "abc"
proc cA(c: var char; s: string; k: int) =
  c = 'z'
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc q1(k: int) =
  var s = mk()
  cA(s[0], s, k)
proc q1d(k: int) =        # the view's write is not seen elsewhere
  var s = mk()
  cA(s[1], s, k)
proc cB(c: var char; s: var string; k: int) =
  s[0] = 'y'
  if c == 'y' and k == 3: symexTarget("hit")
proc q2(k: int) =
  var s = mk()
  cB(s[0], s, k)
proc cB2(c: var char; s: var string; k: int) =
  s[0] = 'y'
  if c == 'a' and k == 3: symexTarget("hit")
proc q2d(k: int) =
  var s = mk()
  cB2(s[0], s, k)
proc cC(c: var char; s: var string; k: int) =
  s.add 'd'
  c = 'z'
  if s[0] == 'z' and k == 3: symexTarget("hit")
proc q3(k: int) =
  var s = mk()
  cC(s[0], s, k)
proc cD(c: var char; s: string) =
  c = 'z'
proc q4(k: int) =
  var s = mk()
  cD(s[0], s)
  if s == "zbc" and k == 3: symexTarget("hit")
proc q4d(k: int) =
  var s = mk()
  cD(s[0], s)
  if s == "abc" and k == 3: symexTarget("hit")
proc cE(c: var char; s: string; k: int) =
  c = char(k)
  if s[1] == 'q' and k == 113: symexTarget("hit")
proc q6(k: int) =
  if k < 0 or k > 255: return
  var s = mk()
  cE(s[1], s, k)
proc q6d(k: int) =
  if k < 0 or k > 255: return
  var s = mk()
  cE(s[1], s, k)
  if s[1] == 'b' and k == 100: symexTarget("h2")
proc cF(c: var char; s: var string) =
  c = 'x'
  s[0] = 'y'
  c = 'w'
proc q7(k: int) =         # writes in turn: the last one stands
  var s = mk()
  cF(s[1], s)
  if s == "ywc" and k == 3: symexTarget("hit")
proc q7d(k: int) =
  var s = mk()
  cF(s[1], s)
  if s[1] == 'x' and k == 3: symexTarget("hit")
# a symbolic index and string
proc cG(c: var char; s: string; k: int) =
  c = 'z'
  if s[k] == 'z': symexTarget("hit")
proc q8(k: int) =
  var s = mk()
  if k >= 0 and k < 3: cG(s[k], s, k)
proc q9(k: int) =
  var s = mk()
  if k >= 0 and k < 3:
    cG(s[1], s, 0)

# -- a string of a seq[string], beside the seq (already decided) --
proc vA(x: var string; s: seq[string]; k: int) =
  x.add 'c'
  if s[0] == "abc" and k == 3: symexTarget("hit")
proc e1(k: int) =
  var s = @["ab", "q"]
  vA(s[0], s, k)
proc vB(x: var string; s: var seq[string]; k: int) =
  s[0] = "w"
  if x == "w" and k == 3: symexTarget("hit")
proc e2(k: int) =
  var s = @["ab", "z"]
  vB(s[0], s, k)
proc vE(x: var string; s: var seq[string]; k: int) =
  s.add "n"
  x.add 'c'
  if s[0] == "abc" and k == 3: symexTarget("hit")
proc e3(k: int) =
  var s = @["ab", "z"]
  vE(s[0], s, k)

suite "PRC-STRVIEW":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 552
  test "W-42: a write through the char is s[i]":
    check pinFind(q1, tLabel("hit")).status == sxSat
    check pinFind(q1d, tLabel("hit")).status == sxUnsat
    check pinFind(q4, tLabel("hit")).status == sxSat
    check pinFind(q4d, tLabel("hit")).status == sxUnsat
  test "W-42: a write of s[i] is the char":
    check pinFind(q2, tLabel("hit")).status == sxSat
    check pinFind(q2d, tLabel("hit")).status == sxUnsat
  test "W-42: a symbolic char, in turn, a symbolic index":
    check pinFind(q6, tLabel("hit")).status == sxSat
    check pinFind(q6d, tLabel("h2")).status == sxUnsat
    check pinFind(q7, tLabel("hit")).status == sxSat
    check pinFind(q7d, tLabel("hit")).status == sxUnsat
    check pinFind(q8, tLabel("hit")).status == sxSat
    check pinFind(q9, tLabel("hit")).status == sxUnsat
  test "W-42: a resize of the string while the char is held declines by name":
    pinDecline(q3, strCell, feUnsupportedOp, needle = "resized or assigned whole")
  test "W-42: a string of a seq of strings beside its seq":
    check pinFind(e1, tLabel("hit")).status == sxSat
    check pinFind(e2, tLabel("hit")).status == sxSat
    pinDecline(e3, strCell, feUnsupportedOp, needle = "resized or assigned whole")
