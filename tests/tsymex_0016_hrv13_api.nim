## RFC-0016 HRV-13: engine and API gaps that are not declines.
##
## HRV-12: a `raise newException(T, msg)` whose message is a local the walk
## holds as a literal string, or a `&` of those, carries it: on the result of
## `symexFind` (`raisedMsg`, also through `allRaiseFindings`) and to a handler
## that reads `getCurrentExceptionMsg()`. Read from the raising path's OWN env. A symbolic message
## stays `none`.
## HRV-22: a `symexTarget` inside a statement the parse declined is named by
## `symexFindAllWitnesses` (never dropped), and its finding is not a trusted
## verdict.
## HRV-28: `symexForAll` takes a named-field tuple strategy for a multi-arg fn.
## HRV-60: relational proofs across a call-inlining boundary, pinned.
import std/[unittest, strutils, options, parseutils]
import nelli
import nelli/symex
import nelli/engine/types
import ./s8cu_helpers

# ---- HRV-12 ----------------------------------------------------------------

proc rLocal(x: int) =
  let m = "boom"
  if x == 3: raise newException(ValueError, m)

proc rConcat(x: int) =
  let m = "boom"
  if x == 3: raise newException(ValueError, m & "!" & m)

proc rTwoPaths(x: int) =
  var m = "a"
  if x > 5: m = "b"
  if x == 7 or x == 2: raise newException(ValueError, m)

proc rSymbolic(s: string) =
  if s.len == 3: raise newException(ValueError, s)

var gMsg = "g"
proc rGlobal(x: int) =
  gMsg = "h"
  if x == 3: raise newException(ValueError, gMsg)

proc rLiteral(x: int) =
  if x == 3: raise newException(ValueError, "lit")

# handler reads the message
proc hMsg(x: int) =
  let m = "boom"
  try:
    if x == 3: raise newException(ValueError, m & "!")
  except ValueError:
    if getCurrentExceptionMsg() == "boom!": symexTarget("hit")
proc hMsgNo(x: int) =
  let m = "boom"
  try:
    if x == 3: raise newException(ValueError, m & "!")
  except ValueError:
    if getCurrentExceptionMsg() == "boom": symexTarget("hit")
# two paths hold different messages: "b" only when x > 5
proc hPathB(x: int) =
  var m = "a"
  if x > 5: m = "b"
  try:
    if x == 7 or x == 2: raise newException(ValueError, m)
  except ValueError:
    if getCurrentExceptionMsg() == "b": symexTarget("hit")
proc hPathBNo(x: int) =
  var m = "a"
  if x > 5: m = "b"
  try:
    if x == 7 or x == 2: raise newException(ValueError, m)
  except ValueError:
    if getCurrentExceptionMsg() == "b" and x < 3: symexTarget("hit")
proc hPathA(x: int) =
  var m = "a"
  if x > 5: m = "b"
  try:
    if x == 7 or x == 2: raise newException(ValueError, m)
  except ValueError:
    if getCurrentExceptionMsg() == "a" and x == 2: symexTarget("hit")
proc hPathANo(x: int) =
  var m = "a"
  if x > 5: m = "b"
  try:
    if x == 7 or x == 2: raise newException(ValueError, m)
  except ValueError:
    if getCurrentExceptionMsg() == "a" and x == 7: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-13: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 623

suite "HRV-12: a newException message the walk holds":
  test "a local string":
    let r = symexFind(rLocal, tRaisedExn("ValueError"))
    check r.status == sxRaised
    check r.raisedMsg == some("boom")
  test "a literal still reaches the result (it was dropped at the boundary)":
    let r = symexFind(rLiteral, tRaisedExn("ValueError"))
    check r.status == sxRaised
    check r.raisedMsg == some("lit")
  test "a concatenation of locals and literals":
    let r = symexFind(rConcat, tRaisedExn("ValueError"))
    check r.raisedMsg == some("boom!boom")
  test "a global's message is not folded (the walk does not own its value)":
    let r = symexFind(rGlobal, tRaisedExn("ValueError"))
    check r.raisedMsg.isNone
  test "allRaiseFindings carries it":
    let r = symexFind(rLocal, tRaisedExn("ValueError"))
    check allRaiseFindings(r)[0].raisedMsg == some("boom")
  test "a symbolic message stays none, never a guess":
    let r = symexFind(rSymbolic, tRaisedExn("ValueError"))
    check r.status == sxRaised
    check r.raisedMsg.isNone
  test "the winning path's own message":
    let r = symexFind(rTwoPaths, tRaisedExn("ValueError"))
    check r.status == sxRaised
    # x == 7 holds "b", x == 2 holds "a": the message agrees with the witness
    let (x,) = r.raisedWitness
    check r.raisedMsg == some(if x > 5: "b" else: "a")
  test "a handler reads the message (sat, native replay; refuting twin)":
    sat(hMsg)
    unsat(hMsgNo)
  test "two paths with different messages (per-path env)":
    sat(hPathB); unsat(hPathBNo)
    sat(hPathA); unsat(hPathANo)

# ---- HRV-22 ----------------------------------------------------------------

var gDeferHits = 0
iterator cit(n: int): int {.closure.} =
  defer: inc gDeferHits
  yield n

proc hidden(x: int) =
  if x > 3:
    for v in cit(x):
      symexTarget("hid")
      discard v

proc hiddenAndSeen(x: int) =
  symexTarget("seen")
  if x > 3:
    for v in cit(x):
      symexTarget("hid")
      discard v

proc findingOf(fs: seq[SymexFinding]; name: string): seq[SymexFinding] =
  for f in fs:
    if f.targetDesc == "label(\"" & name & "\")": result.add f

suite "HRV-22: a target in a declined statement is named":
  test "the label is a finding, never trusted":
    let fs = symexFindAllWitnesses(hidden, inMemoryDatabase())
    let hf = findingOf(fs, "hid")
    check hf.len == 1
    check not hf[0].trusted
    check hf[0].status != sfNotApplicable
    check hf[0].gaps.len > 0
  test "a seen target beside it keeps its trusted verdict":
    let fs = symexFindAllWitnesses(hiddenAndSeen, inMemoryDatabase())
    let seen = findingOf(fs, "seen")
    check seen.len == 1
    check seen[0].status == sfSat
    check seen[0].trusted
    let hf = findingOf(fs, "hid")
    check hf.len == 1
    check not hf[0].trusted
  test "excludeTargets by name still suppresses it":
    let fs = symexFindAllWitnesses(hidden, inMemoryDatabase(),
                                    excludeTargets = @[tLabel("hid")])
    check findingOf(fs, "hid").len == 0

# ---- HRV-28 ----------------------------------------------------------------

proc two(a: int, b: int) =
  if a == 3 and b == 4: symexTarget("hit")

proc three(a: int, s: string, c: bool) =
  if a == 3 and s == "k" and c: symexTarget("hit")

suite "HRV-28: named-field tuple strategies":
  test "a named-field tuple strategy for a two-arg fn":
    let r = symexForAll(map(a = integers(0, 9), b = integers(0, 9)), two,
                        inMemoryDatabase())
    check r.outcome == otPassed
    var sat = false
    for f in r.symexFindings:
      if f.targetDesc == "label(\"hit\")" and f.status == sfSat: sat = true
    check sat
  test "mixed field types":
    let r = symexForAll(map(a = integers(0, 9), s = strings(maxLen = 3),
                            c = booleans()), three, inMemoryDatabase())
    check r.outcome == otPassed
    var sat = false
    for f in r.symexFindings:
      if f.targetDesc == "label(\"hit\")" and f.status == sfSat: sat = true
    check sat
  test "the positional form is unchanged":
    let r = symexForAll(map(integers(0, 9), integers(0, 9)), two,
                        inMemoryDatabase())
    check r.outcome == otPassed

# ---- HRV-60 ----------------------------------------------------------------
# A relational claim (two routines agree) proved through the walker's call
# inlining. Each `no` pin is the refuting twin of a `yes`: a wrong inlined
# callee must flip it to sat.

proc sq(x: int): int = x * x
proc sqViaMul(x: int): int =
  let y = x
  y * y
proc incBy2(a: var int) = a += 2
proc divmod(a, b: int): (int, int) = (a div b, a mod b)
proc absI(x: int): int = (if x < 0: -x else: x)
proc clampLo(x: int): int =
  if x < 0: return 0
  x
proc twice(x: int): int = sq(sq(x))

proc relSq(x: int) =
  if x > -1000 and x < 1000 and sq(x) != sqViaMul(x): symexTarget("hit")
proc relSqNo(x: int) =
  if x > -1000 and x < 1000 and sq(x) != sqViaMul(x) + 1 - 1 + (if x == 7: 1 else: 0):
    symexTarget("hit")
proc relMut(x: int) =
  if x > -1000 and x < 1000:
    var y = x
    incBy2(y)
    if y != x + 2: symexTarget("hit")
proc relMutNo(x: int) =
  if x > -1000 and x < 1000:
    var y = x
    incBy2(y)
    if y != x + 3: symexTarget("hit")
proc relSame(x: int) =
  if x > -1000 and x < 1000 and sq(x) != sq(x): symexTarget("hit")
proc relDivmod(a, b: int) =
  if a > 0 and a < 1000 and b > 0 and b < 1000:
    let (q, r) = divmod(a, b)
    if q * b + r != a: symexTarget("hit")
proc relDivmodNo(a, b: int) =
  if a > 0 and a < 1000 and b > 0 and b < 1000:
    let (q, r) = divmod(a, b)
    if q * b + r != a + 1: symexTarget("hit")
proc relAbs(x: int) =
  if x > -1000 and x < 1000 and absI(x) < 0: symexTarget("hit")
proc relAbsNo(x: int) =
  if x > -1000 and x < 1000 and absI(x) < 1: symexTarget("hit")
proc relClamp(x: int) =
  if clampLo(x) < 0: symexTarget("hit")
proc relClampNo(x: int) =
  if clampLo(x) == 0 and x != 0: symexTarget("hit")
proc relNest(x: int) =
  if x > -30 and x < 30 and twice(x) != sq(x) * sq(x): symexTarget("hit")
proc relNestNo(x: int) =
  if x > -30 and x < 30 and twice(x) != sq(x) * sq(x) + (if x == 2: 1 else: 0):
    symexTarget("hit")

suite "HRV-60: relational proofs across an inlined call":
  test "agreeing callees prove unreachable":
    unsat(relSq); unsat(relMut); unsat(relSame); unsat(relDivmod)
    unsat(relAbs); unsat(relClamp); unsat(relNest)
  test "refuting twins are sat, with native replay":
    sat(relSqNo); sat(relMutNo); sat(relDivmodNo); sat(relAbsNo)
    sat(relClampNo); sat(relNestNo)

# ---- HRV-104 ---------------------------------------------------------------
# `{.cover.}` / `{.covercmp.}` on a `func`: the instrumentation hooks no longer
# carry an inferred side effect.

func covF(x: int): int {.cover.} =
  if x > 3: 1 else: 2
func covCmpF(x: int, s: string): int {.covercmp.} =
  if x == 4 and s == "k": 1 else: 2

suite "HRV-104: cover on a func":
  test "a covered func compiles and computes":
    check covF(5) == 1
    check covF(1) == 2
    check covCmpF(4, "k") == 1
    check covCmpF(4, "z") == 2
  test "it still records when the gate is on":
    resetCoverage()
    setCoverageMode(cmRecording)
    discard covF(5)
    discard covF(1)
    setCoverageMode(cmOff)
    check currentCoverage() >= 2
    resetCoverage()
