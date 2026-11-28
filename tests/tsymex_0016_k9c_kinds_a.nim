## RFC-0016 K9c-a. Decline pins for the be/ce/ee/we error kinds: each SUT
## reaches its kind through `symexFind` and `pinDeclineJudge` records the
## `errorkind:<kind>` evidence (a `pvDeclined` record naming the kind).
##
## Not pinned here, no program reaches them through `symexFind`: ceNotImplemented
## (closure iterators are declined at their use, a closure-typed witness leaf
## needs a closure-typed input the bridge refuses), eeUninterpRefExtraction (an
## exception-ref input is a plain ref, never an svUninterpRef leaf),
## weBreakOutsideLoop (the parser resolves every source break), the ekZ3* kinds
## (a Z3 API fault) and weInternalWalkerFault (a walker bug; pinDecline refuses it).
import std/unittest
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

template ck(name: static string): CellKey = cellKey(axConstruct, "k9c/" & name)

const inlineOne = withSymexSettings() do (s: var SymexSettings):
  s.budget.maxClosureInlineCount = 1

template pinK(r: untyped; name: static string; tgt: SymexTarget;
             kind: SymexErrorKind; excluding: set[SymexErrorKind] = {}) =
  pinDeclineJudge(r, ck(name), tgt, kind, "tsymex_0016_k9c_kinds_a.nim",
                  "", excluding)

# weRecursionCycleCut: a self-call with an identical argument shape is cut.
proc selfCycle(x: int): int =
  if x > 0: result = selfCycle(x)
  else: result = 0

proc cycleUser(x: int) =
  if selfCycle(x) == 7: symexTarget("hit")

# eeRaiseOutsideHandler: a bare raise in a callee with nothing in flight.
proc bareRaiseHelper(x: int) =
  discard x
  raise

proc bareRaiseUser(x: int) =
  bareRaiseHelper(x)
  symexTarget("hit")

# ceClosureBodyDiverged: the closure body halts on every path. The halt is a
# bare `raise` inside a try with no in-flight exception: eeHandlerReraiseUnmodelled.
proc closureDiverge(x: int) =
  let f = proc(y: int): int =
    try:
      raise
    except ValueError:
      discard
  if f(x) > 0: symexTarget("hit")

# ceInlineBudgetExceeded: two closure inlines under a budget of one.
proc inlineDead(x: int) =
  let f = proc(y: int): int = y + 1
  let g = proc(y: int): int = f(y) + 1
  discard g(x)
  if x == 5 and x == 6: symexTarget("hit")

# ceClosureBodyUncertain: a closure body that drops an unmodelled mutation.
type
  Disc = object
    case k: bool
    of true: a: float
    of false: b: float
  DiscRef = ref Disc

proc closureUncertain(t: float) =
  let f = proc(s: float): int =
    let r = DiscRef(k: true, a: s)
    {.cast(uncheckedAssign).}:
      r.k = false
    if r.a == 10.0: return 1
    return 0
  if f(t) == 1: symexTarget("hit")

# eeFinallyReturnOnRaise / eeFinallyJumpOnRaise: a jump out of a finally that
# runs on a raised exit (the c and cpp backends disagree).
proc retInRaisedFin(x: int): int =
  try:
    if x == 1: raise newException(ValueError, "a")
  finally:
    return 7

proc callsRetInRaisedFin(x: int) =
  try:
    if retInRaisedFin(x) == 7: symexTarget("hit")
  except ValueError:
    symexTarget("raised")

proc brkOnRaise(x: int) =
  for i in 0..1:
    try:
      if x == 1: raise newException(ValueError, "r")
    finally:
      break
  if x == 1: symexTarget("hit")

# eeNotInHandler: getCurrentExceptionMsg outside any handler.
proc msgOutsideHandler(x: int): int =
  result = x
  if getCurrentExceptionMsg() == "": symexTarget("hit")

# beBudgetExhaustedAssumedBound: a loop bounded by an assumption, with continue.
proc loopAssumed(n: int) =
  symexAssume(n >= 0 and n < 1_000)
  var i = 0
  var acc = 0
  while i < n + 1:
    if i mod 2 == 0:
      inc i
      continue
    acc += 1
    inc i
  if acc == 3: symexTarget("hit")

suite "RFC-0016 K9c-a: be/ce/ee/we kinds":
  test "weRecursionCycleCut":
    pinK(symexFind(cycleUser, tLabel("hit"), pinSettingsConst), "weRecursionCycleCut", tLabel("hit"), weRecursionCycleCut)
  test "eeRaiseOutsideHandler":
    pinK(symexFind(bareRaiseUser, tLabel("hit"), pinSettingsConst), "eeRaiseOutsideHandler", tLabel("hit"), eeRaiseOutsideHandler)
  test "eeHandlerReraiseUnmodelled":
    pinK(symexFind(closureDiverge, tLabel("hit"), pinSettingsConst), "eeHandlerReraiseUnmodelled", tLabel("hit"), eeHandlerReraiseUnmodelled)
  test "ceClosureBodyDiverged":
    pinK(symexFind(closureDiverge, tLabel("hit"), pinSettingsConst), "ceClosureBodyDiverged", tLabel("hit"), ceClosureBodyDiverged)
  test "ceInlineBudgetExceeded":
    pinK(symexFind(inlineDead, tLabel("hit"), inlineOne), "ceInlineBudgetExceeded", tLabel("hit"), ceInlineBudgetExceeded)
  test "ceClosureBodyUncertain":
    pinK(symexFind(closureUncertain, tLabel("hit"), pinSettingsConst), "ceClosureBodyUncertain", tLabel("hit"), ceClosureBodyUncertain)
  test "eeFinallyReturnOnRaise":
    pinK(symexFind(callsRetInRaisedFin, tLabel("raised"), pinSettingsConst), "eeFinallyReturnOnRaise", tLabel("raised"), eeFinallyReturnOnRaise)
  test "eeFinallyJumpOnRaise":
    pinK(symexFind(brkOnRaise, tLabel("hit"), pinSettingsConst), "eeFinallyJumpOnRaise", tLabel("hit"), eeFinallyJumpOnRaise)
  test "eeNotInHandler":
    pinK(symexFind(msgOutsideHandler, tLabel("hit"), pinSettingsConst), "eeNotInHandler", tLabel("hit"), eeNotInHandler)
  test "beBudgetExhaustedAssumedBound":
    pinK(symexFind(loopAssumed, tLabel("hit"), pinSettingsConst), "beBudgetExhaustedAssumedBound", tLabel("hit"), beBudgetExhaustedAssumedBound)
