## RFC-0016 K9c-a. Decline pins for the be/ce/ee/we error kinds: each SUT
## reaches its kind through `symexFind` and `pinDeclineJudge` records the
## `errorkind:<kind>` evidence (a `pvDeclined` record naming the kind).
##
## Not pinned here: weInternalWalkerFault (a walker bug; pinDecline refuses it)
## and ekZ3Error (a Z3 API fault no program or setting reaches; see errorkind.txt).
## The kinds that no program reached (ceNotImplemented, eeUninterpRefExtraction,
## weBreakOutsideLoop, ekZ3MemoryError, ekZ3InternalError, ekZ3SolverError) were
## deleted by RFC-0016 K10d-1; `tsymex_0016_k10d1_kinds` holds them out.
import std/[unittest, strutils]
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

# ceClosureBodyUncertain: a closure body that drops an unmodelled mutation, a
# write through the destructured `var` view of a tuple component, `for (a, b)
# in mitems(st)` (declined by name, `tsymex_0016_int75_fortuple.nim`). A stale
# walk reads the element as `s` and would accept t == 10.0; natively the loop
# wrote 3.0, so "hit" is unreachable.
proc closureUncertain(t: float) =
  let f = proc(s: float): int =
    var st = @[(s, 2.0)]
    for (a, b) in mitems(st):
      a = 3.0
    if st[0][0] == 10.0: return 1
    return 0
  if f(t) == 1: symexTarget("hit")

# The former ceClosureBodyUncertain vehicle: a ref discriminator write under
# `{.cast(uncheckedAssign).}`, then a read of the old arm. Modelled since
# RFC-0016 PRC-53 through a ref (2672cc49, walker 609): the read is the native
# FieldDefect for every t, an exact trusted sxRaised (pinned by pinFind).
type
  Disc = object
    case k: bool
    of true: a: float
    of false: b: float
  DiscRef = ref Disc

proc closureUncertainFormer(t: float) =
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
  test "the former ceClosureBodyUncertain vehicle is exact: the native FieldDefect, trusted sxRaised":
    let r = pinFind(closureUncertainFormer, tLabel("hit"))
    check r.status == sxRaised
    check r.trusted
    check r.raisedTypeId.endsWith("FieldDefect")
  test "eeFinallyReturnOnRaise":
    pinK(symexFind(callsRetInRaisedFin, tLabel("raised"), pinSettingsConst), "eeFinallyReturnOnRaise", tLabel("raised"), eeFinallyReturnOnRaise)
  test "eeFinallyJumpOnRaise":
    pinK(symexFind(brkOnRaise, tLabel("hit"), pinSettingsConst), "eeFinallyJumpOnRaise", tLabel("hit"), eeFinallyJumpOnRaise)
  test "eeNotInHandler":
    pinK(symexFind(msgOutsideHandler, tLabel("hit"), pinSettingsConst), "eeNotInHandler", tLabel("hit"), eeNotInHandler)
  test "beBudgetExhaustedAssumedBound":
    pinK(symexFind(loopAssumed, tLabel("hit"), pinSettingsConst), "beBudgetExhaustedAssumedBound", tLabel("hit"), beBudgetExhaustedAssumedBound)
