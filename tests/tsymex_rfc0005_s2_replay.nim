## RFC-0005 (soundness channels) slice S2 -- the replay substrate (§4.2).
##
## `replayWitness(fn, witness, target, pathTaint): ReplayOutcome` executes a
## witness against the REAL `fn`. Pinned here, end to end against real SUT
## procs (and, wherever today's engine can produce one, a real `symexFind`
## witness): all three outcomes; the `dcFreshSymbol`-only eligibility gate;
## witness fidelity (a lossy `ref` render confirms on a hit but never
## refutes, an unexecutable `ptr` placeholder is never run; since S8h a
## `ref`/`ptr` to modelled scalars is faithful and refutes); target-kind
## scope (`tNilAccess` declined); escaping-raise semantics; `var` params;
## and the stackable capture context (`engine/markers.nim`) that keeps an
## engine-internal replay from clobbering a user's in-flight capture.
## Wired into the verdict by S10 (`emitRunSymexReplayed`, `symex.nim`); the
## roRefuted case below now drives a REAL eligible candidate through
## `symexFind` (its verdict-side coverage is
## `tsymex_rfc0005_s10_replay_verdict`). No walker bump in S2 itself.

import std/[unittest, sets]
import nelli/symex
import nelli/smt/types
import s8ct_platform   ## RFC-0005 S8ct

var runsAtStart = 0
proc runsSince(): int =
  ## RFC-0005 S8ct: real SUT executions, counted by the host. A replay runs in a
  ## child, so a counter in the SUT cannot report them.
  replayExecutions() - runsAtStart

var sideEffects = 0   ## counts real SUT executions; proves "declined" means
                      ## "never ran", not "ran and was ignored"

proc tick() {.symexTransparent.} =
  ## A REAL side effect the walker is promised it cannot observe (statement
  ## position, void) -- so the SUTs below stay fully modelled and `symexFind`
  ## returns genuine clean witnesses, while replay's execution is countable.
  inc sideEffects

proc magicSut(x: int) =
  tick()
  if x == 42:
    symexTarget("magic")

# RFC-0005 S8cb: this was `a < a`, a fresh symbol until the walker modelled the
# order on bool. A module-level `var` no one writes is a fresh symbol at its
# read (`feGlobalHavoc`, `dcFreshSymbol`), and really holds false.
var freshGlobal = false

proc setFresh() {.symexOpaque.} =
  ## RFC-0016 K9d-gN7: a plain `bool` global's entry value is carried by the
  ## witness, so a bare read is no candidate. The opaque write makes the read
  ## the havoc of a call the replay reproduces (the global is false there).
  freshGlobal = false

proc freshFalse(a: bool): bool {.inline.} =
  setFresh()
  freshGlobal and (a or not a)

proc freshSut(a: bool; x: int) =
  ## `freshFalse(a)` is a FRESH symbol to the walker: the label's path carries
  ## exactly `{scSpurious}` -- replay-eligible. Reality: it is always false,
  ## so the label is unreachable and every candidate the solver picks for it
  ## is refuted.
  tick()
  let o = freshFalse(a)
  if o and x == 100:
    symexTarget("fresh")

proc freshTwinSut(a: bool; x: int) =
  ## The confirming twin: the same fresh symbol, negated guard.
  tick()
  let o = freshFalse(a)
  if not o and x == 100:
    symexTarget("freshTwin")

proc refSut(p: ref int) =
  tick()
  if p[] == 5:
    symexTarget("refHit")

proc ptrSut(p: ptr int) =
  tick()
  if p[] == 3:
    symexTarget("ptrHit")

type
  LossyDist = object
    ## RFC-0005 S8at: an object with a `seq[(int, int)]` part, which no
    ## heap cell holds (a seq of tuples is backed nowhere, a stated
    ## decline). The by-value case object this was (S8ar) is a cell
    ## value since S8at.
    x: int
    ys: seq[(int, int)]
  LossyBox = object
    n: int
    s: LossyDist   ## a field kind the logical heap does not model (S8h;
                   ## RFC-0005 S8ap models `string`, so a `distinct` here)

proc lossySut(p: ref LossyBox) =
  tick()
  if p.n == 5:
    symexTarget("lossyHit")

proc ptrStrSut(p: ptr string) =
  tick()
  if p[].len == 3:
    symexTarget("ptrStrHit")

proc ptrSeqSut(p: ptr seq[int]) =
  tick()
  if p[].len == 3:
    symexTarget("ptrSeqHit")

proc ptrRefSut(p: ptr ref int) =
  tick()
  if p[] != nil and p[][] == 3:
    symexTarget("ptrRefHit")

proc raiser(x: int) =
  tick()
  if x == 7:
    raise newException(ValueError, "seven")

proc indexer(i: int) =
  tick()
  let a = [1, 2, 3]
  discard a[i]

proc caughtRaiser(x: int) =
  tick()
  try:
    if x == 7:
      raise newException(ValueError, "seven")
  except ValueError:
    discard

proc bumper(x: var int) =
  tick()
  x = x + 1
  if x == 10:
    symexTarget("bumped")

suite "RFC-0005 S2 -- replayWitness":
  test "roConfirmed: a real symexFind witness replays onto its label":
    let r = symexFind(magicSut, tLabel("magic"))
    check r.status == sxSat
    runsAtStart = replayExecutions()
    check replayWitness(magicSut, r.witness, tLabel("magic"), {}).outcome == roConfirmed
    check runsSince() == 1

  test "roRefuted: a real fresh-symbol candidate the real fn does not reach":
    ## The model of `freshSut` havocs `freshFalse(a)`, so it solves the label's path
    ## into a CANDIDATE (x = 100, the havoc true). Since S10 that candidate is
    ## replayed by `symexFind` itself -- the typed witness never reaches this
    ## module (`SatCandidate` exposes none) -- and reality refutes it: the
    ## verdict stays `sxUnknown`, the refutation is recorded as a
    ## `feReplayRefuted` hint, and `fn` ran exactly once.
    runsAtStart = replayExecutions()
    let r = symexFind(freshSut, tLabel("fresh"))
    check r.status == sxUnknown
    check runsSince() == 1
    var refuted = false
    for e in r.errors:
      if e.kind == feReplayRefuted: refuted = true
    check refuted
    ## The twin's candidate is CONFIRMED by the same replay, so it surfaces as
    ## sxSat -- and that real witness, replayed through the public substrate
    ## call, confirms on its label and refutes on the refuted twin's.
    runsAtStart = replayExecutions()
    let t = symexFind(freshTwinSut, tLabel("freshTwin"))
    check t.status == sxSat
    check t.witness[1] == 100
    check runsSince() == 1
    check replayWitness(freshTwinSut, t.witness, tLabel("freshTwin"),
                        pathTaint(dcFreshSymbol)).outcome == roConfirmed
    check replayWitness(freshSut, t.witness, tLabel("fresh"),
                        pathTaint(dcFreshSymbol)).outcome == roRefuted

  test "eligibility gate: only an entirely-dcFreshSymbol path taint replays":
    ## Real witness, reaching input -- so any non-confirmed answer below is the
    ## GATE, not the SUT. Every declined case must also leave `fn` unrun.
    let r = symexFind(magicSut, tLabel("magic"))
    check r.status == sxSat
    check replayEligible({})
    check replayEligible(pathTaint(dcFreshSymbol))
    check replayEligible(pathTaint(dcOmitted))
    for c in [dcSubstituted, dcFabricated, dcNoAnswer]:
      check not replayEligible(pathTaint(c))
      runsAtStart = replayExecutions()
      check replayWitness(magicSut, r.witness, tLabel("magic"),
                          pathTaint(c)).outcome == roInconclusive
      check runsSince() == 0
    ## A fresh-symbol join with any other class is no longer "entirely"
    ## fresh-symbol.
    check not replayEligible(pathTaint(dcFreshSymbol) + pathTaint(dcFabricated))

  test "witness fidelity: a faithful ref int witness confirms and refutes":
    ## RFC-0005 S8h: `resolveRef` renders a `ref int` cell exactly as the
    ## model's input heap has it, so the witness is faithful -- a hit
    ## confirms and a miss refutes.
    let r = symexFind(refSut, tLabel("refHit"))
    check r.status == sxSat
    runsAtStart = replayExecutions()
    check replayWitness(refSut, r.witness, tLabel("refHit"), {}).outcome == roConfirmed
    check runsSince() == 1
    var cell = new int
    cell[] = 0
    check replayWitness(refSut, (cell,), tLabel("refHit"), {}).outcome == roRefuted
    check runsSince() == 2

  test "witness fidelity: a lossy ref witness confirms on a hit, never refutes":
    ## A pointee with a field kind the logical heap does not model (`distinct`)
    ## keeps that field's zero value in the render -- safe to run, not the
    ## model.
    var box = new LossyBox
    box.n = 5
    runsAtStart = replayExecutions()
    check replayWitness(lossySut, (box,), tLabel("lossyHit"), {}).outcome == roConfirmed
    check runsSince() == 1
    ## A miss on a lossy render says nothing about the model's witness.
    box.n = 0
    check replayWitness(lossySut, (box,), tLabel("lossyHit"), {}).outcome ==
          roInconclusive
    check runsSince() == 2

  test "witness fidelity: a ptr int witness is a real cell and runs":
    ## RFC-0005 S8h: a `ptr` to a scalar `alloc0` can hold is faithful.
    var cellVal = 3
    runsAtStart = replayExecutions()
    check replayedOrNotMarshallable(replayWitness(ptrSut, (addr cellVal,), tLabel("ptrHit"), {}), roConfirmed)
    # A re-executed child cannot be handed a `ptr` witness; nothing runs.
    check runsSince() == (if replayReexecs: 0 else: 1)

  test "witness fidelity: a ptr string witness is a real cell and runs":
    ## RFC-0005 S8bn (item 2): a `ptr string` renders through `resolveRef`
    ## (it was the unexecutable example below until S8bn).
    var strVal = "abc"
    runsAtStart = replayExecutions()
    check replayedOrNotMarshallable(replayWitness(ptrStrSut, (addr strVal,), tLabel("ptrStrHit"), {}), roConfirmed)
    # A re-executed child cannot be handed a `ptr` witness; nothing runs.
    check runsSince() == (if replayReexecs: 0 else: 1)

  test "witness fidelity: a ptr seq witness is a real cell and runs":
    ## RFC-0016 K9d-wit1: a `ptr` to a container renders through `resolveRef`
    ## (`alloc0` holds the empty one, `readCellField` fills it from the
    ## model's heap), so `ptr seq[int]` is a real cell. It was the
    ## unexecutable example below until K9d-wit1.
    var seqVal = @[1, 2, 3]
    runsAtStart = replayExecutions()
    check replayedOrNotMarshallable(replayWitness(ptrSeqSut, (addr seqVal,), tLabel("ptrSeqHit"), {}), roConfirmed)
    # A re-executed child cannot be handed a `ptr` witness; nothing runs.
    check runsSince() == (if replayReexecs: 0 else: 1)

  test "witness fidelity: an unexecutable ptr witness is never run":
    ## `ptr ref int` (a `ptr` to a `ref`) is outside `resolvesByRef`'s
    ## accepted pointees: running its placeholder would SIGSEGV. Declined at
    ## macro time, so even a reaching, valid input is not run.
    var inner = new int
    inner[] = 3
    runsAtStart = replayExecutions()
    check replayWitness(ptrRefSut, (addr inner,), tLabel("ptrRefHit"), {}).outcome ==
          roInconclusive
    check runsSince() == 0

  test "target scope: tNilAccess is declined without running":
    let r = symexFind(magicSut, tLabel("magic"))
    check r.status == sxSat
    runsAtStart = replayExecutions()
    check replayWitness(magicSut, r.witness, tNilAccess(), {}).outcome == roInconclusive
    check runsSince() == 0

  test "raise targets: an escaping raise confirms; a miss or wrong type refutes":
    let r = symexFind(raiser, tRaisedExn("ValueError"))
    check r.status == sxRaised
    check r.raisedTypeId == "ValueError"
    runsAtStart = replayExecutions()
    check replayWitness(raiser, r.raisedWitness, tRaisedExn(r.raisedTypeId),
                        {}).outcome == roConfirmed
    check replayWitness(raiser, r.raisedWitness, tRaisedExn(), {}).outcome == roConfirmed
    check replayWitness(raiser, r.raisedWitness, tRaisedExn("KeyError"),
                        {}).outcome == roRefuted
    check replayWitness(raiser, (1,), tRaisedExn("ValueError"), {}).outcome == roRefuted
    check runsSince() == 4

  test "raise targets: a handler-caught raise is not an escaping raise":
    ## The walker reports only raises that escape the SUT frame; replay
    ## observes exactly that, so a caught raise refutes.
    runsAtStart = replayExecutions()
    check replayWitness(caughtRaiser, (7,), tRaisedExn("ValueError"), {}).outcome ==
          roRefuted
    check runsSince() == 1

  test "defect targets: an IndexDefect witness confirms (catchable, panics:off)":
    let r = symexFind(indexer, tIndexError())
    check r.status == sxRaised
    runsAtStart = replayExecutions()
    check replayWitness(indexer, r.raisedWitness, tIndexError(), {}).outcome ==
          roConfirmed
    check replayWitness(indexer, r.raisedWitness,
                        tRaisedExn(r.raisedTypeId), {}).outcome == roConfirmed
    check replayWitness(indexer, (1,), tIndexError(), {}).outcome == roRefuted
    check runsSince() == 3

  test "var params: the witness is splatted through a var local":
    let r = symexFind(bumper, tLabel("bumped"))
    check r.status == sxSat
    runsAtStart = replayExecutions()
    check replayWitness(bumper, r.witness, tLabel("bumped"), {}).outcome == roConfirmed
    check runsSince() == 1

suite "RFC-0005 S2 -- stackable capture context":
  test "a nested capture neither clears nor leaks into the enclosing one":
    symexCaptureBegin()
    symexTarget("outerBefore")
    symexCaptureBegin()
    symexTarget("inner")
    let inner = symexCaptureEnd()
    symexTarget("outerAfter")
    let outer = symexCaptureEnd()
    check inner == toHashSet(["inner"])
    check outer == toHashSet(["outerBefore", "outerAfter"])
    ## Fully unwound: the marker is inert again.
    symexTarget("stray")
    symexCaptureBegin()
    check symexCaptureEnd().len == 0

  test "replay inside a user's active capture leaves that capture intact":
    ## The §4.2 reentrancy hazard, end to end: S10 runs replay INSIDE
    ## `symexFind`, which a user may call during their own capture.
    let r = symexFind(magicSut, tLabel("magic"))
    check r.status == sxSat
    symexCaptureBegin()
    symexTarget("userBefore")
    check replayWitness(magicSut, r.witness, tLabel("magic"), {}).outcome == roConfirmed
    symexTarget("userAfter")
    let userHits = symexCaptureEnd()
    check userHits == toHashSet(["userBefore", "userAfter"])
    check "magic" notin userHits

  test "replay nested in replay: each execution reads only its own frame":
    proc outerSut(x: int) =
      symexTarget("outerLabel")
      ## The inner replay reaches "magic"; the outer frame must not see it.
      doAssert replayWitness(magicSut, (42,), tLabel("magic"), {}).outcome ==
               roConfirmed
    check replayedOrNotMarshallable(replayWitness(outerSut, (0,), tLabel("outerLabel"), {}), roConfirmed)
    check replayedOrNotMarshallable(replayWitness(outerSut, (0,), tLabel("magic"), {}), roRefuted)
