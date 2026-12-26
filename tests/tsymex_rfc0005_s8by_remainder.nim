## RFC-0005 (soundness channels) slice S8by -- S8bp's remainder, all
## precision.
##
## Pinned here (the RFC's "As landed (S8by)" note has the mechanism and
## the measurements):
##   (1) concolic collection's scratch solves (`concreteBranchOutcome`,
##       `concretelyInfeasible`, the concrete-inputs check) check in
##       contexts of their own: a factoring branch condition took 876,296
##       units in one context and 5,854,996 in one that made the query's
##       constants the other way round (Z3 5.1; 23,956 and 911,593 on
##       4.13.4), and under a bound between them one decided it and the
##       other did not. Now what its context holds moves neither.
##       RFC-0016 S8cj: what DOES move it is Z3's process-wide allocation
##       counter (the tactic layer's `memory` probe): its default solver's
##       QF_NIA portfolio skips its bit-blasting stage above 100 MB, so the
##       same query costs 72,053 units in a small process and 876,223 /
##       5,854,994 (by term order) in one holding 100 MB of Z3 contexts
##       (23,883 / 911,591 on 4.13.4). The spend is a function of the
##       query AND the process's Z3 memory at the time; the outcome under
##       a bound above both figures is not. The threads below release
##       their contexts before exiting (a thread's current context is
##       otherwise never freed) so all run in one process state, where the
##       comparison is exact;
##   (2) after a facts-first SAT, `checkCapped` runs neither (1b) nor
##       (1c)'s uncapped half: the facts-first check is (1c)'s query under
##       a smaller budget, and (1b)'s is a subset of it, so both are known
##       SAT. Where the facts-first model also satisfies the caps, (1c)'s
##       capped half is known SAT too and is skipped. Verdicts are
##       unchanged; 607,363 of `lastNl`'s 1,106,184 units are gone (Z3
##       5.1, in S8bp's term order; (3) moves the rest of its search).
##   (3) a query's terms are made in its own context in one order, a
##       function of the query alone; Z3's search, so its wall time per
##       unit and its units, follows that order (and the process's Z3
##       memory, S8cj). RFC-0016 S8ci replaced S8by's order (the roots in
##       order, each term's arguments last to first) with Z3's own
##       translation order of the roots, the least Z3 units over the
##       heaviest solver-bound suites; pinned by `lastNl`'s units;
##   (4) a regex membership below the top level -- under a disjunction
##       (`a or not s.contains(re"b")`), in an `ite` branch, under a `not`
##       -- is merged with the memberships of the same string that hold
##       where it is read, as S8bp merges top-level ones: S8bp's empty
##       `s.endsWith(re"b+") and not s.contains(re"b")` with the negated
##       membership inside a disjunction was `sxUnknown` on Z3 4.13.4.
##       Pinned against native Nim.
from ./s8cu_helpers import named, pinFind
import std/[unittest, strutils, re, options]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/runtime
import z3

when not defined(symexQueryStats):
  {.error: "tsymex_rfc0005_s8by_remainder needs -d:symexQueryStats (its .nim.cfg)".}

proc lastNl(s, t: string; x, y: int) =
  ## S8bp's `rfind` query refuted only by the cap (step 1 UNSAT), so step
  ## 3 decides it; the facts-first check is SAT.
  if t.len > 10 and s.rfind("bc") == 1 and x > 1 and y > 1 and x < 2000 and
     y < 2000 and x * y == 1022117:
    symexTarget("s8by_lastnl")

proc preSufNl(s: string; x, y: int) =
  ## S8bp's: UNSAT on its own, decided by step 1d (batch 8: `s.len` bounds
  ## it) after a facts-first SAT whose model has `s.len == 2`, inside the cap.
  if x > 1 and y > 1 and x < 2000 and y < 2000 and x * y == 1022117 and
     s.startsWith("ab") and s.endsWith("ba") and s.len == 2:
    symexTarget("s8by_presuf")

proc pastCap(t: string) =
  ## SAT only past the cap of 8: the facts-first model (`t.len > 10`)
  ## breaks the cap, so (1c)'s capped half still runs and declines.
  if t.len > 10:
    symexTarget("s8by_pastcap")

const smallCap = SymexSettings(budget: ResourceBudget(maxSeqLen: 8))

proc recorded(): seq[string] =
  ## `symexStepStats` as `step/status=units`.
  for s in symexStepStats: result.add s.step & "/" & s.status & "=" & $s.units

proc names(steps: seq[string]): seq[string] =
  for x in steps: result.add x.split('/')[0]

template walkBegin() =
  symexStepStats = @[]
  symexQueryStats = @[]

template walkEnd(r: untyped): untyped =
  ## The steps and units the walk that produced `r` spent.
  var u = 0
  for q in symexQueryStats: u += q.rlimitDelta
  let st = recorded()
  checkpoint $r.status & " units=" & $u & ": " & st.join(" ")
  symexStepStats = @[]
  symexQueryStats = @[]
  (status: r.status, steps: st, units: u, errs: r.errors)

template walk(sut: untyped; lbl: string; settings: SymexSettings):
    tuple[status: SymexStatusKind, steps: seq[string], units: int,
          errs: seq[SymexErrorInfo]] =
  walkBegin()
  let r = symexFind(sut, tLabel(lbl), settings)
  walkEnd(r)

let z351 = z3FullVersion().startsWith("5.")

# ---- (1) the concolic scratch solves -----------------------------------------

type ScratchRun = tuple[outcome: Option[bool], infeasible: bool,
                        units, infeasibleUnits: int]

var scratchOut: ScratchRun

proc ctxCount(ctx: Z3Context): int =
  ## The step count of `ctx` itself (an empty check there reads it).
  let s = newSolver(ctx)
  discard s.check()
  let st = s.getStatistics()
  if st.contains("rlimit count"): st.getInt("rlimit count") else: 0

proc scratchSolves(arg: tuple[holds: int; bound: uint]) {.thread.} =
  ## On a fresh thread and in a fresh context: a branch condition `x > 1`
  ## beside a factoring search, decided by `concreteBranchOutcome` under
  ## `bound`, and the same facts with `x <= 1` by `concretelyInfeasible`.
  ## `holds` is what the context holds before the query is made; no query
  ## mentions it. `units` and `infeasibleUnits` are what each spent, in
  ## contexts of their own or in this one.
  {.cast(gcsafe).}:
    let ctx = newContext()
    var keep: seq[Z3Int]
    var x, y: Z3Int
    case arg.holds
    of 1:   # the query's constants made the other way round
      y = mkIntVar(ctx, "y")
      x = mkIntVar(ctx, "x")
    of 2:   # 300 unrelated constants between them
      x = mkIntVar(ctx, "x")
      for k in 0 ..< 300: keep.add mkIntVar(ctx, "s8by_unrelated_" & $k)
      y = mkIntVar(ctx, "y")
    of 3:   # terms over them that the query does not hold
      x = mkIntVar(ctx, "x")
      y = mkIntVar(ctx, "y")
      keep.add y * x
      keep.add x + y
    else:
      x = mkIntVar(ctx, "x")
      y = mkIntVar(ctx, "y")
    let one = mkInt(ctx, 1)
    let lim = mkInt(ctx, 2000)
    let facts = @[x > one, y > one, x < lim, y < lim,
                  x * y == mkInt(ctx, 1_022_117)]
    let settings = SymexSettings(budget: ResourceBudget(queryRLimit: arg.bound))
    var own = ownContextUnits
    var here = ctxCount(ctx)
    let o = concreteBranchOutcome(ctx, @[], x > one, settings, facts)
    let units = ownContextUnits - own + ctxCount(ctx) - here
    own = ownContextUnits
    here = ctxCount(ctx)
    let inf = concretelyInfeasible(ctx, @[], facts & @[x <= one], settings)
    scratchOut = (o, inf, units, ownContextUnits - own + ctxCount(ctx) - here)
    # RFC-0016 S8cj: `newContext` made `ctx` this thread's current context;
    # a threadvar is never destroyed with its thread, so without this the
    # context (17 MB) outlives the thread and moves every later solve.
    setCurrentContext(nil)

proc settleProcess() {.thread.} =
  ## A factoring search over other constants, on a thread of its own. A
  ## fresh thread's spend on one query also moves with the process's Z3
  ## memory (RFC-0016 S8cj: the default solver's strategy reads it), which
  ## is what "what earlier threads ran" was; with every thread releasing
  ## its context the process stays in one state, and the comparison below
  ## is exact.
  {.cast(gcsafe).}:
    let ctx = newContext()
    let p = mkIntVar(ctx, "p")
    let q = mkIntVar(ctx, "q")
    let x = mkIntVar(ctx, "x")
    let s = newSolver(ctx)
    let sp = newParams(ctx)
    sp.set("rlimit", 2_000_000'u)
    s.setParams(sp)
    s.add p > mkInt(ctx, 1)
    s.add q > mkInt(ctx, 1)
    s.add p * q == mkInt(ctx, 4093 * 4099)
    s.add p < x
    discard s.check()
    setCurrentContext(nil)   # RFC-0016 S8cj, as in `scratchSolves`

proc scratchIn(holds: int; bound: uint): ScratchRun =
  var th: Thread[tuple[holds: int; bound: uint]]
  createThread(th, scratchSolves, (holds, bound))
  joinThread(th)
  checkpoint "holds " & $holds & ", bound " & $bound & ": " & $scratchOut
  scratchOut

suite "S8by (1): a concolic scratch solve is the same in any context":

  test "what the context holds moves neither a scratch solve's spend nor its outcome":
    ## Before S8by, in the context itself: 876,296 units as is and
    ## 5,854,996 with the constants made the other way round (Z3 5.1);
    ## 23,956 and 911,593 (4.13.4). Under a bound between them the one
    ## was decided and the other was not.
    var settle: Thread[void]
    createThread(settle, settleProcess)
    joinThread(settle)
    # Each once to settle: the process's first solves of this query.
    for holds in 0 .. 3: discard scratchIn(holds, 50_000_000'u)
    let base = scratchIn(0, 50_000_000'u)
    check base.outcome == some(true)
    check base.infeasible
    check base.units > 0
    check base.infeasibleUnits > 0
    let between = if z351: 3_000_000'u else: 400_000'u
    let bounded = scratchIn(0, between)
    for holds in 1 .. 3:
      let r = scratchIn(holds, 50_000_000'u)
      # Exact in one process state (RFC-0016 S8cj): the threads release
      # their contexts, so Z3's memory is the same for `base` and `r`.
      check r.units == base.units
      check r.infeasibleUnits == base.infeasibleUnits
      check r.outcome == base.outcome
      check scratchIn(holds, between).outcome == bounded.outcome

suite "S8by (2): no (1b) or (1c) after a facts-first SAT":

  test "lastNl: the facts-first SAT, step 1, step 3; no 1b or 1c":
    walkBegin()
    let r = pinFind(lastNl, tLabel("s8by_lastnl"), smallCap)
    let w = walkEnd(r)
    check r.status == sxSat
    let n = names(w.steps)
    check "factsFirst" in n
    check "1b" notin n
    check "1c" notin n
    # The walk spends exactly the steps it ran.
    var steps = 0
    for x in w.steps: steps += parseInt(x.split('=')[1])
    check w.units == steps
    ## Before S8by (S8bp): 1,106,184 units on Z3 5.1, of which (1b)
    ## 295,900 and (1c) 311,463 (498,821 without them in S8bp's term
    ## order); 1,499,189 on 4.13.4. (1c) is the facts-first query again,
    ## so it cost what that check did.
    ## RFC-0016 HANG-1: a sequence search of 10,000 units or more is charged
    ## `seqSearchUnitWeight` times, so the bound is the old one weighted.
    const weight = 16   # seqSearchUnitWeight
    if z351: check w.units < 1_106_184 * weight
    else: check w.units < 1_499_189 * weight

  test "preSufNl: still UNSAT by step 1d, with no 1b, 1c or 1c-capped":
    let w = walk(preSufNl, "s8by_presuf", defaultSymexSettings())
    check w.status == sxUnsat
    let n = names(w.steps)
    check "1d" in n
    check "2" notin n
    check "1b" notin n
    check "1c" notin n
    # The facts-first model has `s.len == 2`: the caps hold in it.
    check "1c-capped" notin n

  test "pastCap: the model breaks the cap, so (1c)'s capped half declines":
    let w = walk(pastCap, "s8by_pastcap", smallCap)
    check w.status == sxUnknown
    check w.errs.named(beSolverUndef)
    let n = names(w.steps)
    check "1c-capped" in n
    check "1b" notin n
    check "1c" notin n

# ---- (3) the order a query's terms are made in --------------------------------

suite "S8by (3), RFC-0016 S8ci: a query's terms in Z3's own translation order":

  test "lastNl's walk spends what Z3's translation order costs, on both Z3s":
    ## RFC-0016 S8ci: `ownContextSolver` translates the query's roots as
    ## one vector, so its terms are made in the own context in Z3's own
    ## translation order; no Nim-side order. The order moves the search,
    ## so the units: `lastNl`'s walk took 1,026,624 units (Z3 5.1) and
    ## 1,219,607 (4.13.4) in S8by's order (roots in order, arguments last
    ## to first), 498,867 and 676,321 sorted by the walk context's ids.
    ## The pinned 4.13.4 count is the one measured on the z3-4.13.4 dev
    ## image (786,490; the earlier 786,466 was a stale reading).
    walkBegin()
    let r = pinFind(lastNl, tLabel("s8by_lastnl"), smallCap)
    let w = walkEnd(r)
    check r.status == sxSat
    ## RFC-0016 HANG-1: the same walk with its sequence searches (the step 3
    ## model search, 154,580 Z3 units) charged `seqSearchUnitWeight` (16)
    ## times: 3,062,336 units on Z3 5.1 (was 498,821; the verdict is the same).
    ## RFC-0016 INT-43 2b: under the explicit pipeline (no wall-clock or
    ## memory tactic) the figures are deterministic: 3,057,125 on Z3 5.1
    ## and 5,875,054 on Z3 4.13.4. The old figures were 3,062,336 (5.1) and
    ## 786,490 (4.13.4). 786,490 predates HANG-1: the HANG-1 seqSearchUnitWeight
    ## =16 charge on 347,061 raw sequence-search units gives 5,992,405 on the
    ## old default (A/B on eos, Z3 4.13.4 c: i43g-prehang1 = dacf81aa^ passes
    ## 786,490, i43g-hang1 = dacf81aa gives 5,992,405); HANG-1 re-pinned only
    ## the 5.1 line. The pipeline's figure moves 117,351 units (5,211 on 5.1)
    ## from the HANG-1 count.
    if z351: check w.units == 3_057_125
    else: check w.units == 5_875_054

  test "symexWalkerVersion >= 379 (S8ci: Z3's translation order)":
    check parseInt(symexWalkerVersion) >= 379

# ---- (4) memberships below the top level -------------------------------------

proc orRun(s: string; a: bool) =
  ## Empty: with `a` false the disjunction needs `s` to hold no `b`, but
  ## it ends in a run of them.
  if s.endsWith(re"b+") and not a and (a or not s.contains(re"b")):
    symexTarget("s8by_or")

proc orSat(s: string; a: bool) =
  ## SAT, with `a` true or with no `b` at all -- not both.
  if s.endsWith(re"b+") and (a or not s.contains(re"b")):
    symexTarget("s8by_or_sat")

proc iteRun(s: string; i: int) =
  ## Empty: `flags[i]` is an `ite` on `i`; index 1 is never false, and at
  ## index 0 `s` holds no `b` but ends in a run of them.
  let flags = [s.contains(re"b"), true]
  if i >= 0 and i <= 1 and s.endsWith(re"b+") and not flags[i]:
    symexTarget("s8by_ite")

proc iteSat(s: string; i: int) =
  ## SAT only at index 1, with a string of at most three characters.
  let flags = [s.contains(re"b"), s.len > 3]
  if i >= 0 and i <= 1 and s.endsWith(re"b+") and not flags[i]:
    symexTarget("s8by_ite_sat")

proc twoNeg(s: string) =
  ## Empty, at the top level: two negated memberships and a plain one on
  ## one string. `mergeMemberships` complements both negated ones into one
  ## intersection (each complement is now referenced as it is made).
  if s.endsWith(re"b+") and not s.contains(re"a") and not s.contains(re"b"):
    symexTarget("s8by_twoneg")

template reproduces(call: untyped; label: string): bool =
  ## Runs the SUT natively in a capture frame.
  block:
    symexCaptureBegin()
    call
    let hits = symexCaptureEnd()
    label in hits

proc words(n: int): seq[string] =
  ## Every string over `a`, `b` and `c` of at most `n` characters.
  result = @[""]
  var last = @[""]
  for k in 1 .. n:
    var next: seq[string]
    for w in last:
      for c in "abc": next.add w & c
    result.add next
    last = next

template verdictBegin() =
  symexQueryStats = @[]

template verdictEnd(r: untyped): untyped =
  var u = 0
  for q in symexQueryStats: u += q.rlimitDelta
  checkpoint $r.status & " units=" & $u & "\n" & symexQueryStatsSummary()
  for e in r.errors: checkpoint $e.kind & ": " & e.msg
  symexQueryStats = @[]
  (status: r.status, units: u, r: r)

template verdict4(sut: untyped; lbl: string): untyped =
  ## `sut`'s walk to `lbl`, with the units its queries spent.
  block:
    verdictBegin()
    let r = symexFind(sut, tLabel(lbl))
    verdictEnd(r)

suite "S8by (4): a membership under a disjunction or an ite is merged":

  test "native: the empty ones reach their label on no short string":
    for w in words(6):
      for a in [false, true]:
        check not reproduces(orRun(w, a), "s8by_or")
      for i in -1 .. 2:
        check not reproduces(iteRun(w, i), "s8by_ite")
      check not reproduces(twoNeg(w), "s8by_twoneg")

  test "a or not s.contains(re\"b\"), beside s.endsWith(re\"b+\"): UNSAT":
    ## Before S8by: `sxUnknown` on Z3 4.13.4, 8,524,640 units (step 1
    ## 5,139,708, step 2 3,383,088, the cap in its core).
    let v = verdict4(orRun, "s8by_or")
    check v.status == sxUnsat
    check v.units <= 20_000

  test "the same disjunction, SAT: the witness reaches the label natively":
    verdictBegin()
    let r = pinFind(orSat, tLabel("s8by_or_sat"))
    let v = verdictEnd(r)
    check r.status == sxSat
    if r.status == sxSat:
      check reproduces(orSat(v.r.witness[0], v.r.witness[1]), "s8by_or_sat")

  test "not flags[i], an ite over a membership: UNSAT":
    let v = verdict4(iteRun, "s8by_ite")
    check v.status == sxUnsat
    check v.units <= 20_000

  test "two negated memberships and a plain one at the top level: UNSAT":
    let v = verdict4(twoNeg, "s8by_twoneg")
    check v.status == sxUnsat
    check v.units <= 20_000

  test "the same ite, SAT: the witness reaches the label natively":
    verdictBegin()
    let r = pinFind(iteSat, tLabel("s8by_ite_sat"))
    let v = verdictEnd(r)
    check r.status == sxSat
    if r.status == sxSat:
      check reproduces(iteSat(v.r.witness[0], v.r.witness[1]), "s8by_ite_sat")

suite "S8by: walker version floor":

  test "symexWalkerVersion >= 231":
    check parseInt(symexWalkerVersion) >= 231
