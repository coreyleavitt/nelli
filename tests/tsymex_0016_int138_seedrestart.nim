## RFC-0016 INT-138. An own-context search on the `naQfnia` arm whose S8ci
## first share (seven eighths of its bound, Z3's defaults, seed 0) ran out
## undecided spends the rest of the bound as a truncated Luby restart
## schedule (Luby, Sinclair and Zuckerman 1993): fresh own contexts, slice k
## under `random_seed` k with the cheap equality search off, R/2 then R/2
## (the last slice takes the remainder), where R is what the first share
## left. Every slice's units are charged, and the total never exceeds the
## bound (`ownContextCheck`).
##
## Before INT-138 the rest phase re-checked the same solver: on Z3 4.13.4
## the `bvIntForm` step of `x * y == 1022117` spent its whole 1M
## (`bvIntFormRLimit`) UNKNOWN and the walk fell through to the bit-blast
## (`plain`, 1,095,223 units in all). The same assertions in a fresh context
## at seed 0 are SAT in 43,384 units, inside the first slice (62,500).
##
## Pinned: (1) the factoring walk decides at `bvIntForm` and
## `bvIntFormPinned` within their bounds, natively replayed; (2) its prime
## twin is refuted at `bvIntForm`; (3) the walk and its schedule record are
## deterministic; (4) a query UNKNOWN under every seed is charged exactly its
## bound, over two slices; (5) the walker version floor.
import std/[unittest, strutils]
import z3
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/walk_solve
import ./s8cu_helpers

when not defined(symexQueryStats):
  {.error: "tsymex_0016_int138_seedrestart needs -d:symexQueryStats (its .nim.cfg)".}

proc factorSat(x, y: int) =
  if x > 1 and y > 1 and x < 2000 and y < 2000 and x * y == 1022117:
    symexTarget("i138_sat")

proc factorPrime(x, y: int) =
  if x > 1 and y > 1 and x < 2000 and y < 2000 and x * y == 3995989:
    symexTarget("i138_prime")

proc steps(): string =
  for s in symexStepStats: result.add " " & s.step & "/" & s.status & "=" & $s.units

proc stepUnits(name, status: string): int =
  ## The units of the first step `name` that answered `status`; -1 if none.
  for s in symexStepStats:
    if s.step == name and s.status == status: return s.units
  -1

proc restarts(): seq[tuple[slices, seed: int]] =
  ## The restart records (INT-138): one `"restart"` step entry per own-context
  ## check whose rest phase ran as a schedule.
  for s in symexStepStats:
    if s.step == "restart": result.add (slices: s.slices, seed: s.seed)

proc plainAfter(name: string): bool =
  ## Whether a `plain` step (the bit-blast) follows the first step `name`.
  var seen = false
  for s in symexStepStats:
    if s.step == name: seen = true
    elif seen and s.step == "plain": return true

suite "INT-138: the rest of a naQfnia search is a fresh-context seed restart":

  test "1022117 = 1009 * 1013 is decided at bvIntForm within its bound":
    symexStepStats = @[]
    let u0 = ownContextUnits
    let r = pinFind(factorSat, tLabel("i138_sat"), defaultSymexSettings())
    let spent = ownContextUnits - u0
    checkpoint "units=" & $spent & " |" & steps()
    echo "  I138 walk units=", spent, " |", steps(), " restarts=", restarts()
    check r.status == sxSat
    let nia = stepUnits("bvIntForm", "zsSat")
    let pinned = stepUnits("bvIntFormPinned", "zsSat")
    check nia >= 0
    check pinned >= 0
    # Each step runs under `bvIntFormRLimit` (the source of both bounds).
    check nia <= int(bvIntFormRLimit)
    check pinned <= int(bvIntFormRLimit)
    # The query ends at the pinned step: no bit-blast of the multiplier.
    # (An earlier query of the walk, another path, has a `plain` step.)
    check not plainAfter("bvIntForm")
    symexStepStats = @[]

  test "3995989 (prime) is refuted at bvIntForm":
    symexStepStats = @[]
    let r = pinFind(factorPrime, tLabel("i138_prime"), defaultSymexSettings())
    checkpoint steps()
    check r.status == sxUnsat
    let nia = stepUnits("bvIntForm", "zsUnsat")
    check nia >= 0
    check nia <= int(bvIntFormRLimit)
    symexStepStats = @[]

  test "the walk and its restart record are deterministic":
    var lists: array[2, seq[(string, string, int)]]
    var logs: array[2, string]
    for i in 0 .. 1:
      symexStepStats = @[]
      let r = pinFind(factorSat, tLabel("i138_sat"), defaultSymexSettings())
      check r.status == sxSat
      for s in symexStepStats: lists[i].add (s.step, s.status, s.units)
      logs[i] = $restarts()
    checkpoint $lists[0] & " / " & logs[0]
    check lists[0] == lists[1]
    check logs[0] == logs[1]
    symexStepStats = @[]

  test "a query UNKNOWN under every seed is charged exactly its bound":
    # A 62-bit semiprime, 2147483647 * 2147483629 (both prime), with both
    # factors below 2^32: out of reach of 1M units under every seed.
    let ctx = newContext()
    let x = mkIntVar(ctx, "i138_x")
    let y = mkIntVar(ctx, "i138_y")
    let one = mkInt(ctx, 1)
    let lim = mkBigInt(ctx, "4294967296")
    let roots = @[one < x, one < y, x < lim, y < lim,
                  x * y == mkBigInt(ctx, "4611685975477714963")]
    const bound = 1_000_000'u
    symexStepStats = @[]
    let u0 = ownContextUnits
    let st = ownContextCheck(ownContextSolver(ctx, roots, bound))
    let spent = ownContextUnits - u0
    checkpoint "status=" & $st & " units=" & $spent
    check st == zsUnknown
    # Every slice is charged and the schedule stops at the bound (its source).
    check spent == int(bound)
    checkpoint "restarts=" & $restarts()
    check restarts().len == 1
    if restarts().len == 1:
      check restarts()[0].slices == 2
      check restarts()[0].seed == -1
    symexStepStats = @[]
    setCurrentContext(nil)

  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1033
