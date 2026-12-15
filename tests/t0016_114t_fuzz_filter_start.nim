## RFC-0016 slice 114t: `fuzz` over a filtered strategy from an empty start
## (no `initialIRCorpus`) must make progress. A rejected first generation used
## to leave no seed, so the loop ran zero iterations in silence. The initial
## draw now retries with fresh randomness, bounded by the existing rejection
## budget (`Settings.maxRejections`, default 1000), and a start that never
## generates says so in `FuzzReport.initialDrawExhausted`.

import std/[unittest, options]
import nelli

let okTarget = Target[seq[int]](run: proc(x: seq[int]): Observation[seq[int]] =
  Observation[seq[int]](verdict: vOk, coverage: Coverage(counters: @[1'u8])))

# Pass rate of `x >= 100` over 0..1000 is 0.9 per element, so a list of up to
# 20 passes with probability >= 0.9^20 ~ 0.12 per attempt: well inside the
# 1000-attempt budget (Settings.maxRejections default, engine/types.nim).
proc filteredList(): Strategy[seq[int]] =
  lists(integers(0, 1000).filter(proc(x: int): bool = x >= 100), 0, 20)

suite "114t: fuzz over a filtered strategy from an empty start":
  test "the filtered list runs iterations":
    var fr = newCoverageFrontier()
    let r = fuzz(filteredList(), okTarget, fr,
                 FuzzSettings(maxIterations: 20, seed: 1))
    check r.iterations > 0
    check not r.initialDrawExhausted
  test "never-passing filter: reported, not a silent zero":
    let never = integers(0, 1000).filter(proc(x: int): bool = x > 2000)
    let tgt = Target[int](run: proc(x: int): Observation[int] =
      Observation[int](verdict: vOk, coverage: Coverage(counters: @[1'u8])))
    var fr = newCoverageFrontier()
    let r = fuzz(never, tgt, fr, FuzzSettings(maxIterations: 20, seed: 1))
    check r.iterations == 0
    check r.initialDrawExhausted
