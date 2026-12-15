## RFC-0016 slice 114q: a Defect raised by STRATEGY code while generating a
## value (a `doAssert` in a `map` lambda) is a finding, reported the same way
## on every path: the initial draw, a preloaded seed (`captureIR`), and the
## loop's worker. It is never silently dropped and never escapes `fuzz`.
## Rejections (`filter`/`assume`) are not Defects and stay rejections.

import std/[unittest, options, strutils]
import nelli
import nelli/choice

proc zeroGuard(): Strategy[int] =
  integers(0, 0).map(proc(x: int): int =
    doAssert x != 0, "generator saw zero"
    x)

let okTarget = Target[int](run: proc(x: int): Observation[int] =
  Observation[int](verdict: vOk, coverage: Coverage(counters: @[1'u8])))

proc anyGeneratorCrash(r: FuzzReport): bool =
  for c in r.irCrashes:
    if "generator crashed" in c.message and "generator saw zero" in c.message:
      return true

suite "114q: a generator Defect is a finding on every path":
  test "initial draw: reported, not dropped":
    var fr = newCoverageFrontier()
    var r: FuzzReport
    var escaped = false
    try: r = fuzz(zeroGuard(), okTarget, fr, FuzzSettings(maxIterations: 5, seed: 1))
    except Defect: escaped = true
    check not escaped
    check anyGeneratorCrash(r)
  test "preloaded seed (captureIR): reported, not counted as dropped":
    var fr = newCoverageFrontier()
    var r: FuzzReport
    var escaped = false
    try:
      r = fuzz(zeroGuard(), okTarget, fr,
               FuzzSettings(maxIterations: 5, seed: 1,
                            initialIRCorpus: @[@[integerChoice(0, 0, 0, 0)]]))
    except Defect: escaped = true
    check not escaped
    check anyGeneratorCrash(r)
    check r.droppedSeeds == 0
  test "loop worker: the same Defect is a vInteresting observation with the same text":
    let w = newInProcessWorker(zeroGuard(), okTarget)
    var escaped = false
    var o: Observation[int]
    try: o = w.submit(@[integerChoice(0, 0, 0, 0)])
    except Defect: escaped = true
    check not escaped
    check o.verdict == vInteresting
    check "generator crashed" in o.message and "generator saw zero" in o.message
    check o.crash.isSome and o.crash.get.kind == ckException
  test "a rejection from a generator is still a rejection":
    let w = newInProcessWorker(integers(0, 0).filter(proc(x: int): bool = false),
                               okTarget)
    check w.submit(@[integerChoice(0, 0, 0, 0)]).verdict == vRejected
  test "a misaligned preloaded seed is still dropped and counted":
    var fr = newCoverageFrontier()
    let r = fuzz(integers(0, 1000), okTarget, fr,
                 FuzzSettings(maxIterations: 1, seed: 1,
                              initialIRCorpus: @[@[booleanChoice(true, 0.5)]]))
    check r.droppedSeeds == 1
    check r.irCrashes.len == 0
