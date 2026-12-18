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

# 114q follow-ups: DB-resume and legacy-key preload, an end-to-end loop-path
# run, and crash identity (one dedup, decided in `recordCrashIfInteresting`).

proc lowGuard(sameMessage: bool): Strategy[int] =
  ## Raises for x < 3. `sameMessage` keeps the text identical across values,
  ## otherwise it names the value (distinct Defects).
  integers(0, 10).map(proc(x: int): int =
    if x < 3:
      if sameMessage: doAssert false, "low value"
      else: doAssert false, "low value " & $x
    x)

proc zeroOnlyGuard(): Strategy[int] =
  ## Raises only for 0, so a random first draw is clean and a crash entry can
  ## only come from the seed that was replayed.
  integers(0, 1000).map(proc(x: int): int =
    doAssert x != 0, "generator saw zero"
    x)

proc crashesWith(r: FuzzReport; text: string): int =
  for c in r.irCrashes:
    if "generator crashed" in c.message and text in c.message: inc result

proc lowSeeds(): seq[seq[ChoiceNode]] =
  for i in 0 .. 2: result.add @[integerChoice(i, 0, 10, 0)]

suite "114q follow-ups: preload paths, loop path, and dedup":
  test "DB-resumed seed: a generator Defect is an irCrashes entry, not dropped":
    let db = inMemoryDatabase()
    let seed = @[integerChoice(0, 0, 1000, 0)]
    db.saveCorpus(fuzzCorpusKey("camp", "bin1"), seed)
    var fr = newCoverageFrontier("bin1")
    let r = fuzz(zeroOnlyGuard(), okTarget, fr,
                 FuzzSettings(maxIterations: 1, seed: 1, database: db,
                              persistKey: "camp"))
    check r.droppedSeeds == 0
    # the initial draw is not a crash, so this entry is the DB seed's
    check r.irCrashes.len == 1
    check r.irCrashes[0].choices == seed
    check "generator saw zero" in r.irCrashes[0].message
  test "legacy-key seed: a generator Defect is an irCrashes entry, not dropped":
    let db = inMemoryDatabase()
    let seed = @[integerChoice(0, 0, 1000, 0)]
    db.saveCorpus("camp#", seed)
    var fr = newCoverageFrontier()
    let r = fuzz(zeroOnlyGuard(), okTarget, fr,
                 FuzzSettings(maxIterations: 1, seed: 1, database: db,
                              persistKey: "camp"))
    check r.droppedSeeds == 0
    check r.irCrashes.len == 1
    check r.irCrashes[0].choices == seed
    check "generator saw zero" in r.irCrashes[0].message
  test "end to end: a Defect on a loop-path draw returns normally with one entry":
    var fr = newCoverageFrontier()
    var r: FuzzReport
    var escaped = false
    try:
      r = fuzz(lowGuard(true), okTarget, fr,
               FuzzSettings(maxIterations: 300, seed: 3,
                            initialIRCorpus: @[@[integerChoice(9, 0, 10, 0)]]))
    except Defect: escaped = true
    check not escaped
    check r.droppedSeeds == 0
    # the preload was clean, so every entry below came from the loop worker
    check r.crashesWith("low value") == 1
  test "dedup: the same Defect from several choice sequences is one entry (preload)":
    var fr = newCoverageFrontier()
    let r = fuzz(lowGuard(true), okTarget, fr,
                 FuzzSettings(maxIterations: 1, seed: 1,
                              initialIRCorpus: lowSeeds()))
    check r.crashesWith("low value") == 1
  test "dedup: DB-resume and legacy seeds share the same identity":
    let db = inMemoryDatabase()
    db.saveCorpus("camp", @[integerChoice(0, 0, 10, 0)])
    db.saveCorpus("camp#", @[integerChoice(1, 0, 10, 0)])
    var fr = newCoverageFrontier()
    let r = fuzz(lowGuard(true), okTarget, fr,
                 FuzzSettings(maxIterations: 1, seed: 1, database: db,
                              persistKey: "camp",
                              initialIRCorpus: @[@[integerChoice(2, 0, 10, 0)]]))
    check r.crashesWith("low value") == 1
  test "dedup: a preload crash and the initial-draw crash of the same Defect are one":
    # every value crashes with one message, so the initial draw (random choice)
    # and the preload (value 7) are the same Defect from different sequences
    let always = integers(0, 1000).map(proc(x: int): int =
      doAssert false, "always bad"
      x)
    var fr = newCoverageFrontier()
    let r = fuzz(always, okTarget, fr,
                 FuzzSettings(maxIterations: 5, seed: 1,
                              initialIRCorpus: @[@[integerChoice(7, 0, 1000, 0)]]))
    check r.crashesWith("always bad") == 1
  test "distinct Defects stay distinct entries":
    var fr = newCoverageFrontier()
    let r = fuzz(lowGuard(false), okTarget, fr,
                 FuzzSettings(maxIterations: 1, seed: 1,
                              initialIRCorpus: lowSeeds()))
    check r.crashesWith("low value 0") == 1
    check r.crashesWith("low value 1") == 1
    check r.crashesWith("low value 2") == 1

# 114qf2: `stopOnFirstCrash` ends the campaign at a preload or initial-draw
# crash, exactly as it does in the main loop.

suite "114qf2: stopOnFirstCrash honoured at preload sites":
  test "initialIRCorpus: first crash stops before later seeds and the loop":
    var fr = newCoverageFrontier()
    let r = fuzz(lowGuard(false), okTarget, fr,
                 FuzzSettings(maxIterations: 50, seed: 1, stopOnFirstCrash: true,
                              initialIRCorpus: lowSeeds()))
    check r.irCrashes.len == 1
    check r.crashesWith("low value 0") == 1
    check r.crashesWith("low value 1") == 0
    check r.crashesWith("low value 2") == 0
    check r.iterations == 0
  test "DB-resumed seeds: first crash stops before later seeds and the loop":
    let db = inMemoryDatabase()
    db.saveCorpus(fuzzCorpusKey("camp", "bin1"), @[integerChoice(0, 0, 10, 0)])
    db.saveCorpus(fuzzCorpusKey("camp", "bin1"), @[integerChoice(1, 0, 10, 0)])
    var fr = newCoverageFrontier("bin1")
    let r = fuzz(lowGuard(false), okTarget, fr,
                 FuzzSettings(maxIterations: 50, seed: 1, database: db,
                              persistKey: "camp", stopOnFirstCrash: true))
    check r.irCrashes.len == 1
    check r.iterations == 0
  test "a crash in initialIRCorpus skips the DB preload":
    let db = inMemoryDatabase()
    db.saveCorpus(fuzzCorpusKey("camp", "bin1"), @[integerChoice(1, 0, 10, 0)])
    var fr = newCoverageFrontier("bin1")
    let r = fuzz(lowGuard(false), okTarget, fr,
                 FuzzSettings(maxIterations: 50, seed: 1, database: db,
                              persistKey: "camp", stopOnFirstCrash: true,
                              initialIRCorpus: @[@[integerChoice(0, 0, 10, 0)]]))
    check r.crashesWith("low value 0") == 1
    check r.crashesWith("low value 1") == 0
    check r.iterations == 0
  test "initial draw crash stops the campaign":
    let always = integers(0, 1000).map(proc(x: int): int =
      doAssert false, "always bad"
      x)
    var fr = newCoverageFrontier()
    let r = fuzz(always, okTarget, fr,
                 FuzzSettings(maxIterations: 50, seed: 1, stopOnFirstCrash: true))
    check r.crashesWith("always bad") == 1
    check r.iterations == 0
  test "twin, stopOnFirstCrash false: both distinct crashes recorded, loop runs":
    var fr = newCoverageFrontier()
    let r = fuzz(lowGuard(false), okTarget, fr,
                 FuzzSettings(maxIterations: 3, seed: 1,
                              initialIRCorpus: @[@[integerChoice(0, 0, 10, 0)],
                                                 @[integerChoice(1, 0, 10, 0)]]))
    check r.crashesWith("low value 0") == 1
    check r.crashesWith("low value 1") == 1
    check r.iterations > 0
