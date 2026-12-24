## RFC-0016 WIN-H: a generated batch must not hold every case's temporaries
## in one C frame.
##
## The K8b/K8c batches (`runBatch_<tag>`) were one straight-line proc over
## 45-150 cases. Where the C compiler shares no stack slots (MSVC `/Od`, as
## the debug walker leg builds), that proc's frame was about 2 MB (measured
## with gcc `-fstack-reuse=none -fstack-usage`: `runBatch_locstr` 2021104
## bytes), past the 1 MB default main-thread stack, and the suite died with
## 0xC00000FD 0.3 s into its first batch. The walk itself was never the
## cause: it runs on its own 16 MB fiber, and no engine frame exceeds 80 KB.
## The generators now emit one proc per run, and `runBatch_<tag>` only calls
## them; this pins that shape, which is what bounds the frame on any compiler.
import std/[unittest, strutils]
import ./s8cu_helpers
import nelli/symex
import ./s0016_k8a_gen
import ./s0016_k8c_storage

proc procBodies(src: string): seq[string] =
  ## Each top-level proc of the emitted source, header included.
  let parts = src.split("\nproc ")
  for i, p in parts:
    if i > 0 or p.startsWith("proc "): result.add p

proc checkBounded(src: string; tag: string): int =
  ## The most runs any one emitted proc performs; `runBatch_<tag>` must
  ## perform none itself.
  for b in procBodies(src):
    let runs = b.count("pinExactImpl(")
    if b.contains("runBatch_" & tag & "*"):
      check runs == 0
    result = max(result, runs)

suite "WIN-H: generated batches keep one run per frame":
  test "the K8c storage batch is one proc per run":
    let progs = genStorage(hoLocal, skStr)
    check progs.len > 40
    check checkBounded(storageSrc(progs, "wh", "f.nim"), "wh") == 1

  test "the K8a/K8b case batch is one proc per case":
    let progs = genPrograms(7, 12)
    var cases: seq[Case]
    for p in progs:
      cases.add Case(prog: p, tw: twNone)
    check cases.len == 12
    check checkBounded(casesSrc(cases, false, "wh"), "wh") == 1

# The batches are walked by `pinExactImpl` per run; the verdict of one run,
# walked through the K9 verb on both sides, is what a frame-bounded batch
# must still return.
proc whBatchRun(x: int) =
  if x == 7: symexTarget("wh_batch_reach")

proc whBatchRefute(x: int) =
  if x == 7 and x == 8: symexTarget("wh_batch_refute")

suite "WIN-H: one run still decides":
  test "a run reaches, and an unreachable run is refuted":
    let a = pinFind(whBatchRun, tLabel("wh_batch_reach"))
    let b = pinFind(whBatchRefute, tLabel("wh_batch_refute"))
    check a.status == sxSat
    check b.status == sxUnsat
