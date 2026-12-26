## RFC-0016 INT-43 slice 1 -- a scratch thread must give back its Z3 context.
##
## tsymex_rfc0005_s8by_remainder runs its solves on short-lived threads that
## each build a context, call `concreteBranchOutcome` / `concretelyInfeasible`
## and end with `setCurrentContext(nil)`. Before this slice every such thread
## left about 16.5 MB of Z3 allocation alive (0 to 198 MB over 12 threads),
## so the process crossed the default strategy's 100 MB `cond(memory)` line
## and later unit counts changed regime (s8by lines 219 and 290).
##
## The bound is sourced from the model, not picked: `footprint` is one live
## context's Z3 allocation, measured once in this same run (the thread's
## allocation at its peak, minus the process's allocation before it started).
## A thread that releases its context grows the process by less than one
## footprint over the whole loop; a leaking one grows it by `threads` x
## `footprint`.
import std/[unittest, dynlib]
import z3
import nelli/symex
import nelli/smt/runtime

type AllocSizeFn = proc (): uint64 {.cdecl.}
var allocSizeFn: AllocSizeFn

proc allocSize(): uint64 =
  if allocSizeFn == nil:
    discard z3FullVersion()
    for name in ["libz3.so", "libz3.so.5", "libz3.so.5.1", "libz3.so.5.1.0.0",
                 "libz3.so.4.13", "libz3.dylib", "libz3.dll"]:
      let h = loadLib(name)
      if h != nil:
        let p = symAddr(h, "Z3_get_estimated_alloc_size")
        if p != nil:
          allocSizeFn = cast[AllocSizeFn](p)
          break
  if allocSizeFn == nil: 0'u64 else: allocSizeFn()

var peakInThread: uint64

proc scratchSolves(bound: uint) {.thread.} =
  {.cast(gcsafe).}:
    let ctx = newContext()
    let x = mkIntVar(ctx, "x")
    let y = mkIntVar(ctx, "y")
    let one = mkInt(ctx, 1)
    let lim = mkInt(ctx, 2000)
    let facts = @[x > one, y > one, x < lim, y < lim,
                  x * y == mkInt(ctx, 1_022_117)]
    let settings = SymexSettings(budget: ResourceBudget(queryRLimit: bound))
    discard concreteBranchOutcome(ctx, @[], x > one, settings, facts)
    discard concretelyInfeasible(ctx, @[], facts & @[x <= one], settings)
    peakInThread = allocSize()
    setCurrentContext(nil)

proc runThread() =
  var th: Thread[uint]
  createThread(th, scratchSolves, 50_000_000'u)
  joinThread(th)

suite "INT-43 (1): scratch threads release their Z3 contexts":
  test "the process's Z3 allocation returns to its pre-loop value":
    check allocSize() > 0'u64 or z3FullVersion().len > 0
    # Settle: the first thread pays one-time process state.
    runThread()
    let pre = allocSize()
    # One live context's footprint, measured once, in this run.
    runThread()
    let footprint = peakInThread - pre
    check footprint > 0'u64
    for i in 1 .. 4: runThread()
    let post = allocSize()
    check post >= pre
    check post - pre < footprint
