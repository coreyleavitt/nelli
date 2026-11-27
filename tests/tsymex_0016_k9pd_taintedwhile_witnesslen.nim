## RFC-0016 W4 perf. A walk whose routine declines `feCheckOption`
## answers every target hit as a tainted candidate, so it never stops at the
## first hit: it solves, extracts and replays the witness of EVERY path that
## reaches the label. A nested seq element of a parameter has no allocation
## bound, and Z3 gave one the path does not constrain a model length in the
## tens of thousands; rendering and replaying those took about 100 s for the
## `While` probe (`k9cg_probes.nim`) over a `seq[seq[int]]` parameter, 1.2 GB
## and a kill past 240 s on the Windows legs, where the same probe's walk is
## 0.05 s while its routine is read (and tsymex_0016_k9cg_unbacked_p_d runs
## 3.2 s, 60 MB, in all).
##
## The routine here is declared in a macro's block, which the check-options
## resolver cannot read, so its walk is tainted as the probe's is. The bound
## is the contract of `boundWitnessLens` (a witness stays within
## `preferredNestedSeqLen` where the path allows it), proved by the walk's
## wall clock: 20 s is more than six times the whole part-d suite on the slow
## Windows leg and a fifth of the unbounded walk on the fast Linux one.
import std/[times, macros, strutils]
import ./k9cg_probes

macro idm(b: untyped): untyped = b
idm:
  proc whileTainted(o0: seq[seq[int]]; k: int) =
    var o = o0
    bWhile(o, k)

suite "tainted walk witness lengths":
  test "the symexWalkerVersion floor pin":
    check parseInt(symexWalkerVersion) >= 500

  test "a declined While over a seq[seq[int]] parameter ends within the bound":
    let t0 = epochTime()
    let r = symexFind(whileTainted, tLabel("t"))
    let took = epochTime() - t0
    checkpoint $r.status & " " & show(r.errors) & " in " & $took & " s"
    check r.errors.anyIt(it.kind == feCheckOption)   # the routine is declined
    check r.status == sxUnknown and not r.trusted
    check took < 20.0
