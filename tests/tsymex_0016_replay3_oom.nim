## RFC-0016 INT-23. A replay child that ends at the replay's memory limit or
## is killed from outside is run-dependent in every build, so its `:unk` is
## never stored.
##
## * default build: the child's `outOfMemHook` reports the limit.
## * `-d:useMalloc` (the `_malloc` twin): no hook runs. The failed allocation
##   returns nil and the child dies of `SIGSEGV`; before the fix that read as
##   the program's own crash (`runDependence == {}`) and was cached.
## * a SIGKILL (the kernel's OOM killer, an operator) is `reSignalled` and
##   run-dependent by construction (INT-32); pinned here for both builds.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/errorkind
import nelli/smt/replayproc
import nelli/smt/canonicalize
from nelli/smt/runtime import hostAdmission
import ./s8cu_helpers except show
when defined(posix):
  import std/posix

proc oomHog(k: int) {.symexOpaque.} =
  if k > 0:
    var s = newSeq[int](400_000_000)   # 3.2 GB: past the replay's limit
    s[k] = k

proc sutHog(k: int) =
  symexAssume(k > 0 and k < 10)
  oomHog(k)
  symexTarget("hit")

proc selfKill(k: int) {.symexOpaque.} =
  when defined(posix):
    if k > 0: discard kill(getpid(), SIGKILL)

proc sutKilled(k: int) =
  symexAssume(k > 0 and k < 10)
  selfKill(k)
  symexTarget("hit")

proc labelFinding(fs: seq[SymexFinding]; label: string): SymexFinding =
  for f in fs:
    if f.targetDesc == "label(\"" & label & "\")": return f
  SymexFinding(targetDesc: "missing", status: sfNotApplicable)

template notStored(sut: untyped) =
  let db = inMemoryDatabase()
  let n0 = replayExecutions()
  let f1 = labelFinding(symexFindAllWitnesses(sut, db), "hit")
  check f1.status == sfUnknown
  check rdReplay in f1.soundness.runDependence
  let n1 = replayExecutions()
  check n1 > n0
  let f2 = labelFinding(symexFindAllWitnesses(sut, db), "hit")
  check f2.status == sfUnknown
  check not f2.fromCache
  check replayExecutions() > n1

suite "INT-23: a replay ended by memory exhaustion is run-dependent":
  test "a child that ends at the memory limit is tried again on the next run":
    if hostAdmission().isSome:
      skipUnadmitted()
    else:
      notStored(sutHog)
      pinDecline(sutHog, cellKey(axConstruct, "replay/memoryLimit"),
                 feOpaqueEffectHavoc)

  test "a child killed from outside (the OOM killer) is tried again":
    when defined(posix):
      if hostAdmission().isSome:
        skipUnadmitted()
      else:
        notStored(sutKilled)
        pinDecline(sutKilled, cellKey(axConstruct, "replay/killedFromOutside"),
                   feOpaqueEffectHavoc)

suite "INT-23: the walker's version floor":
  test "REPLAY-3 is at walker 509 or later":
    check parseInt(symexWalkerVersion) >= 509

suite "WIN-I: an access violation at the memory limit (useMalloc, Windows)":
  test "run-dependent only where the allocator reports failure by nil":
    let av = ReplayChild(ending: reSignalled, code: statusAccessViolation)
    check accessViolationFromOutside(av, true)
    check not accessViolationFromOutside(av, false)
    # another exception code, or an exit, is the program's own
    check not accessViolationFromOutside(
      ReplayChild(ending: reSignalled, code: 0xC00000FD), true)
    check not accessViolationFromOutside(
      ReplayChild(ending: reExited, code: statusAccessViolation), true)
