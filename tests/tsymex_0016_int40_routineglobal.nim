## RFC-0016 INT-40. A routine's `{.global.}` that earlier host calls have
## advanced, read by a SUT whose witness a replay then confirms.
##
## Probed through `symexFind`, both ways. The walk havocs the global (it may
## hold any value of its type: `feGlobalHavoc`), so a hit through it is a claim
## that SOME state of the global reaches the target, and only a replay decides
## it. What the replay's child holds differs by path, and each is a real state
## of the program:
##   * fork (Linux default): the child inherits the host's current value, so it
##     sees the history (`sutOne` after `sutOne(0)` holds 1 and finds nothing).
##   * re-exec (Windows; Linux `-d:nelliReplayReexec`, the twin file): the child
##     is a fresh process, so it sees the declaration's initial value.
## Neither path trusts a verdict that a run of its own child did not produce,
## and neither yields a trusted `sxUnsat` for a target a state of the global
## reaches (a havoc hit is never refuted by the walker). The paths therefore
## differ in WHICH witness they confirm, never in soundness; INT-40's premise
## (a verdict from run history that the other path refutes, unsound) does not
## reproduce. This file pins the per-path outcomes so a change to either is seen.
import std/[unittest, strutils, options]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/errorkind
from nelli/smt/runtime import hostAdmission
import ./s8cu_helpers except show

var gG: int          # never written: its read marks the replay candidate

type History = object
  ## RFC-0016 K9d-gN7: the routine globals below are not a plain `int`. The
  ## witness carries a by-value global's entry value and the replay child
  ## assigns it, so a bare `cnt` would no longer be the host's history. A
  ## holder with a `ref` is not carriable: its entry value stays ambient.
  n: int
  keep: ref int

proc sutOne(v: int) =
  var cnt {.global.}: History
  inc cnt.n
  if gG == 0 and v == 3 and cnt.n == 1: symexTarget("t")

proc sutTwo(v: int) =
  var cnt {.global.}: History
  inc cnt.n
  if gG == 0 and v == 3 and cnt.n == 2: symexTarget("t")

proc sutThree(v: int) =
  var cnt {.global.}: History
  inc cnt.n
  if gG == 0 and v == 3 and cnt.n == 3: symexTarget("t")

const childIsFresh = defined(windows) or defined(nelliReplayReexec)

suite "INT-40: a routine's {.global.} advanced by earlier host calls":
  test "the replay child's view of the global decides, never a trusted unsat":
    if hostAdmission().isSome:
      skipUnadmitted()
    else:
      # The host has run `sutOne` and `sutTwo` once: each global holds 1.
      # A definite verdict is pinned natively (`pinFind`) in the state the
      # host holds when it is pinned, which is the state the replay child saw
      # on the fork path. A fresh child saw the initial state, which the host
      # holds for `sutOne` only if nothing advanced it first: there the
      # verdict is pinned before `sutOne` is advanced (a fresh child's
      # verdict does not depend on the host's history, `two` shows).
      sutTwo(0)
      when not childIsFresh: sutOne(0)
      let one = pinFind(sutOne, tLabel("t"))       # hit needs the global at 0
      let two = pinFind(sutTwo, tLabel("t"))       # hit needs the global at 1
      for r in [one, two]:
        check r.status != sxUnsat
        if r.status == sxSat:
          check r.witness[0] == 3
          # K9d-gN7: the history lives in a non-carriable global, whose entry
          # value the witness does not carry: a confirmed hit is `rsAmbient`.
          check r.soundness.replay == rsAmbient
          check not r.trusted
        else:
          check not r.trusted
      when childIsFresh:
        check one.status == sxSat        # initial 0: a fresh process hits
        check two.status == sxUnknown    # the host's 1 is not seen
        # Not run on this host (a fresh child is Windows / re-exec only): the
        # kind of this decline is read from the `else` arm, which this host runs.
      else:
        check one.status == sxUnknown    # inherited 1: no hit
        check one.errors.named(feGlobalHavoc)
        check two.status == sxSat        # inherited 1 then inc: a hit
      # Advanced twice more: the fork child follows the host.
      sutThree(0)
      sutThree(0)
      let three = pinFind(sutThree, tLabel("t"))  # needs 2 before the call
      check three.status != sxUnsat
      when childIsFresh:
        check three.status == sxUnknown
      else:
        check three.status == sxSat

proc sutStale(v: int) =
  var cnt {.global.}: History
  inc cnt.n
  if gG == 0 and v == 3 and cnt.n == 1: symexTarget("t")

proc sutStaleFresh(v: int) =
  var cnt {.global.}: History
  inc cnt.n
  if gG == 0 and v == 3 and cnt.n == 2: symexTarget("t")

suite "INT-40: the path that cannot see the other's state declines":
  test "the witness the child's own state refutes is a recorded decline":
    if hostAdmission().isSome:
      skipUnadmitted()
    else:
      sutStale(0)
      sutStaleFresh(0)
      when childIsFresh:
        pinDecline(sutStaleFresh, cellKey(axConstruct, "routineGlobal/hostHistory"),
                   feGlobalHavoc, tLabel("t"))
      else:
        pinDecline(sutStale, cellKey(axConstruct, "routineGlobal/hostHistory"),
                   feGlobalHavoc, tLabel("t"))
