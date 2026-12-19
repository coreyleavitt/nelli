## RFC-0016 K9d-gN8. A routine's `{.global.}` the witness carries must link.
##
## The witness carries a by-value routine global's entry value and the replay
## (and the native judge, `entryApply`) assigns it from code OUTSIDE the
## routine. A routine global is defined by the backend where its routine's body
## is generated, and a reference the backend meets first declares it `extern`
## without defining it (its owner is the routine, not the module): a program
## whose first reference was the entry assignment failed to LINK ("undefined
## reference"), on c and cpp. The assignment is now preceded by a reference to
## the owning routine (`forceRoutineGlobalOwners`), so the definition is
## generated first.
##
## Deliberately no host call of the SUT before the first query: the
## assignment is the first reference to the global in the program.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import ./s8cu_helpers

proc sutArr(v: int) =
  var a {.global.}: array[3, int]
  if v == 3 and a[1] == 7: symexTarget("t")

proc sutInt(v: int) =
  var c {.global.}: int
  c = v
  if c == 5: symexTarget("t")

proc sutOuter(v: int) =
  ## A routine global of a NESTED routine: the entry assignment could only name
  ## it through a closure, so it is not carried and its entry read is ambient.
  proc inner(w: int) =
    var q {.global.}: int
    if w == 2 and q == 4: symexTarget("t")
  inner(v)

suite "K9d-gN8: a carried routine {.global.} links":
  test "an array routine global is carried, replayed and trusted":
    let r = pinFind(sutArr, tLabel("t"))
    check r.status == sxSat
    check r.witness[0] == 3
    check r.trusted
    check r.soundness.replay == rsConfirmed
    check r.entryApply.apply != nil          # the witness carries `a`
    r.entryApply.apply()                      # the native judge's assignment
    r.entryApply.restore()
  test "a global written before it is read is carried and trusted":
    let r = pinFind(sutInt, tLabel("t"))
    check r.status == sxSat
    check r.witness[0] == 5
    check r.trusted
  test "a nested routine's global is not carried":
    let r = pinFind(sutOuter, tLabel("t"))
    check r.status != sxUnsat
    check r.entryApply.apply == nil
    if r.status == sxSat: check not r.trusted
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 981
