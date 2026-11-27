## RFC-0016 W4: `assertsMaybeOff` where the toolchain answers the position
## and the scan cannot read the module. The compiler's `getCheckOptions`
## places the routine's OWN options exactly; `RoutineChecks.assertsMaybeOff`
## asks more: may this module compile an `assert` out ANYWHERE, since a
## stdlib iterator instance the module shares (`items`, `mitems`, a table's)
## takes the options of its first instantiation, wherever that stands. Only
## the text scan answers that, and where it has not read the module whole the
## answer is unknown: the flag is true, as the fallback has always had it.
## The W4 change took it from `scan.everything.maybeOff` alone, which an
## incomplete scan leaves empty.
##
## This module's text holds a statement the check scan does not list (an
## `export ... except`), so its scan is unknown: on the fallback every routine
## here declines; with the API the routine walks, and `assertsMaybeOff` must
## still be true.
##
## Walker version floor: 507.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers

export strutils except toUpperAscii   # unlisted by the check scan: the module is unknown

const sk = cellKey(faGeneric, "w4_scanincomplete")

proc hitR(v: int) =
  if v == 3: symexTarget("hit")

macro scanWhy(fn: typed): string =
  ## Why the text scan cannot read `fn`'s position at all ("" where it can).
  beginCheckOptionRun()
  newLit(scannedPosition(fn.getImpl).why)

macro assertsMaybeOffOf(fn: typed): bool =
  ## `routineChecks(fn).assertsMaybeOff`, as `routineChecks` is asked.
  beginCheckOptionRun()
  newLit(routineChecks(fn.getImpl).assertsMaybeOff)

suite "W4 scan incomplete: version floor":
  test "the walker is at or past the conservative assertsMaybeOff":
    check parseInt(symexWalkerVersion) >= 507

suite "W4 scan incomplete: the module the scan cannot read":
  test "the premise: this module's scan is unknown":
    let w = scanWhy(hitR)
    checkpoint w
    check "ExportExcept" in w
  test "assertsMaybeOff is true on either toolchain (finding 1)":
    check assertsMaybeOffOf(hitR)
  test "the routine walks with the API and declines without it":
    check native(hitR(3)) == "hit"
    when compilerCheckOptions:
      let r = pinFind(hitR, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == sxSat
      check r.trusted
    else:
      pinDecline(hitR, sk, feCheckOption, needle = "does not read")
