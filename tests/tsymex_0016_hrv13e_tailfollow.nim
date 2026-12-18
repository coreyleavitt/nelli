## RFC-0016 HRV-13e item 2, the tail walk. The follow walk serves two
## consumers: the concolic flip, which needs a pure value-level `if` joined to
## one `ite` (so a flip reaches a gate behind a combining function's own
## decision), and the whole-run gate's tail walk (`verifyTailDefined`), which
## follows the witness. The tail walk's pins decide the condition, so it
## follows the witness's own arm; joining both arms there built
## `ite(k > 0, "pos", "neg" ++ str.from_int(k))`, spent the run's tail budget
## and failed a replay-confirmed sat closed (`ubTailUnverified`).
##
## Pins: the cursor target is sxSat and trusted; the tail walk joins no value
## `if` (`containerCard.valueIfMergedTail`); the concolic walk still joins.
import std/[unittest, strutils]
import nelli
import nelli/concolic
import nelli/symex
import nelli/smt/heap_model
import ./s8cu_helpers

let cur = cellKey(axPragma, "local/cursor")

template guardK(): untyped {.dirty.} =
  if k > 100 or k < -100 or k == 9 or k == 7: return

proc mkStr(k: int): string =
  if k > 0: "pos" else: "neg" & $k
proc dStrUnknown(k: int) =
  guardK()
  var s = mkStr(k)
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'J': symexTarget("hit")

proc rareGate(x: int) {.cover.} =
  if x == 2222: discard "gate"
  else: discard "miss"

suite "HRV-13e: the tail walk follows the witness's arm of a value if":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 976

  test "a call result whose callee decides a string is sat and trusted":
    discard pinExact(dStrUnknown, cur)

  test "the tail walk joins no value-level if on that witness":
    let r = symexFind(dStrUnknown, tLabel("hit"))
    checkpoint($r.errors)
    check r.status == sxSat
    check r.trusted
    check containerCard.valueIfMergedTail == 0

  test "the concolic follow walk still joins a value-level if":
    let assist = concolicAssist(
      map(integers(0, 100000), integers(0, 100000),
          proc(a, b: int): int =
            (if a > b + 90000: a - b - 90000 else: 0)), rareGate)
    var frontier = newCoverageFrontier()
    let rep = fuzz(map(integers(0, 100000), integers(0, 100000),
                       proc(a, b: int): int =
                         (if a > b + 90000: a - b - 90000 else: 0)),
                   inProcessTarget(rareGate), frontier,
                   FuzzSettings(seed: 42'u64, maxIterations: 60),
                   assist = assist)
    check rep.coverageHits == 2
    check containerCard.valueIfMergedConcolic > 0
