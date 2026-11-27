## RFC-0016 W4 (SND-13): the order rule and a template that expands an
## argument, or a parameter's default, other than once (round 11, F1). The
## composed stack effect (`check_options.expEffect`, now `expEvents` read by
## `expFold`) applied a helper's
## effect once per place its name is written, but `twice(pushOffP())`
## expands `pushOffP()` twice: `twiceOff()` (that, then one `popP()`) reads
## balanced while a frame stays pushed, and `twiceR` after it runs
## unchecked natively. A name whose effect is not the identity, or a written
## push, pop or check pragma, standing where a call's argument (or a
## default) is, has no one count: the closure is no one effect, an opener.
## First opener of this module: `twiceOff()`. The other shapes (a dropped
## pop, a helper passed through two levels, a default, a written push in a
## block argument) and the controls are pinned by `orderVerdict`.
##
## Walker version floor: 507.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./w4lib/s0016_w4_order_pairs
import ./w4lib/s0016_w4_order_args

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_order_g")
include ./w4lib/w4_order_harness

proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Balanced by any count: no opener.
twiceNoop()
twicePair()
proc afterControlsR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Two pushes, one pop.
twiceOff()
proc twiceR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
popP()

suite "W4 order rule (g): version floor":
  test "the walker is at or past the argument-count rule":
    check parseInt(symexWalkerVersion) >= 507

suite "W4 order rule (g): an argument expanded other than once":
  test "the natives":
    check coRange in buildSemantics.checks
    check native(plainR(3)) == "hit"
    check native(afterControlsR(3)) == "hit"
    check native(twiceR(300)) == "hit"
  test "the controls, before the opener":
    staysRead(plainR)
    staysRead(afterControlsR)
    check orderVerdict(plainR, "twiceNoop") == ""
    check orderVerdict(plainR, "twicePair") == ""
  test "a push expanded twice by its argument's template is an opener":
    declinesAfter(twiceR, "twiceOff")
    check "leaves the option stack changed" in orderVerdict(plainR, "twiceOff")
  test "a pop its argument's template never expands":
    check "leaves the option stack changed" in orderVerdict(plainR, "dropPop")
  test "a push passed through two templates":
    check "leaves the option stack changed" in orderVerdict(plainR, "relayOff")
  test "a push as a parameter's default, expanded twice":
    check "leaves the option stack changed" in orderVerdict(plainR, "defaultOff")
  test "a written push in a block argument expanded twice":
    check "leaves the option stack changed" in orderVerdict(plainR, "blockOff")
