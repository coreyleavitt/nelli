## RFC-0016 W4 (SND-13): the order rule and a template whose stack effect is
## one `when` branch's. `pushOffWhen()` compiles exactly one of its branches:
## the taken one pushes `rangeChecks: off` and nothing takes it back, the
## other pops. A composition reading every branch in sequence
## (`check_options.expEffect` before this round; now `expFold`) saw a push and then a pop,
## balanced, and read `whenR` under the build's range checks while it runs
## unchecked natively. A `when`'s effect is each branch's on its own; where
## the branches differ no one number is the template's, and it is an opener.
## First opener of this module: `pushOffWhen()`.
##
## Walker version floor: 507.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./w4lib/s0016_w4_order_when

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_order_f")
include ./w4lib/w4_order_harness

proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# One branch pushes, the other pops: no one effect, an opener.
pushOffWhen()
proc whenR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
{.pop.}

suite "W4 order rule (f): version floor":
  test "the walker is at or past the per-branch when effect":
    check parseInt(symexWalkerVersion) >= 507

suite "W4 order rule (f): a template whose effect is one when branch's":
  test "the natives":
    check coRange in buildSemantics.checks
    check native(plainR(3)) == "hit"
    check native(whenR(300)) == "hit"
  test "the control, before the opener":
    staysRead(plainR)
  test "a when whose branches push and pop is an opener":
    declinesAfter(whenR, "pushOffWhen")
