## RFC-0016 W4 (SND-13): the order rule, a composed stack effect whose NET is
## zero (see `tsymex_0016_w4_order_d`). `popThenPush()` takes the frame the
## module's written `{.push rangeChecks: on.}` built and leaves a helper's
## `rangeChecks: off` in force: `swappedR` runs unchecked natively while the
## text reads it under the written push. A rule crediting the net count alone
## would read it balanced; the composition tracks the lowest depth reached
## (`check_options.expEffect`, the caller's frame taken), and it is an
## opener. First opener of this module: `popThenPush()`.
##
## Walker version floor: 504.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./w4lib/s0016_w4_order_pairs

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_order_e")
include ./w4lib/w4_order_harness

proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Net zero, not balanced: the written frame is taken, a helper's left.
{.push rangeChecks: on.}
popThenPush()
proc swappedR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
{.pop.}

suite "W4 order rule (e): version floor":
  test "the walker is at or past the composed stack effect":
    check parseInt(symexWalkerVersion) >= 504

suite "W4 order rule (e): a net-zero effect that takes the caller's frame":
  test "the natives":
    check coRange in buildSemantics.checks
    check native(plainR(3)) == "hit"
    check native(swappedR(300)) == "hit"
  test "the control, before the opener":
    staysRead(plainR)
  test "a pop of the caller's frame then a push is an opener":
    declinesAfter(swappedR, "popThenPush")
