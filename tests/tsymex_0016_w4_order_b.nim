## RFC-0016 W4 (SND-13): the order rule, a written `{.pop.}` after hidden
## pushes (see `tsymex_0016_w4_order`). `pushTwiceS()` builds two pushes;
## one written `{.pop.}` takes one, and `twiceR` runs under the other. The
## rule once let a written pop clear the opener: a pop bounds ONE push, and
## the number an unread expansion built is unknown, so no written pop clears
## an opener now (`check_options.expHiddenPushBefore`). First opener of this
## module: `pushTwiceS()`.
##
## Walker version floor: 504.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./w4lib/s0016_w4_order_tpls

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_order_b")
include ./w4lib/w4_order_harness

proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Finding 5: two pushes a macro builds, one written pop. The second frame
# stays open to the module's end (a second written `{.pop.}` with no call
# between would make the module unknown to the scan, which is its own rule).
pushTwiceS()
{.pop.}
proc twiceR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")

suite "W4 order rule (b): version floor":
  test "the walker is at or past the order rule's openers by shape":
    check parseInt(symexWalkerVersion) >= 504

suite "W4 order rule (b): two hidden pushes, one written pop":
  test "the natives":
    check coRange in buildSemantics.checks
    check native(plainR(3)) == "hit"
    check native(twiceR(300)) == "hit"
  test "the control, before the opener":
    staysRead(plainR)
  test "the routine after the written pop is still under a hidden push (finding 5)":
    declinesAfter(twiceR, "pushTwiceS")
