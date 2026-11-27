## RFC-0016 W4 (SND-13): the order rule, a stack effect composed of helpers
## (see `tsymex_0016_w4_order`). `expHiddenPushBefore` once judged each
## template's TEXT alone (`stackUnbalanced`): `pairOff` (a push in one
## helper's text, the pop in another's) read as an opener, and every routine
## after it declined, where `{.push X.}; body; {.pop.}` in one text was
## transparent. The closure's effect is composed in source order now
## (`check_options.expEffect`): `pairOff` is balanced and no opener, and
## `pushOnly()` (a helper's push, nothing taking it back) is one. First
## opener of this module: `pushOnly()`.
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
const sk = cellKey(faGeneric, "w4_order_d")
include ./w4lib/w4_order_harness

proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Balanced by composition: no opener.
pairOff:
  discard
proc afterPairR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Unbalanced by composition: a helper's push the caller's stack keeps.
pushOnly()
proc onlyR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
popP()

suite "W4 order rule (d): version floor":
  test "the walker is at or past the composed stack effect":
    check parseInt(symexWalkerVersion) >= 505

suite "W4 order rule (d): a stack effect composed of helpers":
  test "the natives":
    check coRange in buildSemantics.checks
    check native(plainR(3)) == "hit"
    check native(afterPairR(3)) == "hit"
    check native(onlyR(300)) == "hit"
  test "the control, before any opener":
    staysRead(plainR)
  test "a push and a pop in two helpers' texts are balanced: no opener":
    staysRead(afterPairR)
  test "a helper's push nothing takes back is an opener":
    declinesAfter(onlyR, "pushOnly")
