## RFC-0016 W4 (SND-13): the order rule, a push built inside a module-level
## compound statement (see `tsymex_0016_w4_order`). Nim's check options are
## not block-scoped: `block: pushOffS()` leaves the push in force for
## `blockR` after it (the frame alone is dropped at the block's end, so no
## written `{.pop.}` can even take it back). The rule once judged statement-position entries by kind (a call,
## a bare name, a pragma) and skipped a `block`, `if`, `try`, `for`, `while`
## or `case` statement; such a statement is an opener now when any name
## inside it expands what the scan does not read, or a template whose text
## leaves the stack changed (`check_options.expHiddenPushBefore`). First
## opener of this module: the `block:`; the `if` after it is the same arm.
##
## Walker version floor: 507.
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./w4lib/s0016_w4_order_tpls

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_order_c")
include ./w4lib/w4_order_harness

proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# A compound statement whose calls the scan reads whole: no opener.
block:
  plainR(0)

# Finding 2: a push built inside a block statement, then inside an `if`.
# Probed on 2.2.10: the options stay in force after the block (`blockR` runs
# unchecked), while the frame is gone from the stack (a `{.pop.}` written
# after the block is "without a corresponding push"), so neither push is
# popped here: both stand to the module's end.
block:
  pushOffS()
proc blockR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
if true:
  pushOffS()
proc ifR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")

suite "W4 order rule (c): version floor":
  test "the walker is at or past the order rule's openers by shape":
    check parseInt(symexWalkerVersion) >= 507

suite "W4 order rule (c): a push built inside a compound statement":
  test "the natives":
    check coRange in buildSemantics.checks
    check native(plainR(3)) == "hit"
    check native(blockR(300)) == "hit"
    check native(ifR(300)) == "hit"
  test "the control, before the opener":
    staysRead(plainR)
  test "a push built inside a module-level block (finding 2)":
    declinesAfter(blockR, "block")
  test "a push built inside a module-level if":
    declinesAfter(ifR, "block")
