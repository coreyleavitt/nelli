## RFC-0016 W4 (SND-13): the order rule of the scan fallback, sound by shape.
## A routine at the module's level compiles under whatever the statements
## BEFORE it left on the option stack. The text scan reads the written
## pushes; the order rule (`check_options.expHiddenPushBefore`) declines a
## routine after a module-level statement whose expansion may have moved the
## stack where no text shows it. Review of the W4 change found four shapes
## the rule let through, each a false verdict on the fallback (the routine
## runs with `rangeChecks: off` natively, the walker modelled the check on).
## Two are here, one per module so each is its module's FIRST opener (the
## rule names the first, and nothing after it is read): a template of
## ANOTHER module whose text pushes without popping (`pushOffT()`: its
## closure was read whole and not judged an opener), and a product of
## another module's template (`mkHitX(productR)`: its definition's text is
## the template's file, where no statement of this module precedes it by
## ordinal, so nothing was ever "before"; it is placed by its name's
## position now). `tsymex_0016_w4_order_b` holds the hidden pushes a written
## pop cannot bound, `_c` the push built inside a block statement.
##
## Each shape is pinned natively, on the scan's reading (`scannedPosition`,
## on either toolchain), and on the walk: a `feCheckOption` decline without
## `macros.getCheckOptions`, a trusted walk with it. A balanced pushing
## template (`rangeOffX`, every pop matching a push of its own text) stays
## transparent: the precision the sound rule keeps.
##
## Walker version floor: 507 (the order rule's openers, by shape).
import std/[unittest, strutils, macros]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/errorkind
import nelli/smt/check_options
import ./s8cu_helpers
import ./w4lib/s0016_w4_order_tpls

type R = range[0 .. 10]
const sk = cellKey(faGeneric, "w4_order")
include ./w4lib/w4_order_harness

# The control: nothing before it.
proc plainR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# A balanced pushing template of another module, read whole: no opener.
rangeOffX:
  discard
proc afterBalancedR(v: int) =
  if int(R(v)) == 3: symexTarget("hit")

# Finding 3: another module's template pushes and does not pop.
pushOffT()
proc tplPushR(v: int) =
  if int(R(v)) == 300: symexTarget("hit")
popT()

# Finding 4: a product of another module's template, after a hidden push.
# The push is a template's, not a macro's: a macro call opens the module's
# scope, and the spanning rule then declines the product by its argument's
# name alone (`productR`, unresolvable in an open scope). With the scope
# closed the spanning rule reads the instantiation whole, and only the
# routine's position in the order can catch the push before it.
pushOffT()
mkHitX(productR)
popT()

suite "W4 order rule: version floor":
  test "the walker is at or past the order rule's openers by shape":
    check parseInt(symexWalkerVersion) >= 507

suite "W4 order rule: the build and the natives":
  test "the build checks range":
    check coRange in buildSemantics.checks
  test "each routine under a hidden push runs unchecked natively":
    check native(plainR(3)) == "hit"
    check native(afterBalancedR(3)) == "hit"
    check native(afterBalancedR(300)) == "RangeDefect"
    check native(tplPushR(300)) == "hit"
    check native(productR(300)) == "hit"

suite "W4 order rule: what stays read":
  test "the control, before every statement":
    staysRead(plainR)
  test "a balanced pushing template of another module is no opener":
    staysRead(afterBalancedR)

suite "W4 order rule: the openers the scan cannot bound":
  test "another module's template pushes without popping (finding 3)":
    declinesAfter(tplPushR, "pushOffT")
  test "a product of another module's template after a hidden push (finding 4)":
    declinesAfter(productR, "pushOffT")
