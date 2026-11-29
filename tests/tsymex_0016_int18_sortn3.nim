## RFC-0016 INT-18 (precision): S8cb's pre-tag probe p7. A user-defined
## `=dup` hook called explicitly (`var b = `=dup`(a)`), then read, beside an
## unused proc that calls `=sink` and `quit`. On the pre-tag candidate
## (`8177eb27`, walker 264) it answered `sxUnknown` on c, cpp and ASan, where
## `main` (`6cbfe8f`) answered `sxSat`. At walker 597 it is `sxSat` again,
## replay-confirmed (the dup-hook shapes of PRC-44..51 and the hook-call fix
## of INT-92 landed between), so the regression is closed at head. The row
## was titled "sort N3", a mistitle: the SUT has no sort in it. The old
## rc=139 is not in this suite.
##
## Pinned by `pinFind` (each definite verdict reproduced natively): the probe
## itself, a sat twin, a never-UNSAT twin and an unsat twin, with and without
## the unused hook proc beside it.
import std/[unittest, strutils]
import nelli/symex
import ./s8cu_helpers

type H = object
  v: int

proc `=sink`(d: var H; s: H) = d.v = s.v
proc `=dup`(s: H): H = H(v: s.v)

proc unusedP(k: int) =
  var a = H(v: k)
  var b = `=dup`(a)
  `=sink`(b, a)
  if b.v == 99: quit(1)

proc p7(k: int) =
  var a = H(v: k)
  var b = `=dup`(a)
  if b.v == 3: symexTarget("hit")
proc p7ne(k: int) =
  var a = H(v: k)
  var b = `=dup`(a)
  if b.v != 3: symexTarget("hit")
proc p7un(k: int) =
  var a = H(v: k)
  var b = `=dup`(a)
  if b.v == 3 and k != 3: symexTarget("hit")
proc p7sink(k: int) =
  var a = H(v: k)
  var b = H(v: 0)
  `=sink`(b, a)
  if b.v == 3: symexTarget("hit")
proc p7sinkUn(k: int) =
  var a = H(v: k)
  var b = H(v: 0)
  `=sink`(b, a)
  if b.v == 3 and k != 3: symexTarget("hit")

suite "INT-18: an explicit =dup / =sink call is exact":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 597

  test "p7: the dup copy carries the value (sat)":
    check pinFind(p7, tLabel("hit")).status == sxSat
    check pinFind(p7sink, tLabel("hit")).status == sxSat

  test "p7: the never-UNSAT twin is sat":
    check pinFind(p7ne, tLabel("hit")).status == sxSat

  test "p7: the unsat twin is exact":
    check pinFind(p7un, tLabel("hit")).status == sxUnsat
    check pinFind(p7sinkUn, tLabel("hit")).status == sxUnsat
