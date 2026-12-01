## RFC-0016 HRV-07d (measurement). Built with `--fieldChecks:off` (its
## `.nim.cfg`). An unchecked out-of-arm read of a multi-case value built with
## a symbolic discriminator past the fork budget (`mvMergedCtor`): the merged
## value carries no byte image, so on c the read has no value to give.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  M3 = object
    case k: K
    of kA: a: int
    of kB: b: int
    of kC: discard
    case j: K
    of kA: c: int
    of kB: d: int
    of kC: discard

proc u1(k, j: K) =
  var v = M3(k: k, j: j)
  if k == kA and v.b == 0: symexTarget("hit")
proc u2(k, j: K) =
  ## the in-arm read is exact
  var v = M3(k: k, j: j)
  if k == kB and v.b == 0: symexTarget("hit")

import nelli/smt/errorkind
proc u2d(k, j: K) =
  var v = M3(k: k, j: j)
  if k == kB and v.b != 0: symexTarget("hit")

suite "HRV-07d: an unchecked out-of-arm read of a merged multi-case value":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 663

  test "the out-of-arm read declines, the in-arm read is exact":
    # Measured (not a new decline): the merged value carries no byte image,
    # so c has no value for the read (`fieldChecksOffLayout`,
    # `feUnsupportedOp`, path-local); cpp reads an inactive union member,
    # which is undefined (`ubInactiveVariantField`).
    let r1 = pinFind(u1, tLabel("hit"))
    check r1.status == sxUnknown
    when defined(cpp):
      check r1.errors.anyIt(it.kind == ubInactiveVariantField)
    else:
      check r1.errors.anyIt(it.kind == feUnsupportedOp)
    check pinFind(u2, tLabel("hit")).status == sxSat
    check pinFind(u2d, tLabel("hit")).status == sxUnsat
