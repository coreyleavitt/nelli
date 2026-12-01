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

suite "HRV-07d: an unchecked out-of-arm read of a merged multi-case value":
  test "measure":
    let r1 = pinFind(u1, tLabel("hit"))
    echo "U1 ", r1.status, " ", r1.errors.mapIt($it.kind)
    let r2 = pinFind(u2, tLabel("hit"))
    echo "U2 ", r2.status, " ", r2.errors.mapIt($it.kind)
    check parseInt(symexWalkerVersion) >= 690
