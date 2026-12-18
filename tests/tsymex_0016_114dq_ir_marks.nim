## RFC-0016 slice 114dq: the type marks that cross the emitted IR round trip.
##
## `emitIRType` rebuilds a type for the RUNTIME program (`SymexProgram`). A
## field it does not write reverts to its default there. Three did, though the
## canonical form keys each of them:
##
## * `seqDeque` (PRC-42c, `:deque`): a `Deque[T]` parameter arrived as
##   `seq[T]`;
## * `isChar` (S8am, `:c`): a `char` parameter arrived as `uint8`;
## * an array's `lo` (S8am, `:lo=`): `array[1..3, T]` arrived as `array[3, T]`.
##
## The verdict cache keys the runtime program (`symexCacheKey`), and the SUT's
## name is not in the key, so a SUT over one type was served the verdicts and
## witnesses stored for a SUT of the same body over the other. Each pair
## below shares a body; the control pair shows two SUTs over the SAME type
## share a key, so only the type tells each pair apart.
import std/[unittest, strutils, deques]
import nelli
import nelli/symex
import nelli/smt/canonicalize

proc dqA(d: Deque[int]) = symexTarget("hit")
proc sqA(s: seq[int]) = symexTarget("hit")
proc sqB(s: seq[int]) = symexTarget("hit")
proc chA(c: char) = symexTarget("hit")
proc u8A(c: uint8) = symexTarget("hit")
proc arLo(a: array[1..3, int]) = symexTarget("hit")
proc arZero(a: array[3, int]) = symexTarget("hit")

template keyOf(fn: untyped): string =
  symexCacheKeyForFn(fn, tLabel("hit"), defaultSymexSettings())

suite "114dq: a type's marks key the runtime program":
  test "control: one type, one key":
    check keyOf(sqA) == keyOf(sqB)
  test "a Deque parameter is not a seq parameter":
    check keyOf(dqA) != keyOf(sqA)
  test "a char parameter is not a uint8 parameter":
    check keyOf(chA) != keyOf(u8A)
  test "an array's low bound keys it":
    check keyOf(arLo) != keyOf(arZero)
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 969
