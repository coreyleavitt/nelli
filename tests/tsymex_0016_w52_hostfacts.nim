## RFC-0016 W-52 -- shifts and `sizeof` as host facts; symbolic `low(T) div -1`.
##
## Native facts (patched Nim 2.2.10, gcc, x86-64 Linux, c and cpp identical,
## probed through the pins below): the C backend masks a shift count with the
## operand width, `x shl n` is `x << (n & (W-1))`, so a count at or above the
## width wraps and a negative count shifts by `W-1 - ...` (its low bits); the
## walker models exactly that (`shiftCountBV`, RFC-0005 S8ac).
import std/[unittest, strutils, posix]
import nelli
import nelli/symex
import ./s8cu_helpers

const counts = sampled([0, 1, 7, 31, 32, 63, 64, 65, 127, -1, -64, high(int)])
const vals = sampled([low(int), -2, -1, 0, 1, 5, 7, high(int)])

proc sShl(x, n: int) =
  if n >= 64 and x != 0 and x shl n == x: symexTarget("hit")
proc sShlWrap(x, n: int) =
  if n >= 64 and x shl n == 0 and x != 0: symexTarget("hit")
proc sShlNeg(x, n: int) =
  if n < 0 and x == 1 and x shl n == low(int): symexTarget("hit")
proc sShr(x, n: int) =
  if n >= 64 and x < 0 and x shr n == x: symexTarget("hit")
proc sShrZero(x, n: int) =
  if n >= 64 and x < 0 and x shr n == -1: symexTarget("hit")
proc sAshr(x, n: int) =
  if n >= 64 and x < 0 and ashr(x, n) == x: symexTarget("hit")
proc sAshrNo(x, n: int) =
  if n >= 64 and x < 0 and ashr(x, n) == -1 and x != -1: symexTarget("hit")
proc sShlLit(x: int) =
  if x != 0 and x shl 64 == x: symexTarget("hit")
proc sShrLit(x: int) =
  if x < 0 and x shr 65 == x shr 1: symexTarget("hit")
proc sUShr(x: uint, n: int) =
  if n >= 64 and x > 1'u and x shr n == x: symexTarget("hit")
proc sUShl(x: uint, n: int) =
  if n >= 64 and x > 1'u and x shl n == x: symexTarget("hit")
proc sShl32(x: int32, n: int) =
  if n >= 32 and x != 0 and x shl n == x: symexTarget("hit")
proc sShr8(x: int8, n: int) =
  if n >= 8 and x < 0 and x shr n == x: symexTarget("hit")
proc sShlU8(x: uint8, n: int) =
  if n >= 8 and x > 1'u8 and x shl n == x: symexTarget("hit")
proc sShlCnt8(x: int, n: uint8) =
  if n >= 64 and x != 0 and x shl n == x: symexTarget("hit")

const cnt = sampled([0, 1, 7, 31, 32, 63, 64, 65, 127, -1, -64, 1 shl 62, low(int), high(int)])

{.push overflowChecks: off.}
proc sDivU64(x, y: int) =
  if x == low(int) and y == -1 and x div y == low(int): symexTarget("hit")
proc sDivU32(x, y: int32) =
  if x == low(int32) and y == -1 and x div y == low(int32): symexTarget("hit")
proc sDivU16(x, y: int16) =
  if x == low(int16) and y == -1 and x div y == low(int16): symexTarget("hit")
proc sDivU8(x, y: int8) =
  if x == low(int8) and y == -1 and x div y == low(int8): symexTarget("hit")
{.pop.}
const noChecks = SymexSettings(integerSemantics: isOptimised)

proc sShl64No(x, n: int) =
  if n == 64 and x != 0 and x shl n == 0: symexTarget("hit")
proc sShr64No(x, n: int) =
  if n == 64 and x != 0 and x shr n != x: symexTarget("hit")
proc sShr65No(x: int, n: int) =
  if n == 65 and x shr n != x shr 1: symexTarget("hit")
proc sShlNegNo(x, n: int) =
  if n == -1 and x == 1 and x shl n != low(int): symexTarget("hit")
proc sAshrNo2(x, n: int) =
  if n == 128 and ashr(x, n) != x: symexTarget("hit")
proc sSizeImport(x: int) =
  if sizeof(Stat) > 0 and x == 1: symexTarget("hit")
proc sSizeImportNo(x: int) =
  if sizeof(Stat) == 0 and x == 1: symexTarget("hit")

# ---- symbolic `low(T) div -1` ----------------------------------------------
proc sDivSym(x, y: int) =
  if x div y == low(int): symexTarget("hit")           # unreachable but for -1? no: low div 1
proc sDivRaise(x, y: int) =
  discard x div y
proc sDivRaise32(x, y: int32) =
  discard x div y
proc sDivRaise8(x, y: int8) =
  discard x div y
proc sDivRaise16(x, y: int16) =
  discard x div y

# ---- sizeof ------------------------------------------------------------------
type
  W52Obj = object
    a: int8
    b: int64
    c: int16
  W52Packed {.packed.} = object
    a: int8
    b: int64
  W52Var = object
    case k: bool
    of true: x: int32
    of false: y: int64
  W52Enum = enum weA, weB, weC

proc sSizeInt(x: int) = (if sizeof(int) == 8 and sizeof(x) == 8: symexTarget("hit"))
proc sSizeObj(x: int) = (if sizeof(W52Obj) == 24: symexTarget("hit"))
proc sSizeObjNo(x: int) = (if sizeof(W52Obj) == 16: symexTarget("hit"))
proc sSizeTup(x: int) = (if sizeof((int8, int64)) == 16 and sizeof((int8, int8)) == 2: symexTarget("hit"))
proc sSizeArr(x: int) = (if sizeof(array[5, int16]) == 10 and sizeof(array[0, int]) == 0: symexTarget("hit"))
proc sSizePacked(x: int) = (if sizeof(W52Packed) == 9: symexTarget("hit"))
proc sSizeVar(x: int) = (if sizeof(W52Var) == 16: symexTarget("hit"))
proc sSizeEnum(x: int) = (if sizeof(W52Enum) == 1 and sizeof(string) == 16 and sizeof(pointer) == 8: symexTarget("hit"))
proc sSizeSeq(x: seq[int]) = (if sizeof(x) == 16 and sizeof(x[0]) == 8: symexTarget("hit"))
proc sSizeGen[T](x: T) = (if sizeof(T) == 4: symexTarget("hit"))
proc sSizeGenI(x: int32) = sSizeGen(x)
proc sSizeVarSym(x: int) =
  let y = sizeof(x) + x
  if y == 12: symexTarget("hit")

suite "W-52 symbolic low(T) div -1":
  test "checks on: every width forks an OverflowDefect":
    check pinExact(sDivRaise, cellKey(axDefinedness, "div/intMin/symbolic"),
                   target = tRaisedExn("OverflowDefect"), domain = cnt).status == sxRaised
    check pinFind(sDivRaise32, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinFind(sDivRaise16, tRaisedExn("OverflowDefect")).status == sxRaised
    check pinFind(sDivRaise8, tRaisedExn("OverflowDefect")).status == sxRaised

  test "checks off, 64 and 32 bits: undefined, declined":
    for r in [symexFind(sDivU64, tLabel("hit"), noChecks)]:
      check not r.trusted
      check r.errors.named(ubSignedOverflow)
    let r2 = symexFind(sDivU32, tLabel("hit"), noChecks)
    check not r2.trusted
    check r2.errors.named(ubSignedOverflow)

  test "checks off, 16 and 8 bits: C computes in int, the wrap is defined":
    let r16 = symexFind(sDivU16, tLabel("hit"), noChecks)
    let r8 = symexFind(sDivU8, tLabel("hit"), noChecks)
    check r16.status == sxSat and r16.trusted
    check r8.status == sxSat and r8.trusted
    discard pinExactOn(sDivU16, r16,
                       cellKey(axDefinedness, "div/int16Min/minusOne/unchecked"),
                       domain = sampled([low(int16), -1'i16, 0, 7]))
    discard pinExactOn(sDivU8, r8,
                       cellKey(axDefinedness, "div/int8Min/minusOne/unchecked"),
                       domain = sampled([low(int8), -1'i8, 0, 7]))

suite "W-52 sizeof is the host's":
  test "builtin, object, tuple, array, packed, variant, enum, seq":
    for st in [pinFind(sSizeInt, tLabel("hit")).status, pinFind(sSizeObj, tLabel("hit")).status,
               pinFind(sSizeTup, tLabel("hit")).status, pinFind(sSizeArr, tLabel("hit")).status,
               pinFind(sSizePacked, tLabel("hit")).status, pinFind(sSizeVar, tLabel("hit")).status,
               pinFind(sSizeEnum, tLabel("hit")).status, pinFind(sSizeSeq, tLabel("hit")).status,
               pinFind(sSizeGenI, tLabel("hit")).status, pinFind(sSizeVarSym, tLabel("hit")).status]:
      check st == sxSat
    check pinFind(sSizeObjNo, tLabel("hit")).status == sxUnsat

  test "a size the compiler cannot fold declines by name":
    pinDecline(sSizeImport, cellKey(axBuild, "sizeof/unfolded"), feUnsupportedOp)
    pinDecline(sSizeImportNo, cellKey(axBuild, "sizeof/unfolded/no"), feUnsupportedOp)


suite "W-52 shifts: the count is masked to the operand width":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 580

  test "native: int shl by a count at or above the width wraps":
    check pinExact(sShl, cellKey(axDefinedness, "shift/shl/count64"), domain = cnt).status == sxSat
    check pinExact(sShlWrap, cellKey(axDefinedness, "shift/shl/wrap"), domain = cnt).status == sxSat
    check pinExact(sShlNeg, cellKey(axDefinedness, "shift/shl/neg"), domain = cnt).status == sxSat
    check pinExact(sShl64No, cellKey(axDefinedness, "shift/shl/count64/exact"), domain = cnt).status == sxUnsat
    check pinExact(sShlNegNo, cellKey(axDefinedness, "shift/shl/neg/exact"), domain = cnt).status == sxUnsat

  test "native: signed shr and ashr mask the count too":
    check pinExact(sShr, cellKey(axDefinedness, "shift/shr/count64"), domain = cnt).status == sxSat
    check pinExact(sShrZero, cellKey(axDefinedness, "shift/shr/signfill"), domain = cnt).status == sxSat
    check pinExact(sAshr, cellKey(axDefinedness, "shift/ashr/count64"), domain = cnt).status == sxSat
    check pinExact(sAshrNo, cellKey(axDefinedness, "shift/ashr/signfill"), domain = cnt).status == sxSat
    check pinExact(sShr64No, cellKey(axDefinedness, "shift/shr/count64/exact"), domain = cnt).status == sxUnsat
    check pinExact(sShr65No, cellKey(axDefinedness, "shift/shr/count65/exact"), domain = cnt).status == sxUnsat
    check pinExact(sAshrNo2, cellKey(axDefinedness, "shift/ashr/count128/exact"), domain = cnt).status == sxUnsat

  test "native: a literal count behaves as a runtime one":
    check pinExact(sShlLit, cellKey(axDefinedness, "shift/shl/literal"), domain = cnt).status == sxSat
    check pinExact(sShrLit, cellKey(axDefinedness, "shift/shr/literal"), domain = cnt).status == sxSat

  test "native: the other operand and count widths":
    check pinFind(sUShr, tLabel("hit")).status == sxSat
    check pinFind(sUShl, tLabel("hit")).status == sxSat
    check pinFind(sShl32, tLabel("hit")).status == sxSat
    check pinFind(sShr8, tLabel("hit")).status == sxSat
    check pinFind(sShlU8, tLabel("hit")).status == sxSat
    check pinFind(sShlCnt8, tLabel("hit")).status == sxSat

