## RFC-0016 PRC-GENVAR (W-36b, part). Defects of the generic-instantiation
## path, each a false decline.
##
## Before (walker 522):
##   1. `var T` formal: the walker bound `T` to the actual's type `var[int]`
##      (the hidden addr's type), so `parseHex(s, v)` failed `SomeInteger`
##      (`geConceptViolation`, "var[int]").
##   2. the concept check compared the type's printed name with a table, so a
##      `Natural` / `range[0..9]` given for `T: SomeInteger` declined.
import std/[unittest, strutils, algorithm, parseutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc gt3[T: SomeInteger](x: T): bool = x > 3
proc bump[T: SomeInteger](x: var T) = x = x + 1
type Digit = range[0 .. 9]
type MyD = distinct int
type MyInt = int
type EnumX = enum exA, exB, exC
type EnumRange = range[exA .. exB]
type Unit = range[0.0 .. 1.0]
type Letter = range['a' .. 'z']
proc isOne[T: SomeOrdinal](x: T): bool = ord(x) == 1
proc halfUp[T: SomeFloat](x: T): bool = x > 0.5
proc fits[T: SomeNumber](x: T): bool = x > 2
proc big[T: SomeUnsignedInt](x: T): bool = x > 200

proc sNatural(x: int): bool =
  if x < 0 or x > 100: return true
  if gt3(Natural(x)): symexTarget("hit")
  result = true
proc sRange(x: int): bool =
  if x < 0 or x > 9: return true
  if gt3(Digit(x)): symexTarget("hit")
  result = true
proc sInlineRange(x: int): bool =
  if x < 0 or x > 9: return true
  if gt3(range[0 .. 9](x)): symexTarget("hit")
  result = true
proc sByte(x: int): bool =
  if x < 0 or x > 255: return true
  if big(byte(x)): symexTarget("hit")
  result = true
proc sCint(x: int): bool =
  if x < -100 or x > 100: return true
  if gt3(cint(x)): symexTarget("hit")
  result = true
proc sAlias(x: int): bool =
  if gt3(MyInt(x)): symexTarget("hit")
  result = true
proc sEnumRange(x: int): bool =
  if x < 0 or x > 1: return true
  if isOne(EnumRange(x)): symexTarget("hit")
  result = true
proc sFloatRange(x: float): bool =
  if x < 0.0 or x > 1.0: return true
  if halfUp(Unit(x)): symexTarget("hit")
  result = true
proc sNumber(x: int): bool =
  if x < 0 or x > 100: return true
  if fits(Natural(x)): symexTarget("hit")
  result = true
proc sVarBump(x: int): bool =
  var v = x
  bump(v)
  if v == 8: symexTarget("hit")
  result = true
proc sParseHex(n: int): bool =
  var v: int
  if parseHex("ff", v) == 2 and v == 255 and n == 1: symexTarget("hit")
  result = true

proc sSortCmp(n: int): bool =
  var s = @[3, 1, 2]
  s.sort(system.cmp[int], Descending)
  if s[0] == 3 and n == 1: symexTarget("hit")
  result = true
proc sSortedCmp(n: int): bool =
  let s = sorted(@[3, 1, 2], system.cmp[int], Descending)
  if s[0] == 3 and n == 1: symexTarget("hit")
  result = true

proc appG[T](a, b: T; c: proc (x, y: T): int): bool = c(a, b) > 0
proc myCmp[T](x, y: T): int =
  if x < y: -1 elif x == y: 0 else: 1
proc sAppUser(x: int): bool =
  if appG(x, 3, myCmp[int]): symexTarget("hit")
  result = true
proc sAppUserEq(x: int): bool =
  if appG(x, 3, myCmp[int]) and x < 3: symexTarget("hit")
  result = true
proc sAppTwo(x: int): bool =
  # two instances of one generic, as values, in one run
  if appG(x, 3, myCmp[int]) and appG('b', 'a', myCmp[char]):
    symexTarget("hit")
  result = true
proc sAppSys(x: int): bool =
  if appG(x, 3, system.cmp[int]): symexTarget("hit")
  result = true

suite "PRC-GENVAR":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 527

  test "a var T formal binds T at the pointee (user generic)":
    let r = pinFind(sVarBump, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
    check r.witness[0] == 7

  test "parseHex(s, var int) no longer declines on its instantiation":
    # `T` binds at `int` and meets `SomeInteger`. The call then declines
    # because the stdlib table has no row for `parseHex` (W-36b).
    let r = symexFind(sParseHex, tLabel("hit"))
    check r.status == sxUnknown
    check not r.errors.named(weInternalWalkerFault)
    check r.errors.named(feUnadmitted)
    check "stdlib:parseutils.parseHex" in show(r.errors)

  test "a Natural for T: SomeInteger":
    let r = pinFind(sNatural, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.witness[0] > 3

  test "a range type for T: SomeInteger":
    let r = pinFind(sRange, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.witness[0] in 4 .. 9
    let i = pinFind(sInlineRange, tLabel("hit"))
    checkpoint show(i.errors)
    check i.status == sxSat

  test "a distinct int is not a SomeInteger natively":
    check not compiles(gt3(MyD(1)))


  test "a user generic instance as a proc value binds and walks":
    let r = pinFind(sAppUser, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.witness[0] > 3
    let u = pinFind(sAppUserEq, tLabel("hit"))
    checkpoint show(u.errors)
    check u.status == sxUnsat

  test "two instances of one generic as values do not share a closure":
    let r = pinFind(sAppTwo, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.witness[0] > 3

  test "system.cmp[int] as a value declines for its missing row, not its param":
    let r = symexFind(sAppSys, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(feUnadmitted)
    check "stdlib:system.cmp" in show(r.errors)
    check not r.errors.named(feUnsupportedParamType)

  test "sort / sorted with system.cmp[int]: the reported kind is the callee's":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(sSortCmp, c, feUnsupportedOp, needle = render(c))
    let r = symexFind(sSortedCmp, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.named(feUnadmitted)
    check "stdlib:algorithm.sorted" in show(r.errors)
    check not r.errors.named(feUnsupportedParamType)

  test "an alias of an integer type is that type":
    for r in [pinFind(sByte, tLabel("hit")), pinFind(sCint, tLabel("hit")),
              pinFind(sAlias, tLabel("hit"))]:
      checkpoint show(r.errors)
      check r.status == sxSat

  test "a range over an enum or a float conforms to its concept":
    let e = pinFind(sEnumRange, tLabel("hit"))
    checkpoint show(e.errors)
    check e.status == sxSat
    check e.witness[0] == 1
    # `SomeOrdinal` has no `char` (lib/system/basic_types.nim), nor a range of
    # one: not a program Nim compiles, so not a walk.
    check not compiles(isOne('a'))
    check not compiles(isOne(Letter('a')))
    let f = pinFind(sFloatRange, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status == sxSat
    let n = pinFind(sNumber, tLabel("hit"))
    checkpoint show(n.errors)
    check n.status == sxSat
