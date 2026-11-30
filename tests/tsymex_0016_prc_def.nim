## RFC-0016 PRC-DEF (W-36). A formal declared by its default alone
## (`pad = 'x'`, `order = SortOrder.Ascending`) has an empty type slot in the
## routine's formal list; the walker declined every call of such a routine
## (`formalsReadable`, "formals cannot be read"). The formal's symbol carries
## its type (`formalDefaultType`), so the call binds and the default fills.
##
## Before (walker 519), every shape below declined `feUnsupportedOp`
## ("routine `f1`, whose formals cannot be read ... typed by its default").
## After (522): the user shapes are exact and pinned natively; the stdlib
## calls the row names keep a decline whose reason is no longer the formal.
import std/[unittest, strutils, algorithm, options, parseutils]
import nelli
import nelli/symex
import ./s8cu_helpers

type Dir = enum Up, Down

proc padOk(x: int, pad = 'x'): bool = pad == 'x' and x > 3
proc intPlus(x: int, k = 5): int = x + k
proc natPlus(x: int, n = 3.Natural): int = x - n.int
proc dirOk(x: int, d = Up): bool = d == Up and x == 2
proc strLen(x: int, s = "ab"): bool = s.len == x
proc mixed(x: int, a = 1; b = 'c', c: int = 9): int =
  x + a + (if b == 'c': 100 else: 0) + c

proc userDefault(x: int): bool =
  if padOk(x): symexTarget("hit")
  result = true
proc userExplicit(x: int): bool =
  if padOk(x, 'y'): symexTarget("hit")
  result = true
proc userBoth(x: int): bool =
  if padOk(x, 'x') and padOk(x): symexTarget("hit")
  result = true
proc userIntDefault(x: int): bool =
  if intPlus(x) == 9: symexTarget("hit")
  result = true
proc userIntOverride(x: int): bool =
  if intPlus(x, 1) == 9: symexTarget("hit")
  result = true
proc userNatDefault(x: int): bool =
  if natPlus(x) == 4: symexTarget("hit")
  result = true
proc userEnumDefault(x: int): bool =
  if dirOk(x): symexTarget("hit")
  result = true
proc userEnumOverride(x: int): bool =
  if dirOk(x, Down): symexTarget("hit")
  result = true
proc userStrDefault(x: int): bool =
  if strLen(x): symexTarget("hit")
  result = true
proc userMixed(x: int): bool =
  if mixed(x) == 120: symexTarget("hit")
  result = true
proc userMixedNamed(x: int): bool =
  if mixed(x, b = 'd') == 20: symexTarget("hit")
  result = true

proc sAlign(n: int) =
  if align("ab", 4).len == 4 and n == 1: symexTarget("hit")
proc sAlignPad(n: int) =
  if align("ab", 4, '0') == "00ab" and n == 1: symexTarget("hit")
proc sAlignLeft(n: int) =
  if alignLeft("ab", 4) == "ab  " and n == 1: symexTarget("hit")
proc sFormatFloat(n: int): bool =
  if formatFloat(1.5, ffDecimal, 2) == "1.50" and n == 1: symexTarget("hit")
  result = true
proc sFormatFloatDef(n: int): bool =
  if formatFloat(1.5).len > 0 and n == 1: symexTarget("hit")
  result = true
proc sParseHex(n: int) =
  var v: int
  if parseHex("ff", v) == 2 and v == 255 and n == 1: symexTarget("hit")
proc sSortAsc(n: int) =
  var s = @[3, 1, 2]
  s.sort()
  if s[0] == 1 and n == 1: symexTarget("hit")
proc sSortDesc(n: int) =
  var s = @[3, 1, 2]
  s.sort(system.cmp[int], Descending)
  if s[0] == 3 and n == 1: symexTarget("hit")
proc sSortedAsc(n: int) =
  let s = sorted(@[3, 1, 2])
  if s[0] == 1 and n == 1: symexTarget("hit")
proc sSortedAscD(n: int) =
  let s = sorted(@[3, 1, 2])
  if s[0] != 1 and n == 1: symexTarget("hit")
proc sSortedDesc(n: int) =
  let s = sorted(@[3, 1, 2], system.cmp[int], Descending)
  if s[0] == 3 and n == 1: symexTarget("hit")

suite "PRC-DEF: formals typed by a default":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 522

  test "a defaulted char formal, called without it: sat, exact":
    let r = pinFind(userDefault, tLabel("hit"))
    check r.status == sxSat
    check r.trusted
    check r.witness[0] > 3

  test "the same formal overridden: unsat, exact":
    let r = pinFind(userExplicit, tLabel("hit"))
    check r.status == sxUnsat
    check r.trusted

  test "default and explicit in one body: sat":
    let r = pinFind(userBoth, tLabel("hit"))
    check r.status == sxSat
    check r.trusted

  test "a defaulted int formal":
    let r = pinFind(userIntDefault, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == 4
    let o = pinFind(userIntOverride, tLabel("hit"))
    check o.status == sxSat
    check o.witness[0] == 8

  test "a defaulted Natural formal keeps its declared type":
    let r = pinFind(userNatDefault, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == 7

  test "a defaulted enum formal":
    let r = pinFind(userEnumDefault, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == 2
    let o = pinFind(userEnumOverride, tLabel("hit"))
    check o.status == sxUnsat

  test "a defaulted string formal":
    let r = pinFind(userStrDefault, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == 2

  test "several defaults, positional and named":
    let r = pinFind(userMixed, tLabel("hit"))
    check r.status == sxSat
    check r.witness[0] == 10
    let n = pinFind(userMixedNamed, tLabel("hit"))
    check n.status == sxSat
    check n.witness[0] == 10

suite "PRC-DEF: the named stdlib calls (W-36b, PRC-STDROWS)":
  # Each declined for a reason that was not the formal (`feUnadmitted`, no
  # stdlib-axis row). PRC-STDROWS gives them rows: exact, but `formatFloat`.
  let dom = sampled([0, 1, 2])
  test "strutils.align":
    let c = cellKey(axStdlibBody, "strutils.align")
    check pinExact(sAlign, c, domain = dom).status == sxSat
    check pinExact(sAlignPad, c, domain = dom).status == sxSat
  test "strutils.alignLeft":
    let c = cellKey(axStdlibBody, "strutils.alignLeft")
    check pinExact(sAlignLeft, c, domain = dom).status == sxSat
  test "strutils.formatFloat declines at the C library's snprintf":
    let c = cellKey(axStdlibBody, "strutils.formatFloat")
    pinDecline(sFormatFloat, c, feOpaqueCallUnmodelled, needle = render(c))
    pinDecline(sFormatFloatDef, c, feOpaqueCallUnmodelled, needle = render(c))
  test "parseutils.parseHex":
    let c = cellKey(axStdlibBody, "parseutils.parseHex")
    check pinExact(sParseHex, c, domain = dom).status == sxSat
  test "algorithm.sort":
    let c = cellKey(axStdlibBody, "algorithm.sort")
    check pinExact(sSortAsc, c, domain = dom).status == sxSat
    check pinExact(sSortDesc, c, domain = dom).status == sxSat
  test "algorithm.sorted":
    let c = cellKey(axStdlibBody, "algorithm.sorted")
    # the default comparator declined here (`mergeAlt` by value, past the
    # call depth) until W-36c's `sorted` row made it exact
    # (`tsymex_0016_w36c_stdrows` sd1/sd1d pin the same shape); the sort
    # is deterministic, so the twin's target is unreachable natively:
    check sorted(@[3, 1, 2])[0] == 1
    check pinExact(sSortedAsc, c, domain = dom).status == sxSat
    check pinFind(sSortedAscD, tLabel("hit")).status == sxUnsat
    check pinExact(sSortedDesc, c, domain = dom).status == sxSat
