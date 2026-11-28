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

proc sAlign(n: int): bool =
  if align("ab", 4).len == 4 and n == 1: symexTarget("hit")
  result = true
proc sAlignPad(n: int): bool =
  if align("ab", 4, '0') == "00ab" and n == 1: symexTarget("hit")
  result = true
proc sAlignLeft(n: int): bool =
  if alignLeft("ab", 4) == "ab  " and n == 1: symexTarget("hit")
  result = true
proc sFormatFloat(n: int): bool =
  if formatFloat(1.5, ffDecimal, 2) == "1.50" and n == 1: symexTarget("hit")
  result = true
proc sFormatFloatDef(n: int): bool =
  if formatFloat(1.5).len > 0 and n == 1: symexTarget("hit")
  result = true
proc sParseHex(n: int): bool =
  var v: int
  if parseHex("ff", v) == 2 and v == 255 and n == 1: symexTarget("hit")
  result = true
proc sSortAsc(n: int): bool =
  var s = @[3, 1, 2]
  s.sort()
  if s[0] == 1 and n == 1: symexTarget("hit")
  result = true
proc sSortDesc(n: int): bool =
  var s = @[3, 1, 2]
  s.sort(system.cmp[int], Descending)
  if s[0] == 3 and n == 1: symexTarget("hit")
  result = true
proc sSortedAsc(n: int): bool =
  let s = sorted(@[3, 1, 2])
  if s[0] == 1 and n == 1: symexTarget("hit")
  result = true
proc sSortedDesc(n: int): bool =
  let s = sorted(@[3, 1, 2], system.cmp[int], Descending)
  if s[0] == 3 and n == 1: symexTarget("hit")
  result = true

proc declinedBy[T](r: SymexResult[T]; kind: SymexErrorKind; needle: string): bool =
  ## `r` is an untrusted decline, `kind` was recorded with `needle` in its
  ## message, and no error is the old unreadable-formal decline.
  if r.status != sxUnknown or r.trusted: return false
  var hit = false
  for e in r.errors:
    if "formals cannot be read" in e.msg: return false
    if e.kind == kind and needle in e.msg: hit = true
  hit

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

suite "PRC-DEF: the named stdlib calls decline for a reason that is not the formal":
  # `align`, `alignLeft`, `formatFloat`, `sorted`: the stdlib axis has no row
  # (absent is a decline, feUnadmitted). Modelling each is its own work: W-36b.
  test "strutils.align":
    check declinedBy(symexFind(sAlign, tLabel("hit")), feUnadmitted,
                     "stdlib:strutils.align")
    check declinedBy(symexFind(sAlignPad, tLabel("hit")), feUnadmitted,
                     "stdlib:strutils.align")
  test "strutils.alignLeft":
    check declinedBy(symexFind(sAlignLeft, tLabel("hit")), feUnadmitted,
                     "stdlib:strutils.alignLeft")
  test "strutils.formatFloat":
    check declinedBy(symexFind(sFormatFloat, tLabel("hit")), feUnadmitted,
                     "stdlib:strutils.formatFloat")
    check declinedBy(symexFind(sFormatFloatDef, tLabel("hit")), feUnadmitted,
                     "stdlib:strutils.formatFloat")
  test "parseutils.parseHex: `T` binds at int (PRC-GENVAR); the call has no stdlib row":
    check declinedBy(symexFind(sParseHex, tLabel("hit")), feUnadmitted,
                     "stdlib:parseutils.parseHex")
  test "algorithm.sort: the never facet, by the call (callDeclines)":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(sSortAsc, c, feUnsupportedOp, needle = render(c))
    pinDecline(sSortDesc, c, feUnsupportedOp, needle = render(c))
  test "algorithm.sorted":
    check declinedBy(symexFind(sSortedAsc, tLabel("hit")), feUnadmitted,
                     "stdlib:algorithm.sorted")
    check declinedBy(symexFind(sSortedDesc, tLabel("hit")), feUnadmitted,
                     "stdlib:algorithm.sorted")
