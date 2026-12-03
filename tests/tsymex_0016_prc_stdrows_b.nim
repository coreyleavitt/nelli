## RFC-0016 PRC-STDROWS (W-36b), part b: the stdlib rows. `parseutils.parseHex`,
## `system.cmp[T]` (called, and as a proc value), `algorithm.sort` and
## `sorted` (exact at a concrete length, a named decline at a symbolic one),
## `strutils.align` and `alignLeft` are walked by their compiler bodies;
## `system.cmp` on strings declines by name; `strutils.formatFloat` is exact
## since W-36f (it declined at `snprintf`).
## Every definite verdict is pinned against the compiled program's own run.
import std/[unittest, strutils, algorithm, parseutils]
import nelli
import nelli/symex
from nelli/smt/errorkind import UbKind
import ./s8cu_helpers

proc hex1(c: char) =
  var v: int
  if parseHex("1" & c, v) == 2 and v == 0x1f: symexTarget("hit")
proc hex1d(c: char) =
  var v: int
  if parseHex("1" & c, v) == 2 and v == 0x1f and c != 'f' and c != 'F':
    symexTarget("hit")
proc hex2(n: int) =
  var v: int
  if parseHex("0x1F", v) == 4 and v == 31 and n == 1: symexTarget("hit")
proc hex3(n: int) =
  var v: int
  if parseHex("#a_b", v) == 4 and v == 0xab and n == 1: symexTarget("hit")
proc hex4(n: int) =
  var v = 7
  if parseHex("xyz", v) == 0 and v == 7 and n == 1: symexTarget("hit")
proc hex5(n: int) =
  var v: int8
  if parseHex("1ff", v) == 3 and v == -1 and n == 1: symexTarget("hit")

proc cmpI(a, b: int) =
  if cmp(a, b) == 1 and a < 3: symexTarget("hit")
proc cmpId(a, b: int) =
  if cmp(a, b) == 1 and a < b: symexTarget("hit")
proc cmpC(a, b: char) =
  if cmp(a, b) == -1 and a == 'q': symexTarget("hit")
proc cmpF(a: float) =
  if cmp(a, 1.0) == 0: symexTarget("hit")
proc cmpS(a, b: string) =
  if cmp(a, b) == -1: symexTarget("hit")
proc cmpSd(a, b: string) =
  # the strings fixed first: the prefix path alone (W-36e)
  if a == "ab" and b == "abc" and cmp(a, b) != -1: symexTarget("hit")
proc cmpSx(a, b: string) =
  # past a differing byte: `memcmp`'s magnitude
  if cmp(a, b) == -1 and a == "a" and b == "b": symexTarget("hit")
proc appG[T](a, b: T; c: proc (x, y: T): int): bool = c(a, b) > 0
proc myCmp[T](x, y: T): int =
  if x < y: -1 elif x == y: 0 else: 1
proc valI(x: int) =
  if appG(x, 3, system.cmp[int]) and x < 5: symexTarget("hit")
proc valS(n: int) =
  if appG("a", "b", myCmp[string]) and n == 1: symexTarget("hit")

proc valS2(n: int) =
  if appG("b", "a", myCmp[string]) and n == 1: symexTarget("hit")

proc sortC(n: int) =
  var s = @[3, 1, 2]
  s.sort()
  if s == @[1, 2, 3] and n == 1: symexTarget("hit")
proc sortSym(a, b, c: int) =
  var s = @[a, b, c]
  s.sort()
  if s[0] == 1 and s[2] == 9: symexTarget("hit")
proc sortSymD(a, b, c: int) =
  var s = @[a, b, c]
  s.sort()
  if s[0] > s[1]: symexTarget("hit")
proc sortDesc(a, b, c: int) =
  var s = @[a, b, c]
  s.sort(system.cmp[int], Descending)
  if s[0] == 9 and s[1] == 5 and s[2] == 1: symexTarget("hit")
proc sortDescD(a, b, c: int) =
  var s = @[a, b, c]
  s.sort(system.cmp[int], Descending)
  if s[0] < s[1]: symexTarget("hit")
proc mulOrd(x: int) =
  if x * Descending == -5 and x * Ascending == 5: symexTarget("hit")
proc mulOrdD(x: int) =
  if x * Descending == -5 and x != 5: symexTarget("hit")
proc sortedDesc(a, b, c: int) =
  let s = sorted(@[a, b, c], system.cmp[int], Descending)
  if s[0] == 9 and s[2] == 1: symexTarget("hit")
proc sortedDescD(a, b, c: int) =
  let s = sorted(@[a, b, c], system.cmp[int], Descending)
  if s[0] < s[2]: symexTarget("hit")
proc sortedLen(s: seq[int]) =
  # W-36i: `sorted(s)` by `cmp` is modelled at any length (W-36j: and by a
  # `mod`/`div` key); any other comparator is walked and meets the unwind
  # bound (`abs` is a key the model does not admit, W-36k)
  let t = sorted(s, proc (x, y: int): int = cmp(abs(x), abs(y)))
  if t.len > 1 and t[0] > t[1]: symexTarget("hit")

proc al1(n: int) =
  if align("ab", 4) == "  ab" and n == 1: symexTarget("hit")
proc al2(c: char) =
  if align("ab", 4, c) == "zzab": symexTarget("hit")
proc al2d(c: char) =
  if align("ab", 4, c) == "zzab" and c != 'z': symexTarget("hit")
proc al3(n: int) =
  if align("abcd", 2) == "abcd" and n == 1: symexTarget("hit")
proc al4(n: int) =
  if alignLeft("ab", 4) == "ab  " and n == 1: symexTarget("hit")
proc al5(c: char) =
  if alignLeft("ab", 4, c) == "ab--" and c != '-': symexTarget("hit")
proc al6(c: char) =
  if alignLeft("ab", 4, c) == "ab--": symexTarget("hit")
proc al7(n: int) =
  if alignLeft("", 3, '.') == "..." and n == 1: symexTarget("hit")
proc al8(n: int) =
  if align("", 0) == "" and n == 1: symexTarget("hit")

proc ff1(n: int) =
  if formatFloat(1.5, ffDecimal, 2) == "1.50" and n == 1: symexTarget("hit")

let dom = sampled([0, 1, 2])
let idom = sampled([low(int), -1, 0, 1, 2, 3, 4, 5, 9, high(int)])

suite "PRC-STDROWS b: parseHex, cmp, sort, sorted, align, alignLeft":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 532

  test "parseutils.parseHex":
    let c = cellKey(axStdlibBody, "parseutils.parseHex")
    check pinExact(hex2, c, domain = dom).status == sxSat
    check pinExact(hex3, c, domain = dom).status == sxSat
    check pinExact(hex4, c, domain = dom).status == sxSat
    check pinExact(hex5, c, domain = dom).status == sxSat
    check pinFind(hex1, tLabel("hit")).status == sxSat
    check pinFind(hex1d, tLabel("hit")).status == sxUnsat

  test "system.cmp[T], called":
    let c = cellKey(axStdlibBody, "system.cmp")
    check pinExact(cmpI, c, domain = idom).status == sxSat
    check pinExact(cmpId, c, domain = idom).status == sxUnsat
    check pinFind(cmpC, tLabel("hit")).status == sxSat

  test "system.cmp[int] as a proc value":
    let c = cellKey(axStdlibBody, "system.cmp")
    check pinExact(valI, c, domain = idom).status == sxSat

  test "system.cmp on strings, its value used past a differing byte, declines: the magnitude is memcmp's":
    let c = cellKey(axStdlibBody, "system.cmp/string")
    pinDecline(cmpSx, c, feUnsupportedOp, needle = render(c))

  test "system.cmp on strings, its value used on the prefix path, is exact (W-36e)":
    # W-36e: `memcmp` over the shorter length is 0 exactly where the shorter
    # string is a prefix of the longer, and the value there is
    # `a.len - b.len` (strmantle.nim `cmpStrings`); the witness is on that
    # path and replays natively, and the twin reaches no other path
    check cmp("ab", "abc") == -1
    check pinFind(cmpS, tLabel("hit")).status == sxSat
    check pinFind(cmpSd, tLabel("hit")).status == sxUnsat

  test "a string argument to a closure call is exact (W-36c)":
    # RFC-0005 S8bh declined it; the declined shape decides now, and is
    # pinned against the compiled run.
    check pinFind(valS, tLabel("hit")).status == sxUnsat
    check pinFind(valS2, tLabel("hit")).status == sxSat

  test "algorithm.sort, concrete length":
    let c = cellKey(axStdlibBody, "algorithm.sort")
    check pinExact(sortC, c, domain = dom).status == sxSat
    check pinFind(sortSym, tLabel("hit")).status == sxSat
    check pinFind(sortDesc, tLabel("hit")).status == sxSat
    check pinFind(sortDescD, tLabel("hit")).status == sxUnsat

  test "algorithm.* flips the sign of a comparator's result":
    let c = cellKey(axStdlibBody, "algorithm.*")
    check pinExact(mulOrd, c, domain = idom).status == sxSat
    check pinExact(mulOrdD, c, domain = idom).status == sxRaised

  test "algorithm.sorted, concrete length":
    check pinFind(sortedDesc, tLabel("hit")).status == sxSat

  test "a symbolic length declines at the loop unwind (HRV-105)":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    pinDecline(sortedLen, c, beBudgetExhausted, needle = "maxLoopUnwind")

  test "strutils.align":
    let c = cellKey(axStdlibBody, "strutils.align")
    check pinExact(al1, c, domain = dom).status == sxSat
    check pinExact(al3, c, domain = dom).status == sxSat
    check pinExact(al8, c, domain = dom).status == sxSat
    check pinFind(al2, tLabel("hit")).status == sxSat
    check pinFind(al2d, tLabel("hit")).status == sxUnsat

  test "strutils.alignLeft, through the slice assignment":
    let c = cellKey(axStdlibBody, "strutils.alignLeft")
    check pinExact(al4, c, domain = dom).status == sxSat
    check pinExact(al7, c, domain = dom).status == sxSat
    check pinFind(al6, tLabel("hit")).status == sxSat
    check pinFind(al5, tLabel("hit")).status == sxUnsat

  test "strutils.formatFloat (W-36f: lowered by name, exact)":
    check pinFind(ff1, tLabel("hit")).status == sxSat
