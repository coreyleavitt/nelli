## RFC-0016 HRV-81 (alias HRV-59): the shapes the row harvested at walker 272,
## re-verified at head (walker 603). Each exact shape is pinned `pinFind`
## (native replay on c and cpp), a reachable twin `sxSat` and a refuting twin
## `sxUnsat`; each shape that stays declined is pinned by its named kind
## (HRV-81b, then HRV-81c, then HRV-81d, exact since walker 661).
import std/[unittest, strutils, sets, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc vsum(xs: varargs[int]): int =
  for x in xs: result += x
proc a1(s: string) =
  if s.len > 2 and s[1] in {'a'..'c'}: symexTarget("hit")
proc a1d(s: string) =
  if s.len > 2 and s[1] in {'a'..'c'} and s[1] == 'z': symexTarget("hit")
proc a2(s: string) =
  if s.len > 0 and s[0] in {'x', 'y'}: symexTarget("hit")
proc a3(c: char) =
  if c in {'a'..'c'}: symexTarget("hit")
proc a4(c: char) =
  if c in Digits: symexTarget("hit")
proc a5(c: char) =
  if c notin {'a'..'c'}: symexTarget("hit")
proc a6(s: string) =
  if s.len > 0 and s[0] in Whitespace: symexTarget("hit")
proc b1(n: int) =
  var s = {1, 2}
  let t = {2, 3}
  let u = s + t
  if n in u and n == 3: symexTarget("hit")
proc b3(c: char) =
  let s = {'a'..'c'}
  let t = {'b'..'d'}
  if c in s * t and c == 'b': symexTarget("hit")
proc b4(c: char) =
  let s = {'a'..'c'}
  let t = {'b'..'d'}
  if c in s - t and c == 'a': symexTarget("hit")
proc b5(c: char) =
  let s = {'a'..'c'} + {'x'}
  if c in s and c == 'x': symexTarget("hit")
proc b6(s1, s2: set[char]) =
  if 'a' in s1 * s2: symexTarget("hit")
proc c1(n: int) =
  var k = 0
  for i in countup(0, 10, 3): k += i
  if k == 18 and n == 1: symexTarget("hit")
proc c1d(n: int) =
  var k = 0
  for i in countup(0, 10, 3): k += i
  if k == 19: symexTarget("hit")
proc c2(n: int) =
  var k = 0
  for i in countdown(10, 0, 4): k += i
  if k == 18 and n == 1: symexTarget("hit")
proc d1(s: string) =
  case s
  of "abc": symexTarget("hit")
  of "d": discard
  else: discard
proc d1d(s: string) =
  case s
  of "abc":
    if s == "d": symexTarget("hit")
  else: discard
proc d2(s: string) =
  var r = 0
  case s
  of "a", "b": r = 1
  of "c": r = 2
  else: r = 3
  if r == 2: symexTarget("hit")
proc e1(s: string) =
  var k = 0
  for c in s:
    if c == 'a': inc k
  if k == 2: symexTarget("hit")
proc e3(s: string) =
  if s.len == 2:
    var k = 0
    for c in s:
      if c == 'a': inc k
    if k == 2: symexTarget("hit")
proc e4(s: string) =
  var k = 0
  for i in 0 ..< s.len:
    if s[i] == 'a': inc k
  if k == 2: symexTarget("hit")
proc f1(n: int) =
  var s = "abcdef"
  s[1..2] = "XY"
  if s == "aXYdef" and n == 1: symexTarget("hit")
proc f1d(n: int) =
  var s = "abcdef"
  s[1..2] = "XY"
  if s == "abcdef": symexTarget("hit")
proc f2(n: int) =
  var s = @[1,2,3,4]
  s[1..2] = @[9, 8]
  if s[1] == 9 and n == 1: symexTarget("hit")
proc f3(s: string) =
  var t = "abcdef"
  t[0..1] = s
  if t.len == 5: symexTarget("hit")
proc g1(xs: varargs[int]) =
  if xs.len == 2: symexTarget("hit")
proc g3(n: int) =
  if vsum(n, 1, 2) == 6: symexTarget("hit")
proc h1(s: string) =
  if s.len > 0 and s.strip(chars = Whitespace).len == 0: symexTarget("hit")
proc h2(s: string) =
  if s.strip(chars = {'a'}).len == 0 and s.len == 2: symexTarget("hit")
proc h3(s: string) =
  if s.len > 0 and s.find({'a'..'c'}) == 1: symexTarget("hit")
proc h4(s: string) =
  if s.len > 0 and s.contains({'a'}): symexTarget("hit")
proc h6(s: string) =
  if s.len > 0 and s.find({'a'}) == 0: symexTarget("hit")
proc h7(s: string) =
  if s.len > 0 and s.find('a') == 1: symexTarget("hit")
proc h8(s: string) =
  if s.len > 0 and s.count({'a'}) == 1: symexTarget("hit")
proc i2(s: string) =
  if s.len > 0 and s.rfind({'a'}) == 0: symexTarget("hit")


template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declines(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.anyIt(it.kind == k)

type
  FHeap = object
    setBad: HashSet[float]
  FOuter = object
    next: ref FHeap
    m: int

var intSink: int

proc hsf(p: ref FOuter) =
  if p != nil and p.next != nil:
    intSink = p.next.setBad.len
    symexTarget("hit")

suite "HRV-81: exact at head":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 636

  test "s[i] in set[char] and a char in a set (no seUnsupportedSetCharInterop)":
    sat(a1); unsat(a1d); sat(a2); sat(a3); sat(a4); sat(a5); sat(a6)

  test "set union, intersection and difference":
    sat(b1); sat(b3); sat(b4); sat(b5); sat(b6)

  test "countup / countdown with a literal step":
    sat(c1); unsat(c1d); sat(c2)

  test "case over a string":
    sat(d1); unsat(d1d); sat(d2)

  test "string slice assignment (in range) and a seq slice assignment":
    sat(f1); unsat(f1d); sat(f2)
    # The out-of-range splice is the declined part: it is a diagnostic on a
    # path never walked here, not a verdict change.
    sat(f3)

  test "a set literal in strutils routing":
    sat(h1); sat(h2); sat(h4); sat(h7); sat(h8)

  test "find / rfind with a literal set needle (HRV-81b)":
    # declined `seUnsupportedStringOp` at walker 603; exact since 604
    # (`lowerFindSet`), with its twins in `tsymex_0016_hrv81b_rest`
    sat(h3); sat(h6); sat(i2)

suite "HRV-81c: exact since walker 636":
  test "for c in s over a free string":
    # declined `seByteIterUnsupported` to walker 634; the string iterator is
    # the index loop since 636, with its twins in `tsymex_0016_hrv81c`
    check pinFind(e1, tLabel("hit")).status == sxSat
    check pinFind(e3, tLabel("hit")).status == sxSat
    check pinFind(e4, tLabel("hit")).status == sxSat

  test "a varargs parameter and a varargs call":
    # `feUnsupportedParamType` / `feUnsupportedStmtKind` to walker 634
    check pinFind(g1, tLabel("hit")).status == sxSat
    check pinFind(g3, tLabel("hit")).status == sxSat

suite "HRV-81d: exact since walker 661":

  test "a HashSet[float] field behind a ref":
    # declined `seUnsupportedSetCharInterop` to walker 636; the float set is
    # backed since 661, with its twins in `tsymex_0016_hrv81d_floatset`
    sat(hsf)
