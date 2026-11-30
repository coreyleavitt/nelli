## RFC-0016 HRV-81c: the remainder of HRV-81b.
## (1) `for c in s` / `for i, c in s` over a string is system's byte iterator,
##     the index loop over the length read once with the seq iterator's
##     length assert; it declined `seByteIterUnsupported`.
## (2) a `varargs[T]` parameter is the `seq[T]` an `openArray[T]` is held as,
##     and a call's argument list is the array it builds; a parameter was
##     `feUnsupportedParamType`, a call `feUnsupportedStmtKind`.
## Each exact shape is `pinFind` (native replay on c and cpp), with a
## reachable twin and a refuting twin.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

# (1) for c in s
proc it1(s: string) =
  var k = 0
  for c in s:
    if c == 'a': inc k
  if k == 2: symexTarget("hit")
proc it1d(s: string) =
  # a refutation over every length is the unbounded loop: bound it
  if s.len <= 3:
    var k = 0
    for c in s:
      if c == 'a': inc k
    if k == 2 and s.len < 2: symexTarget("hit")
proc it1u(s: string) =
  # unbounded: the refutation is past the loop budget, never a false sxUnsat
  var k = 0
  for c in s:
    if c == 'a': inc k
  if k == 2 and s.len < 2: symexTarget("hit")
proc it2(s: string) =
  if s.len == 2:
    var k = 0
    for c in items(s):
      if c == 'a': inc k
    if k == 2: symexTarget("hit")
proc it2d(s: string) =
  if s.len == 2:
    var k = 0
    for c in s:
      if c == 'a': inc k
    if k == 2 and s[1] != 'a': symexTarget("hit")
proc ip1(s: string) =
  for i, c in s:
    if c == 'b' and i == 2: symexTarget("hit")
proc ip1d(s: string) =
  if s.len <= 4:
    for i, c in s:
      if c == 'b' and i == 2 and s[2] != 'b': symexTarget("hit")
proc im1(s: string) =
  # the body's write is read by a later step (`a[i]` re-reads `t`)
  if s.len == 2:
    var t = s
    var last = ' '
    for c in t:
      t[1] = 'z'
      last = c
    if last == 'z': symexTarget("hit")
proc im1d(s: string) =
  if s.len == 2:
    var t = s
    var last = ' '
    for c in t:
      t[1] = 'z'
      last = c
    if last != 'z': symexTarget("hit")
proc ic1(s: string) =
  # a computed string is evaluated once
  var k = 0
  for c in s & "a":
    if c == 'a': inc k
  if k == 1 and s.len == 1: symexTarget("hit")
proc ic1d(s: string) =
  if s.len <= 3:
    var k = 0
    for c in s & "a":
      if c == 'a': inc k
    if k == 0: symexTarget("hit")
proc ia1(s: string) =
  # the body grows the string: the iterator's assert raises
  if s.len == 1:
    var t = s
    for c in t: t.add c
    symexTarget("hit")
proc ib1(s: string) =
  if s.len == 9:
    var k = 0
    for c in s:
      if c == 'a': inc k
    if k == 9: symexTarget("hit")

# (2) varargs
proc vsum(xs: varargs[int]): int =
  for x in xs: result += x
proc vlen(xs: varargs[string, `$`]): int = xs.len
proc vg1(xs: varargs[int]) =
  if xs.len == 2 and xs[0] > xs[1]: symexTarget("hit")
proc vg1d(xs: varargs[int]) =
  if xs.len == 2 and xs[0] > xs[1] and xs[1] > xs[0]: symexTarget("hit")
proc vc1(n: int) =
  if vsum(n, 1, 2) == 6: symexTarget("hit")
proc vc1d(n: int) =
  # bounded: `vsum` overflows natively near high(int) (`sxRaised` otherwise)
  if n in -100 .. 100 and vsum(n, 1, 2) == 6 and n != 3: symexTarget("hit")
proc vc1o(n: int) =
  if vsum(n, 1, 2) == 6 and n != 3: symexTarget("hit")
proc vc2(n: int) =
  if vsum(@[n, n]) == 4: symexTarget("hit")
proc vc2d(n: int) =
  if n in -100 .. 100 and vsum(@[n, n]) == 3: symexTarget("hit")
proc vc3(n: int) =
  if vsum() == 0 and n == 1: symexTarget("hit")
proc vc3d(n: int) =
  if vsum() == 1: symexTarget("hit")
proc vc4(n: int) =
  if vsum(n) == 7: symexTarget("hit")
proc vc5(n: int) =
  if vlen(n, 2) == 2 and n == 1: symexTarget("hit")
proc vc5d(n: int) =
  if vlen(n, 2) == 1: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81c: for c in s over a string":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 659
  test "seByteIterUnsupported left SymexErrorKind (its only producer is gone)":
    check not declared(seByteIterUnsupported)
    for k in SymexErrorKind: check $k != "seByteIterUnsupported"
  test "items over a free string":
    sat(it1); unsat(it1d); sat(it2); unsat(it2d)
    let r = pinFind(it1u, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.anyIt(it.kind == beBudgetExhausted)
  test "pairs over a free string":
    sat(ip1); unsat(ip1d)
  test "a write in the body is read by a later step":
    sat(im1); unsat(im1d)
  test "a computed string is evaluated once":
    sat(ic1); unsat(ic1d)
  test "a body that grows the string raises the iterator's assert":
    check native(ia1("a")) == "AssertionDefect"
    let r = pinFind(ia1, tLabel("hit"))
    check r.status in {sxUnsat, sxRaised}
    check pinFind(ia1, tRaisedExn("AssertionDefect")).status == sxRaised
  test "past the loop budget is the budget, as the index loop":
    let r = pinFind(ib1, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.anyIt(it.kind == beBudgetExhausted)

suite "HRV-81c: varargs":
  test "a varargs parameter":
    sat(vg1); unsat(vg1d)
  test "a call: the argument list, a seq, none, one":
    sat(vc1); unsat(vc1d); sat(vc2); unsat(vc2d); sat(vc3); unsat(vc3d)
    sat(vc4)
    # the unbounded twin: the sum's overflow is the reachable raise
    check native(vc1o(high(int) - 2)) == "OverflowDefect"
    check pinFind(vc1o, tLabel("hit")).status == sxRaised
  test "a converting varargs[string, `$`]":
    sat(vc5); unsat(vc5d)
