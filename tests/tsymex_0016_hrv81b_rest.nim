## RFC-0016 HRV-81b: `find` / `rfind` with a literal `set[char]` needle
## (`find:set:` / `rfind:set:`, `lowerFindSet`), and the shapes of the row
## pinned as they stand: `set[T]` membership of a constant-folded set versus
## a set value (the HRV-81 `sxRaised` question), `countdown` with no step.
## Each exact shape is `pinFind` (native replay on c and cpp), with a
## reachable twin and a refuting twin.
import std/[unittest, strutils, sets, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

# find / rfind with a literal set
proc fs1(s: string) =
  if s.len > 0 and s.find({'a'..'c'}) == 1: symexTarget("hit")
proc fs1d(s: string) =
  if s.len > 0 and s.find({'a'..'c'}) == 1 and s[0] in {'a'..'c'}:
    symexTarget("hit")
proc fs2(s: string) =
  if s.find({'a', 'x'}) == -1 and s.len == 2: symexTarget("hit")
proc fs2d(s: string) =
  if s.find({'a', 'x'}) == -1 and s.len > 0 and s[0] == 'x':
    symexTarget("hit")
proc fs3(s: string) =
  if s.find({'a'}, 2) == 3: symexTarget("hit")
proc fs3d(s: string) =
  if s.find({'a'}, 2) == 1: symexTarget("hit")
proc fs3e(s: string) =
  if s.find({'a'}, 2) == 3 and s.len > 3 and s[2] == 'b': symexTarget("hit")
proc rs1(s: string) =
  if s.len == 3 and s.rfind({'a'..'c'}) == 2 and s[1] in {'a'..'c'}:
    symexTarget("hit")
proc rs1d(s: string) =
  if s.len == 3 and s.rfind({'a'..'c'}) == 1 and s[2] == 'b':
    symexTarget("hit")
proc rs2(s: string) =
  if s.rfind({'a'}) == 0 and s.len == 3: symexTarget("hit")
proc rs2d(s: string) =
  if s.rfind({'a'}) == 0 and s.len > 1 and s[1] == 'a': symexTarget("hit")
proc rs3(s: string) =
  if s.rfind({'a'}, 1) == 1 and s.len == 2: symexTarget("hit")
proc rs3d(s: string) =
  if s.rfind({'a'}, 1) == 0: symexTarget("hit")
proc fsAbsent(s: string) =
  if s.len == 3 and s.find({'a'..'c'}) == -1 and s.rfind({'a'..'c'}) == -1 and
     s.count({'a'..'c'}) == 0: symexTarget("hit")
proc fsAbsentD(s: string) =
  if s.len == 3 and s.find({'a'..'c'}) == -1 and s.rfind({'a'..'c'}) == 1:
    symexTarget("hit")
proc fsFirstLast(s: string) =
  if s.find({'a'}) == 0 and s.rfind({'a'}) == 2 and s.len == 3 and s[1] == 'b':
    symexTarget("hit")
proc fsFirstLastD(s: string) =
  if s.find({'a'}) == 2 and s.rfind({'a'}) == 0: symexTarget("hit")

# the HRV-81 sxRaised question
proc m1(n: int) =
  if n in {1, 2} * {2, 3}: symexTarget("hit")
proc m1d(n: int) =
  if n in {1, 2} * {2, 3} and n == 1: symexTarget("hit")
proc m2(n: int) =
  if n == 1 and not (n in {1, 2} * {2, 3}): symexTarget("hit")
proc m3(n: int) =
  var s = {1, 2}
  let t = {2, 3}
  if n in s * t: symexTarget("hit")
proc m3d(n: int) =
  var s = {1, 2}
  let t = {2, 3}
  if n in s * t and n == 1: symexTarget("hit")
proc m3g(n: int) =
  var s = {1, 2}
  let t = {2, 3}
  if n >= 0 and n <= 3 and n in s * t and n == 1: symexTarget("hit")
proc m3h(n: int) =
  var s = {1, 2}
  let t = {2, 3}
  if n >= 0 and n <= 3 and n in s * t and n == 2: symexTarget("hit")
proc m4(n: int) =
  var s = {1, 2}
  let t = {2, 3}
  if n in s * t: raise newException(ValueError, "x")
proc m5(n: int) =
  if n in {1, 2} * {2, 3}: raise newException(ValueError, "x")

# countdown with no step: the loop is the step-1 loop, so only the unwind
# budget (`maxLoopUnwind` = 5) separates the shapes
proc cd1(n: int) =
  var k = 0
  for i in countdown(4, 0): k += i
  if k == 10 and n == 1: symexTarget("hit")
proc cd1d(n: int) =
  var k = 0
  for i in countdown(4, 0): k += i
  if k == 9: symexTarget("hit")
proc cd2(n: int) =
  var k = 0
  for i in countdown(10, 0): k += i
  if k == 55 and n == 1: symexTarget("hit")
proc cd3(n: int) =
  var k = 0
  for i in 0 ..< 11: k += i
  if k == 55 and n == 1: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template budget(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.anyIt(it.kind == beBudgetExhausted)
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81b: find / rfind with a literal set":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 619
  test "find":
    sat(fs1); unsat(fs1d); sat(fs2); unsat(fs2d)
  test "find from a literal start":
    sat(fs3); unsat(fs3d); sat(fs3e)
  test "rfind":
    sat(rs1); unsat(rs1d); sat(rs2); unsat(rs2d)
  test "rfind from a literal start":
    sat(rs3); unsat(rs3d)
  test "absent, and first versus last":
    sat(fsAbsent); unsat(fsAbsentD); sat(fsFirstLast); unsat(fsFirstLastD)

suite "HRV-81b: n in a set expression (the HRV-81 sxRaised question)":
  test "constant-folded set: membership never raises":
    sat(m1); unsat(m1d); sat(m2)
    check pinFind(m5, tRaisedExn("RangeDefect")).status == sxUnsat
  test "a set held in a variable: out-of-range key raises RangeDefect":
    sat(m3)
    # `n in s * t` raises for an out-of-range `n` before `n == 1` is read, so
    # the label is unreachable but a raise is: `sxRaised`, native-confirmed
    # (the HRV-81 note's `sxRaised`). Guarded to the set's range the same
    # shape is exact.
    check pinFind(m3d, tLabel("hit")).status == sxRaised
    unsat(m3g); sat(m3h)
    check pinFind(m4, tRaisedExn("RangeDefect")).status == sxRaised

suite "HRV-81b: countdown without a step":
  test "a trip count within the unwind budget is exact":
    sat(cd1); unsat(cd1d)
  test "11 trips decline by the budget, like the index loop of the same count":
    budget(cd2); budget(cd3)
