## RFC-0016 HRV-81g: `toHashSet` of an array or a seq; a `distinct` over a
## non-scalar base; set `==`.
## Native semantics (Nim 2.2.10, c and cpp; sets.nim): `toHashSet(keys)` is
## `initHashSet(keys.len)` then `incl` of each key in order, so `len` and
## `contains` are those of the fold; a NaN member is never found and every
## NaN is a new entry. Iteration order is the slot order and stays declined.
## Each exact shape is `pinFind` (native replay) with a reachable and a
## refuting twin.
import std/[unittest, strutils, sets, sequtils, hashes]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv81g_aggset")

# ---- toHashSet ----------------------------------------------------------
proc th1(x: int) =
  let s = toHashSet([1, x])
  if s.len == 1: symexTarget("hit")
proc th1d(x: int) =
  let s = toHashSet([1, x])
  if s.len == 1 and x != 1: symexTarget("hit")
proc th2(x: int) =
  let s = toHashSet([1, 2, 3])
  if x in s and x > 2: symexTarget("hit")
proc th2d(x: int) =
  let s = toHashSet([1, 2, 3])
  if x in s and x > 3: symexTarget("hit")
proc th3(a: seq[int]) =
  if a.len != 3: return
  let s = toHashSet(a)
  if a.len == 3 and s.len == 1 and a[0] == 4: symexTarget("hit")
proc th3d(a: seq[int]) =
  if a.len != 3: return
  let s = toHashSet(a)
  if a.len == 3 and s.len == 1 and a[0] != a[1]: symexTarget("hit")
proc th4(x: int) =
  let s = toHashSet([(1, 2), (x, 2)])
  if s.len == 1: symexTarget("hit")
proc th4d(x: int) =
  let s = toHashSet([(1, 2), (x, 2)])
  if s.len == 1 and x != 1: symexTarget("hit")
proc th5(x: int) =
  let a = [x, 2, 3]
  let s = toHashSet(a)
  if s.len == 2 and x != 2: symexTarget("hit")
proc th5d(x: int) =
  let a = [x, 2, 3]
  let s = toHashSet(a)
  if s.len == 2 and x != 2 and x != 3: symexTarget("hit")
proc th6(x: float) =
  let s = toHashSet([x, x])
  if s.len == 2: symexTarget("hit")
proc th6d(x: float) =
  let s = toHashSet([x, x])
  if s.len == 2 and x == x: symexTarget("hit")
proc th7(x: int) =
  let s = toHashSet(@[x, 1, 7])
  if s.len == 2 and x != 7: symexTarget("hit")
proc th7d(x: int) =
  let s = toHashSet(@[x, 1, 7])
  if s.len == 3 and x == 7: symexTarget("hit")
proc th8(a: seq[int8]) =
  if a.len != 2: return
  let s = toHashSet(a)
  if a.len == 2 and 5'i8 in s and s.len == 2: symexTarget("hit")
proc th8d(a: seq[int8]) =
  if a.len != 2: return
  let s = toHashSet(a)
  if a.len == 2 and 5'i8 in s and s.len == 3: symexTarget("hit")
proc th9(x: int) =
  var s = toHashSet([1, 2])
  s.incl x
  s.excl 1
  if s.len == 1 and x != 2: symexTarget("hit")
proc th9d(x: int) =
  var s = toHashSet([1, 2])
  s.incl x
  s.excl 1
  if s.len == 3: symexTarget("hit")
# a shape outside the model declines by name
proc thu(x: int) =
  let s = toHashSet("ab")
  if 'a' in s and x > 0: symexTarget("hit")


# ---- a distinct over a non-scalar base, borrowed `==`/`hash` --------------
type
  Col = enum red, green, blue
  Rg = range[0 .. 9]
  Pt = tuple[a: int, b: int]
  DE = distinct Col
  DR = distinct Rg
  DT = distinct Pt
  D = distinct int
  D2 = distinct D
  Col2 = enum c2a, c2b, c2c
  DE2 = distinct Col2
  DI = distinct int          # int base, a module-scope user `==(int, int)`

proc `==`(x, y: DE): bool {.borrow.}
proc hash(x: DE): Hash {.borrow.}
proc `==`(x, y: DR): bool {.borrow.}
proc hash(x: DR): Hash {.borrow.}
proc `==`(x, y: DT): bool {.borrow.}
proc hash(x: DT): Hash {.borrow.}
proc `==`(x, y: D): bool {.borrow.}
proc hash(x: D): Hash {.borrow.}
proc `==`(x, y: D2): bool {.borrow.}
proc hash(x: D2): Hash {.borrow.}
proc `==`(x, y: Col2): bool = false          # a user `==` on the base
proc `==`(x, y: DE2): bool {.borrow.}        # ... reached by this borrow
proc hash(x: DE2): Hash {.borrow.}

proc de1(x: int) =
  var s: HashSet[DE]
  s.incl DE(red); s.incl DE(if x > 0: green else: red)
  if s.len == 1: symexTarget("hit")
proc de1d(x: int) =
  var s: HashSet[DE]
  s.incl DE(red); s.incl DE(if x > 0: green else: red)
  if s.len == 1 and x > 0: symexTarget("hit")
proc de2(s: HashSet[DE]) =
  if s.len == 2 and DE(red) in s and DE(blue) notin s: symexTarget("hit")
proc de2d(s: HashSet[DE]) =
  if s.len == 0 and DE(red) in s: symexTarget("hit")
proc dr1(x: int) =
  var s: HashSet[DR]
  s.incl DR(3); s.incl DR(x mod 10)
  if s.len == 1: symexTarget("hit")
proc dr1d(x: int) =
  var s: HashSet[DR]
  s.incl DR(3); s.incl DR(x mod 10)
  if s.len == 1 and x mod 10 != 3: symexTarget("hit")
proc dt1(x: int) =
  var s: HashSet[DT]
  s.incl DT((1, 2)); s.incl DT((x, 2))
  if s.len == 1: symexTarget("hit")
proc dt1d(x: int) =
  var s: HashSet[DT]
  s.incl DT((1, 2)); s.incl DT((x, 2))
  if s.len == 1 and x != 1: symexTarget("hit")
proc dt2(s: HashSet[DT]) =
  if s.len == 2 and DT((1, 2)) in s and DT((2, 1)) notin s: symexTarget("hit")
proc dt2d(s: HashSet[DT]) =
  if s.len == 0 and DT((1, 2)) in s: symexTarget("hit")
proc dd1(x: int) =
  var s: HashSet[D2]
  s.incl D2(1); s.incl D2(x)
  if s.len == 1: symexTarget("hit")
proc dd1d(x: int) =
  var s: HashSet[D2]
  s.incl D2(1); s.incl D2(x)
  if s.len == 1 and x != 1: symexTarget("hit")
proc dd2(s: HashSet[D2]) =
  if s.len == 2 and D2(5) in s and D2(6) notin s: symexTarget("hit")
proc dd2d(s: HashSet[D2]) =
  if s.len == 0 and D2(5) in s: symexTarget("hit")
proc dl1(x: int) =                          # a tuple leaf
  var s: HashSet[(DE, int)]
  s.incl((DE(red), 2)); s.incl((DE(if x > 0: green else: red), 2))
  if s.len == 1: symexTarget("hit")
proc dl1d(x: int) =
  var s: HashSet[(DE, int)]
  s.incl((DE(red), 2)); s.incl((DE(if x > 0: green else: red), 2))
  if s.len == 1 and x > 0: symexTarget("hit")
# the base's own `==` is a user's: declined
proc ub1(x: int) =
  var s: HashSet[DE2]
  s.incl DE2(c2a); s.incl DE2(c2b)
  if s.len == 1: symexTarget("hit")


# ---- set `==` ---------------------------------------------------------------
proc eq1(x: int) =
  var a, b: HashSet[int]
  a.incl 1; b.incl x
  if a == b: symexTarget("hit")
proc eq1d(x: int) =
  var a, b: HashSet[int]
  a.incl 1; b.incl x
  if a == b and x != 1: symexTarget("hit")
proc eq2(x: int) =
  var a, b: HashSet[(int, int)]
  a.incl((1, 2)); a.incl((3, 4))
  b.incl((3, 4)); b.incl((x, 2))
  if a == b and x > 0: symexTarget("hit")
proc eq2d(x: int) =
  var a, b: HashSet[(int, int)]
  a.incl((1, 2)); a.incl((3, 4))
  b.incl((3, 4)); b.incl((x, 2))
  if a == b and x != 1: symexTarget("hit")
proc eq3(x: int) =
  var a, b: HashSet[int]
  a.incl 1
  b.incl 1; b.incl x
  if a == b: symexTarget("hit")
proc eq3d(x: int) =
  var a, b: HashSet[int]
  a.incl 1
  b.incl 1; b.incl x
  if a == b and x != 1: symexTarget("hit")
proc ne1(x: int) =
  var a, b: HashSet[int]
  a.incl 1; b.incl x
  if a != b: symexTarget("hit")
proc ne1d(x: int) =
  var a, b: HashSet[int]
  a.incl 1; b.incl x
  if a != b and x == 1: symexTarget("hit")
proc eq4(x: int) =
  let a = toHashSet([1, 2])
  let b = toHashSet([2, x])
  if a == b: symexTarget("hit")
proc eq4d(x: int) =
  let a = toHashSet([1, 2])
  let b = toHashSet([2, x])
  if a == b and x != 1: symexTarget("hit")
proc eq5(s: HashSet[int]) =
  var b: HashSet[int]
  b.incl 1; b.incl 2
  if s == b and 2 in s: symexTarget("hit")
proc eq5d(s: HashSet[int]) =
  var b: HashSet[int]
  b.incl 1; b.incl 2
  if s == b and 5 in s: symexTarget("hit")
proc eq6(x: int) =
  var a, b: HashSet[string]
  a.incl "p"; b.incl (if x > 0: "p" else: "q")
  if a == b: symexTarget("hit")
proc eq6d(x: int) =
  var a, b: HashSet[string]
  a.incl "p"; b.incl (if x > 0: "p" else: "q")
  if a == b and x <= 0: symexTarget("hit")
proc eq7(x: int8) =
  var a, b: HashSet[int8]
  a.incl 1; b.incl x
  if a == b and x == 1: symexTarget("hit")
proc eq7d(x: int8) =
  var a, b: HashSet[int8]
  a.incl 1; b.incl x
  if a == b and x != 1: symexTarget("hit")
# a float element: a NaN member is never found, so `==` is not the array's
proc eqf(x: float) =
  var a, b: HashSet[float]
  a.incl 1.0; b.incl x
  if a == b: symexTarget("hit")

# two free sets: the unnamed members are the extractor's to place
proc fe1(a, b: HashSet[int]) =
  if a == b and a.len == 2 and 5 in a and 6 notin a: symexTarget("hit")
proc fe1d(a, b: HashSet[int]) =
  if a == b and a.len == 2 and b.len == 3: symexTarget("hit")
proc fe2(a, b: HashSet[int]) =
  if a == b and a.len == 2 and 5 in a and 6 in a: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81g: toHashSet, distinct bases, set ==":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 678
  test "toHashSet of an array literal":
    sat(th1); unsat(th1d); sat(th2); unsat(th2d)
  test "toHashSet of a seq parameter":
    sat(th3); unsat(th3d); sat(th8); unsat(th8d)
  test "toHashSet of a tuple element array":
    sat(th4); unsat(th4d)
  test "toHashSet of an array variable and a seq literal":
    sat(th5); unsat(th5d); sat(th7); unsat(th7d)
  test "toHashSet keeps the NaN fold":
    sat(th6); unsat(th6d)
  test "toHashSet then incl and excl":
    sat(th9); unsat(th9d)
  test "toHashSet of a string declines by name":
    pinDecline(thu, declKey, feUnsupportedOp)
  test "distinct over an enum, local and free":
    sat(de1); unsat(de1d); sat(de2); unsat(de2d)
  test "distinct over a range":
    sat(dr1); unsat(dr1d)
  test "distinct over a tuple, local and free":
    sat(dt1); unsat(dt1d); sat(dt2); unsat(dt2d)
  test "distinct of a distinct, local and free":
    sat(dd1); unsat(dd1d); sat(dd2); unsat(dd2d)
  test "a borrowed distinct as a tuple leaf":
    sat(dl1); unsat(dl1d)
  test "a user `==` on the base is still declined by name":
    pinDecline(ub1, declKey, seUnsupportedSetCharInterop)
  test "set `==` of local sets":
    sat(eq1); unsat(eq1d); sat(eq2); unsat(eq2d); sat(eq3); unsat(eq3d)
  test "set `!=`":
    sat(ne1); unsat(ne1d)
  test "set `==` over toHashSet and a free parameter":
    sat(eq4); unsat(eq4d); sat(eq5); unsat(eq5d)
  test "set `==` over a string and a narrow element":
    sat(eq6); unsat(eq6d); sat(eq7); unsat(eq7d)
  test "set `==` of a float element declines by name":
    pinDecline(eqf, declKey, feUnsupportedOp)
  test "set `==` of two free sets":
    unsat(fe1d)
    check pinFind(fe1, tLabel("hit")).status == sxSat
    check pinFind(fe2, tLabel("hit")).status == sxSat
