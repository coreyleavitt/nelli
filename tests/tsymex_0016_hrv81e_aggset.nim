## RFC-0016 HRV-81e: a `HashSet` of a tuple or object of scalar leaves.
## Native semantics (sets.nim, hashcommon.nim, hashes.nim, system.nim, Nim
## 2.2.10, probed on c and cpp): a lookup compares the hash, then `key ==
## key`. For a tuple or object, `==` is system's, the conjunction of the
## fields' `==`, so a NaN field makes the member never found (`incl((1, NaN))`
## twice gives `len == 2`), and `hash` is hashes.nim's over the fields', where
## `hash(float)` hashes `x + 0.0`: `(1, -0.0)` and `(1, 0.0)` are one member.
## A type with its own `==`/`hash` uses those (`U` below: one member per `a`),
## so the model backs a record element only when a probe in the caller's scope
## shows both are the stdlib's.
## Each shape is `pinFind` (native replay), with a reachable and a refuting
## twin. Each was `sxUnknown` `seUnsupportedSetCharInterop`.
import std/[unittest, strutils, sets, sequtils, hashes, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  Pt = object
    x: int
    y: int
  FP = object
    a: int
    f: float
  Col = enum red, green, blue
  U = object
    a: int
    b: int
  D = distinct int

proc `==`(x, y: U): bool = x.a == y.a
proc hash(x: U): Hash = hash(x.a)
proc `==`(x, y: D): bool {.borrow.}
proc hash(x: D): Hash {.borrow.}

# local tuple set
proc a1(x: int) =
  var s: HashSet[(int, int)]
  s.incl((1, 2))
  s.incl((x, 2))
  if s.len == 1: symexTarget("hit")
proc a1d(x: int) =
  var s: HashSet[(int, int)]
  s.incl((1, 2))
  s.incl((x, 2))
  if s.len == 1 and x != 1: symexTarget("hit")
proc a2(x, y: int) =
  var s: HashSet[(int, int)]
  s.incl((1, 2))
  if (x, y) in s and x + y == 3: symexTarget("hit")
proc a2d(x, y: int) =
  var s: HashSet[(int, int)]
  s.incl((1, 2))
  if (x, y) in s and y == 1: symexTarget("hit")
proc a3(x: int) =
  var s: HashSet[(int, int)]
  s.incl((1, 2)); s.incl((3, 4))
  s.excl((x, 4))
  if s.len == 1 and (1, 2) in s: symexTarget("hit")
proc a3d(x: int) =
  var s: HashSet[(int, int)]
  s.incl((1, 2)); s.incl((3, 4))
  s.excl((x, 4))
  if s.len == 1 and x != 3: symexTarget("hit")
# a free parameter
proc p1(s: HashSet[(int, int)]) =
  if s.len == 2 and (1, 2) in s and (2, 1) notin s: symexTarget("hit")
proc p1d(s: HashSet[(int, int)]) =
  if s.len == 0 and (1, 2) in s: symexTarget("hit")
proc p2(s: HashSet[(bool, char)]) =
  if s.len == 3 and (true, 'a') in s: symexTarget("hit")
proc p2d(s: HashSet[(bool, char)]) =
  if s.len == 3 and (true, 'a') in s and (true, 'a') notin s: symexTarget("hit")
proc p3(s: HashSet[(bool, bool)]) =
  if s.len == 4: symexTarget("hit")
proc p3d(s: HashSet[(bool, bool)]) =
  if s.len == 4 and (true, false) notin s: symexTarget("hit")
# an object
proc o1(s: HashSet[Pt]; x: int) =
  if Pt(x: x, y: 2) in s and s.len == 1 and x > 5: symexTarget("hit")
proc o1d(s: HashSet[Pt]; x: int) =
  var t = s
  t.incl Pt(x: x, y: 2)
  if t.len == s.len and Pt(x: x, y: 2) notin s: symexTarget("hit")
# float leaves
proc f1(x: float) =
  var s: HashSet[(int, float)]
  s.incl((1, x)); s.incl((1, x))
  if s.len == 2: symexTarget("hit")
proc f1d(x: float) =
  var s: HashSet[(int, float)]
  s.incl((1, x)); s.incl((1, x))
  if s.len == 2 and x == x: symexTarget("hit")
proc f2(x: float) =
  var s: HashSet[FP]
  s.incl FP(a: 1, f: x)
  s.incl FP(a: 1, f: 0.0)
  if s.len == 1 and 1.0 / x < 0.0: symexTarget("hit")
proc f2d(x: float) =
  var s: HashSet[FP]
  s.incl FP(a: 1, f: x)
  s.incl FP(a: 1, f: 0.0)
  if s.len == 2 and x == 0.0: symexTarget("hit")
# enum leaf
proc e1(s: HashSet[(Col, bool)]) =
  if s.len == 6: symexTarget("hit")
proc e1d(s: HashSet[(Col, bool)]) =
  if s.len == 6 and (red, true) notin s: symexTarget("hit")
# toHashSet, ==, iteration
proc t1(x: int) =
  let s = toHashSet([(1, 2), (x, 2)])
  if s.len == 1: symexTarget("hit")
proc t1d(x: int) =
  let s = toHashSet([(1, 2), (x, 2)])
  if s.len == 1 and x != 1: symexTarget("hit")
proc q1(x: int) =
  var a, b: HashSet[(int, int)]
  a.incl((1, 2)); b.incl((x, 2))
  if a == b: symexTarget("hit")
proc it1(x: int) =
  var a: HashSet[(int, int)]
  a.incl((x, 2))
  var n = 0
  for e in a: n += e[0]
  if n == 7: symexTarget("hit")
# scalar analogues
proc si1(x: int) =
  let s = toHashSet([1, x])
  if s.len == 1: symexTarget("hit")
proc sq1(x: int) =
  var a, b: HashSet[int]
  a.incl 1; b.incl x
  if a == b: symexTarget("hit")
proc sit1(x: int) =
  var a: HashSet[int]
  a.incl x
  var n = 0
  for e in a: n += e
  if n == 7: symexTarget("hit")
# declines
proc u1(x: int) =
  var s: HashSet[U]
  s.incl U(a: 1, b: 2); s.incl U(a: 1, b: x)
  if s.len == 1: symexTarget("hit")
proc d1(x: int) =
  var s: HashSet[D]
  s.incl D(1); s.incl D(x)
  if s.len == 1: symexTarget("hit")
proc sq(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[x]
  if s.len == 1: symexTarget("hit")


# more NaN / signed zero
proc f3(x: float) =
  var s: HashSet[(float, int)]
  s.incl((x, 1))
  if (x, 1) notin s: symexTarget("hit")
proc f3d(x: float) =
  var s: HashSet[(float, int)]
  s.incl((x, 1))
  if (x, 1) notin s and x == x: symexTarget("hit")
proc f4(x: float) =
  var s: HashSet[(float, int)]
  s.incl((x, 1))
  s.excl((x, 1))
  if s.len == 1: symexTarget("hit")
proc f4d(x: float) =
  var s: HashSet[(float, int)]
  s.incl((x, 1))
  s.excl((x, 1))
  if s.len == 1 and x == x: symexTarget("hit")
proc f5(s: HashSet[(int, float)]) =
  if s.len == 1 and (1, -0.0) in s: symexTarget("hit")
proc f5d(s: HashSet[(int, float)]) =
  if s.len == 1 and (1, -0.0) in s and (1, 0.0) notin s: symexTarget("hit")
# a named tuple
proc n1(s: HashSet[tuple[k: int8, c: char]]; x: int8) =
  if (k: x, c: 'z') in s and s.len == 2 and x < -100: symexTarget("hit")
proc n1d(s: HashSet[tuple[k: int8, c: char]]; x: int8) =
  if (k: x, c: 'z') in s and s.len == 0: symexTarget("hit")
# a heap field and a Table value
type
  RH = object
    ps: HashSet[(int, bool)]
  RO = object
    next: ref RH
proc h1(p: ref RO) =
  if p != nil and p.next != nil and p.next.ps.len == 2 and
     (3, true) in p.next.ps: symexTarget("hit")
proc h1d(p: ref RO) =
  if p != nil and p.next != nil and p.next.ps.len == 0 and
     (3, true) in p.next.ps: symexTarget("hit")
proc tv1(t: Table[string, HashSet[(int, int)]]) =
  if t.hasKey("a") and t["a"].len == 2 and (1, 2) in t["a"]: symexTarget("hit")
proc tv1d(t: Table[string, HashSet[(int, int)]]) =
  if t.hasKey("a") and t["a"].len == 0 and (1, 2) in t["a"]: symexTarget("hit")
# a field type's own `==`
type E2 = enum e2a, e2b
proc `==`(x, y: E2): bool = true
proc u2(x: int) =
  var s: HashSet[(E2, int)]
  s.incl((e2a, 1)); s.incl((e2b, x))
  if s.len == 2: symexTarget("hit")
# only a user `hash`
type HO = object
  a, b: int
proc hash(x: HO): Hash = hash(x.a)
proc u3(x: int) =
  var s: HashSet[HO]
  s.incl HO(a: 1, b: 2); s.incl HO(a: 1, b: x)
  if s.len == 1: symexTarget("hit")
# a nested tuple
proc nt(x: int) =
  var s: HashSet[(int, (int, int))]
  s.incl((x, (1, 2)))
  if s.len == 1: symexTarget("hit")
# the probe's verdict is the call site's
proc sc1(x: int8) =
  var s: HashSet[(int8, int16)]
  s.incl((x, 1'i16)); s.incl((x, 2'i16))
  if s.len == 2: symexTarget("hit")
proc sc1d(x: int8) =
  var s: HashSet[(int8, int16)]
  s.incl((x, 1'i16)); s.incl((x, 2'i16))
  if s.len != 2: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template declines(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxUnknown
    check r.errors.anyIt(it.kind == k)
    check not r.errors.anyIt(it.kind == weInternalWalkerFault)

suite "HRV-81e: HashSet of a tuple or object":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 646
  test "incl, len on a local tuple set":
    sat(a1); unsat(a1d)
  test "contains with a symbolic member":
    sat(a2); unsat(a2d)
  test "excl":
    sat(a3); unsat(a3d)
  test "a free set parameter (witness replay)":
    sat(p1); unsat(p1d)
  test "bool and char leaves, a bounded domain":
    sat(p2); unsat(p2d); sat(p3); unsat(p3d)
  test "an enum leaf":
    sat(e1); unsat(e1d)
  test "an object element":
    sat(o1); unsat(o1d)
  test "a named tuple of narrow leaves":
    sat(n1); unsat(n1d)
  test "a NaN leaf: incl adds an entry every time":
    sat(f1); unsat(f1d)
  test "a NaN leaf is never found, excl removes nothing":
    sat(f3); unsat(f3d); sat(f4); unsat(f4d)
  test "a -0.0 leaf is the 0.0 member":
    sat(f2); unsat(f2d); sat(f5); unsat(f5d)
  test "a heap field":
    sat(h1); unsat(h1d)
  test "declined by name: a Table whose value is a record set (HRV-81f)":
    declines(tv1, feUnsupportedWitnessType)
    declines(tv1d, feUnsupportedWitnessType)
  test "declined by name: a user `==`/`hash` on the type or a field's type":
    declines(u1, seUnsupportedSetCharInterop)
    declines(u2, seUnsupportedSetCharInterop)
    declines(u3, seUnsupportedSetCharInterop)
  test "the `==`/`hash` verdict is the call site's, not the type's":
    sat(sc1); unsat(sc1d)
    block:
      # a closer `==` at this call site (the SUT, compiled above, does not
      # see it): the probe here finds a user `==` and declines, where the
      # verdict of the call above was the stdlib's
      proc `==`(a, b: (int8, int16)): bool = a[0] == b[0]
      declines(sc1, seUnsupportedSetCharInterop)
  test "declined by name: distinct, seq, nested tuple elements (HRV-81f)":
    declines(d1, seUnsupportedSetCharInterop)
    declines(sq, seUnsupportedSetCharInterop)
    declines(nt, seUnsupportedSetCharInterop)
  test "declined by name, as for a scalar set (HRV-81f): toHashSet, ==, iteration":
    declines(t1, feUnadmitted); declines(t1d, feUnadmitted)
    declines(si1, feUnadmitted)
    declines(q1, feUnsupportedOp); declines(sq1, feUnsupportedOp)
    declines(it1, feUnsupportedStmtKind); declines(sit1, feUnsupportedStmtKind)
