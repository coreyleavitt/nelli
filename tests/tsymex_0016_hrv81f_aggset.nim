## RFC-0016 HRV-81f: a `HashSet` of a `distinct` or nested-record element.
## Native semantics (Nim 2.2.10, c and cpp; sets.nim, hashes.nim, system.nim):
## a lookup compares the hash, then `==`. A `distinct` has no `==`/`hash` of
## its own unless borrowed or user-written: a borrow from a scalar base is
## that base's, a user one is the user's. A nested tuple or object's `==` and
## `hash` are the fields' (the leaves'), so a nested NaN leaf is never found
## and a nested `-0.0` is `0.0`. A seq or a ref element has no fixed-width
## key (HRV-81h) and declines by name.
## Each exact shape is `pinFind` (native replay) with a reachable and a
## refuting twin.
import std/[unittest, strutils, sets, sequtils, hashes]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv81f_aggset")

type
  D = distinct int
  DB = distinct int8
  DF = distinct float
  DU = distinct int         # a user `==`
  DH = distinct int         # borrowed `==`, user `hash`
  Pt = object
    x: int
    y: int
  Wide = object
    id: int
    p: Pt
  WF = object
    a: int
    q: tuple[f: float, k: int]

proc `==`(x, y: D): bool {.borrow.}
proc hash(x: D): Hash {.borrow.}
proc `==`(x, y: DB): bool {.borrow.}
proc hash(x: DB): Hash {.borrow.}
proc `==`(x, y: DF): bool {.borrow.}
proc hash(x: DF): Hash {.borrow.}
proc `==`(x, y: DU): bool = int(x) mod 10 == int(y) mod 10
proc hash(x: DU): Hash = hash(int(x) mod 10)
proc `==`(x, y: DH): bool {.borrow.}
proc hash(x: DH): Hash = hash(int(x) mod 10)

# a distinct element, local
proc d1(x: int) =
  var s: HashSet[D]
  s.incl D(1); s.incl D(x)
  if s.len == 1: symexTarget("hit")
proc d1d(x: int) =
  var s: HashSet[D]
  s.incl D(1); s.incl D(x)
  if s.len == 1 and x != 1: symexTarget("hit")
proc d2(x: int) =
  var s: HashSet[D]
  s.incl D(1)
  if D(x) in s and x > 0: symexTarget("hit")
proc d2d(x: int) =
  var s: HashSet[D]
  s.incl D(1)
  if D(x) in s and x != 1: symexTarget("hit")
proc d3(x: int) =
  var s: HashSet[D]
  s.incl D(1); s.incl D(2)
  s.excl D(x)
  if s.len == 1 and D(2) in s: symexTarget("hit")
proc d3d(x: int) =
  var s: HashSet[D]
  s.incl D(1); s.incl D(2)
  s.excl D(x)
  if s.len == 1 and x == 3: symexTarget("hit")
# a free parameter
proc dp1(s: HashSet[D]) =
  if s.len == 2 and D(5) in s and D(6) notin s: symexTarget("hit")
proc dp1d(s: HashSet[D]) =
  if s.len == 0 and D(5) in s: symexTarget("hit")
proc dp2(s: HashSet[DB]) =
  if s.len == 3 and DB(-100) in s: symexTarget("hit")
proc dp2d(s: HashSet[DB]) =
  if s.len == 3 and DB(-100) in s and DB(-100) notin s: symexTarget("hit")
# a distinct float: NaN is never found, -0.0 is 0.0
proc df1(x: float) =
  var s: HashSet[DF]
  s.incl DF(x); s.incl DF(x)
  if s.len == 2: symexTarget("hit")
proc df1d(x: float) =
  var s: HashSet[DF]
  s.incl DF(x); s.incl DF(x)
  if s.len == 2 and x == x: symexTarget("hit")
proc df2(x: float) =
  var s: HashSet[DF]
  s.incl DF(x); s.incl DF(0.0)
  if s.len == 1 and 1.0 / x < 0.0: symexTarget("hit")
proc df2d(x: float) =
  var s: HashSet[DF]
  s.incl DF(x); s.incl DF(0.0)
  if s.len == 2 and x == 0.0: symexTarget("hit")
# a distinct leaf of a tuple
proc dt1(x: int) =
  var s: HashSet[(D, int)]
  s.incl((D(1), 2)); s.incl((D(x), 2))
  if s.len == 1: symexTarget("hit")
proc dt1d(x: int) =
  var s: HashSet[(D, int)]
  s.incl((D(1), 2)); s.incl((D(x), 2))
  if s.len == 1 and x != 1: symexTarget("hit")
# a nested tuple
proc n1(x: int) =
  var s: HashSet[(int, (int, int))]
  s.incl((1, (2, 3))); s.incl((x, (2, 3)))
  if s.len == 1: symexTarget("hit")
proc n1d(x: int) =
  var s: HashSet[(int, (int, int))]
  s.incl((1, (2, 3))); s.incl((x, (2, 3)))
  if s.len == 1 and x != 1: symexTarget("hit")
proc n2(x, y: int) =
  var s: HashSet[(int, (int, int))]
  s.incl((1, (2, 3)))
  if (x, (y, 3)) in s and x + y == 3: symexTarget("hit")
proc n2d(x, y: int) =
  var s: HashSet[(int, (int, int))]
  s.incl((1, (2, 3)))
  if (x, (y, 3)) in s and y != 2: symexTarget("hit")
proc n3(s: HashSet[(int, (int, int))]) =
  if s.len == 2 and (1, (2, 3)) in s and (1, (3, 2)) notin s:
    symexTarget("hit")
proc n3d(s: HashSet[(int, (int, int))]) =
  if s.len == 0 and (1, (2, 3)) in s: symexTarget("hit")
proc n4(s: HashSet[(bool, (bool, bool))]) =
  if s.len == 8: symexTarget("hit")
proc n4d(s: HashSet[(bool, (bool, bool))]) =
  if s.len == 8 and (true, (true, false)) notin s: symexTarget("hit")
# a nested object
proc o1(s: HashSet[Wide]; x: int) =
  if Wide(id: 1, p: Pt(x: x, y: 2)) in s and s.len == 1 and x > 5:
    symexTarget("hit")
proc o1d(s: HashSet[Wide]; x: int) =
  var t = s
  t.incl Wide(id: 1, p: Pt(x: x, y: 2))
  if t.len == s.len and Wide(id: 1, p: Pt(x: x, y: 2)) notin s:
    symexTarget("hit")
# a nested float leaf
proc w1(x: float) =
  var s: HashSet[WF]
  s.incl WF(a: 1, q: (f: x, k: 2)); s.incl WF(a: 1, q: (f: x, k: 2))
  if s.len == 2: symexTarget("hit")
proc w1d(x: float) =
  var s: HashSet[WF]
  s.incl WF(a: 1, q: (f: x, k: 2)); s.incl WF(a: 1, q: (f: x, k: 2))
  if s.len == 2 and x == x: symexTarget("hit")
proc w2(x: float) =
  var s: HashSet[WF]
  s.incl WF(a: 1, q: (f: x, k: 2)); s.incl WF(a: 1, q: (f: 0.0, k: 2))
  if s.len == 1 and 1.0 / x < 0.0: symexTarget("hit")
proc w2d(x: float) =
  var s: HashSet[WF]
  s.incl WF(a: 1, q: (f: x, k: 2)); s.incl WF(a: 1, q: (f: 0.0, k: 2))
  if s.len == 2 and x == 0.0: symexTarget("hit")
# a heap field
type
  RH = object
    ds: HashSet[D]
    ns: HashSet[(int, (int, bool))]
  RO = object
    next: ref RH
proc h1(p: ref RO) =
  if p != nil and p.next != nil and p.next.ds.len == 2 and
     D(3) in p.next.ds: symexTarget("hit")
proc h1d(p: ref RO) =
  if p != nil and p.next != nil and p.next.ds.len == 0 and
     D(3) in p.next.ds: symexTarget("hit")
proc h2(p: ref RO) =
  if p != nil and p.next != nil and p.next.ns.len == 2 and
     (3, (4, true)) in p.next.ns: symexTarget("hit")
proc h2d(p: ref RO) =
  if p != nil and p.next != nil and p.next.ns.len == 0 and
     (3, (4, true)) in p.next.ns: symexTarget("hit")
# declines by name
proc u1(x: int) =
  var s: HashSet[DU]
  s.incl DU(1); s.incl DU(x)
  if s.len == 1: symexTarget("hit")
proc u2(x: int) =
  var s: HashSet[DH]
  s.incl DH(1); s.incl DH(x)
  if s.len == 1: symexTarget("hit")
proc u6(x: int) =
  var s: HashSet[(DU, int)]
  s.incl((DU(1), 2)); s.incl((DU(x), 2))
  if s.len == 1: symexTarget("hit")
# `sq` (a seq element) is exact since HRV-81h: tsymex_0016_hrv81h_seqset `sq1`.
proc sq2(x: int) =
  var s: HashSet[(int, seq[int])]
  s.incl((1, @[x]))
  if s.len == 1: symexTarget("hit")
type RP = ref object
  v: int
proc hash(x: RP): Hash = hash(cast[int](x))
proc rf(x: int) =
  var s: HashSet[RP]
  s.incl RP(v: x)
  if s.len == 1: symexTarget("hit")
proc rfd(x: int) =
  var s: HashSet[RP]
  s.incl RP(v: x)
  s.incl RP(v: x)
  if s.len == 1: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81f: HashSet of a distinct or nested record":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 657
  test "distinct: incl, len":
    sat(d1); unsat(d1d)
  test "distinct: contains with a symbolic member":
    sat(d2); unsat(d2d)
  test "distinct: excl":
    sat(d3); unsat(d3d)
  test "distinct: a free set parameter (witness replay)":
    sat(dp1); unsat(dp1d); sat(dp2); unsat(dp2d)
  test "distinct float: NaN never found, -0.0 is 0.0":
    sat(df1); unsat(df1d); sat(df2); unsat(df2d)
  test "a distinct leaf of a tuple":
    sat(dt1); unsat(dt1d)
  test "nested tuple: incl, contains":
    sat(n1); unsat(n1d); sat(n2); unsat(n2d)
  test "nested tuple: a free set parameter and a bounded domain":
    sat(n3); unsat(n3d); sat(n4); unsat(n4d)
  test "nested object":
    sat(o1); unsat(o1d)
  test "nested float leaf":
    sat(w1); unsat(w1d); sat(w2); unsat(w2d)
  test "a heap field":
    sat(h1); unsat(h1d); sat(h2); unsat(h2d)
  test "declined by name: a user `==`/`hash` on the distinct":
    pinDecline(u1, declKey, seUnsupportedSetCharInterop)
    pinDecline(u2, declKey, seUnsupportedSetCharInterop)
    pinDecline(u6, declKey, seUnsupportedSetCharInterop)
  # a borrow from an enum or a distinct base is backed by HRV-81g (its suite)
  test "declined by name: a seq leaf of a tuple element (HRV-81j)":
    pinDecline(sq2, declKey, seUnsupportedSetCharInterop)
  # exact since HRV-81i (was `seUnsupportedSetCharInterop`): an address-only
  # `hash` on a ref (tsymex_0016_hrv81i_refset `rf*`)
  test "a ref element with an address-only hash":
    sat(rf); unsat(rfd)
