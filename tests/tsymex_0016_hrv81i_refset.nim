## RFC-0016 HRV-81i: a `HashSet` of a ref element whose `hash` reads the
## address alone; a record set as a `Table` value.
## Native semantics (Nim 2.2.10, c and cpp; sets.nim, hashes.nim): a ref has
## no `hash` of its own (`hash(ref T)` is not defined without
## `nimPreviewHashRef`), so every compiling `HashSet[ref T]` names a user's
## or a borrowed one; its members are compared by system's `==` on a ref,
## which is identity. When that `hash` reads only the address
## (`hash(cast[int](x))`, `hash(addr x[])`), two members are one exactly
## when one object: mutating a member's fields does not lose it, and two
## objects with equal fields are two members. A `hash` that reads a field,
## or a user `==`, declines by name. A record `HashSet` as a `Table` value
## is held leaf-split as every container value is, its members at the
## record key's width. Each exact shape is `pinFind` (native replay) with a
## reachable and a refuting twin.
import std/[unittest, strutils, sets, hashes, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv81i_refset")

# ---- (2) a ref element with an address-only `hash` ----------------------
type RP = ref object
  v: int
proc hash(x: RP): Hash = hash(cast[int](x))
proc rf1(x: int) =
  var s: HashSet[RP]
  s.incl RP(v: x)
  if s.len == 1 and x > 7: symexTarget("hit")
proc rf1d(x: int) =
  var s: HashSet[RP]
  s.incl RP(v: x)
  if s.len != 1: symexTarget("hit")
# two objects with equal fields are two members; one object is one
proc rf2(x: int) =
  var s: HashSet[RP]
  let a = RP(v: x)
  s.incl a
  s.incl RP(v: x)
  s.incl a
  if s.len == 2 and a in s: symexTarget("hit")
proc rf2d(x: int) =
  var s: HashSet[RP]
  let a = RP(v: x)
  s.incl a
  s.incl RP(v: x)
  if s.len == 1: symexTarget("hit")
# a member mutated after `incl` is still found (its address is its key)
proc rf3(x: int) =
  var s: HashSet[RP]
  let a = RP(v: 1)
  s.incl a
  a.v = x
  if a in s and x == 5: symexTarget("hit")
proc rf3d(x: int) =
  var s: HashSet[RP]
  let a = RP(v: 1)
  s.incl a
  a.v = x
  if a notin s: symexTarget("hit")
# a fresh object with a member's fields is not found
proc rf4(x: int) =
  var s: HashSet[RP]
  s.incl RP(v: x)
  if RP(v: x) notin s and x < 0: symexTarget("hit")
proc rf4d(x: int) =
  var s: HashSet[RP]
  s.incl RP(v: x)
  if RP(v: x) in s: symexTarget("hit")
# `nil` is a member like any other address
proc rf5(x: int) =
  var s: HashSet[RP]
  var n: RP
  s.incl n
  if x > 0: s.incl RP(v: x)
  if nil in s and s.len == 2: symexTarget("hit")
proc rf5d(x: int) =
  var s: HashSet[RP]
  var n: RP
  s.incl n
  if x > 0: s.incl RP(v: x)
  if s.len == 2 and x <= 0: symexTarget("hit")
# input refs: one member exactly when they alias
proc rf6(a, b: RP) =
  var s: HashSet[RP]
  s.incl a
  s.incl b
  if s.len == 1 and a != nil: symexTarget("hit")
proc rf6d(a, b: RP) =
  var s: HashSet[RP]
  s.incl a
  s.incl b
  if s.len == 1 and a != b: symexTarget("hit")
# set `==`
proc rf7(x: int) =
  var s, t: HashSet[RP]
  let a = RP(v: x)
  s.incl a
  t.incl (if x > 0: a else: RP(v: x))
  if s == t: symexTarget("hit")
proc rf7d(x: int) =
  var s, t: HashSet[RP]
  let a = RP(v: x)
  s.incl a
  t.incl (if x > 0: a else: RP(v: x))
  if s == t and x <= 0: symexTarget("hit")
# `hash(addr x[])` and `excl` through an alias
type RA = ref object
  v: int
proc hash(x: RA): Hash = hash(addr x[])
proc ra1(x: int) =
  var s: HashSet[RA]
  let a = RA(v: x)
  let b = a
  s.incl a
  s.incl RA(v: 2)
  s.excl b
  if s.len == 1 and x > 3: symexTarget("hit")
proc ra1d(x: int) =
  var s: HashSet[RA]
  let a = RA(v: x)
  let b = a
  s.incl a
  s.incl RA(v: 2)
  s.excl b
  if s.len != 1 or a in s: symexTarget("hit")
# still declined: a `hash` that reads a field, a user `==`, a `hash` that
# reads a global
type RQ = ref object
  v: int
proc hash(x: RQ): Hash = hash(x.v)
proc rq1(x: int) =
  var s: HashSet[RQ]
  s.incl RQ(v: x)
  if s.len == 1: symexTarget("hit")
type RE = ref object
  v: int
proc hash(x: RE): Hash = hash(cast[int](x))
proc `==`(a, b: RE): bool = a.isNil == b.isNil
proc re1(x: int) =
  var s: HashSet[RE]
  s.incl RE(v: x)
  if s.len == 1: symexTarget("hit")
var hashSalt = 3
type RG = ref object
  v: int
proc hash(x: RG): Hash = hash(cast[int](x)) !& hashSalt
proc rg1(x: int) =
  var s: HashSet[RG]
  s.incl RG(v: x)
  if s.len == 1: symexTarget("hit")

# ---- (3) a record set as a Table value -----------------------------------
proc tv1(t: Table[string, HashSet[(int, int)]]) =
  if t.hasKey("a") and t["a"].len == 2 and (1, 2) in t["a"]: symexTarget("hit")
proc tv1d(t: Table[string, HashSet[(int, int)]]) =
  if t.hasKey("a") and t["a"].len == 0 and (1, 2) in t["a"]: symexTarget("hit")
proc tv2(t: Table[string, HashSet[(int, int)]]) =
  if t.hasKey("a") and t["a"].len == 2 and (1, 2) in t["a"] and
     (3, 4) in t["a"]: symexTarget("hit")
proc tv2d(t: Table[string, HashSet[(int, int)]]) =
  if t.hasKey("a") and t["a"].len == 1 and (1, 2) in t["a"] and
     (3, 4) in t["a"]: symexTarget("hit")
proc tb1(x: int) =
  var t: Table[string, HashSet[(int, int)]]
  t["a"] = initHashSet[(int, int)]()
  t["a"].incl((x, 2))
  if (1, 2) in t["a"]: symexTarget("hit")
proc tb1d(x: int) =
  var t: Table[string, HashSet[(int, int)]]
  t["a"] = initHashSet[(int, int)]()
  t["a"].incl((x, 2))
  if (1, 2) in t["a"] and x != 1: symexTarget("hit")
proc tb2(x: int) =
  var t: Table[int, HashSet[(int8, bool)]]
  var h: HashSet[(int8, bool)]
  h.incl((3'i8, true))
  h.incl((3'i8, x > 0))
  t[x] = h
  if t.hasKey(4) and t[4].len == 1: symexTarget("hit")
proc tb2d(x: int) =
  var t: Table[int, HashSet[(int8, bool)]]
  var h: HashSet[(int8, bool)]
  h.incl((3'i8, true))
  h.incl((3'i8, x > 0))
  t[x] = h
  if t.hasKey(-4) and t[-4].len == 1: symexTarget("hit")
type Pt = object
  a: int16
  b: char
proc tb3(t: Table[string, HashSet[Pt]]; x: int16) =
  if "k" in t and Pt(a: x, b: 'q') in t["k"] and t["k"].len == 1 and
     x < -9: symexTarget("hit")
proc tb3d(t: Table[string, HashSet[Pt]]; x: int16) =
  if "k" in t and Pt(a: x, b: 'q') in t["k"] and t["k"].len == 0:
    symexTarget("hit")
# still declined: a record whose `hash` is a user's, as a Table value
type PU = tuple[a: int]
proc hash(p: PU): Hash = hash(p.a div 2)
proc tu1(t: Table[string, HashSet[PU]]) =
  if t.hasKey("a") and t["a"].len == 2: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81i: a ref element with an address-only hash; a record-set Table value":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 736
  test "a ref element: incl, len":
    sat(rf1); unsat(rf1d)
  test "a ref element: one object one member, equal fields two":
    sat(rf2); unsat(rf2d)
  test "a ref element: a member mutated after incl is found":
    sat(rf3); unsat(rf3d)
  test "a ref element: a fresh object with equal fields is not found":
    sat(rf4); unsat(rf4d)
  test "a ref element: nil is a member":
    sat(rf5); unsat(rf5d)
  test "a ref element: input refs are one member when they alias":
    sat(rf6); unsat(rf6d)
  test "a ref element: set ==":
    sat(rf7); unsat(rf7d)
  test "a ref element: hash(addr x[]), excl through an alias":
    sat(ra1); unsat(ra1d)
  test "a ref element declines by name: a field hash, a user ==, a global in hash":
    pinDecline(rq1, declKey, seUnsupportedSetCharInterop)
    pinDecline(re1, declKey, seUnsupportedSetCharInterop)
    pinDecline(rg1, declKey, seUnsupportedSetCharInterop)
  test "a record set as a Table value: a free table":
    sat(tv1); unsat(tv1d); sat(tv2); unsat(tv2d)
  test "a record set as a Table value: built":
    sat(tb1); unsat(tb1d); sat(tb2); unsat(tb2d)
  test "a record set as a Table value: an object element":
    sat(tb3); unsat(tb3d)
  test "a record set of a user hash as a Table value declines by name":
    pinDecline(tu1, declKey, feUnsupportedWitnessType)
