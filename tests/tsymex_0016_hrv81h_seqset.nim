## RFC-0016 HRV-81h: a `HashSet` of a seq element; `==` of a float-element
## set; `toHashSet` of more shapes.
## Native semantics (Nim 2.2.10, c and cpp; sets.nim, hashes.nim): a seq
## member is found by `hash` (over the elements) and system's `==` (equal
## lengths, equal elements), so `@[0]` and `@[0, 0]` are two members. `s ==
## t` is `s.counter == t.counter and s <= t`, and `<=` asks `contains` of
## every member of `s`: a NaN member is never found, so a float set holding
## a NaN is `==` to no set, itself included. Each exact shape is `pinFind`
## (native replay) with a reachable and a refuting twin.
import std/[unittest, strutils, sets, hashes]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv81h_seqset")

# ---- (1) a seq element --------------------------------------------------
proc sq1(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[x]
  s.incl @[1]
  if s.len == 1: symexTarget("hit")
proc sq1d(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[x]
  s.incl @[1]
  if s.len == 1 and x != 1: symexTarget("hit")
proc sq2(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[x, 2]
  if @[1, 2] in s: symexTarget("hit")
proc sq2d(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[x, 2]
  if @[1, 2] in s and x > 1: symexTarget("hit")
# the length is part of the member: `@[x]` and `@[x, x]` are two
proc sq3(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[x]
  s.incl @[x, x]
  if s.len == 2 and x == 0: symexTarget("hit")
proc sq3d(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[x]
  s.incl @[x, x]
  if s.len == 1: symexTarget("hit")
proc sq4(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[1, 2]
  let a = if x > 0: @[1, 2] else: @[3]
  if a in s: symexTarget("hit")
proc sq4d(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[1, 2]
  let a = if x > 0: @[1, 2] else: @[3]
  if a in s and x <= 0: symexTarget("hit")
# an input's seq has no length bound: no key
proc sqp(a: seq[int]) =
  var s: HashSet[seq[int]]
  s.incl @[1, 2]
  if a in s: symexTarget("hit")
proc sq5(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[1]
  s.incl @[2]
  s.excl @[x]
  if s.len == 1 and x != 2: symexTarget("hit")
proc sq5d(x: int) =
  var s: HashSet[seq[int]]
  s.incl @[1]
  s.incl @[2]
  s.excl @[x]
  if s.len == 1 and x != 1 and x != 2: symexTarget("hit")
proc sq6(x: int) =
  var a, b: HashSet[seq[int]]
  a.incl @[1, 2]
  b.incl @[x, 2]
  if a == b: symexTarget("hit")
proc sq6d(x: int) =
  var a, b: HashSet[seq[int]]
  a.incl @[1, 2]
  b.incl @[x, 2]
  if a == b and x != 1: symexTarget("hit")
proc sq7(x: int8) =
  var s: HashSet[seq[int8]]
  s.incl @[x, 3'i8]
  if @[4'i8, 3'i8] in s: symexTarget("hit")
proc sq7d(x: int8) =
  var s: HashSet[seq[int8]]
  s.incl @[x, 3'i8]
  if @[4'i8, 3'i8] in s and x != 4: symexTarget("hit")
proc sq8(x: int) =
  var s: HashSet[seq[string]]
  s.incl @["p"]
  s.incl @[(if x > 0: "p" else: "q")]
  if s.len == 2: symexTarget("hit")
proc sq8d(x: int) =
  var s: HashSet[seq[string]]
  s.incl @["p"]
  s.incl @[(if x > 0: "p" else: "q")]
  if s.len == 2 and x > 0: symexTarget("hit")
proc sq9(x: int) =
  let s = toHashSet(@[@[x], @[1]])
  if s.len == 1: symexTarget("hit")
proc sq9d(x: int) =
  let s = toHashSet(@[@[x], @[1]])
  if s.len == 1 and x != 1: symexTarget("hit")
# still declined: a free seq-element set, and a seq leaf of a tuple element
proc sqf(s: HashSet[seq[int]]) =
  if s.len == 1: symexTarget("hit")
proc sqt(x: int) =
  var s: HashSet[(int, seq[int])]
  s.incl((1, @[x]))
  if s.len == 1: symexTarget("hit")

# an untouched call result with a seq-element set field: its free retSym
# allocates a free seq-element set, which declines (it was a sort-mismatch
# `weInternalWalkerFault` once the zero took the sequence sort)
type
  SqvK = enum sqA, sqB
  SQV = object
    case k: SqvK
    of sqB: b: int
    else: a: HashSet[seq[int]]
proc mkSqv(x: int): SQV = discard x
proc sqv(x: int) =
  let r = mkSqv(x)
  if r.k == sqA and r.a.len == 0 and x > 0: symexTarget("hit")

# ---- (4) set `==` of a float element -----------------------------------
proc fq1(x: float) =
  var a, b: HashSet[float]
  a.incl 1.0; b.incl x
  if a == b: symexTarget("hit")
proc fq1d(x: float) =
  var a, b: HashSet[float]
  a.incl 1.0; b.incl x
  if a == b and x != 1.0: symexTarget("hit")
# a set holding a NaN is `==` to no set, itself included
proc fq2(x: float) =
  var a: HashSet[float]
  a.incl x
  if a != a: symexTarget("hit")
proc fq2d(x: float) =
  var a: HashSet[float]
  a.incl x
  if a != a and x == x: symexTarget("hit")
# `-0.0` and `0.0` are one member
proc fq3(x: float) =
  var a, b: HashSet[float]
  a.incl x; b.incl 0.0
  if a == b and 1.0 / x < 0.0: symexTarget("hit")
proc fq3d(x: float) =
  var a, b: HashSet[float]
  a.incl x; b.incl 0.0
  if a == b and x > 0.0: symexTarget("hit")
# an `excl` of a NaN removes nothing
proc fq4(x: float) =
  var a = toHashSet([1.0])
  a.incl x; a.excl x
  if a != toHashSet([1.0]) and x != 1.0: symexTarget("hit")
proc fq4d(x: float) =
  var a = toHashSet([1.0])
  a.incl x; a.excl x
  if a != toHashSet([1.0]) and x != 1.0 and x == x: symexTarget("hit")
proc fq5(x: float32) =
  var a, b: HashSet[float32]
  a.incl x; b.incl x
  if a != b: symexTarget("hit")
proc fq5d(x: float32) =
  var a, b: HashSet[float32]
  a.incl x; b.incl x
  if a != b and x == x: symexTarget("hit")
# a free set: its NaN member is rendered
proc fq6(s: HashSet[float]) =
  if s.len == 1 and s != s: symexTarget("hit")
proc fq6d(s: HashSet[float]) =
  if s.len == 1 and s != s and 0.0 in s: symexTarget("hit")

# ---- (5) toHashSet of a string and of a long array ----------------------
proc ts1(x: char) =
  let s = toHashSet("abca")
  if x in s and s.len == 3 and x > 'b': symexTarget("hit")
proc ts1d(x: char) =
  let s = toHashSet("abca")
  if x in s and x > 'c': symexTarget("hit")
proc ts2(t: string) =
  if t.len != 3: return
  let s = toHashSet(t)
  if s.len == 1: symexTarget("hit")
proc ts2d(t: string) =
  if t.len != 2: return
  let s = toHashSet(t)
  if s.len == 3 or (s.len == 1 and t[0] != t[1]): symexTarget("hit")
proc ta1(x: int) =
  var a: array[70, int]
  a[69] = x
  let s = toHashSet(a)
  if s.len == 2 and x in s: symexTarget("hit")
proc ta1d(x: int) =
  var a: array[70, int]
  a[69] = x
  let s = toHashSet(a)
  if s.len == 2 and x == 0: symexTarget("hit")

# a loop of 70 trips needs an unwind budget past the default 5
proc wideUnwind(): SymexSettings =
  result = pinSettingsConst
  result.budget.maxLoopUnwind = 72
const wide = wideUnwind()

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81h: seq-element sets, float-set ==, toHashSet":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 694
  test "a seq element: incl, in, len":
    sat(sq1); unsat(sq1d); sat(sq2); unsat(sq2d)
  test "a seq element: the length is part of the member":
    sat(sq3); unsat(sq3d)
  test "a seq element: a branch-merged seq as the probe":
    sat(sq4); unsat(sq4d)
  test "a seq parameter as the probe declines by name":
    pinDecline(sqp, declKey, seUnsupportedSetCharInterop)
  test "a seq element: excl":
    sat(sq5); unsat(sq5d)
  test "a seq element: set ==":
    sat(sq6); unsat(sq6d)
  test "a seq element: int8 and string elements":
    sat(sq7); unsat(sq7d); sat(sq8); unsat(sq8d)
  test "a seq element: toHashSet of a seq of seqs":
    sat(sq9); unsat(sq9d)
  test "a free seq-element set declines by name":
    pinDecline(sqf, declKey, feUnsupportedWitnessType)
  test "a seq leaf of a tuple element declines by name":
    pinDecline(sqt, declKey, seUnsupportedSetCharInterop)
  test "float set ==: equal members, -0.0 and 0.0, NaN never ==":
    sat(fq1); unsat(fq1d); sat(fq2); unsat(fq2d); sat(fq3); unsat(fq3d)
  test "float set ==: excl of a NaN, float32":
    sat(fq4); unsat(fq4d); sat(fq5); unsat(fq5d)
  test "float set ==: a free set holding a NaN":
    sat(fq6); unsat(fq6d)
  test "toHashSet of a string":
    sat(ts1); unsat(ts1d); sat(ts2); unsat(ts2d)
  test "toHashSet of an array past 64 elements":
    check pinFind(ta1, tLabel("hit"), wide).status == sxSat
    check pinFind(ta1d, tLabel("hit"), wide).status == sxUnsat
    # at the default budget the loop is honestly cut (not a wrong verdict)
    pinDecline(ta1, declKey, beBudgetExhausted, needle = "maxLoopUnwind")
  test "an untouched call result with a seq-element set field declines by name (no walker fault)":
    pinDecline(sqv, declKey, seUnsupportedSetCharInterop)
