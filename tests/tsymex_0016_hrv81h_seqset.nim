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

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81h: seq-element sets, float-set ==, toHashSet":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 720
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
