## RFC-0016 HRV-81d: a `HashSet[float]` / `HashSet[float32]` is backed.
## Native semantics (sets.nim, setimpl.nim, hashcommon.nim, hashes.nim, Nim
## 2.2.10): `hash(x: float)` hashes `x + 0.0`, so `-0.0` and `0.0` hash alike,
## and `==` makes them one member. A lookup compares the hash and then
## `key == key`, which is false for a NaN: `incl(s, NaN)` inserts a new entry
## every time (`len` grows), and `contains`/`excl` of a NaN find nothing. A
## `float32` element hashes through the same `hash(float)`.
## Each shape is `pinFind` (native replay on c and cpp), with a reachable and
## a refuting twin. It was `sxUnknown` `seUnsupportedSetCharInterop`.
import std/[unittest, strutils, sets, sequtils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

# a free set parameter
proc p1(s: HashSet[float]) =
  if s.len == 2 and 1.5 in s and 2.5 notin s: symexTarget("hit")
proc p1d(s: HashSet[float]) =
  if s.len == 1 and 1.5 in s and 2.5 in s: symexTarget("hit")
proc p2(s: HashSet[float]) =
  # card is len
  if s.card == 3 and 0.5 in s: symexTarget("hit")
proc p2d(s: HashSet[float]) =
  if s.card == 0 and 0.5 in s: symexTarget("hit")
proc p3(s: HashSet[float]; x: float) =
  # a symbolic member
  if s.len == 1 and x in s and x > 10.0: symexTarget("hit")
proc p3d(s: HashSet[float]; x: float) =
  # a NaN is never found
  if x in s and x != x: symexTarget("hit")
proc p4(s: HashSet[float]) =
  # -0.0 finds the member 0.0 (one member)
  if s.len == 1 and -0.0 in s: symexTarget("hit")
proc p4d(s: HashSet[float]) =
  if s.len == 1 and -0.0 in s and 0.0 notin s: symexTarget("hit")
proc p5(s: HashSet[float]) =
  var t = s
  t.excl 1.5
  if s.len == 3 and t.len == 2: symexTarget("hit")
proc p5d(s: HashSet[float]) =
  var t = s
  t.excl 1.5
  if 1.5 in s and t.len == s.len: symexTarget("hit")
proc p6(s: HashSet[float]) =
  var t = s
  t.incl 4.0
  if t.len == s.len and s.len == 2: symexTarget("hit")
proc p6d(s: HashSet[float]) =
  var t = s
  t.incl 4.0
  if t.len == s.len and 4.0 notin s: symexTarget("hit")

# a local set: NaN and the signed zero
proc l1(x: float) =
  # a NaN incl adds an entry every time
  var s: HashSet[float]
  s.incl x
  s.incl x
  if s.len == 2: symexTarget("hit")
proc l1d(x: float) =
  var s: HashSet[float]
  s.incl x
  s.incl x
  if s.len == 2 and x == x: symexTarget("hit")
proc l2(x: float) =
  # ... and no lookup finds it
  var s: HashSet[float]
  s.incl x
  if x notin s: symexTarget("hit")
proc l2d(x: float) =
  var s: HashSet[float]
  s.incl x
  if x notin s and x == x: symexTarget("hit")
proc l3(x: float) =
  # excl of a NaN removes nothing
  var s: HashSet[float]
  s.incl x
  s.excl x
  if s.len == 1: symexTarget("hit")
proc l3d(x: float) =
  var s: HashSet[float]
  s.incl x
  s.excl x
  if s.len == 1 and x == x: symexTarget("hit")
proc l4(x: float) =
  # -0.0 and 0.0 are one member
  var s: HashSet[float]
  s.incl x
  s.incl 0.0
  if s.len == 1 and 1.0 / x < 0.0: symexTarget("hit")
proc l4d(x: float) =
  var s: HashSet[float]
  s.incl x
  s.incl 0.0
  if s.len == 2 and x == 0.0: symexTarget("hit")
proc l5(x: float) =
  var s: HashSet[float]
  s.incl x
  s.incl 0.0
  if s.len == 2 and x == x and x > 0.0: symexTarget("hit")
proc l5d(x: float) =
  var s: HashSet[float]
  s.incl x
  s.incl 0.0
  if s.len == 2 and x == -0.0: symexTarget("hit")

# float32
proc f1(s: HashSet[float32]) =
  if s.len == 2 and 1.5'f32 in s: symexTarget("hit")
proc f1d(s: HashSet[float32]) =
  if s.len == 0 and 1.5'f32 in s: symexTarget("hit")
proc f2(x: float32) =
  var s: HashSet[float32]
  s.incl x
  s.incl x
  if s.len == 2 and x notin s: symexTarget("hit")
proc f2d(x: float32) =
  var s: HashSet[float32]
  s.incl x
  s.incl x
  if s.len == 2 and x == x: symexTarget("hit")
proc f3(x: float32) =
  var s: HashSet[float32]
  s.incl x
  s.incl -0.0'f32
  if s.len == 1 and x == 0.0'f32: symexTarget("hit")
proc f3d(x: float32) =
  var s: HashSet[float32]
  s.incl x
  s.incl -0.0'f32
  if s.len == 1 and x != 0.0'f32: symexTarget("hit")

# a heap field
type
  FHeap = object
    fs: HashSet[float]
  FOuter = object
    next: ref FHeap

proc h1(p: ref FOuter) =
  if p != nil and p.next != nil and p.next.fs.len == 2 and
     2.0 in p.next.fs: symexTarget("hit")
proc h1d(p: ref FOuter) =
  if p != nil and p.next != nil and p.next.fs.len == 0 and
     2.0 in p.next.fs: symexTarget("hit")

# a Table value
proc t1(t: Table[string, HashSet[float]]) =
  if t.len == 1 and t.hasKey("a") and t["a"].len == 2 and 3.5 in t["a"]:
    symexTarget("hit")
proc t1d(t: Table[string, HashSet[float]]) =
  if t.hasKey("a") and t["a"].len == 0 and 3.5 in t["a"]: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81d: HashSet[float]":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 661
  test "a free set parameter":
    sat(p1); unsat(p1d)
  test "card is len":
    sat(p2); unsat(p2d)
  test "a symbolic member; a NaN is never found":
    sat(p3); unsat(p3d)
  test "-0.0 and 0.0 are one member of a free set":
    sat(p4); unsat(p4d)
  test "excl and incl on a free set":
    sat(p5); unsat(p5d); sat(p6); unsat(p6d)
  test "a NaN incl adds an entry every time":
    sat(l1); unsat(l1d)
  test "no lookup finds a NaN":
    sat(l2); unsat(l2d)
  test "excl of a NaN removes nothing":
    sat(l3); unsat(l3d)
  test "-0.0 and 0.0 are one member of a local set":
    sat(l4); unsat(l4d); sat(l5); unsat(l5d)
  test "float32":
    sat(f1); unsat(f1d); sat(f2); unsat(f2d); sat(f3); unsat(f3d)
  test "a heap field":
    sat(h1); unsat(h1d)
  test "a Table value":
    sat(t1); unsat(t1d)
