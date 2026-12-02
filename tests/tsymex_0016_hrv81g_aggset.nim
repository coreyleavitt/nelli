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

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-81g: toHashSet, distinct bases, set ==":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 703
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
