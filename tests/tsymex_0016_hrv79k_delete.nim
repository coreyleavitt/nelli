## RFC-0016 HRV-79k: an element store beside a closure that calls `delete`
## (the order-keeping removal) on the captured seq.
##
## Native (probed on Nim 2.2.10, c and cpp, handoff entry HRV-79k): `delete`
## moves the elements after `i` down one inside the same buffer and shrinks
## the length, so `s[i] = g()` (the bounds check reads the ENTRY length) lands
## in the retained buffer exactly as after a `setLen` down or a `pop`: an
## index at or past the new length is unread, a regrow zeroes it. Exact here:
## the shift alone, twice, and `del`; a shrink after the shift since HRV-79l.
## A copy shifted and assigned back (HRV-79o, probed c and cpp, debug,
## release and ASan, the shape of x1/x2): the store lands in the NEW buffer at
## an index inside it, and at the new length it wrote spare capacity natively
## on every backend and build; the model does not track capacity, so that
## index is halted as undefined (`ubArrayOutOfBounds`). Declined by name
## (HRV-79n): a grow PAST the entry length (capacity; HRV-79i's d6).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc m1(a: int) =       # delete(0), the store at the old last slot
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  if s.len == 3 and s[0] == 2 and s[1] == 3 and s[2] == 4: symexTarget("hit")
proc m1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  if s.len == 3 and s[2] == 5: symexTarget("hit")
proc m2(a: int) =       # delete(1), the store at the front
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(1); 5)
  s[0] = g()
  if s.len == 3 and s[0] == 5 and s[1] == 3 and s[2] == 4: symexTarget("hit")
proc m2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(1); 5)
  s[0] = g()
  if s[0] == a and a != 5: symexTarget("hit")
proc m3(a: int) =       # the store inside the new length, a shifted slot
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[1] = g()
  if s.len == 3 and s[0] == 2 and s[1] == 5 and s[2] == 4: symexTarget("hit")
proc m3d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[1] = g()
  if s[1] == 3: symexTarget("hit")
proc m4(a: int) =       # a symbolic index
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[a] = g()
  if a == 3 and s.len == 3 and s[0] == 2 and s[2] == 4: symexTarget("hit")
proc m4d(a: int) =
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[a] = g()
  if a == 3 and s[2] == 5: symexTarget("hit")
proc m4b(a: int) =
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[a] = g()
  if a == 1 and s[1] == 5 and s[0] == 2 and s[2] == 4: symexTarget("hit")
proc m4bd(a: int) =
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[a] = g()
  if a == 1 and s[1] == 3: symexTarget("hit")
proc m5(a: int) =       # the regrow zeroes the slot past the new length
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  s.setLen(4)
  if s[3] == 0 and s[2] == 4 and s[0] == 2: symexTarget("hit")
proc m5d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  s.setLen(4)
  if s[3] == 5: symexTarget("hit")
proc m6(a: int) =       # two deletes
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.delete(0); 5)
  s[3] = g()
  if s.len == 2 and s[0] == 3 and s[1] == 4: symexTarget("hit")
proc m6d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.delete(0); 5)
  s[3] = g()
  if s.len == 2 and s[0] == 2: symexTarget("hit")
proc m7(a: int) =       # delete, then a setLen down
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.setLen(1); 5)
  s[3] = g()
  if s.len == 1 and s[0] == 2: symexTarget("hit")
proc m8(a: int) =       # delete, then a pop
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); discard s.pop(); 5)
  s[3] = g()
  if s.len == 2 and s[0] == 2 and s[1] == 3: symexTarget("hit")
proc m10(a: int) =      # `del` (swap with the last): the store at the old last slot
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.del(0); 5)
  s[3] = g()
  if s.len == 3 and s[0] == 4 and s[1] == 2 and s[2] == 3: symexTarget("hit")
proc m10d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.del(0); 5)
  s[3] = g()
  if s.len == 3 and s[0] == a and a != 4: symexTarget("hit")
proc m11(a: int) =      # the entry length decides the bounds check
  var s = @[10, 20, 30, 40]
  let g = proc (): int = (s.delete(0); 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 4: symexTarget("hit")
proc m11d(a: int) =
  var s = @[10, 20, 30, 40]
  let g = proc (): int = (s.delete(0); 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 0 and a < 4: symexTarget("hit")
proc m12(a: int) =      # delete applied in h
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  let h = proc (k: proc (): int): int = k()
  s[3] = h(g)
  if s.len == 3 and s[2] == 4: symexTarget("hit")
proc m12d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  let h = proc (k: proc (): int): int = k()
  s[3] = h(g)
  if s.len == 3 and s[2] == 5: symexTarget("hit")

# A copy shifted and assigned back: the store at the new length is undefined.
proc x1(a: int) =       # a copy shifted, then assigned back
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc x1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  if s.len == 4: symexTarget("hit")
proc x2(a: int) =       # a shift, then a copy of the result assigned back
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc x2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[3] = g()
  if s.len != 3: symexTarget("hit")
proc x1i(a: int) =      # the same, the store inside the new length
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[2] = g()
  if s.len == 3 and s[0] == 2 and s[2] == 5: symexTarget("hit")
proc x1id(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[2] = g()
  if s.len == 3 and s[2] == 4: symexTarget("hit")
proc x2i(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[2] = g()
  if s.len == 3 and s[0] == 2 and s[2] == 5: symexTarget("hit")
proc x2id(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[2] = g()
  if s.len == 3 and s[2] == 4: symexTarget("hit")
proc m13(a: int) =      # a grow after the delete, back to the entry length
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.add 8; 5)
  s[3] = g()
  if s.len == 4 and s[0] == 2 and s[2] == 4 and s[3] == 5: symexTarget("hit")
proc m13d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.add 8; 5)
  s[3] = g()
  if s[3] == 8: symexTarget("hit")
proc x4(a: int) =       # a string seq (exact since HRV-79o: a string slot past the new length behaves as an int's)
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); 5)
  s[2] = $g()
  if s.len == 2 and s[0] == "y" and s[1] == "z": symexTarget("hit")
proc x4d(a: int) =
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.delete(0); 5)
  s[2] = $g()
  if s.len == 2 and s[1] == "5": symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79k")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79k: a closure that deletes from the seq beside an element store":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 677
  test "delete(0), the store at the old last slot":
    sat(m1); unsat(m1d)
  test "delete(1), the store at the front":
    sat(m2); unsat(m2d)
  test "the store inside the new length lands in the shifted slot":
    sat(m3); unsat(m3d)
  test "a symbolic index":
    sat(m4); unsat(m4d); sat(m4b); unsat(m4bd)
  test "a regrow zeroes the slot past the new length":
    sat(m5); unsat(m5d)
  test "two deletes":
    sat(m6); unsat(m6d)
  test "del (swap with the last)":
    sat(m10); unsat(m10d)
  test "the entry length decides the bounds check":
    sat(m11); unsat(m11d)
  test "a grow back to the entry length after the delete (the replaced path)":
    # native (c and cpp alike): no reallocation, the store lands after the add
    sat(m13); unsat(m13d)
  test "delete applied in h":
    sat(m12); unsat(m12d)
  test "delete, then setLen down (exact since HRV-79l; twins in hrv79l_shiftshrink)":
    sat(m7)
  test "delete, then pop (exact since HRV-79l; twins in hrv79l_shiftshrink)":
    sat(m8)

suite "HRV-79k/79o: a copy shifted and assigned back":
  test "a store inside the new length is exact, its twin refutes":
    check pinFind(x1i, tLabel("hit")).status == sxSat
    check pinFind(x1id, tLabel("hit")).status == sxUnsat
    check pinFind(x2i, tLabel("hit")).status == sxSat
    check pinFind(x2id, tLabel("hit")).status == sxUnsat
  test "a store at the new length is a store into spare capacity (HRV-79o S1)":
    # x1: `var t = s` and `s = t` agree on capacity 4 (probed: eqcopy then
    # eqsink; ASan clean at index 3): defined, exact.
    check pinFind(x1, tLabel("hit")).status == sxSat
    check pinFind(x1d, tLabel("hit")).status == sxUnsat
  test "a cursor copied back: the store at the new length is spare (HRV-79o S4)":
    # `t` is a cursor and `s = t` is `=copy` of s's own payload (probed,
    # nimcache): capacity 4, ASan clean at index 3.
    check pinFind(x2, tLabel("hit")).status == sxSat
    check pinFind(x2d, tLabel("hit")).status == sxUnsat
    check symexFind(x2, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "the inside-length twins reach no undefined access":
    check symexFind(x1i, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check symexFind(x2i, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "the new-length store of x1 is inside its capacity: no undefined access":
    check symexFind(x1, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat

suite "HRV-79k: declined by name":
  test "a shifted string seq is exact since HRV-79o":
    check pinFind(x4, tLabel("hit")).status == sxSat
    check pinFind(x4d, tLabel("hit")).status == sxUnsat
