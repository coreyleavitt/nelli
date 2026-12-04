## RFC-0016 HRV-79l: an element store beside a closure that shifts the
## captured seq with `delete` and then shrinks it (`setLen` down, `pop`) or
## stores into it.
##
## Native (probed on Nim 2.2.10, c and cpp identical, handoff entry HRV-79l):
## `delete` moves the elements down inside the same buffer, a later `setLen`
## down or `pop` keeps that buffer, and the closure's own `s[j] = v` writes
## it; `s[i] = g()` (the bounds check reads the ENTRY length) lands in the
## retained buffer after the call: inside the new length it is read, past it
## the slot is unread and a regrow zeroes it. Declined by name (HRV-79n): a
## copy shifted and assigned back, a shifted string seq (HRV-79k's x1, x2, x4).
## The element values here are literals. A sat query that reads a shifted
## element equal to the symbolic input timed out in Z3 until HRV-79n (the
## write-back equated a fresh seq with `delete`'s `lambda`); those shapes are
## pinned in `tsymex_0016_hrv79n_shiftbind`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc n1(a: int) =       # delete(0), setLen(1): the store at the old last slot
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.setLen(1); 5)
  s[3] = g()
  if s.len == 1 and s[0] == 2: symexTarget("hit")
proc n1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.setLen(1); 5)
  s[3] = g()
  if s.len != 1 or s[0] != 2: symexTarget("hit")
proc n2(a: int) =       # delete, then pop: the store inside the new length
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); discard s.pop(); 5)
  s[0] = g()
  if s.len == 2 and s[0] == 5 and s[1] == 3: symexTarget("hit")
proc n2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); discard s.pop(); 5)
  s[0] = g()
  if s[0] == 2 or s.len != 2: symexTarget("hit")
proc n3(a: int) =       # the regrow zeroes the slot past the new length
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); discard s.pop(); 5)
  s[3] = g()
  s.setLen(4)
  if s[0] == 2 and s[1] == 3 and s[2] == 0 and s[3] == 0: symexTarget("hit")
proc n3d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); discard s.pop(); 5)
  s[3] = g()
  s.setLen(4)
  if s[3] == 5 or s[2] == 4: symexTarget("hit")
proc n4(a: int) =       # delete, then the closure's own store, the old last slot
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[0] = 9; 5)
  s[3] = g()
  if s.len == 3 and s[0] == 9 and s[1] == 3 and s[2] == 4: symexTarget("hit")
proc n4d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[0] = 9; 5)
  s[3] = g()
  if s.len != 3 or s[0] != 9 or s[2] == 5: symexTarget("hit")
proc n5(a: int) =       # the outer store lands after the closure's own store
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[2] = 9; 5)
  s[2] = g()
  if s.len == 3 and s[0] == 2 and s[2] == 5: symexTarget("hit")
proc n5d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[2] = 9; 5)
  s[2] = g()
  if s[2] == 9: symexTarget("hit")
proc n6(a: int) =       # delete, store, setLen down
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[0] = 7; s.setLen(1); 5)
  s[2] = g()
  if s.len == 1 and s[0] == 7: symexTarget("hit")
proc n6d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s[0] = 7; s.setLen(1); 5)
  s[2] = g()
  s.setLen(3)
  if s[0] != 7 or s[2] != 0: symexTarget("hit")
proc n7(a: int) =       # delete, setLen down, store inside it
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.setLen(2); s[1] = 9; 5)
  s[0] = g()
  if s.len == 2 and s[0] == 5 and s[1] == 9: symexTarget("hit")
proc n7d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); s.setLen(2); s[1] = 9; 5)
  s[0] = g()
  if s[1] == 3 or s[0] == 2: symexTarget("hit")
proc n8(a, k: int) =    # a symbolic outer index after delete and pop
  if a > 100 or a < -100: return
  if k < 0 or k > 3: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); discard s.pop(); 5)
  s[k] = g()
  if s.len == 2 and s[1] == 5: symexTarget("hit")
proc n8d(a, k: int) =
  if a > 100 or a < -100: return
  if k < 0 or k > 3: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); discard s.pop(); 5)
  s[k] = g()
  if s[1] == 5 and k != 1: symexTarget("hit")
proc n9(a: int) =       # pop, then delete, then a store
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (discard s.pop(); s.delete(0); s[1] = 7; 5)
  s[3] = g()
  if s.len == 2 and s[0] == 2 and s[1] == 7: symexTarget("hit")
proc n9d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (discard s.pop(); s.delete(0); s[1] = 7; 5)
  s[3] = g()
  if s.len != 2 or s[1] != 7: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-79l: a closure that shifts the seq, then shrinks or stores into it":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 696
  test "delete, then setLen down: the store at the old last slot":
    sat(n1); unsat(n1d)
  test "delete, then pop: the store inside the new length":
    sat(n2); unsat(n2d)
  test "delete, then pop: a regrow zeroes the slot past the new length":
    sat(n3); unsat(n3d)
  test "delete, then the closure's own store":
    sat(n4); unsat(n4d)
  test "the outer store lands after the closure's own store":
    sat(n5); unsat(n5d)
  test "delete, a store, then setLen down":
    sat(n6); unsat(n6d)
  test "delete, setLen down, then a store inside it":
    sat(n7); unsat(n7d)
  test "a symbolic outer index":
    sat(n8); unsat(n8d)
  test "pop, then delete, then a store":
    sat(n9); unsat(n9d)
