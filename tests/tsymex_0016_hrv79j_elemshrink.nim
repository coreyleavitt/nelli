## RFC-0016 HRV-79j: an element store whose value applies a closure that
## shrinks or replaces the captured seq.
##
## Native (probed on Nim 2.2.10, c and cpp, `--mm:orc`, debug and
## `-d:release`, all four runs identical): `s[i] = g()` checks `i` against
## the length BEFORE the call.
##   - `g` shrinks `s` (`setLen` down, `pop`, `delete`): no IndexDefect for
##     any index the entry length admitted; the store goes into the retained
##     buffer, and `s` is left at the shrunk length. A slot written past the
##     new length is unread (`s[i]` raises), and a regrow (`setLen`, `add`)
##     zeroes or overwrites it.
##   - `g` reassigns `s` whole: the store lands in the NEW buffer.
##   - `g` grows `s` past its capacity: c keeps the store, cpp loses it, so
##     growth stays declined (`ceCaptureByRefUnmodelled`).
## A reassignment to a shorter seq, stored at an index past its length,
## writes outside the new buffer: undefined since HRV-79o (`ubArrayOutOfBounds`,
## a halt; c and cpp agree, and the capacity of the replacement is not tracked).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc j1(a: int) =       # setLen down, the store index is the new length
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s.setLen(1); 5)
  s[1] = g()
  if s.len == 1 and s[0] == a: symexTarget("hit")
proc j1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s.setLen(1); 5)
  s[1] = g()
  if s.len == 3: symexTarget("hit")
proc j2(a: int) =       # setLen(0), applied in h; the store is past the length
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.setLen(0); 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s.len == 0 and a > 0: symexTarget("hit")
proc j2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.setLen(0); 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s.len == 1: symexTarget("hit")
proc j3(a: int) =       # pop, the stored index still live
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (discard s.pop(); 5)
  s[0] = g()
  if s.len == 2 and s[0] == 5 and s[1] == 0: symexTarget("hit")
proc j3d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (discard s.pop(); 5)
  s[0] = g()
  if s.len == 2 and s[0] == a and a != 5: symexTarget("hit")
proc j3b(a: int) =      # pop, the stored index is the popped slot: no defect
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (discard s.pop(); 5)
  s[2] = g()
  if s.len == 2 and s[0] == a and s[1] == 0: symexTarget("hit")
proc j3bd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (discard s.pop(); 5)
  s[2] = g()
  if s.len == 3: symexTarget("hit")
proc j4(a: int) =       # a symbolic index, g shrinks to 2
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.setLen(2); 5)
  s[a] = g()
  if a == 3 and s.len == 2 and s[1] == 2: symexTarget("hit")
proc j4d(a: int) =
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.setLen(2); 5)
  s[a] = g()
  if a == 3 and s.len == 4: symexTarget("hit")
proc j4b(a: int) =
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.setLen(2); 5)
  s[a] = g()
  if a == 1 and s[1] == 5 and s[0] == 1 and s.len == 2: symexTarget("hit")
proc j4bd(a: int) =
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s.setLen(2); 5)
  s[a] = g()
  if a == 1 and s[1] == 2: symexTarget("hit")
proc j5(a: int) =       # the slot past the new length is gone after a regrow
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.setLen(1); 5)
  s[2] = g()
  s.setLen(4)
  if s[2] == 0 and s[1] == 0 and s[0] == a: symexTarget("hit")
proc j5d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.setLen(1); 5)
  s[2] = g()
  s.setLen(4)
  if s[2] == 5: symexTarget("hit")
proc j5b(a: int) =      # ... and so is it after an add
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.setLen(1); 5)
  s[2] = g()
  s.add 9
  s.add 8
  if s.len == 3 and s[1] == 9 and s[2] == 8: symexTarget("hit")
proc j5bd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.setLen(1); 5)
  s[2] = g()
  s.add 9
  s.add 8
  if s.len == 3 and s[2] == 5: symexTarget("hit")
proc j6(a: int) =       # the entry length still decides the bounds check
  var s = @[10, 20, 30]
  let g = proc (): int = (s.setLen(1); 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 3: symexTarget("hit")
proc j6d(a: int) =
  var s = @[10, 20, 30]
  let g = proc (): int = (s.setLen(1); 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 0 and a < 3: symexTarget("hit")
proc j7(a: int) =       # reassign (a seq of the same length)
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s = @[7, 8, 9]; 5)
  s[0] = g()
  if s[0] == 5 and s[1] == 8 and s[2] == 9: symexTarget("hit")
proc j7d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s = @[7, 8, 9]; 5)
  s[0] = g()
  if s[1] == 0: symexTarget("hit")
proc j8(a: int) =       # reassign shorter, the store inside it
  if a > 100 or a < -100: return
  var s = @[a, 0, 1, 2]
  let g = proc (): int = (s = @[7, 8]; 5)
  s[1] = g()
  if s.len == 2 and s[0] == 7 and s[1] == 5: symexTarget("hit")
proc j8d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1, 2]
  let g = proc (): int = (s = @[7, 8]; 5)
  s[1] = g()
  if s[0] == a and a != 7: symexTarget("hit")
proc j9(a: int) =       # reassign shorter, symbolic index: some indices decline
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s = @[7, 8]; 5)
  s[a] = g()
  if a == 1 and s[1] == 5 and s[0] == 7: symexTarget("hit")
proc j9d(a: int) =
  if a > 3 or a < 0: return
  var s = @[1, 2, 3, 4]
  let g = proc (): int = (s = @[7, 8]; 5)
  s[a] = g()
  if a == 1 and s[1] == 8: symexTarget("hit")
proc j10(a: int) =      # delete (shifts, shrinks)
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  if s.len == 3 and s[0] == 2 and s[2] == 4: symexTarget("hit")
proc j10d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); 5)
  s[3] = g()
  if s.len == 3 and s[2] == 5: symexTarget("hit")

proc k2(a: int) =       # a closure's setLen alone, then an element read
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s.setLen(1); 5)
  discard g()
  if s[0] == a and s.len == 1: symexTarget("hit")
proc k2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s.setLen(1); 5)
  discard g()
  if s[0] != a: symexTarget("hit")

# Growth past the entry length (HRV-79o S3): the store index is inside the
# entry length, so inside the grown or replacing buffer; closure shapes land
# the store in the buffer the call left (probes w7p/s3, w7p/s0).
proc d1(a: int) =       # g grows past capacity: the store lands in the grown buffer
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.setLen(40); 5)
  s[0] = g()
  if s[0] == 5 and s.len == 40 and s[39] == 0: symexTarget("hit")
proc d1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.setLen(40); 5)
  s[0] = g()
  if s[0] == a and a != 5: symexTarget("hit")
proc d2(a: int) =       # a reassignment to a longer seq
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s = @[7, 8, 9, 10]; 5)
  s[0] = g()
  if s[0] == 5 and s[1] == 8 and s.len == 4: symexTarget("hit")
proc d2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s = @[7, 8, 9, 10]; 5)
  s[0] = g()
  if s[0] == 7: symexTarget("hit")
proc d3(a: int) =       # a reassignment to a shorter seq, stored past it
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s = @[7]; 5)
  s[2] = g()
  if s.len == 1: symexTarget("hit")
proc d4(a: int, n: int) =   # setLen to a symbolic length
  if a > 100 or a < -100 or n < 0 or n > 50: return
  var s = @[a, 0]
  let g = proc (): int = (s.setLen(n); 5)
  s[0] = g()
  if s[0] == 5: symexTarget("hit")
proc d5(a: int) =       # a shrink of a string seq (exact since HRV-79o)
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.setLen(1); 5)
  s[2] = $g()
  if s.len == 1: symexTarget("hit")
proc d5d(a: int) =
  if a > 100 or a < -100: return
  var s = @["x", "y", "z"]
  let g = proc (): int = (s.setLen(1); 5)
  s[2] = $g()
  if s.len == 2: symexTarget("hit")
proc d6(a: int) =       # a push (add) beside the store
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.add 8; 5)
  s[0] = g()
  if s[0] == 5 and s.len == 3 and s[2] == 8: symexTarget("hit")
proc d6d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.add 8; 5)
  s[0] = g()
  if s[0] == a and a != 5: symexTarget("hit")

proc d7(a: int) =       # `t` is a copy: `s = t` is another, shorter buffer
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (var t = s; t.setLen(1); s = t; 5)
  s[2] = g()
  if s.len == 1: symexTarget("hit")
proc d7d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (var t = s; t.setLen(1); s = t; 5)
  s[2] = g()
  if s.len == 2: symexTarget("hit")
proc d8(a: int) =       # a shrink of s, then s becomes a copy of itself
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s.setLen(1); var t = s; s = t; 5)
  s[2] = g()
  if s.len == 1 and s[0] == a: symexTarget("hit")
proc d8d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (s.setLen(1); var t = s; s = t; 5)
  s[2] = g()
  if s.len != 1 or s[0] != a: symexTarget("hit")
proc j11(a: int) =      # the copy shape, the index inside the new buffer
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (var t = s; t.setLen(1); s = t; 5)
  s[0] = g()
  if s.len == 1 and s[0] == 5: symexTarget("hit")
proc j11d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0, 1]
  let g = proc (): int = (var t = s; t.setLen(1); s = t; 5)
  s[0] = g()
  if s.len == 1 and s[0] != 5: symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79j")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

# The ASan replay of an undefined witness (`nativeRunAsanSelf`): this binary,
# rebuilt under AddressSanitizer, runs the SUT on the witness.
crashForms:
  let parts = crashForm().split(':')
  let a = parseInt(parts[1])
  case parts[0]
  of "d3": d3(a)
  else: discard

suite "HRV-79j: a closure that shrinks the seq beside an element store":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 669
  test "setLen down, the index at the new length":
    sat(j1); unsat(j1d)
  test "setLen(0), applied in h":
    sat(j2); unsat(j2d)
  test "pop":
    sat(j3); unsat(j3d); sat(j3b); unsat(j3bd)
  test "a symbolic index":
    sat(j4); unsat(j4d); sat(j4b); unsat(j4bd)
  test "a regrow zeroes the slot past the length, an add overwrites it":
    sat(j5); unsat(j5d); sat(j5b); unsat(j5bd)
  test "the entry length decides the bounds check":
    sat(j6); unsat(j6d)
  test "delete (the shifted arrays are recorded as a shrink, HRV-79k)":
    sat(j10); unsat(j10d)
  test "a shrink alone, then an element read (a lambda view hung it)":
    sat(k2); unsat(k2d)

suite "HRV-79j: a closure that replaces the seq beside an element store":
  test "a seq of the same length":
    sat(j7); unsat(j7d)
  test "a shorter seq, the store inside it":
    sat(j8); unsat(j8d)
  test "a shorter seq, a symbolic index":
    sat(j9)
    # indices 2 and 3 are undefined (past the new length), so the run cannot
    # refute: an untrusted halt is the sound answer, not a trusted sxUnsat.
    pinDecline(j9d, declKey, ubArrayOutOfBounds)

suite "HRV-79o: a store past the new length of a replaced seq is undefined":
  test "the inside-length twins reach no undefined access":
    check symexFind(j8, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check symexFind(j11, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "the past-length stores do reach it":
    let r3 = symexFind(d3, tUndefined({UbKind(ubArrayOutOfBounds)}))
    check r3.status == sxSat
    check not r3.trusted
    check nativeRunAsanSelf(currentSourcePath(), "d3:" & $r3.witness[0]).hit

suite "HRV-79j: declined by name":
  test "growth past capacity: the store lands in the grown buffer (HRV-79o S3)":
    sat(d1); unsat(d1d)
    check symexFind(d1, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "a reassignment to a longer seq: the store lands in it (HRV-79o S3)":
    sat(d2); unsat(d2d)
    check symexFind(d2, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "a reassignment to a shorter seq, stored past it (undefined, HRV-79o)":
    pinDecline(d3, declKey, ubArrayOutOfBounds)
  test "setLen to a symbolic length":
    pinDecline(d4, declKey, ceCaptureByRefUnmodelled,
               needle = "changed the length of the captured seq")
  test "a shrunk string seq is exact since HRV-79o":
    check pinFind(d5, tLabel("hit")).status == sxSat
    check pinFind(d5d, tLabel("hit")).status == sxUnsat
  test "a copy shrunk then assigned back, stored past its length (spare capacity 3, HRV-79o S2)":
    # Native (S0, ASan clean): the copy keeps the buffer of 3, the store at 2
    # is a spare slot. The refuting twin and the no-UB check pin the verdict.
    sat(d7); unsat(d7d)
    check symexFind(d7, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "a shrink then a cursor copied back, stored past its length (HRV-79o S4)":
    # Probed (c and cpp, nimcache): `t` is a cursor (`t = env.s0`) and
    # `eqcopy(&env.s0, t)` returns at `sameSeqPayload`: capacity 3, the
    # store at 2 is spare (ASan clean, a setLenUninit regrow shows it).
    sat(d8); unsat(d8d)
    check symexFind(d8, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "a copy shrunk then assigned back, stored inside it":
    sat(j11); unsat(j11d)
  test "an add: the store lands in the grown buffer (HRV-79o S3)":
    sat(d6); unsat(d6d)
    check symexFind(d6, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
