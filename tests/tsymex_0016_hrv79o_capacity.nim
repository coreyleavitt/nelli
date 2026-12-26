## RFC-0016 HRV-79o S1: a seq carries the capacity of its buffer.
##
## Native (Nim 2.2.10, c and cpp, debug, release and ASan, nimcache read):
## `s[i] = g()` where `g` replaces the captured seq stores into the buffer
## `s` holds after the call. An index at or past the new length is defined
## while it stays below that buffer's capacity (the slot is spare: unread, a
## `setLen` regrow zeroes it) and a heap overflow beyond it. A literal
## assigned to a name is a sink of a fresh, exact buffer (`newSeqPayload(n)`,
## `eqsink`), a slice and `newSeq` likewise; a copy shifted and assigned back
## (`eqcopy` then `eqsink`) keeps the copy's capacity.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc x1(a: int) =       # a copy shifted, then assigned back: capacity 4, len 3
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  if s.len == 3 and s[0] == 2 and s[2] == 4: symexTarget("hit")
proc x1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  if s.len == 3 and s[2] == 5: symexTarget("hit")
proc x1r(a: int) =      # the spare store is erased by a setLen regrow (probed)
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  s.setLen(4)
  if s[3] == 0 and s[0] == 2: symexTarget("hit")
proc x1rd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  s.setLen(4)
  if s[3] == 5: symexTarget("hit")
proc u1(a: int) =       # a slice is a fresh exact buffer: index 3 is past it
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s = s[1..^1]; 5)
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc u2(a: int) =       # newSeq is exact
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s = newSeq[int](1); 5)
  s[2] = g()
  if s.len == 1: symexTarget("hit")
proc x2(a: int) =       # a cursor copied back: `=copy` of s's own payload, capacity 4
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[3] = g()
  if s.len == 3 and s[0] == 2 and s[2] == 4: symexTarget("hit")
proc x2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[3] = g()
  if s.len == 3 and s[2] == 5: symexTarget("hit")
proc x2u(a: int) =      # the spare store shows through a setLenUninit regrow
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[3] = g()
  s.setLenUninit(4)
  if s[3] == 5: symexTarget("hit")
proc x2ud(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (s.delete(0); var t = s; s = t; 5)
  s[3] = g()
  s.setLenUninit(4)
  if s[3] != 5: symexTarget("hit")

proc g3(a: int) =       # newSeq(2) then setLen(3): grow(2, 3) = 4, so index 3 is spare
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](2); t.setLen(3); s = t; 5)
  s[3] = g()
  if s.len == 3 and s[0] == 0: symexTarget("hit")
proc g3d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](2); t.setLen(3); s = t; 5)
  s[3] = g()
  if s.len == 3 and s[0] == 1: symexTarget("hit")
proc g1(a: int) =       # newSeq(1) then setLen(3), sunk (t's last read): exactly 3, index 3 overflows
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t; 5)
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc g1i(a: int) =      # the same sink, the store inside the new length
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t; 5)
  s[2] = g()
  if s.len == 3 and s[0] == 0 and s[2] == 5: symexTarget("hit")
proc g1id(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t; 5)
  s[2] = g()
  if s.len == 3 and s[2] == 0: symexTarget("hit")
proc g1r(a: int) =      # t read after `s = t`: `=copy` natively, capacity 4
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t; t.len + 2)
  s[3] = g()
  if s.len == 3 and s[2] == 0: symexTarget("hit")
proc g1rd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t; t.len + 2)
  s[3] = g()
  if s.len == 3 and s[2] == 5: symexTarget("hit")
proc g1b(a: int) =      # the later read inside a branch: `=copy`, capacity 4
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t;
                          (if a > 0: t.len + 2 else: 5))
  s[3] = g()
  if s.len == 3 and a > 0: symexTarget("hit")
proc g1w(a: int) =      # the later read inside a loop: `=copy`, capacity 4
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t;
                          var k = 0; (while k < t.len: inc k); k + 2)
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc g1bd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t;
                          (if a > 0: t.len + 2 else: 5))
  s[3] = g()
  if s.len != 3 or s[2] != 0: symexTarget("hit")
proc g1wd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t;
                          var k = 0; (while k < t.len: inc k); k + 2)
  s[3] = g()
  if s.len != 3 or s[0] != 0: symexTarget("hit")
proc g1x(a: int) =      # t redefined before any read: `=sink`, capacity 3
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3); s = t;
                          t = @[9]; t.len + 4)
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc g1l(a: int) =      # `s = t` in a loop: `=copy` (the back-edge reads t again)
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3);
                          (for i in 0 ..< 1: s = t); 5)
  s[3] = g()
  if s.len == 3 and s[0] == 0: symexTarget("hit")
proc g1ld(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](1); t.setLen(3);
                          (for i in 0 ..< 1: s = t); 5)
  s[3] = g()
  if s.len != 3 or s[0] != 0: symexTarget("hit")
proc g1lr(a: int) =     # the loop body rebinds t before `s = t`: `=sink`, capacity 3
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    var t = newSeq[int](1)
    for i in 0 ..< 1:
      t = newSeq[int](1)
      t.setLen(3)
      s = t
    5
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc g1la(a: int) =     # g1lr with t read after the loop: `=copy`, capacity 4
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    var t = newSeq[int](1)
    for i in 0 ..< 1:
      t = newSeq[int](1)
      t.setLen(3)
      s = t
    t.len + 2
  s[3] = g()
  if s.len == 3 and s[0] == 0: symexTarget("hit")
proc g1lad(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    var t = newSeq[int](1)
    for i in 0 ..< 1:
      t = newSeq[int](1)
      t.setLen(3)
      s = t
    t.len + 2
  s[3] = g()
  if s.len != 3 or s[0] != 0: symexTarget("hit")
proc g1df(a: int) =     # a `defer` reading t: `=copy` (the finally reads t)
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    var t = newSeq[int](1)
    t.setLen(3)
    defer: discard t.len
    s = t
    result = 5
  s[3] = g()
  if s.len == 3 and s[0] == 0: symexTarget("hit")
proc g1dfd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    var t = newSeq[int](1)
    t.setLen(3)
    defer: discard t.len
    s = t
    result = 5
  s[3] = g()
  if s.len != 3 or s[0] != 0: symexTarget("hit")
proc g1dx(a: int) =     # the defer reads t, rebound after `s = t`: `=sink`, capacity 3
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int =
    var t = newSeq[int](1)
    t.setLen(3)
    defer: discard t.len
    s = t
    t = @[9]
    result = 5
  s[3] = g()
  if s.len == 3: symexTarget("hit")
proc p1(a: int) =       # a copy popped and assigned back keeps the capacity 4
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; discard t.pop; s = t; 5)
  s[3] = g()
  if s.len == 3 and s[2] == 3: symexTarget("hit")
proc p1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; discard t.pop; s = t; 5)
  s[3] = g()
  if s.len == 3 and s[2] == 5: symexTarget("hit")
proc d7s(a: int) =      # shrink to 1 then regrow to 2 inside the buffer: capacity 4
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.setLen(1); t.setLen(2); s = t; 5)
  s[3] = g()
  if s.len == 2 and s[1] == 0: symexTarget("hit")
proc d7sd(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.setLen(1); t.setLen(2); s = t; 5)
  s[3] = g()
  if s.len == 2 and s[1] == 2: symexTarget("hit")
proc uu(a: int) =       # the spare store shows through a setLenUninit regrow
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  s.setLenUninit(4)
  if s[3] == 5: symexTarget("hit")
proc uud(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); s = t; 5)
  s[3] = g()
  s.setLenUninit(4)
  if s[3] == 0: symexTarget("hit")

let capKey = cellKey(faGeneric, "hrv79o")

suite "HRV-79o S1: the capacity of a seq":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1029
    check parseInt(symexWalkerVersion) >= 1038   # HRV-79o S4: the move analysis
  test "a copy shifted and assigned back: the store at the new length is spare":
    check pinFind(x1, tLabel("hit")).status == sxSat
    check pinFind(x1d, tLabel("hit")).status == sxUnsat
    check symexFind(x1, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "a setLen regrow zeroes the spare store":
    check pinFind(x1r, tLabel("hit")).status == sxSat
    check pinFind(x1rd, tLabel("hit")).status == sxUnsat
  test "a slice and newSeq are exact buffers: a store past them is undefined":
    pinDecline(u1, capKey, ubArrayOutOfBounds)
    pinDecline(u2, capKey, ubArrayOutOfBounds)
  test "a cursor copied back into its own capture keeps the buffer (HRV-79o S4)":
    # Probed (c and cpp, nimcache): `t = env.s0; eqcopy(&env.s0, t)`, the
    # copy returns at `sameSeqPayload`: capacity 4, ASan clean at index 3.
    check pinFind(x2, tLabel("hit")).status == sxSat
    check pinFind(x2d, tLabel("hit")).status == sxUnsat
    check symexFind(x2, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check pinFind(x2u, tLabel("hit")).status == sxSat
    check pinFind(x2ud, tLabel("hit")).status == sxUnsat

suite "HRV-79o S2: setLen, pop and setLenUninit carry the capacity":
  test "a regrow past the length grows by the resize policy":
    check pinFind(g3, tLabel("hit")).status == sxSat
    check pinFind(g3d, tLabel("hit")).status == sxUnsat
    check symexFind(g3, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "the last read of an owning local sinks its buffer (HRV-79o S4)":
    # Probed (c and cpp, nimcache): `eqsink(&env.s0, t)`, capacity 3; ASan
    # reports the store at 3 as a heap-buffer-overflow.
    pinDecline(g1, capKey, ubArrayOutOfBounds)
    check pinFind(g1i, tLabel("hit")).status == sxSat
    check pinFind(g1id, tLabel("hit")).status == sxUnsat
  test "an owning local read after the assignment is copied (HRV-79p)":
    # Probed (scratchpad w7-p79probe probe/p79p.nim, log h79p-pr1.log; c and
    # cpp, debug, release and ASan): g1r, g1b, g1w are `=copy`, capacity 4,
    # ASan clean at 3; g1x (t redefined first) is `=sink`, capacity 3, a
    # heap-buffer-overflow at 3. `isLastRead` reaches the later read on a
    # path (a branch arm, a loop body), so not the last read.
    check parseInt(symexWalkerVersion) >= 1039
    check pinFind(g1r, tLabel("hit")).status == sxSat
    check pinFind(g1rd, tLabel("hit")).status == sxUnsat
    check symexFind(g1r, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check pinFind(g1b, tLabel("hit")).status == sxSat
    check pinFind(g1bd, tLabel("hit")).status == sxUnsat
    check symexFind(g1b, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check pinFind(g1w, tLabel("hit")).status == sxSat
    check pinFind(g1wd, tLabel("hit")).status == sxUnsat
    check symexFind(g1w, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    pinDecline(g1x, capKey, ubArrayOutOfBounds)
  test "a loop back-edge and a defer decide the move (HRV-79p)":
    # Probed (scratchpad w7-p79probe probe/p79p.nim, logs h79p-pr1.log and
    # h79q-pr2.log; c and cpp, debug, release and ASan): g1l, g1la, g1df are
    # `=copy`, capacity 4, ASan clean at 3; g1lr (the body rebinds t before
    # `s = t`) and g1dx (t rebound after `s = t`, before the finally) are
    # `=sink`, capacity 3, heap-buffer-overflow at 3. `isLastRead`: the
    # back-edge reaches `s = t` again unless the body redefines t first,
    # and the way out of g1la reads t; a defer is a finally after the rest.
    check parseInt(symexWalkerVersion) >= 1039
    check pinFind(g1l, tLabel("hit")).status == sxSat
    check pinFind(g1ld, tLabel("hit")).status == sxUnsat
    check symexFind(g1l, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check pinFind(g1la, tLabel("hit")).status == sxSat
    check pinFind(g1lad, tLabel("hit")).status == sxUnsat
    check symexFind(g1la, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check pinFind(g1df, tLabel("hit")).status == sxSat
    check pinFind(g1dfd, tLabel("hit")).status == sxUnsat
    check symexFind(g1df, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    pinDecline(g1lr, capKey, ubArrayOutOfBounds)
    pinDecline(g1dx, capKey, ubArrayOutOfBounds)
  test "pop keeps the capacity":
    check pinFind(p1, tLabel("hit")).status == sxSat
    check pinFind(p1d, tLabel("hit")).status == sxUnsat

suite "HRV-79o S2b: a spare store through a setLen regrow and a setLenUninit":
  test "a shrink then a regrow inside the buffer: the store at 3 is spare":
    check pinFind(d7s, tLabel("hit")).status == sxSat
    check pinFind(d7sd, tLabel("hit")).status == sxUnsat
    check symexFind(d7s, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "a setLenUninit regrow shows the spare store":
    check pinFind(uu, tLabel("hit")).status == sxSat
    check pinFind(uud, tLabel("hit")).status == sxUnsat

proc a3(a: int) =       # newSeq(2) then add: resize(2) = 4, so index 3 is spare
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](2); t.add 7; s = t; 5)
  s[3] = g()
  if s.len == 3 and s[2] == 7 and s[0] == 0: symexTarget("hit")
proc a3d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = newSeq[int](2); t.add 7; s = t; 5)
  s[3] = g()
  if s.len == 3 and s[2] == 8: symexTarget("hit")
proc a4(a: int) =       # a copy shifted, then an add back to the old length: the store lands on it
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); t.add 9; s = t; 5)
  s[3] = g()
  if s.len == 4 and s[3] == 5 and s[2] == 4: symexTarget("hit")
proc a4d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 2, 3, 4]
  let g = proc (): int = (var t = s; t.delete(0); t.add 9; s = t; 5)
  s[3] = g()
  if s.len == 4 and s[3] == 9: symexTarget("hit")

proc pq(p: seq[int]) =   # a by-value param copied into a local, regrown in the closure
  if p.len < 4: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(2); 5)
  s[3] = g()
  if s.len == 2 and s[1] == 0: symexTarget("hit")
proc pqd(p: seq[int]) =
  if p.len < 4: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(2); 5)
  s[3] = g()
  if s.len == 2 and s[1] == 1: symexTarget("hit")
proc pqr(p: seq[int]) =  # the spare store at 3 is erased by a regrow past it
  if p.len < 4: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(2); 5)
  s[3] = g()
  s.setLen(4)
  if s.len == 4 and s[3] == 0: symexTarget("hit")
proc pqx(p: seq[int]) =  # the entry length decides the bounds check: 2 and 3 raise
  if p.len < 2: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(2); 5)
  try:
    s[3] = g()
  except IndexDefect:
    if p.len < 4: symexTarget("hit")
proc pqxd(p: seq[int]) =
  if p.len < 2: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(2); 5)
  try:
    s[3] = g()
  except IndexDefect:
    if p.len >= 4: symexTarget("hit")
proc pqu(p: seq[int]) =  # a regrow past the entry length may reallocate
  if p.len < 4: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  s[3] = g()
  if s.len == 10 and s[3] == 5 and s[1] == 0: symexTarget("hit")
proc pqud(p: seq[int]) =
  if p.len < 4: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  s[3] = g()
  if s.len == 10 and s[3] != 5: symexTarget("hit")
proc pqus(p: seq[int]) =  # past the new length: the spare slot, zeroed by a regrow
  if p.len < 12: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  s[11] = g()
  s.setLen(12)
  if s[11] == 0 and s[3] == 0: symexTarget("hit")
proc pqusd(p: seq[int]) =
  if p.len < 12: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  s[11] = g()
  s.setLen(12)
  if s[11] == 5: symexTarget("hit")
proc pquh(p: seq[int]) =  # a direct call: cpp takes the address first
  if p.len < 4: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  let h = proc (c: proc (): int): int = c()
  s[3] = h(g)
  if s.len == 10 and s[3] == 5: symexTarget("hit")
proc pquhd(p: seq[int]) =
  if p.len < 4: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  let h = proc (c: proc (): int): int = c()
  s[3] = h(g)
  if s.len == 10 and s[3] != 5: symexTarget("hit")
proc pquk(p: seq[int]) =  # pquh with the capacity at least 10: kept on both
  if p.len < 10: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  let h = proc (c: proc (): int): int = c()
  s[3] = h(g)
  if s.len == 10 and s[3] == 5: symexTarget("hit")
proc pqukd(p: seq[int]) =
  if p.len < 10: return
  var s = p
  let g = proc (): int = (s.setLen(1); s.setLen(10); 5)
  let h = proc (c: proc (): int): int = c()
  s[3] = h(g)
  if s.len != 10 or s[3] != 5: symexTarget("hit")
suite "HRV-79o S2c: a parameter's capacity":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1037
  test "a by-value param copied into a local, shrunk and regrown in the closure":
    # A `var` param cannot be captured (Nim: memory safety), so a closure
    # reaches a param's buffer only through a local copy. Every `setLen` the
    # closure ran stays within the entry length (the path proves
    # `2 <= p.len`), so no call reallocated: the store at an index the entry
    # length admitted lands in the entry buffer's spare slot (unread, a
    # regrow zeroes it), and the entry length still decides the check.
    check pinFind(pq, tLabel("hit")).status == sxSat
    check pinFind(pqd, tLabel("hit")).status == sxUnsat
    check pinFind(pqr, tLabel("hit")).status == sxSat
    check pinFind(pqx, tLabel("hit")).status == sxSat
    check pinFind(pqxd, tLabel("hit")).status == sxUnsat
  test "a regrow past the entry length lands in the buffer the call left (HRV-79p)":
    # Probed (scratchpad w7-p79probe probe/p79p.nim, log h79p-pr1.log; c and
    # cpp, debug, release and ASan): `var s = p` has capacity `p.len`; the
    # regrow to 10 moves the buffer when `p.len < 10` (capacity 10 or 12)
    # and keeps it otherwise; the closure call runs first, so the store at
    # 3 lands in the buffer it left, ASan clean; at L=12 the store at 11 is
    # the spare slot of the kept buffer, unread. A `setLen` never lowers the
    # capacity, so the index the entry length admitted is always inside.
    check parseInt(symexWalkerVersion) >= 1039
    check pinFind(pqu, tLabel("hit")).status == sxSat
    check pinFind(pqud, tLabel("hit")).status == sxUnsat
    check symexFind(pqu, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
    check pinFind(pqus, tLabel("hit")).status == sxSat
    check pinFind(pqusd, tLabel("hit")).status == sxUnsat
  test "a direct call regrowing past the entry length (HRV-79p)":
    # Probed (same probe, `pquh`; h79q-pr2.log adds L=4 n=4 and n=5): c
    # stores into the grown buffer; cpp loads the address before `h(g)` and,
    # exactly when the regrow passes the entry capacity `p.len` (n=5, n=10
    # at L=4), writes the freed buffer (ASan heap-use-after-free, the store
    # lost); n=4 at L=4 and L=12 keep it, the store exact. cpp halts that
    # side as S3b does (`ubArrayOutOfBounds`).
    let ub = symexFind(pquh, tUndefined({UbKind(ubArrayOutOfBounds)}))
    check pinFind(pquh, tLabel("hit")).status == sxSat
    when defined(cpp):
      check ub.status == sxSat
      # The freed-buffer write the witness reaches, under ASan.
      check nativeRunAsanSelf(currentSourcePath(), "pquh:" & ub.witness[0].join(",")).hit
      # The halted side is unexplored, so a refuting twin is not trusted.
      pinDecline(pquhd, capKey, ubArrayOutOfBounds, tLabel("hit"))
    else:
      check ub.status == sxUnsat
      check pinFind(pquhd, tLabel("hit")).status == sxUnsat
    check pinFind(pquk, tLabel("hit")).status == sxSat
    check pinFind(pqukd, tLabel("hit")).status == sxUnsat
    check symexFind(pquk, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat

# Native truth: scratchpad w7p/s3/pr.nim (run.sh, out.log), c and cpp, ASan,
# Nim 2.2.10 orc, proc-local shape. a3 idx 3: len=3 cap=4 s[0]=0 s[2]=7, no
# ASan error (the store lands in the spare slot, unread); a4 idx 3: len=4 cap=4
# s[2]=4 s[3]=5, no ASan error. Index 4 raises IndexDefect on both (entry check).
suite "HRV-79o S3: growth by add":
  test "an add inside the doubled buffer leaves a spare slot":
    check pinFind(a3, tLabel("hit")).status == sxSat
    check pinFind(a3d, tLabel("hit")).status == sxUnsat
    check symexFind(a3, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "the store overwrites the slot an add refilled":
    check pinFind(a4, tLabel("hit")).status == sxSat
    check pinFind(a4d, tLabel("hit")).status == sxUnsat

# S3b: a direct call that MAY reallocate. Native truth: scratchpad w7p/s3/pf.nim
# (runf.sh, outf.log), ASan, Nim 2.2.10 orc, proc-local: `s` is len 3 cap 4,
# `g` appends two more only when `k`. k false: the buffer is kept and the
# store is exact on c and cpp. k true: c stores into the grown buffer; cpp
# took `s0.p->data[0]` before `h(g)` and writes freed memory.
proc fk(k: bool) =
  var s = newSeq[int](2)
  s.add 1
  let g = proc (): int =
    if k: (s.add 8; s.add 9)
    5
  let h = proc (c: proc (): int): int = c()
  s[0] = h(g)
  if not k and s.len == 3 and s[0] == 5: symexTarget("in")
  if k and s.len == 5 and s[0] == 5: symexTarget("out")
proc fkd(k: bool) =
  var s = newSeq[int](2)
  s.add 1
  let g = proc (): int =
    if k: (s.add 8; s.add 9)
    5
  let h = proc (c: proc (): int): int = c()
  s[0] = h(g)
  if not k and s.len == 3 and s[0] == 6: symexTarget("in")
when defined(cpp):
  # The ASan replay of an undefined witness (`nativeRunAsanSelf`): this
  # binary, rebuilt under AddressSanitizer, runs the SUT on the witness.
  crashForms:
    let parts = crashForm().split(':')
    case parts[0]
    of "fk": fk(parseBool(parts[1]))
    of "pquh":
      # HRV-79p: the parameter's elements, comma-joined
      var p: seq[int]
      for e in parts[1].split(','):
        if e.len > 0: p.add parseInt(e)
      pquh(p)
    else: discard

suite "HRV-79o S3b: a direct call that may reallocate":
  test "the in-capacity side is exact, the reallocating side is undefined on cpp":
    check pinFind(fk, tLabel("in")).status == sxSat
    let ub = symexFind(fk, tUndefined({UbKind(ubArrayOutOfBounds)}))
    when defined(cpp):
      check ub.status == sxSat
      check nativeRunAsanSelf(currentSourcePath(), "fk:" & $ub.witness[0]).hit
      # The reallocating side halts as undefined: a refuting twin on either
      # side is not trusted (the halted side is unexplored) and records it.
      pinDecline(fkd, capKey, ubArrayOutOfBounds, tLabel("in"))
      pinDecline(fk, capKey, ubArrayOutOfBounds, tLabel("out"))
    else:
      check ub.status == sxUnsat
      check pinFind(fk, tLabel("out")).status == sxSat
      check pinFind(fkd, tLabel("in")).status == sxUnsat
