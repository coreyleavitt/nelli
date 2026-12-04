## RFC-0016 HRV-07f: the remainder of HRV-07e. A void call through an
## inline-lambda element of an array of routines; a `var` seq of routines
## resized by `setLen` or built by `newSeq` (a grown slot holds a nil proc
## value, which is an id of its own, and a call through it declines by name on
## its path only); a dispatch past the routine bounds declines by the budget
## name. Each exact shape is `pinFind`ed (native replay on c and cpp) with a
## sat twin and a refuting twin; the shapes kept declined are named (HRV-07g).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv07f_routines")

type Fn = proc (x: int): int {.nimcall.}

proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc f2(x: int): int = x - 7

var gHit: int
proc s1() = gHit = 1
proc s2(x: int) = gHit = x * 2

# 1. a void call through an inline-lambda element (was feUnsupportedStmtKind)
proc k1(i, n: int) =
  ## a capturing lambda writing a global
  if n < -100 or n > 100: return
  gHit = 0
  let ss = [proc () = gHit = n, s1]
  if i >= 0 and i < 2:
    ss[i]()
    if gHit == 7 and i == 0: symexTarget("hit")
proc k1d(i, n: int) =
  if n < -100 or n > 100: return
  gHit = 0
  let ss = [proc () = gHit = n, s1]
  if i >= 0 and i < 2:
    ss[i]()
    if gHit == 7 and i == 0 and n != 7: symexTarget("hit")
proc k2(i, n: int) =
  ## a lambda with an argument, in a seq literal
  if n < -100 or n > 100: return
  gHit = 0
  let ss = @[proc (x: int) = gHit = x + n, s2]
  if i >= 0 and i < 2:
    ss[i](5)
    if gHit == 10 and n != 5: symexTarget("hit")
proc k2d(i, n: int) =
  if n < -100 or n > 100: return
  gHit = 0
  let ss = @[proc (x: int) = gHit = x + n, s2]
  if i >= 0 and i < 2:
    ss[i](5)
    if gHit == 10 and n != 5 and i == 0: symexTarget("hit")
proc k3(i, n: int) =
  ## the lambda writes a captured local
  if n < -100 or n > 100: return
  var acc = 1
  let ss = [proc () = acc = acc + n, proc () = acc = 0]
  if i >= 0 and i < 2:
    ss[i]()
    if acc == 9 and i == 0: symexTarget("hit")
proc k3d(i, n: int) =
  if n < -100 or n > 100: return
  var acc = 1
  let ss = [proc () = acc = acc + n, proc () = acc = 0]
  if i >= 0 and i < 2:
    ss[i]()
    if acc == 9 and n != 8: symexTarget("hit")

# 2. a var seq of routines resized by setLen or built by newSeq (was
# ceUnsupportedHof)
proc n1(i: int) =
  ## shrunk by setLen
  var fs = @[f0, f1, f2]
  fs.setLen(2)
  if i >= 0 and i < fs.len and fs[i](1) == 2 and i == 1: symexTarget("hit")
proc n1d(i: int) =
  var fs = @[f0, f1, f2]
  fs.setLen(2)
  if i >= 0 and i < fs.len and fs[i](1) == -6: symexTarget("hit")
proc n2(i: int) =
  ## grown by setLen, the new slots written
  var fs = @[f0]
  fs.setLen(3)
  fs[1] = f1
  fs[2] = f2
  if i >= 0 and i < fs.len and fs[i](1) == -6: symexTarget("hit")
proc n2d(i: int) =
  var fs = @[f0]
  fs.setLen(3)
  fs[1] = f1
  fs[2] = f2
  if i >= 0 and i < fs.len and fs[i](1) == -6 and i != 2: symexTarget("hit")
proc n3(i, m: int) =
  ## built by newSeq of a symbolic length, every slot written
  if m < 1 or m > 3: return
  var fs = newSeq[Fn](m)
  for k in 0 ..< m: fs[k] = f1
  fs[0] = f0
  if i >= 0 and i < fs.len and fs[i](3) == 6 and i == 2: symexTarget("hit")
proc n3d(i, m: int) =
  if m < 1 or m > 3: return
  var fs = newSeq[Fn](m)
  for k in 0 ..< m: fs[k] = f1
  fs[0] = f0
  if i >= 0 and i < fs.len and fs[i](3) == 6 and m < 2: symexTarget("hit")
proc n4(i: int) =
  ## declared empty, then added to
  var fs: seq[Fn]
  fs.add f0
  fs.add f2
  if i >= 0 and i < fs.len and fs[i](10) == 3: symexTarget("hit")
proc n4d(i: int) =
  var fs: seq[Fn]
  fs.add f0
  fs.add f2
  if i >= 0 and i < fs.len and fs[i](10) == 3 and i == 0: symexTarget("hit")
proc n5(i, m: int) =
  ## resized by the statement `newSeq(fs, m)`, then written
  var fs = @[f2]
  if m < 0 or m > 2: return
  newSeq(fs, m)
  if m > 0: fs[0] = f1
  if i >= 0 and i < fs.len and fs[i](4) == 8 and m == 1: symexTarget("hit")
proc n5d(i, m: int) =
  var fs = @[f2]
  if m < 0 or m > 2: return
  newSeq(fs, m)
  if m > 0: fs[0] = f1
  if i == 0 and i < fs.len and fs[i](4) == -3: symexTarget("hit")
proc n6(i: int) =
  ## a grown nil slot that the path does not call
  var fs = @[f0]
  fs.setLen(2)
  if i >= 0 and i < fs.len and i == 0 and fs[i](1) == 2: symexTarget("hit")
proc n6d(i: int) =
  var fs = @[f0]
  fs.setLen(2)
  if i >= 0 and i < fs.len and i == 0 and fs[i](1) == 3: symexTarget("hit")
proc nNil(i: int) =
  ## a call through a nil slot: natively the process ends
  var fs = @[f0]
  fs.setLen(2)
  if i == 1 and fs[i](1) == 2: symexTarget("hit")

# 3. past the routine bounds (was feUnsupportedOp)
template mkR(name: untyped; k: int) =
  proc name(x: int): int = x + k
mkR(r0, 0); mkR(r1, 1); mkR(r2, 2); mkR(r3, 3); mkR(r4, 4); mkR(r5, 5)
mkR(r6, 6); mkR(r7, 7); mkR(r8, 8); mkR(r9, 9); mkR(r10, 10); mkR(r11, 11)
mkR(r12, 12); mkR(r13, 13); mkR(r14, 14); mkR(r15, 15); mkR(r16, 16)
mkR(r17, 17); mkR(r18, 18); mkR(r19, 19); mkR(r20, 20); mkR(r21, 21)
mkR(r22, 22); mkR(r23, 23); mkR(r24, 24); mkR(r25, 25); mkR(r26, 26)
mkR(r27, 27); mkR(r28, 28); mkR(r29, 29); mkR(r30, 30); mkR(r31, 31)
mkR(r32, 32)
proc b33(i, n: int) =
  ## 33 distinct routines
  let fs = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
            r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27,
            r28, r29, r30, r31, r32]
  if n > -100 and n < 100 and i >= 0 and i < 33 and fs[i](n) == 40 and
     i == 32: symexTarget("hit")
proc b257(i, n: int) =
  ## 257 elements over 16 routines
  let fs = [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r0]
  if n > -100 and n < 100 and i >= 0 and i < 257 and fs[i](n) == 40 and
     i == 256: symexTarget("hit")
proc b33s(i: int) =
  ## a var seq of 33 distinct routines
  var fs = @[r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14,
             r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27,
             r28, r29, r30, r31]
  fs.add r32
  if i >= 0 and i < fs.len and fs[i](1) == 34: symexTarget("hit")

# 4. kept declined (HRV-07g)
proc g1(i: int) =
  ## a var seq of routines iterated
  var fs = @[f0, f1]
  var t = 0
  for f in fs: t = t + f(i)
  if t == 10: symexTarget("hit")
proc g1d(i: int) =
  ## the refuting twin (HRV-07g): `3*i + 1 == 11` has no integer solution
  if i < -100 or i > 100: return
  var fs = @[f0, f1]
  var t = 0
  for f in fs: t = t + f(i)
  if t == 11: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-07f: a void call through an inline-lambda element":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 698

  test "a capturing lambda writing a global (was feUnsupportedStmtKind)":
    sat(k1); unsat(k1d)

  test "a lambda with an argument in a seq literal":
    sat(k2); unsat(k2d)

  test "two lambdas writing a captured local":
    sat(k3); unsat(k3d)

suite "HRV-07f: a var seq of routines resized or built empty":
  test "shrunk by setLen (was ceUnsupportedHof)":
    sat(n1); unsat(n1d)

  test "grown by setLen, the new slots written":
    sat(n2); unsat(n2d)

  test "built by newSeq of a symbolic length":
    sat(n3); unsat(n3d)

  test "declared empty, then added to":
    sat(n4); unsat(n4d)

  test "resized by the statement newSeq":
    sat(n5); unsat(n5d)

  test "a nil slot the path does not call":
    sat(n6); unsat(n6d)

  test "a call through a nil slot is the nil-dereference crash (HRV-07g)":
    # RFC-0016 HRV-07g: natively a SIGSEGV; it declined feUnsupportedOp
    check pinFind(nNil, tNilAccess()).status == sxRaised
    check pinFind(nNil, tLabel("hit")).status == sxRaised

suite "HRV-07f: past the routine bounds":
  test "33 distinct routines decline by the budget name":
    pinDecline(b33, declKey, beBudgetExhaustedUnmodelled,
               excluding = {feUnsupportedOp})

  test "257 elements decline by the budget name":
    pinDecline(b257, declKey, beBudgetExhaustedUnmodelled,
               excluding = {feUnsupportedOp})

  test "a var seq of 33 distinct routines declines by the budget name":
    pinDecline(b33s, declKey, beBudgetExhaustedUnmodelled,
               excluding = {ceUnsupportedHof})

suite "HRV-07f: a var seq of routines iterated (exact since HRV-07g)":
  test "a var seq of routines iterated (was feUnsupportedOp)":
    sat(g1); unsat(g1d)
