## RFC-0016 HRV-79i: an element store into a captured seq, whose value
## applies a closure that also writes that seq.
##
## Native order (probed on c and cpp, `--mm:orc`, debug and `-d:release`,
## all four runs identical unless noted): `s[i] = f()` evaluates the call,
## then stores; the bounds check reads the length BEFORE the call.
##   - `f` writes elements only (`s[0] = 7`, `s[1] = 9`): the store lands
##     after, in the same buffer; the store wins at its own index, the
##     closure's write survives at every other (`s[0] = h(g)` with `g`
##     writing `s[0]` leaves the stored value; symbolic `i` likewise).
##   - `f` shrinks `s` (`setLen`): no IndexDefect for an index past the new
##     length (the check ran before); the slot is stored beyond `len`.
##   - `f` grows `s` past its capacity: c keeps the store (`s[0] == 5`), cpp
##     LOSES it (`s[0] == 1`, the address was taken before the realloc).
##   - the check reads the pre-call length: after a growing `f` an index
##     that the new length would admit still raises IndexDefect.
##   - `f` reassigns `s` whole: the store lands in the new buffer.
## Only the element-write case is one deterministic order on both backends;
## every other variant declines by name (`ceCaptureByRefUnmodelled`).
##
## The walk stored into the value of `s` as the statement began, a second
## write beside the cell `f` wrote, and declined. Now the store goes on the
## cell's value when `f` wrote elements only (the length term unchanged,
## each backing array the old one under `store`s), and the cell and the name
## hold it both (`walkIndexAssignArm`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc e1(a: int) =       # g writes s[1]; store at 0 (applied in h)
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[1] = 9; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 9 and a > 0: symexTarget("hit")
proc e1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[1] = 9; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 0 and a > 0: symexTarget("hit")
proc e2(a: int) =       # g writes the stored index: the store wins
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[0] = 7; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s[1] == 0 and a != 5: symexTarget("hit")
proc e2d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s[0] = 7; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 7: symexTarget("hit")
proc e3(a: int) =       # in the building frame, symbolic index, g writes s[1]
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 1 and s[1] == 5 and s[0] == 10 and s[2] == 30: symexTarget("hit")
proc e3d(a: int) =
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 1 and s[1] == 9: symexTarget("hit")
proc e3b(a: int) =
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 2 and s[1] == 9 and s[2] == 5 and s[0] == 10: symexTarget("hit")
proc e3bd(a: int) =
  if a > 2 or a < 0: return
  var s = @[10, 20, 30]
  let g = proc (): int = (s[1] = 9; 5)
  s[a] = g()
  if a == 2 and s[1] == 20: symexTarget("hit")
proc e4(a: int) =       # the stored index out of range raises
  var s = @[10, 20]
  let g = proc (): int = (s[1] = 9; 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 2: symexTarget("hit")
proc e4d(a: int) =
  var s = @[10, 20]
  let g = proc (): int = (s[1] = 9; 5)
  try:
    s[a] = g()
  except IndexDefect:
    if a >= 0 and a < 2: symexTarget("hit")
proc e5(a: int) =       # the closure also reads what the frame wrote before
  if a > 100 or a < -100: return
  var s = @[a, 0]
  s[1] = 3
  let g = proc (): int = (s[1] = s[1] + 1; s[1])
  s[0] = g()
  if s[0] == 4 and s[1] == 4: symexTarget("hit")
proc e5d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  s[1] = 3
  let g = proc (): int = (s[1] = s[1] + 1; s[1])
  s[0] = g()
  if s[0] == 4 and s[1] == 3: symexTarget("hit")

# A closure that grows the seq (HRV-79o S3): the store index is inside the
# entry length, so it is inside the grown buffer, and the store lands in the
# buffer the call left (closure shapes: c and cpp agree, ASan clean, probes
# w7p/s3 and w7p/s0 in the scratchpad).
proc d1(a: int) =       # g appends (a realloc): the store lands in the new buffer
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.add 8; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == 5 and s.len == 3 and s[2] == 8: symexTarget("hit")
proc d1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[a, 0]
  let g = proc (): int = (s.add 8; 5)
  let h = proc (k: proc (): int): int = k()
  s[0] = h(g)
  if s[0] == a and a != 5: symexTarget("hit")
# A grown exit over a NON-int element (HRV-79o S3c). c: a growing call lands
# the store in the buffer the call left, for any element type (probe
# w7p/s3n/outn.log, ASan clean; Nim routes a raising call through a temporary,
# ccgcalls.nim `isHarmlessStore`). A grown exit is the one record that admits
# a non-scalar element; a shrunk one declines, so f1 holds `cmGrown` apart
# from `cmShrunk` on c. cpp: Nim 2.2.10 lowers the store of a hook-free
# element (int, float, a tuple of those) to ONE statement `dest = call`
# (ccgstmts.nim genAsgn, ccgcalls.nim fixupCall) and g++ reads the address
# first (w7p/s3n/q/pt.nim: the objdump keeps the buffer pointer in a register
# across the call and stores after it), so a growth past the capacity is a
# write to freed memory: halted ubArrayOutOfBounds (f1, t1). An element with
# a destructor (string, a tuple holding one) is lowered to `=sink(dest, tmp)`
# and the call runs into a temporary first: exact (s1, o1, probe outn.log).
proc f1(a: int) =
  if a > 100 or a < -100: return
  var s = @[1.5, 2.5]
  let g = proc (): float = (s.add 8.5; 5.0)
  let h = proc (k: proc (): float): float = k()
  s[0] = h(g)
  if s[0] == 5.0 and s.len == 3 and s[2] == 8.5 and a > 0: symexTarget("hit")
proc f1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[1.5, 2.5]
  let g = proc (): float = (s.add 8.5; 5.0)
  let h = proc (k: proc (): float): float = k()
  s[0] = h(g)
  if s[0] == 1.5 and a > 0: symexTarget("hit")
proc t1(a: int) =
  if a > 100 or a < -100: return
  var s = @[(a, 2), (3, 4)]
  let g = proc (): (int, int) = (s.add (8, 8); (5, 5))
  let h = proc (k: proc (): (int, int)): (int, int) = k()
  s[0] = h(g)
  if s[0] == (5, 5) and s.len == 3 and s[2] == (8, 8): symexTarget("hit")
proc t1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[(a, 2), (3, 4)]
  let g = proc (): (int, int) = (s.add (8, 8); (5, 5))
  let h = proc (k: proc (): (int, int)): (int, int) = k()
  s[0] = h(g)
  if s[0] == (a, 2): symexTarget("hit")
proc s1(a: int) =
  if a > 100 or a < -100: return
  var s = @["x", "y"]
  let g = proc (): string = (s.add "z"; "five")
  let h = proc (k: proc (): string): string = k()
  s[0] = h(g)
  if s[0] == "five" and s.len == 3 and s[2] == "z" and a > 0: symexTarget("hit")
proc s1d(a: int) =
  if a > 100 or a < -100: return
  var s = @["x", "y"]
  let g = proc (): string = (s.add "z"; "five")
  let h = proc (k: proc (): string): string = k()
  s[0] = h(g)
  if s[0] == "x" and a > 0: symexTarget("hit")
proc o1(a: int) =
  if a > 100 or a < -100: return
  var s = @[(1, "x"), (2, "y")]
  let g = proc (): (int, string) = (s.add (8, "z"); (5, "five"))
  let h = proc (k: proc (): (int, string)): (int, string) = k()
  s[0] = h(g)
  if s[0] == (5, "five") and s.len == 3 and s[2] == (8, "z") and a > 0: symexTarget("hit")
proc o1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[(1, "x"), (2, "y")]
  let g = proc (): (int, string) = (s.add (8, "z"); (5, "five"))
  let h = proc (k: proc (): (int, string)): (int, string) = k()
  s[0] = h(g)
  if s[0] == (1, "x") and a > 0: symexTarget("hit")
# An element whose lowering is not classified (a seq): c exact, cpp declines.
proc q1(a: int) =
  if a > 100 or a < -100: return
  var s = @[@[1], @[2]]
  let g = proc (): seq[int] = (s.add @[8]; @[5])
  let h = proc (k: proc (): seq[int]): seq[int] = k()
  s[0] = h(g)
  if s[0] == @[5] and s.len == 3 and a > 0: symexTarget("hit")
proc q1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[@[1], @[2]]
  let g = proc (): seq[int] = (s.add @[8]; @[5])
  let h = proc (k: proc (): seq[int]): seq[int] = k()
  s[0] = h(g)
  if s[0] == @[1] and a > 0: symexTarget("hit")
# d2 (shrink), d3 (replace) and d4 (pop) are exact since HRV-79j; see
# tsymex_0016_hrv79j_elemshrink.

# HRV-79o S3d: element types the parse classifies by the compiler's own
# lifetime rule (`elemHookOf`). Probe w7p/s3o (ASan, orc): cpp stores a named
# all-plain object into the OLD buffer (s[0] stays 1), an array and a distinct
# int are heap-use-after-free writes; a type with a user `=copy`/`=sink` and a
# seq store exactly. c: an object, a distinct int, a hooked object and a seq
# are exact; an ARRAY is a heap-use-after-free write on c as well (ccgtypes
# `isInvalidReturnType`: the call receives the destination's address).
type
  PlainObj = object
    a: int
    b: bool
  HookObj = object
    a: int
  DistInt = distinct int
  Arr2 = array[2, int]
  Rec24 = object   # 24 bytes: not returned through a pointer on c
    a, b, c: int
  Rec32 = object   # 32 bytes: over `floatSize*3`, returned through a pointer
    a, b, c, d: int
proc `=copy`(d: var HookObj, s: HookObj) = d.a = s.a
proc `=sink`(d: var HookObj, s: HookObj) = d.a = s.a
proc po1(a: int) =
  if a > 100 or a < -100: return
  var s = @[PlainObj(a: 1, b: false), PlainObj(a: 1, b: false)]
  let g = proc (): PlainObj = (s.add PlainObj(a: 1, b: false); PlainObj(a: 5, b: true))
  let h = proc (k: proc (): PlainObj): PlainObj = k()
  s[0] = h(g)
  if s[0].a == 5 and s.len == 3 and a > 0: symexTarget("hit")
proc po1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[PlainObj(a: 1, b: false), PlainObj(a: 1, b: false)]
  let g = proc (): PlainObj = (s.add PlainObj(a: 1, b: false); PlainObj(a: 5, b: true))
  let h = proc (k: proc (): PlainObj): PlainObj = k()
  s[0] = h(g)
  if s[0].a == 1 and a > 0: symexTarget("hit")
proc ho1(a: int) =
  if a > 100 or a < -100: return
  var s = @[HookObj(a: 1), HookObj(a: 1)]
  let g = proc (): HookObj = (s.add HookObj(a: 1); HookObj(a: 5))
  let h = proc (k: proc (): HookObj): HookObj = k()
  s[0] = h(g)
  if s[0].a == 5 and s.len == 3 and a > 0: symexTarget("hit")
proc ho1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[HookObj(a: 1), HookObj(a: 1)]
  let g = proc (): HookObj = (s.add HookObj(a: 1); HookObj(a: 5))
  let h = proc (k: proc (): HookObj): HookObj = k()
  s[0] = h(g)
  if s[0].a == 1 and a > 0: symexTarget("hit")
proc ar1(a: int) =
  if a > 100 or a < -100: return
  var s = @[[1, 1], [1, 1]]
  let g = proc (): Arr2 = (s.add [1, 1]; [5, 5])
  let h = proc (k: proc (): Arr2): Arr2 = k()
  s[0] = h(g)
  if s[0][0] == 5 and s.len == 3 and a > 0: symexTarget("hit")
proc ar1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[[1, 1], [1, 1]]
  let g = proc (): Arr2 = (s.add [1, 1]; [5, 5])
  let h = proc (k: proc (): Arr2): Arr2 = k()
  s[0] = h(g)
  if s[0][0] == 1 and a > 0: symexTarget("hit")
proc r24(a: int) =
  if a > 100 or a < -100: return
  var s = @[Rec24(a: 1), Rec24(a: 1)]
  let g = proc (): Rec24 = (s.add Rec24(a: 1); Rec24(a: 5))
  let h = proc (k: proc (): Rec24): Rec24 = k()
  s[0] = h(g)
  if s[0].a == 5 and s.len == 3 and a > 0: symexTarget("hit")
proc r24d(a: int) =
  if a > 100 or a < -100: return
  var s = @[Rec24(a: 1), Rec24(a: 1)]
  let g = proc (): Rec24 = (s.add Rec24(a: 1); Rec24(a: 5))
  let h = proc (k: proc (): Rec24): Rec24 = k()
  s[0] = h(g)
  if s[0].a == 1 and a > 0: symexTarget("hit")
proc r32(a: int) =
  if a > 100 or a < -100: return
  var s = @[Rec32(a: 1), Rec32(a: 1)]
  let g = proc (): Rec32 = (s.add Rec32(a: 1); Rec32(a: 5))
  let h = proc (k: proc (): Rec32): Rec32 = k()
  s[0] = h(g)
  if s[0].a == 5 and s.len == 3 and a > 0: symexTarget("hit")
proc r32d(a: int) =
  if a > 100 or a < -100: return
  var s = @[Rec32(a: 1), Rec32(a: 1)]
  let g = proc (): Rec32 = (s.add Rec32(a: 1); Rec32(a: 5))
  let h = proc (k: proc (): Rec32): Rec32 = k()
  s[0] = h(g)
  if s[0].a == 1 and a > 0: symexTarget("hit")
proc di1(a: int) =
  if a > 100 or a < -100: return
  var s = @[DistInt(1), DistInt(1)]
  let g = proc (): DistInt = (s.add DistInt(1); DistInt(5))
  let h = proc (k: proc (): DistInt): DistInt = k()
  s[0] = h(g)
  if int(s[0]) == 5 and s.len == 3 and a > 0: symexTarget("hit")
proc di1d(a: int) =
  if a > 100 or a < -100: return
  var s = @[DistInt(1), DistInt(1)]
  let g = proc (): DistInt = (s.add DistInt(1); DistInt(5))
  let h = proc (k: proc (): DistInt): DistInt = k()
  s[0] = h(g)
  if int(s[0]) == 1 and a > 0: symexTarget("hit")

let declKey = cellKey(faGeneric, "hrv79i")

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
  of "d1": d1(a)
  of "f1": f1(a)
  of "t1": t1(a)
  of "po1": po1(a)
  of "ar1": ar1(a)
  of "r24": r24(a)
  of "r32": r32(a)
  of "di1": di1(a)
  else: discard

suite "HRV-79i: an element store beside a closure's element write":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 664
  test "the closure writes another element, applied in h":
    sat(e1); unsat(e1d)
  test "the closure writes the stored element: the store wins":
    sat(e2); unsat(e2d)
  test "a symbolic index":
    sat(e3); unsat(e3d); sat(e3b); unsat(e3bd)
  test "an out-of-range index still raises":
    sat(e4); unsat(e4d)
  test "the closure reads what the frame wrote":
    sat(e5); unsat(e5d)

suite "HRV-79i: a closure that grows the seq":
  test "appends: the store lands in the grown buffer (c), a freed one (cpp)":
    when defined(cpp):
      # ASan probe w7p/s3/outg.log: `h` is a direct call, so cpp loads
      # `s0.p->data[0]` BEFORE it; `g` reallocates `s` (cap 2 -> 4), and the
      # write is a heap-use-after-free. No use-after-free kind exists: the
      # write outside the live buffer is ubArrayOutOfBounds, halted.
      let r = symexFind(d1, tUndefined({UbKind(ubArrayOutOfBounds)}))
      check r.status == sxSat
      check not r.trusted
      check nativeRunAsanSelf(currentSourcePath(), "d1:" & $r.witness[0]).hit
      pinDecline(d1d, declKey, ubArrayOutOfBounds)
    else:
      # c evaluates the call first (the same probe): the store is exact.
      sat(d1); unsat(d1d)
      check symexFind(d1, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
            sxUnsat

template cppUb(f, g: untyped) =
  ## A hook-free element on cpp: the realloc side writes freed memory.
  let r = symexFind(f, tUndefined({UbKind(ubArrayOutOfBounds)}))
  check r.status == sxSat
  check not r.trusted
  check nativeRunAsanSelf(currentSourcePath(), astToStr(f) & ":" & $r.witness[0]).hit
  pinDecline(g, declKey, ubArrayOutOfBounds)

template cppUbClean(f, g: untyped) =
  ## The walker halts here as undefined, but the sanitizer run of the same SUT
  ## at the witness is clean: the halt is conservative, so the verdict is
  ## untrusted (pinDecline) and the native run is pinned as clean.
  let r = symexFind(f, tUndefined({UbKind(ubArrayOutOfBounds)}))
  # k9d-witness: untrusted by design: the ASan child at this witness reports no heap error (checked next line), so no native run confirms the undefined access the model halts at
  check r.status == sxSat
  check not r.trusted
  check not nativeRunAsanSelf(currentSourcePath(), astToStr(f) & ":" & $r.witness[0], quiet = true).hit
  pinDecline(g, declKey, ubArrayOutOfBounds)

suite "HRV-79o S3c: growth under a non-int element":
  test "a float seq grown by the closure (hook-free)":
    when defined(cpp): cppUb(f1, f1d)
    else: sat(f1); unsat(f1d)
  test "a tuple of ints (hook-free, a plain assignment)":
    when defined(cpp): cppUbClean(t1, t1d)
    else: sat(t1); unsat(t1d)
  test "a string (=sink after a temporary): exact on both":
    sat(s1); unsat(s1d)
    check symexFind(s1, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "a tuple holding a string (=sink): exact on both":
    sat(o1); unsat(o1d)
  test "a seq element (a destructor: =sink after a temporary): exact on both":
    sat(q1); unsat(q1d)

suite "HRV-79o S3d: the element's lifetime class decides the store":
  test "a named all-plain object: cpp writes the old buffer, c is exact":
    when defined(cpp): cppUbClean(po1, po1d)
    else: sat(po1); unsat(po1d)
  test "an object with a user =copy/=sink: exact on both":
    sat(ho1); unsat(ho1d)
    check symexFind(ho1, tUndefined({UbKind(ubArrayOutOfBounds)})).status ==
          sxUnsat
  test "an array of ints: a write into the old buffer on both":
    cppUb(ar1, ar1d)
  test "a 24-byte record is exact on c; a 32-byte one writes the old buffer":
    # Native (w7p/s3p, ASan, orc): c m24 s0=5, m32 heap-use-after-free WRITE
    # of 32 bytes; cpp m24 s0=1 (lost store), m32 the same free write.
    when defined(cpp): cppUbClean(r24, r24d)
    else: sat(r24); unsat(r24d)
    cppUb(r32, r32d)
  test "a distinct int: cpp writes the old buffer, c is exact":
    when defined(cpp): cppUb(di1, di1d)
    else: sat(di1); unsat(di1d)
