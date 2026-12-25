## RFC-0016 review R8-1. The `case` scrutinee half of `tsymex_0016_r8a_inlinecalls`.
##
## Split out of `tsymex_0016_r8a_inlinecalls` (WIN-H4 follow-up): that file
## compiled for 289 s of a 318 s local run (peak 5.1 GB), took 556 s on the
## symex-linux runner, and on the run of 2026-12-25 (a runner 1.6x slower across
## the board) passed the 900 s bound and was killed. Each half now carries
## about half of the compile cost. The fixtures and assertions are moved
## unchanged.
##
## A closure call that is a `case` scrutinee, or the key of a set or slice
## membership test under a loop guard, is applied once, not once per guard or
## member compared (`closureApplications` pins the IR, the verdict fixtures the
## walk). Every label is checked natively as well (`exitVerdict`).

from ./s8cu_helpers import named, pinFind
import std/unittest
import std/strutils
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/types
import "./inline_sites"

# `test` expands its body inline, so every entry call's result temporaries of
# the whole file share the frame of the module's main routine: 72 sites cost
# 113 KB under gcc, about 600 KB at MSVC's debug frames, and with the walker's
# own depth that overran the 1 MB Windows main stack (0xC00000FD, the first
# concolic follow walk). Each test body runs in a routine of its own, so its
# temporaries are released when it ends.
template frameTest(name: string; body: untyped) =
  test name:
    (proc () {.closure, noinline.} = body)()

proc show(errs: seq[SymexErrorInfo]): string =
  for e in errs:
    if e.severity == sevError: result.add $e.kind & ": " & e.msg & "\n"

template hits(call: untyped): untyped =
  block:
    symexCaptureBegin()
    try:
      call
    except Defect, CatchableError:
      discard
    symexCaptureEnd()

template nsut(nm, rn: untyped; want: int) =
  proc nm(v: int) =
    if v != 1: return
    let r = rn(v)
    if r == want: symexTarget("ok")
    if r != want: symexTarget("bad")

template exitVerdict(fn: typed) =
  block:
    check "ok" in hits(fn(1))
    let ok = pinFind(fn, tLabel("ok"))
    checkpoint "ok " & $ok.status & "\n" & show(ok.errors)
    check ok.status == sxSat
    let bad = symexFind(fn, tLabel("bad"))
    checkpoint "bad " & $bad.status & "\n" & show(bad.errors)
    check bad.status == sxUnsat

template exhausted(fn: typed, kinds: set[SymexErrorKind]) =
  block:
    check "ok" in hits(fn(1))
    let ok = symexFind(fn, tLabel("ok"))
    checkpoint "ok " & $ok.status & "\n" & show(ok.errors)
    check ok.status == sxUnknown
    for k in kinds: check ok.errors.named(k)
    let bad = symexFind(fn, tLabel("bad"))
    checkpoint "bad " & $bad.status & "\n" & show(bad.errors)
    check bad.status == sxUnknown
    for k in kinds: check bad.errors.named(k)

# ---- R8-1: a bare closure call as a `case` scrutinee ------------------------
#
# Nim applies the scrutinee once. The parser used to embed the inline call in
# every `of` guard, so the walker applied it once per guard evaluated. Every
# fixture starts with `n` at 1, so the call returns 2: Nim takes the `2` label
# and leaves `n` at 2; a per-guard re-application sees 3 at the second guard.

proc rK1(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  case next()
  of 1: result = 100
  of 2: result = 200
  else: result = 300
  result += n
nsut(sK1, rK1, 202)

proc rK2(v: int): int =
  var n = v
  proc bump(): int =
    inc n
    n
  let next = bump
  case next()
  of 1: result = 100
  of 2: result = 200
  else: result = 300
  result += n
nsut(sK2, rK2, 202)

type Holder = object
  f: proc(): int {.closure.}

proc rK3(v: int): int =
  var n = v
  let h = Holder(f: proc(): int =
    inc n
    n)
  case h.f()
  of 1: result = 100
  of 2: result = 200
  else: result = 300
  result += n
nsut(sK3, rK3, 202)

# Several labels of one arm.
proc rK4(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  case next()
  of 1, 2: result = 100
  else: result = 300
  result += n
nsut(sK4, rK4, 102)

# Range labels decide (PRC-STDROWS, e4f988dc, walker 532): each range is a
# bounds comparison, and the scrutinee call is bound once, not repeated per
# label.
proc rK5(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  case next()
  of 5 .. 9: result = 100
  of 2 .. 3: result = 200
  else: result = 300
  result += n
nsut(sK5, rK5, 202)

# Two range arms where a second `next()` would change the arm: the first call
# yields 2 (neither 5 .. 9 nor 3 .. 4 -> else, 302), while a re-evaluation per
# arm would see 3 and land in the second arm (203).
proc rK5b(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  case next()
  of 5 .. 9: result = 100
  of 3 .. 4: result = 200
  else: result = 300
  result += n
nsut(sK5b, rK5b, 302)

# A case EXPRESSION (`hoistCaseExpr`).
proc rK6(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  let r = case next()
    of 1: 100
    of 2: 200
    else: 300
  result = r + n
nsut(sK6, rK6, 202)

# The `var` write-back and a capture read after the case, by pointer.
proc rK7(v: int): int =
  var n = v
  let p = addr n
  let next = proc(): int =
    p[] = p[] + 1
    p[]
  case next()
  of 1: result = 100
  of 2: result = 200
  else: result = 300
  result += n
nsut(sK7, rK7, 202)

# Control: a scrutinee that is not a call.
proc rK0(v: int): int =
  case v + 1
  of 1: result = 100
  of 2: result = 200
  else: result = 300
nsut(sK0, rK0, 200)

# Other sites that repeat one parsed expression. A set or a slice membership
# test compares its key once per member (`k in {2, 3}` is `k == 2 or k == 3`,
# `k in a .. b` is `a <= k and k <= b`); under a loop guard the parse leaves a
# call inline (it cannot hoist: the guard re-runs), so the key was applied
# once per comparison. Bound once per test now, the loop taking the rotation.
# Under an `if` the key was bound already (controls).
proc rK8(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  var k = 0
  while next() in {2, 3}: inc k
  result = k * 10 + n
nsut(sK8, rK8, 24)

proc rK9(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  var k = 0
  while next() in 2 .. 3: inc k
  result = k * 10 + n
nsut(sK9, rK9, 24)

proc rK10(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  var k = 0
  while v > 0 and next() in {2, 3}: inc k
  result = k * 10 + n
nsut(sK10, rK10, 24)

proc rK11(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  var r = 0
  if next() in {1, 2}: r = 7
  result = r * 10 + n
nsut(sK11, rK11, 72)

proc rK12(v: int): int =
  var n = v
  let next = proc(): int =
    inc n
    n
  var r = 0
  if next() in 1 .. 2: r = 7
  result = r * 10 + n
nsut(sK12, rK12, 72)

suite "R8-1: a closure-call `case` scrutinee is applied once":
  frameTest "lambda":
    exitVerdict(sK1)
  frameTest "proc-valued let":
    exitVerdict(sK2)
  frameTest "proc field of a by-value object":
    exitVerdict(sK3)
  frameTest "multi-label arm":
    exitVerdict(sK4)
  frameTest "range labels decide, the scrutinee call is bound once":
    exitVerdict(sK5)
  frameTest "range labels: a second evaluation would change the arm":
    exitVerdict(sK5b)
  frameTest "case expression":
    exitVerdict(sK6)
  frameTest "address-taken local":
    exitVerdict(sK7)
  frameTest "control: a plain scrutinee":
    exitVerdict(sK0)
  frameTest "set membership under a loop guard":
    exitVerdict(sK8)
  frameTest "slice membership under a loop guard":
    exitVerdict(sK9)
  frameTest "set membership after `and` under a loop guard":
    exitVerdict(sK10)
  frameTest "control: set membership under an `if`":
    exitVerdict(sK11)
  frameTest "control: slice membership under an `if`":
    exitVerdict(sK12)

suite "R8-1: the closure call appears once in the IR":
  frameTest "case statement, every label shape":
    check closureApplications(rK1) == 1
    check closureApplications(rK2) == 1
    check closureApplications(rK3) == 1
    check closureApplications(rK4) == 1
    check closureApplications(rK7) == 1
  frameTest "case expression":
    check closureApplications(rK6) == 1
  frameTest "no guard holds the call any longer":
    check inlineSites(rK1) == newSeq[string]()
    check inlineSites(rK4) == newSeq[string]()
