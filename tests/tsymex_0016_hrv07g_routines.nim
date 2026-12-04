## RFC-0016 HRV-07g: the remainder of HRV-07f. A call through a nil proc
## value of a seq of routines is natively a SIGSEGV (Nim 2.2.10, c and cpp,
## rc 139, by default and under `-d:nimPanics`, `--nilChecks:on`,
## `--panics:on` and `-d:danger`; no `except` and no `finally` sees it): the
## same process end as a nil dereference, so it is the walk's nil-dereference
## crash (`sxRaised(NilAccessDefect)`, which no handler catches), not a
## decline. Each exact shape is `pinFind`ed (native replay on c and cpp; a
## crash path is never replayed) with a sat twin and a refuting twin.
## A `var` seq of routines iterated (`for f in fs`) whose body only calls `f`
## and never writes `fs` is exact: system's `items` reads the length once and
## `f` holds the element's id, each call the routine case split (a nil slot
## the crash).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv07g_routines")

type
  Fn = proc (x: int): int {.nimcall.}
  Act = proc () {.nimcall.}

proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2

var gHit: int
proc a0() = gHit = 3

# 1. a call through a nil proc value (was feUnsupportedOp, "nil proc value")
proc nNil(i: int) =
  ## a grown nil slot called: the label behind it is never reached
  var fs = @[f0]
  fs.setLen(2)
  if i == 1 and fs[i](1) == 2: symexTarget("hit")
proc nNilD(i: int) =
  ## the nil slot is never called: no crash
  var fs = @[f0]
  fs.setLen(2)
  if i == 0 and fs[i](1) == 2: symexTarget("hit")
proc nTry(i: int) =
  ## no `except` sees the crash
  var fs = newSeq[Fn](2)
  fs[0] = f1
  try:
    if i >= 0 and i < 2: gHit = fs[i](4)
  except Defect:
    symexTarget("hit")
proc nFin(i: int) =
  ## nor a `finally`
  var fs = newSeq[Fn](2)
  fs[1] = f1
  try:
    if i >= 0 and i < 2: gHit = fs[i](4)
  finally:
    if i == 0: symexTarget("hit")
proc nVoid(i: int) =
  ## a void call through a nil slot
  var fs: seq[Act]
  fs.setLen(1)
  fs.add a0
  if i >= 0 and i < 2:
    fs[i]()
proc nVoidD(i: int) =
  var fs: seq[Act]
  fs.setLen(1)
  fs.add a0
  if i == 1:
    fs[i]()

# 2. a var seq of routines iterated (was feUnsupportedOp)
proc g1(i: int) =
  ## HRV-07f's `g1`: the sum over the routines
  if i < -100 or i > 100: return
  var fs = @[f0, f1]
  var t = 0
  for f in fs: t = t + f(i)
  if t == 10: symexTarget("hit")
proc g1d(i: int) =
  if i < -100 or i > 100: return
  var fs = @[f0, f1]
  var t = 0
  for f in fs: t = t + f(i)
  if t == 11: symexTarget("hit")
proc g2(i: int) =
  ## added to, then iterated with a `break` and a `continue`
  if i < -100 or i > 100: return
  var fs: seq[Fn]
  fs.add f1
  fs.add f0
  fs.add f1
  var n = 0
  for f in fs:
    let v = f(i)
    if v == 7: continue
    n = n + 1
    if v > 20: break
  if n == 2 and i == 6: symexTarget("hit")
proc g2d(i: int) =
  if i < -100 or i > 100: return
  var fs: seq[Fn]
  fs.add f1
  fs.add f0
  fs.add f1
  var n = 0
  for f in fs:
    let v = f(i)
    if v == 7: continue
    n = n + 1
    if v > 20: break
  if n == 2 and i != 6: symexTarget("hit")
proc g3(m: int) =
  ## a void routine per step, over a seq of symbolic length
  if m < 0 or m > 3: return
  gHit = 0
  var fs = newSeq[Act](m)
  for k in 0 ..< m: fs[k] = a0
  for a in fs: a()
  if gHit == 3: symexTarget("hit")
proc g3d(m: int) =
  if m < 0 or m > 3: return
  gHit = 0
  var fs = newSeq[Act](m)
  for k in 0 ..< m: fs[k] = a0
  for a in fs: a()
  if gHit == 3 and m == 0: symexTarget("hit")
proc g4(m: int) =
  ## iterating over a nil slot is the crash
  if m < 1 or m > 2: return
  var fs = @[f0]
  fs.setLen(m)
  var t = 0
  for f in fs: t = t + f(1)
  if t == 2: symexTarget("hit")

# 3. kept declined here, moved by HRV-07h
proc h1(i: int) =
  ## the seq written while it is iterated: every path grows it on the first
  ## step, so `items`'s length assert ends the loop (`AssertionDefect`) and
  ## the label is never reached under the default build (HRV-07h)
  var fs = @[f0]
  for f in fs:
    if fs.len < 3: fs.add f1
  if i == 1: symexTarget("hit")
proc h4(i: int) =
  ## copied to another seq by `let`, then called through: exact since
  ## HRV-07i (the source is not written while the copy is read)
  var fs = @[f0, f1]
  let gs = fs
  if i >= 0 and i < 2 and gs[i](3) == 6: symexTarget("hit")
proc pass(fs: seq[Fn]; i: int): int = fs[0](i)
proc h2(i: int) =
  ## passed on to a routine (exact since HRV-07i)
  var fs = @[f0, f1]
  if pass(fs, i) == 4: symexTarget("hit")
proc h2d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  if pass(fs, i) == 4 and i != 3: symexTarget("hit")
proc h3(i: int) =
  ## an element compared (exact since HRV-07h)
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] == f1: symexTarget("hit")
proc h3d(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] == f1 and i == 0: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-07g: a call through a nil proc value is the nil-dereference crash":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 712

  test "the label behind a nil call is never reached (was feUnsupportedOp)":
    let r = pinFind(nNil, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxRaised
    sat(nNilD)

  test "a nil call is a nil access; a path that cannot reach one is not":
    check pinFind(nNil, tNilAccess()).status == sxRaised
    check pinFind(nNilD, tNilAccess()).status == sxUnsat

  test "no except and no finally sees the crash":
    let t = pinFind(nTry, tLabel("hit"))
    checkpoint show(t.errors)
    check t.status == sxRaised
    check pinFind(nTry, tNilAccess()).status == sxRaised
    let f = pinFind(nFin, tLabel("hit"))
    checkpoint show(f.errors)
    check f.status == sxRaised
    check pinFind(nFin, tNilAccess()).status == sxRaised

  test "a void call through a nil slot":
    check pinFind(nVoid, tNilAccess()).status == sxRaised
    check pinFind(nVoidD, tNilAccess()).status == sxUnsat

suite "HRV-07g: a var seq of routines iterated":
  test "the sum over the routines (was feUnsupportedOp)":
    sat(g1); unsat(g1d)

  test "added to, then iterated with a break and a continue":
    sat(g2); unsat(g2d)

  test "a void routine per step over a symbolic length":
    sat(g3); unsat(g3d)

  test "iterating over a nil slot is the crash":
    check pinFind(g4, tNilAccess()).status == sxRaised
    let r = pinFind(g4, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat

suite "HRV-07g: the remainder (moved by HRV-07h)":
  test "the seq written while it is iterated: the label is never reached":
    ## was seNestedSeqUnsupported; natively the first step's `fs.add` makes
    ## `items` raise AssertionDefect on every path (assertions on here)
    check compileOption("assertions")
    let r = pinFind(h1, tLabel("hit"))
    checkpoint show(r.errors)
    checkpoint $r.status
    check r.status == sxRaised
  test "passed on to a routine (was ceUnsupportedHof)":
    ## exact since HRV-07i: the callee is specialised to the caller's set,
    ## its formal an id seq over it
    sat(h2); unsat(h2d)
  test "an element compared (was ceUnsupportedHof)":
    sat(h3); unsat(h3d)
  test "copied to another seq by `let`":
    ## exact since HRV-07i (was feUnsupportedOp, before it ceUnsupportedHof)
    sat(h4)
