## RFC-0016 HRV-07g: the remainder of HRV-07f. A call through a nil proc
## value of a seq of routines is natively a SIGSEGV (Nim 2.2.10, c and cpp,
## rc 139, by default and under `-d:nimPanics`, `--nilChecks:on`,
## `--panics:on` and `-d:danger`; no `except` and no `finally` sees it): the
## same process end as a nil dereference, so it is the walk's nil-dereference
## crash (`sxRaised(NilAccessDefect)`, which no handler catches), not a
## decline. Each exact shape is `pinFind`ed (native replay on c and cpp; a
## crash path is never replayed) with a sat twin and a refuting twin.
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

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-07g: a call through a nil proc value is the nil-dereference crash":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 740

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

