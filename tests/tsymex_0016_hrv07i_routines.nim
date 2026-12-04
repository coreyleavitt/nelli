## RFC-0016 HRV-07i: the remainder of HRV-07h, items (1) and (4).
##
## (1) A `let` copy of a `var` seq of routines (`let gs = fs`). Native first
## (Nim 2.2.10, c and cpp, by default and under `--mm:arc`, `--mm:refc`,
## `-d:release`, `-d:danger`, `--mm:refc -d:danger`, `--cursorInference:off`):
## - with no write to `fs` while `gs` is read, `gs` reads the routines `fs`
##   held at the copy under every build (a call through `gs[i]` cannot write
##   `fs`: the id seq is a local no nested routine names, each of its routines
##   a top-level one, so no call reaches it);
## - a later store, `add` or `setLen` on `fs` read through `gs`: under orc and
##   arc `gs` is a snapshot (`fs[0] = f1` leaves `gs[0]` `f0`), under refc
##   `let` shares the payload (`gs[0]` is then `f1`; after `fs.add` `gs.len`
##   read 0, after `fs.setLen(1)` `gs[1]` raised `IndexDefect`). That shape
##   keeps the let-sharing guard's decline (`feUnsupportedOp`).
## So the copy is exact (the source's id seq, a value) exactly where the
## source is not written while the copy is read, and declined by name there.
##
## (4) `==` written as a call (`==(fs[i], f1)`) is the infix `==` once typed
## and gives its verdict.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv07i_routines")

type
  Fn = proc (x: int): int {.nimcall.}

proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc f2(x: int): int = x - 5

# 1. a `let` copy of a `var` seq of routines
proc l1(i: int) =
  ## called through the copy
  var fs = @[f0, f1]
  let gs = fs
  if i >= 0 and i < 2 and gs[i](3) == 6: symexTarget("hit")
proc l1d(i: int) =
  var fs = @[f0, f1]
  let gs = fs
  if i >= 0 and i < 2 and gs[i](3) == 5: symexTarget("hit")
proc l2(i: int) =
  ## written before the copy: the copy holds the written routines
  var fs = @[f0, f1]
  fs[0] = f2
  fs.add f0
  let gs = fs
  if i >= 0 and i < 3 and gs[i](3) == -2 and gs.len == 3: symexTarget("hit")
proc l2d(i: int) =
  var fs = @[f0, f1]
  fs[0] = f2
  fs.add f0
  let gs = fs
  if i >= 0 and i < 3 and gs[i](3) == -2 and i != 0: symexTarget("hit")
proc l3(i: int) =
  ## an element of the copy compared, its index checked
  var fs = @[f0, f1]
  let gs = fs
  try:
    if gs[i] == f1 and i == 1: symexTarget("hit")
  except IndexDefect:
    discard
proc l3d(i: int) =
  var fs = @[f0, f1]
  let gs = fs
  try:
    if gs[i] == f1 and i != 1: symexTarget("hit")
  except IndexDefect:
    discard
proc l4(i: int) =
  ## a `let` copy of the `let` copy
  var fs = @[f0, f1]
  let gs = fs
  let hs = gs
  if i >= 0 and i < 2 and hs[i](3) == 4 and gs[i](3) == 4: symexTarget("hit")
proc l4d(i: int) =
  var fs = @[f0, f1]
  let gs = fs
  let hs = gs
  if i >= 0 and i < 2 and hs[i](3) == 4 and i == 1: symexTarget("hit")
proc k1(i: int) =
  ## the source stored while the copy is read: refc shares, orc copies
  var fs = @[f0, f1]
  let gs = fs
  fs[0] = f1
  if i == 0 and gs[i](3) == 4: symexTarget("hit")
proc k2(i: int) =
  ## the source grown while the copy is read
  var fs = @[f0, f1]
  let gs = fs
  fs.add f2
  if i == 0 and gs.len == 2: symexTarget("hit")

# 4. `==` written as a call
proc e1(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and `==`(fs[i], f1): symexTarget("hit")
proc e1d(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and `==`(fs[i], f1) and i == 0: symexTarget("hit")
proc e2(i: int) =
  ## the routine first, and a routine the seq never holds
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and not `==`(f2, fs[i]) and `==`(f0, fs[i]):
    symexTarget("hit")
proc e2d(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and `==`(f2, fs[i]): symexTarget("hit")
proc e3(i: int) =
  ## a plain proc value
  var p: Fn = f0
  if i == 1: p = f1
  if `==`(p, f1) and i == 1: symexTarget("hit")
proc e3d(i: int) =
  var p: Fn = f0
  if i == 1: p = f1
  if `==`(p, f1) and i != 1: symexTarget("hit")

template sat(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
template unsat(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxUnsat

suite "HRV-07i: native":
  test "the measured behaviour the model follows":
    var fs = @[f0, f1]
    let gs = fs
    check gs[1](3) == 6 and gs.len == 2
    var hs = @[f0, f1]
    hs[0] = f2
    hs.add f0
    let js = hs
    check js[0](3) == -2 and js.len == 3 and js[1] == f1
    check `==`(fs[1], f1) and not `==`(f2, fs[0])
    var ks = @[f0, f1]
    let ls = ks
    ks[0] = f1
    # a snapshot under orc and arc (this build); refc shares the payload
    when not defined(gcRefc):
      check ls[0](3) == 4

suite "HRV-07i: a let copy of a var seq of routines":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 759
  test "called through the copy (was feUnsupportedOp)":
    sat(l1); unsat(l1d)
  test "written before the copy":
    sat(l2); unsat(l2d)
  test "an element of the copy compared":
    sat(l3); unsat(l3d)
  test "a let copy of the let copy":
    sat(l4); unsat(l4d)
  test "the source stored while the copy is read: declined by name":
    pinDecline(k1, declKey, feUnsupportedOp, needle = "shares the memory")
  test "the source grown while the copy is read: declined by name":
    pinDecline(k2, declKey, feUnsupportedOp, needle = "shares the memory")

suite "HRV-07i: == written as a call":
  test "an element compared with a routine":
    sat(e1); unsat(e1d)
  test "the routine first, and a routine the seq never holds":
    sat(e2); unsat(e2d)
  test "a plain proc value":
    sat(e3); unsat(e3d)
