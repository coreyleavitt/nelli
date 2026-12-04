## RFC-0016 HRV-07h: the remainder of HRV-07g. A `var` seq of routines is
## modelled as the seq of their ids (HRV-07e: each element the id of a
## routine in a known set, 0 the nil proc value); here the id seq flows
## through a copy and `==`, and the seq is written while it is iterated.
##
## Native first (Nim 2.2.10, c and cpp, by default and under `-d:release`,
## `-d:danger`, `--assertions:off`, `--panics:on`, `--nilChecks:on`):
## - `let gs = fs` is a copy: a later store into `fs` leaves `gs` unchanged,
##   and `gs.add r` of a routine `fs` never holds grows only `gs`.
## - `fs[i] == r` is true exactly for the slot holding `r`; a routine the seq
##   never holds compares unequal, and a nil slot equals `nil`.
## - `for f in fs` with `fs.add` in the body: system's `items` asserts after
##   the step that the length is unchanged, so the step that grew it ends in
##   `AssertionDefect` (a panic under `--panics:on`); under `-d:danger` and
##   `--assertions:off` the loop goes on to the old length. An element store
##   in the body after the call through `f` is seen by the next step.
## Each exact shape is `pinFind`ed with a sat twin and a refuting twin.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

const declKey = cellKey(faGeneric, "hrv/hrv07h_routines")

type
  Fn = proc (x: int): int {.nimcall.}

proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc f2(x: int): int = x - 5

# 1. copied (was ceUnsupportedHof: HRV-07g `h4`); the `let` copy `c1` stays
# declined by the let-sharing guard (feUnsupportedOp, HRV-07i)
proc c1(i: int) =
  ## copied to another seq, then called through
  var fs = @[f0, f1]
  let gs = fs
  if i >= 0 and i < 2 and gs[i](3) == 6: symexTarget("hit")
proc c1d(i: int) =
  var fs = @[f0, f1]
  let gs = fs
  if i >= 0 and i < 2 and gs[i](3) == 5: symexTarget("hit")
proc c2(i: int) =
  ## the copy is a value: a later store into the source leaves it, and a
  ## routine only the copy adds grows only the copy
  if i < -100 or i > 100: return
  var fs = @[f0, f1]
  var gs = fs
  fs[0] = f1
  gs.add f2
  if gs[0](i) == 4 and fs[0](i) == 6 and gs[2](i) == -2 and fs.len == 2:
    symexTarget("hit")
proc c2d(i: int) =
  if i < -100 or i > 100: return
  var fs = @[f0, f1]
  var gs = fs
  fs[0] = f1
  gs.add f2
  if gs[0](i) == fs[0](i) and i != 1: symexTarget("hit")

# 2. an element compared (was ceUnsupportedHof: HRV-07g `h3`)
proc e1(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] == f1: symexTarget("hit")
proc e1d(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] == f1 and i == 0: symexTarget("hit")
proc e2(i: int) =
  ## a routine the seq never holds is unequal to every slot
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] != f2 and i == 1: symexTarget("hit")
proc e2d(i: int) =
  var fs = @[f0, f1]
  if i >= 0 and i < 2 and fs[i] == f2: symexTarget("hit")
proc e3(i: int) =
  ## a nil slot equals `nil`; two slots compared
  var fs = newSeq[Fn](3)
  fs[1] = f0
  fs[2] = f0
  if i >= 0 and i < 3 and fs[i] == nil and fs[1] == fs[2]: symexTarget("hit")
proc e3d(i: int) =
  var fs = newSeq[Fn](3)
  fs[1] = f0
  fs[2] = f0
  if i >= 1 and i < 3 and fs[i] == nil: symexTarget("hit")
proc e4(i: int) =
  ## the index is checked: past the length is IndexDefect, before `==`
  var fs = @[f0, f1]
  try:
    if fs[i] == f0: discard
  except IndexDefect:
    if i == 2: symexTarget("hit")
proc e4d(i: int) =
  var fs = @[f0, f1]
  try:
    if fs[i] == f0: discard
  except IndexDefect:
    if i == 1: symexTarget("hit")

# 3. written while it is iterated (was seNestedSeqUnsupported: HRV-07g `h1`)
proc w1(i: int) =
  ## a store after the call through `f` is the next step's element
  if i < -100 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    t = t + f(i)
    fs[1] = f1
  if t == 10: symexTarget("hit")
proc w1d(i: int) =
  if i < -100 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    t = t + f(i)
    fs[1] = f1
  if t == 9: symexTarget("hit")
proc w2(i: int) =
  ## a step that grew the seq ends in `AssertionDefect`
  var fs = @[f0]
  try:
    for f in fs:
      if i == 0 and fs.len < 3: fs.add f1
  except AssertionDefect:
    if i == 0: symexTarget("hit")
proc w2d(i: int) =
  var fs = @[f0]
  try:
    for f in fs:
      if i == 0 and fs.len < 3: fs.add f1
  except AssertionDefect:
    if i != 0: symexTarget("hit")
proc w3(i: int) =
  ## HRV-07g's `h1`: the label after the loop is reached only by the path
  ## that never grew the seq
  var fs = @[f0]
  for f in fs:
    if i == 0 and fs.len < 3: fs.add f1
  if i == 1: symexTarget("hit")

# 4. kept declined (HRV-07i)
proc k1(i: int) =
  ## a call through `f` after a store: `f` is a view of the slot
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    fs[1] = f1
    t = t + f(i)
  if t == 10: symexTarget("hit")
proc pass(fs: seq[Fn]; i: int): int = fs[0](i)
proc k2(i: int) =
  ## HRV-07g's `h2`: passed on to a routine
  var fs = @[f0, f1]
  if pass(fs, i) == 4: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-07h: native":
  test "the measured behaviour the model follows":
    var fs = @[f0, f1]
    let gs = fs
    fs[0] = f1
    var hs = fs
    hs.add f2
    check gs[0](3) == 4 and fs[0](3) == 6 and hs[2](3) == -2
    check fs[0] == f1 and gs[0] != f1 and fs[1] != f2
    var ns = newSeq[Fn](1)
    check ns[0] == nil
    var ws = @[f0, f0]
    var t = 0
    for f in ws:
      t = t + f(3)
      ws[1] = f1
    check t == 10
    var grew = false
    var es = @[f0]
    try:
      for f in es:
        if es.len < 3: es.add f1
    except AssertionDefect:
      grew = true
    check grew == compileOption("assertions")

suite "HRV-07h: a var seq of routines copied, compared, written while iterated":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 750


  test "the copy is a value":
    sat(c2); unsat(c2d)

  test "an element compared with a routine (was ceUnsupportedHof)":
    sat(e1); unsat(e1d)

  test "a routine the seq never holds":
    sat(e2); unsat(e2d)

  test "a nil slot, and two slots compared":
    sat(e3); unsat(e3d)

  test "the index of a compared element is checked":
    sat(e4); unsat(e4d)

  test "a store after the call is the next step's element (was seNestedSeqUnsupported)":
    sat(w1); unsat(w1d)

  test "a step that grew the seq ends in AssertionDefect":
    sat(w2); unsat(w2d)

  test "the label after the loop":
    let r = pinFind(w3, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat

suite "HRV-07h: kept declined (HRV-07i)":
  test "a `let` copy: the let-sharing guard (HRV-07i)":
    ## `let gs = fs` may share the payload under cursor inference while a
    ## call through a proc value may write it: the guard declines by name
    pinDecline(c1, declKey, feUnsupportedOp)
    pinDecline(c1d, declKey, feUnsupportedOp)
  test "a call through the loop variable after a store":
    pinDecline(k1, declKey, seNestedSeqUnsupported)
  test "passed on to a routine":
    pinDecline(k2, declKey, ceUnsupportedHof)
