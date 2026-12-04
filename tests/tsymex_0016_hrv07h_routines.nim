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
##
## Routine identity (HRV-07h, the `identity/routine` definedness row): `==`
## of two proc values compares code addresses. gcc keeps two routines apart;
## MSVC's `/O2` implies `/Gy` and link.exe's `/OPT:ICF` folds routines whose
## machine code is identical (`fa` and `fc` below compile to one `lea` under
## `-d:danger`), so natively `fa == fc` may be true there. With stack traces
## on (the default build), each prologue calls `nimfr_("<name>", "<file>")`
## and two differently named routines' code differs. The model is exact for a
## routine compared with itself, anything compared with `nil`, and two
## routines that differ in name or file where each one's prologue is known;
## otherwise it declines by name (`feUnsupportedOp`). The rule is shared by
## the id seq's `==` and a plain proc value `==` (`closureEq`).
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
proc fa(x: int): int = x * 2
proc fc(x: int): int = x + x
proc fb(x: int): int = x * 2
{.push stackTrace: off.}
proc ta(x: int): int = x * 2
proc tc(x: int): int = x + x
{.pop.}
proc tb(x: int): int {.stackTrace: off.} = x * 2

# 1. copied (was ceUnsupportedHof: HRV-07g `h4`); the `let` copy `c1` is
# exact since HRV-07i (was feUnsupportedOp by the let-sharing guard)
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

# 4. routine identity (the `identity/routine` row)
proc i1(i: int) =
  ## two routines whose prologues name them: exact
  var fs = @[fa, fc]
  if i >= 0 and i < 2 and fs[i] != fa: symexTarget("hit")
proc i1d(i: int) =
  var fs = @[fa, fc]
  if i >= 0 and i < 2 and fs[i] == fa and i == 1: symexTarget("hit")
proc i2(i: int) =
  ## the same pair under a `{.push stackTrace: off.}` region: may fold
  var fs = @[ta, tc]
  if i == 1 and fs[i] == ta: symexTarget("hit")
proc i3(i: int) =
  ## a routine with its own `{.stackTrace: off.}`
  var fs = @[fa, tb]
  if i == 1 and fs[i] == fa: symexTarget("hit")
proc i2s(i: int) =
  ## HRV-07i (5): the sat twin of `i2` (their addresses decide)
  var fs = @[ta, tc]
  if i == 1 and fs[i] != ta: symexTarget("hit")
proc i3s(i: int) =
  var fs = @[fa, tb]
  if i == 1 and fs[i] != fa: symexTarget("hit")
proc i4(i: int) =
  ## a routine compared with itself: exact under any flags
  var fs = @[ta]
  if i == 0 and fs[i] == ta: symexTarget("hit")
proc i4d(i: int) =
  var fs = @[ta]
  if i == 0 and fs[i] != ta: symexTarget("hit")
proc i5(i: int) =
  ## the decline is on the paths that compare the pair: slot 0 is `fa` itself
  var fs = @[ta, tc]
  if i == 0 and fs[i] == ta: symexTarget("hit")
proc q1(i: int) =
  ## a plain proc value `==` (`closureEq`), the same rule
  var p: Fn = fa
  var q: Fn = fc
  if i > 0: q = fb
  if p != q: symexTarget("hit")
proc q1d(i: int) =
  var p: Fn = fa
  var q: Fn = fc
  if i > 0: q = fb
  if p == q: symexTarget("hit")
proc q2(i: int) =
  var p: Fn = ta
  var q: Fn = tc
  if i > 0 and p == q: symexTarget("hit")
proc q3(i: int) =
  var p: Fn = fa
  var q: Fn = tb
  if i > 0 and p == q: symexTarget("hit")
proc q2s(i: int) =
  ## HRV-07i (5): the sat twin of `q2`
  var p: Fn = ta
  var q: Fn = tc
  if i > 0 and p != q: symexTarget("hit")
proc q3s(i: int) =
  var p: Fn = fa
  var q: Fn = tb
  if i > 0 and p != q: symexTarget("hit")
proc q4(i: int) =
  var p: Fn = ta
  var q: Fn = ta
  if i > 0 and p == q: symexTarget("hit")
proc q4d(i: int) =
  var p: Fn = ta
  var q: Fn = ta
  if i > 0 and p != q: symexTarget("hit")

# 5. moved by HRV-07i
proc k1(i: int) =
  ## a call through `f` after a store: `f` is a view of the slot, so the
  ## call reads the stored routine (exact since HRV-07i, every build)
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    fs[1] = f1
    t = t + f(i)
  if t == 10: symexTarget("hit")
proc k1d(i: range[-1000..1000]) =
  ## the twin: `2 * i + 2` (the stale f0, f0 reading) is never the sum once
  ## the slot holds f1; `i` bounded so no `i + 1` overflow raises first
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    fs[1] = f1
    t = t + f(i)
  if t == 2 * i + 2 and i != 1: symexTarget("hit")
proc pass(fs: seq[Fn]; i: int): int = fs[0](i)
proc k2(i: int) =
  ## HRV-07g's `h2`: passed on to a routine (exact since HRV-07i)
  var fs = @[f0, f1]
  if pass(fs, i) == 4: symexTarget("hit")
proc k2d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  if pass(fs, i) == 4 and i != 3: symexTarget("hit")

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
    # distinct routines with stack trace prologues are distinct here (gcc,
    # and MSVC too while the prologues differ)
    var ids = @[fa, fc, fb]
    check ids[0] != ids[1] and ids[0] != ids[2] and ids[0] == fa

suite "HRV-07h: a var seq of routines copied, compared, written while iterated":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 722


  test "a `let` copy, unwritten while it is read (HRV-07i; was feUnsupportedOp)":
    sat(c1); unsat(c1d)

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

const idKey = cellKey(axDefinedness, "identity/routine")
template byAddress(a, b: Fn; fs, fd: untyped) =
  ## HRV-07i (5): module-level routines compare by their addresses in the
  ## binary the walk runs in; a pair the linker folded declines by name.
  if cast[pointer](a) != cast[pointer](b):
    sat(fs); unsat(fd)
  else:
    pinDecline(fd, idKey, feUnsupportedOp, needle = "defined:identity/routine")

suite "HRV-07h: routine identity (identity/routine)":
  test "two routines whose prologues name them: exact":
    sat(i1); unsat(i1d)
  test "a routine compared with itself: exact under any flags":
    sat(i4); unsat(i4d)
  test "a pair under a push stackTrace: off region: the binary's addresses (HRV-07i; was identity/routine)":
    byAddress(ta, tc, i2s, i2)
  test "a routine with its own stackTrace: off: the binary's addresses (HRV-07i; was identity/routine)":
    byAddress(fa, tb, i3s, i3)
  test "only the paths that compare the pair decline":
    sat(i5)
  test "a plain proc value ==: exact under default flags":
    sat(q1); unsat(q1d)
  test "a plain proc value ==: itself, exact under any flags":
    sat(q4); unsat(q4d)
  test "a plain proc value ==: a push stackTrace: off region (HRV-07i; was identity/routine)":
    byAddress(ta, tc, q2s, q2)
  test "a plain proc value ==: its own stackTrace: off (HRV-07i; was identity/routine)":
    byAddress(fa, tb, q3s, q3)

suite "HRV-07h: moved by HRV-07i":
  test "a call through the loop variable after a store (was seNestedSeqUnsupported)":
    sat(k1); unsat(k1d)
  test "passed on to a routine (was ceUnsupportedHof)":
    sat(k2); unsat(k2d)
