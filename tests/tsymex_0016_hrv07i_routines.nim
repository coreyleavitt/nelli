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
##
## (7) An array of routines holding a local closure (`let fs = [g, f1]`, `g`
## a `let` closure, a nested routine or an inline lambda), named inside a
## closure nested in its owner: the `let` array is never written, so the
## call is dispatched over its literal there and the closure captures what
## the elements reach. A `var` closure element keeps
## `seUnsupportedCompoundSortLeaf`.
##
## (8) A seq of routines passed to an `openArray` formal (by value, read
## only; or `var`, its stores the caller's) or a generic callee (per
## instantiation) is the caller's id seq. A local seq of routines copied
## into a module-level one in a callee (`r2`) is a copy of ids (slice B).
##
## (9) A module-level seq of routines: a `let` of a literal read in the entry
## is exact (`m1`). A `var` global's entry value is free (a walked store
## survives into the next run, measured); a read-closed one is an id seq
## (slice A), and passed on to a `seq`, `openArray` or `var seq` formal it
## specialises the callee over its set (slice B, a `let` one too).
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


# 3. a call through the loop variable after a store in the same step
proc v1(i: int) =
  ## hrv07h `k1`: the store to the next slot, then the call
  if i < 0 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    fs[1] = f1
    t = t + f(i)
  if t == 10: symexTarget("hit")
proc v1d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    fs[1] = f1
    t = t + f(i)
  if t != 3 * i + 1: symexTarget("hit")
proc v2(i: int) =
  ## the store to the current slot: `f` reads what was stored
  if i < 0 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  var j = 0
  for f in fs:
    fs[j] = f2
    t = t + f(i)
    inc j
  if t == -4: symexTarget("hit")
proc v2d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  var j = 0
  for f in fs:
    fs[j] = f2
    t = t + f(i)
    inc j
  if t != 2 * i - 10: symexTarget("hit")
proc v3(i: int) =
  ## a call before and after the store, in one step
  if i < 0 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    t = t + f(i)
    fs[0] = f1
    t = t * 10 + f(i)
  if t == 504: symexTarget("hit")
proc v3d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    t = t + f(i)
    fs[0] = f1
    t = t * 10 + f(i)
  if t != 131 * i + 111: symexTarget("hit")
proc v4(i: int) =
  ## a resize before the call: the view may read freed storage
  var fs = @[f0, f0]
  var t = 0
  for f in fs:
    fs.add f1
    t = t + f(i)
  if t == 10: symexTarget("hit")


# 2. passed on to a routine
proc pick(fs: seq[Fn]; i: int): int = fs[0](i)
proc p1(i: int) =
  ## hrv07h `k2`, hrv07g `h2`: by value, called through in the callee
  var fs = @[f0, f1]
  if pick(fs, i) == 4: symexTarget("hit")
proc p1d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  if pick(fs, i) == 4 and i != 3: symexTarget("hit")
proc sumAll(fs: seq[Fn]; i: int): int =
  for f in fs: result = result + f(i)
  result = result * 10 + fs.len
proc p2(i: int) =
  ## by value, iterated in the callee, after a store in the caller
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  fs[1] = f2
  if sumAll(fs, i) == 2: symexTarget("hit")
proc p2d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  fs[1] = f2
  if sumAll(fs, i) != 20 * i - 38: symexTarget("hit")
proc grow(fs: var seq[Fn]) =
  fs[0] = f2
  fs.add f1
proc p3(i: int) =
  ## by `var`: the callee stores and adds routines the caller never names
  var fs = @[f0]
  grow(fs)
  if i >= 0 and i < 2 and fs[i](3) == -2 and fs.len == 2: symexTarget("hit")
proc p3d(i: int) =
  var fs = @[f0]
  grow(fs)
  if i >= 0 and i < 2 and fs[i](3) == 4: symexTarget("hit")
proc relay(fs: seq[Fn]; i: int): int = pick(fs, i) + 1
proc isF1(fs: seq[Fn]; i: int): bool = fs[i] == f1
proc p4(i: int) =
  ## passed on again by the callee, and an element compared there
  var fs = @[f0, f1]
  try:
    if relay(fs, i) == 9 and isF1(fs, 1) and not isF1(fs, 0):
      symexTarget("hit")
  except IndexDefect:
    discard
proc p4d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  try:
    if relay(fs, i) == 9 and isF1(fs, i) and i != 1: symexTarget("hit")
  except IndexDefect:
    discard
proc growRaise(fs: var seq[Fn]) =
  fs[0] = f2
  raise newException(ValueError, "after the store")
proc p5(i: int) =
  ## by `var`: a store before the callee raises is the caller's
  var fs = @[f0, f1]
  try:
    growRaise(fs)
  except ValueError:
    discard
  if i >= 0 and i < 2 and fs[i](3) == -2 and fs.len == 2: symexTarget("hit")
proc p5d(i: int) =
  var fs = @[f0, f1]
  try:
    growRaise(fs)
  except ValueError:
    discard
  if i >= 0 and i < 2 and fs[i](3) == 4: symexTarget("hit")
proc rec(fs: seq[Fn]; n: int): int =
  if n <= 0: fs[0](n) else: rec(fs, n - 1)
proc r1(i: int) =
  ## a recursive callee: declined by name
  var fs = @[f0, f1]
  if i >= 0 and i < 3 and rec(fs, i) == 1: symexTarget("hit")
var gFs: seq[Fn]
proc keep(fs: seq[Fn]) = gFs = fs
proc r2(i: int) =
  ## the routines escape to a global: declined by name
  var fs = @[f0, f1]
  keep(fs)
  if gFs.len == 2 and i == 1: symexTarget("hit")
proc where(fs: seq[Fn]): int = fs.find(f1)
proc r3(i: int) =
  ## the callee hands the seq to a routine the model does not read
  var fs = @[f0, f1]
  if where(fs) == 1 and i == 1: symexTarget("hit")

# 7. an array of routines holding a local closure, named inside a closure
proc a1(i, n: int) =
  ## hrv07d `d2`: a `let` closure element, the array named in a lambda
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 2 and r() == 2: symexTarget("hit")
proc a1d(i, n: int) =
  if n < -100 or n > 100: return
  let c = n
  let g = proc (x: int): int = x + c
  let fs = [g, f1]
  let r = proc (): int = fs[i](1)
  if i == 0 and r() == 2 and n != 1: symexTarget("hit")
proc a2(i, n: int) =
  ## an inline lambda element over a `var` written after the array, the
  ## array named in a nested proc
  var c = 0
  let fs = [proc (x: int): int = x + c, f2]
  proc r(): int = fs[i](1)
  c = n
  if i >= 0 and i < 2 and r() == 7: symexTarget("hit")
proc a2d(i, n: int) =
  if n < -100 or n > 100: return
  var c = 0
  let fs = [proc (x: int): int = x + c, f2]
  proc r(): int = fs[i](1)
  c = n
  if i >= 0 and i < 2 and r() == 7 and n != 6: symexTarget("hit")
proc a3(i, n: int) =
  ## r6_lows N41-6: three elements, the closure first
  let c = i
  let g = proc (x: int): int = x + c
  let fs = [g, f1, f2]
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 3 and r() == 2: symexTarget("hit")
proc a3d(i, n: int) =
  let c = i
  let g = proc (x: int): int = x + c
  let fs = [g, f1, f2]
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 3 and r() == 2 and i != 1: symexTarget("hit")
proc a4(i, n: int) =
  ## a `var` closure element: the array holds the value `g` had at the
  ## literal, which a later store to `g` does not change
  var g = proc (x: int): int = x + n
  let fs = [g, f1]
  g = f2
  let r = proc (): int = fs[i](1)
  if i >= 0 and i < 2 and r() == 2: symexTarget("hit")

# 8. passed on to an `openArray` formal, and to a generic callee
proc pickO(fs: openArray[Fn]; i: int): int = fs[i](3)
proc o1(i: int) =
  ## an `openArray` formal, indexed in the callee
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and pickO(fs, i) == -2: symexTarget("hit")
proc o1d(i: int) =
  var fs = @[f0, f1]
  fs.add f2
  if i >= 0 and i < 3 and pickO(fs, i) == -2 and i != 2: symexTarget("hit")
proc sumO(fs: openArray[Fn]; i: int): int =
  for f in fs: result = result + f(i)
  result = result * 10 + fs.len
proc o2(i: int) =
  ## an `openArray` formal, iterated in the callee, after a store
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  fs[0] = f2
  if sumO(fs, i) == 42: symexTarget("hit")
proc o2d(i: int) =
  if i < 0 or i > 100: return
  var fs = @[f0, f1]
  fs[0] = f2
  if sumO(fs, i) != 30 * i - 48: symexTarget("hit")
proc setO(fs: var openArray[Fn]) = fs[0] = f2
proc o3(i: int) =
  ## a `var openArray` formal stored in the callee
  var fs = @[f0, f1]
  setO(fs)
  if i >= 0 and i < 2 and fs[i](3) == -2: symexTarget("hit")
proc o3d(i: int) =
  var fs = @[f0, f1]
  setO(fs)
  if i >= 0 and i < 2 and fs[i](3) == 4: symexTarget("hit")
proc pickG[T](fs: seq[Fn]; x: T): int = fs[0](int(x)) + fs.len
proc g1(i: int) =
  ## a generic callee, two instantiations over one routine set and one
  ## instantiation over another
  if i < -100 or i > 100: return
  var fs = @[f1, f0]
  var hs = @[f2]
  if pickG(fs, i) == 10 and pickG(fs, 2'i8) == 6 and pickG(hs, i) == 0:
    symexTarget("hit")
proc g1d(i: int) =
  if i < -100 or i > 100: return
  var fs = @[f1, f0]
  var hs = @[f2]
  if pickG(fs, i) == 10 and pickG(fs, 2'i8) == 6 and pickG(hs, i) != 0:
    symexTarget("hit")
proc firstG[T](fs: seq[T]; i: int): int = fs[i](3)
proc g2(i: int) =
  ## a generic callee over `seq[T]`
  var fs = @[f0, f1]
  fs[1] = f2
  if i >= 0 and i < 2 and firstG(fs, i) == -2: symexTarget("hit")
proc g2d(i: int) =
  var fs = @[f0, f1]
  fs[1] = f2
  if i >= 0 and i < 2 and firstG(fs, i) == -2 and i != 1: symexTarget("hit")

# 9. a module-level seq of routines (the remainder of item 8)
let gL9 = @[f0, f1]
var gW9 = @[f0, f1]
proc bump9() = gW9[0] = f2
proc m1(i: int) =
  ## a module-level `let` of a literal of routines, read in the entry
  if i >= 0 and i < 2 and gL9[i](3) == 6: symexTarget("hit")
proc m1d(i: int) =
  if i >= 0 and i < 2 and gL9[i](3) == 6 and i != 1: symexTarget("hit")

# 9, slice A: a read-closed module-level `var` seq of routines, its entry
# value the last run's (an element outside the walked set unknown)
var gA9 = @[f0, f1]
proc w1(i: int) =
  ## assigned a literal, then a store, then called through
  gA9 = @[f0, f0]
  gA9[0] = f2
  gA9[1] = f1
  if i >= 0 and i < 2 and gA9[i](3) == 6: symexTarget("hit")
proc w1d(i: int) =
  gA9 = @[f0, f0]
  gA9[0] = f2
  gA9[1] = f1
  if i >= 0 and i < 2 and gA9[i](3) == 6 and i != 1: symexTarget("hit")
var gB9 = @[f0]
proc set9() =
  gB9 = @[f1]
  gB9.add f2
proc w2(i: int) =
  ## stored and appended by a by-name callee the walk enters
  set9()
  gB9.add f0
  if i >= 0 and i < 3 and gB9[i](3) == -2: symexTarget("hit")
proc w2d(i: int) =
  set9()
  gB9.add f0
  if i >= 0 and i < 3 and gB9[i](3) == -2 and i != 1: symexTarget("hit")
var gC9 = @[f0, f1]
proc w3(i: int) =
  ## read at its entry value: a call through an element the walk never
  ## stored may reach a routine outside the walked set
  if i >= 0 and i < gC9.len and gC9[i](3) == 100: symexTarget("hit")
var gD9 = @[f0, f1]
proc w4(i: int) =
  ## outside the model: a copy of the global
  var cp = gD9
  if i >= 0 and i < 2 and cp[i](3) == 6: symexTarget("hit")
var gE9 = @[f0, f1]
proc peek9(): int {.symexOpaque.} =
  ## a reader the walk never enters (opaque): `gE9` is not read-closed
  gE9.len
proc w5(i: int) =
  ## admitted by the scan (a literal, `len`, a call through an element), but
  ## a routine outside the walk reads it
  gE9 = @[f0, f1]
  if i >= 0 and i < 2 and peek9() == 2 and gE9[i](3) == 6: symexTarget("hit")

# 9, slice B: the global passed on to a routine the walk reads whole
proc pickV9(fs: seq[Fn]; i: int): int = fs[i](3)
var gF9 = @[f0, f1]
proc q1(i: int) =
  ## a `var` global passed by value, after a store
  gF9 = @[f0, f1]
  gF9[1] = f2
  if i >= 0 and i < 2 and pickV9(gF9, i) == -2: symexTarget("hit")
proc q1d(i: int) =
  gF9 = @[f0, f1]
  gF9[1] = f2
  if i >= 0 and i < 2 and pickV9(gF9, i) == -2 and i != 1: symexTarget("hit")
var gG9 = @[f0, f1]
proc q2(i: int) =
  ## a `var` global passed to an `openArray` formal, after an `add`
  gG9 = @[f0, f1]
  gG9.add f2
  if i >= 0 and i < 3 and pickO(gG9, i) == -2: symexTarget("hit")
proc q2d(i: int) =
  gG9 = @[f0, f1]
  gG9.add f2
  if i >= 0 and i < 3 and pickO(gG9, i) == -2 and i != 2: symexTarget("hit")
var gH9 = @[f0]
proc q3(i: int) =
  ## a `var` global passed to a `var seq` formal: the callee's stores and
  ## adds are the global's
  gH9 = @[f0]
  grow(gH9)
  if i >= 0 and i < 2 and gH9[i](3) == -2 and gH9.len == 2: symexTarget("hit")
proc q3d(i: int) =
  gH9 = @[f0]
  grow(gH9)
  if i >= 0 and i < 2 and gH9[i](3) == 4: symexTarget("hit")
let gK9 = @[f1, f2]
proc q4(i: int) =
  ## a `let` global of a literal passed by value
  if i >= 0 and i < 2 and pickV9(gK9, i) == -2: symexTarget("hit")
proc q4d(i: int) =
  if i >= 0 and i < 2 and pickV9(gK9, i) == -2 and i != 1: symexTarget("hit")
proc q5(i: int) =
  ## a `let` global of a literal passed to an `openArray` formal
  if i >= 0 and i < 2 and pickO(gK9, i) == 6: symexTarget("hit")
proc q5d(i: int) =
  if i >= 0 and i < 2 and pickO(gK9, i) == 6 and i != 0: symexTarget("hit")
var gN9 = @[f0, f1]
proc pokeRead9(fs: seq[Fn]; i: int): int =
  gN9[0] = f2
  fs[0](i)
proc q6(i: int) =
  ## a `var` global passed by value to a callee that stores into it: the
  ## formal shares the global's payload, so the walk's copy is not Nim's
  gN9 = @[f0, f1]
  if pokeRead9(gN9, i) == 4 and i == 3: symexTarget("hit")
proc r2d(i: int) =
  ## `r2`'s twin: the global holds only the local's routines
  var fs = @[f0, f1]
  keep(fs)
  if i >= 0 and i < 2 and gFs[i](3) == -2: symexTarget("hit")
var gM9 = @[f0, f1]
proc peek9b(): int {.symexOpaque.} =
  ## a reader the walk never enters, on a path apart from the target
  gM9.len
proc w6(i: int) =
  ## `w5` with the opaque reader off the target's path: only the read-closed
  ## guard stands between the target and a trusted sat
  gM9 = @[f0, f1]
  if i == 7:
    discard peek9b()
    return
  if i >= 0 and i < 2 and gM9[i](3) == 6: symexTarget("hit")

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
    check parseInt(symexWalkerVersion) >= 730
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
  test "the source grown while the copy is read: a copy (PRC-05b)":
    # RFC-0016 PRC-05b (walker 768): under orc and arc the copy of a local
    # `var` its own name writes is a copy at the `let`; declined before. The
    # stored source above stays declined: the call through the copy is a
    # proc value, which may reach the source.
    check parseInt(symexWalkerVersion) >= 738
    sat(k2)

suite "HRV-07i: == written as a call":
  test "an element compared with a routine":
    sat(e1); unsat(e1d)
  test "the routine first, and a routine the seq never holds":
    sat(e2); unsat(e2d)
  test "a plain proc value":
    sat(e3); unsat(e3d)

suite "HRV-07i: a call through the loop variable after a store":
  test "the measured behaviour the model follows":
    ## `items` yields `lent T`: `f` is a view of the slot, so a call after a
    ## store in the same step reads the stored routine (every build: c and
    ## cpp; orc, arc, refc, -d:release, -d:danger, refc -d:danger,
    ## --cursorInference:off)
    var fs = @[f0, f0]
    var t = 0
    for f in fs:
      fs[1] = f1
      t = t + f(3)
    check t == 10
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 730
  test "the next slot stored, then called (was seNestedSeqUnsupported)":
    sat(v1); unsat(v1d)
  test "the current slot stored, then called":
    sat(v2); unsat(v2d)
  test "a call before and after the store":
    sat(v3); unsat(v3d)
  test "a resize before the call: declined by name":
    pinDecline(v4, declKey, seNestedSeqUnsupported)

suite "HRV-07i: passed on to a routine":
  test "the measured behaviour the model follows":
    ## c and cpp; orc, arc, refc, -d:release, -d:danger, refc -d:danger,
    ## --cursorInference:off: a by-value formal reads the caller's routines,
    ## a `var` formal's stores and adds are the caller's
    var fs = @[f0, f1]
    check pick(fs, 3) == 4 and sumAll(fs, 3) == 102 and relay(fs, 3) == 5
    var gs = @[f0]
    grow(gs)
    check gs.len == 2 and gs[0](3) == -2 and gs[1](3) == 6
    check isF1(fs, 1) and not isF1(fs, 0) and where(fs) == 1
    var hs = @[f0, f1]
    try:
      growRaise(hs)
    except ValueError:
      discard
    check hs[0](3) == -2
  test "by value, called through in the callee (was ceUnsupportedHof)":
    sat(p1); unsat(p1d)
  test "by value, iterated in the callee":
    sat(p2); unsat(p2d)
  test "by var, the callee stores and adds":
    sat(p3); unsat(p3d)
  test "passed on again, and compared in the callee":
    sat(p4); unsat(p4d)
  test "by var, a store before the callee raises":
    sat(p5); unsat(p5d)
  test "a recursive callee: declined by name":
    pinDecline(r1, declKey, ceUnsupportedHof)
  test "escaping to a global, a copy of the caller's ids (was seNestedSeqUnsupported)":
    ## `gFs = fs`: the formal's set is the caller's, a copy of ids
    sat(r2); unsat(r2d)
  test "handed to a routine the model does not read: declined by name":
    pinDecline(r3, declKey, ceUnsupportedHof)

suite "HRV-07i: an array of routines holding a local closure, named inside a closure":
  test "the measured behaviour the model follows":
    ## c and cpp; orc, arc, refc, -d:release, -d:danger: the closure reads
    ## the element's routine at the call, a lambda element its variables
    ## by reference, a `var` element the value it had at the literal
    let c = 4
    let g = proc (x: int): int = x + c
    let fs = [g, f1]
    let r = proc (i: int): int = fs[i](1)
    check r(0) == 5 and r(1) == 2
    var k = 0
    let hs = [proc (x: int): int = x + k, f2]
    proc q(i: int): int = hs[i](1)
    k = 6
    check q(0) == 7 and q(1) == -4
    var v = proc (x: int): int = x + 10
    let vs = [v, f1]
    v = f2
    let w = proc (i: int): int = vs[i](1)
    check w(0) == 11 and v(1) == -4
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 736
  test "a let closure element, named in a lambda (hrv07d d2; was seUnsupportedCompoundSortLeaf)":
    sat(a1); unsat(a1d)
  test "an inline lambda element over a var written later, named in a nested proc":
    sat(a2); unsat(a2d)
  test "three elements, the closure first (r6_lows N41-6)":
    sat(a3); unsat(a3d)
  test "a var closure element: declined by name":
    pinDecline(a4, declKey, seUnsupportedCompoundSortLeaf)

suite "HRV-07i: passed on to an openArray formal and a generic callee":
  test "the measured behaviour the model follows":
    ## c and cpp; orc, arc, refc, -d:release, -d:danger: an `openArray`
    ## formal reads the caller's routines; a generic callee's instances
    ## read the routines of the seq each is passed
    var fs = @[f0, f1]
    fs.add f2
    check pickO(fs, 2) == -2 and pickO(fs, 0) == 4
    var ks = @[f2, f1]
    check sumO(ks, 3) == 42
    var ws = @[f0, f1]
    setO(ws)
    check ws[0](3) == -2 and ws[1](3) == 6
    var gs = @[f1, f0]
    var hs = @[f2]
    check pickG(gs, 4) == 10 and pickG(gs, 2'i8) == 6 and pickG(hs, 4) == 0
    var js = @[f0, f2]
    check firstG(js, 1) == -2 and firstG(js, 0) == 4
  test "an openArray formal, indexed (was seNestedSeqUnsupported)":
    sat(o1); unsat(o1d)
  test "an openArray formal, iterated":
    sat(o2); unsat(o2d)
  test "a var openArray formal, stored":
    sat(o3); unsat(o3d)
  test "a generic callee, per instantiation":
    sat(g1); unsat(g1d)
  test "a generic callee over seq[T]":
    sat(g2); unsat(g2d)

suite "HRV-07i: a module-level seq of routines":
  test "the measured behaviour the model follows":
    ## c (orc): a `var` global written by a walked routine is not at its
    ## initialiser when the entry runs again: the second run reads the
    ## first run's store (4, then -2), so its entry value is free (S8as),
    ## never the module-level initialiser
    let a1 = gW9[0](3)
    bump9()
    let a2 = gW9[0](3)
    check a1 == 4 and a2 == -2
    gW9 = @[f0, f1]
    check gL9[1](3) == 6
  test "a let of a literal, read in the entry":
    sat(m1); unsat(m1d)
  test "a var global assigned and stored, then called through":
    sat(w1); unsat(w1d)
  test "a var global written by a by-name callee the walk enters":
    sat(w2); unsat(w2d)
  test "an element at the entry value declines on its path, by one kind":
    let r = pinFind(w3, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status notin {sxSat, sxUnsat}
    check r.errors.len > 0
    # the read of the entry value carries its taint (feGlobalHavoc); the
    # one decline is the call's
    var unknown = false
    for e in r.errors:
      check e.kind in {ceClosureUnknownCallee, feGlobalHavoc}
      if e.kind == ceClosureUnknownCallee: unknown = true
    check unknown
  test "a shape outside the model (a copy of the global) declines by one kind":
    ## was four at once (feGlobalReadUnmodelled, seNestedSeqUnsupported,
    ## ceUnsupportedHof, ceClosureUnknownCallee)
    let r = pinFind(w4, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status notin {sxSat, sxUnsat}
    var kinds: set[SymexErrorKind]
    for e in r.errors:
      if taintsRun(e): kinds.incl e.kind
    check kinds == {seNestedSeqUnsupported}
    pinDecline(w4, declKey, seNestedSeqUnsupported, needle = "`gD9`")
  test "a global the scan admits but code outside the walk reads declines":
    check native(w5(1)) == "hit"
    pinDecline(w5, declKey, feGlobalRouteUnproved,
               needle = "not read-closed")
  test "a global the scan admits, its opaque reader off the target's path":
    ## mutation (guard off): trusted sat
    check native(w6(1)) == "hit"
    pinDecline(w6, declKey, feGlobalRouteUnproved,
               needle = "not read-closed")

suite "HRV-07i: a module-level seq of routines passed on":
  test "the measured behaviour the model follows":
    ## c (orc): the callee reads the global's routines through a by-value
    ## `seq`, an `openArray`, and a `var seq` formal whose stores and adds
    ## are the global's; a `let` global's literal is the callee's
    gF9 = @[f0, f1]
    gF9[1] = f2
    check pickV9(gF9, 1) == -2 and pickV9(gF9, 0) == 4
    gG9 = @[f0, f1]
    gG9.add f2
    check pickO(gG9, 2) == -2 and pickO(gG9, 1) == 6
    gH9 = @[f0]
    grow(gH9)
    check gH9.len == 2 and gH9[0](3) == -2 and gH9[1](3) == 6
    check pickV9(gK9, 1) == -2 and pickO(gK9, 0) == 6
    var fs = @[f0, f1]
    keep(fs)
    check gFs.len == 2 and gFs[0](3) == 4 and gFs[1](3) == 6
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 736
  test "a var global by value (was seNestedSeqUnsupported)":
    sat(q1); unsat(q1d)
  test "a var global to an openArray formal":
    sat(q2); unsat(q2d)
  test "a var global to a var seq formal":
    sat(q3); unsat(q3d)
  test "a let global by value":
    sat(q4); unsat(q4d)
  test "a let global to an openArray formal":
    sat(q5); unsat(q5d)
  test "a var global by value to a callee that stores into it: declined":
    ## native: the formal reads the callee's store (`f2`), not a copy
    gN9 = @[f0, f1]
    check pokeRead9(gN9, 3) == -2
    pinDecline(q6, declKey, feUnsupportedOp, needle = "`gN9`")
