## RFC-0016 PRC-VIEWS part 1 (PRC-14, PRC-13, PRC-11). A pointer view of a
## field (`let p = addr o.xs`) reads and writes the field; a proc value held
## under a named proc type (`type Cl = proc (x: int): int`) is the routine or
## closure it was built from or nil, so `f != nil`, `f == nil` and `f.isNil`
## decide; `len` of an element of a nested seq is the inner length, with the
## `IndexDefect` on the outer index. Every shape goes through `symexFind`,
## pinned against the compiled program.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  O = object
    xs: seq[int]
    n: int
  OR = ref object
    xs: seq[int]
    n: int
  Fn = proc (x: int): int {.nimcall.}
  Cl = proc (x: int): int

proc inc1(x: int): int = x + 1
proc dbl(x: int): int = x * 2

# -- PRC-14: a pointer view of a field --
proc a1(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  if p[].len == 3 and a == 3: symexTarget("hit")
proc a2(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  p[].add(a)
  if o.xs.len == 4 and o.xs[3] == 3: symexTarget("hit")
proc a3(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  p[][1] = a
  if o.xs[1] == 3: symexTarget("hit")
proc a5(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.n
  p[] = a + 1
  if o.n == 4: symexTarget("hit")
proc a6(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  o.xs = @[a]
  if p[][0] == 3: symexTarget("hit")
proc a7(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  let q = addr o.n
  q[] = 5
  p[][0] = a
  if o.xs[0] == 3 and o.n == 5: symexTarget("hit")
proc a8(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  var o2 = o
  p[][0] = a
  if o2.xs[0] == 3: symexTarget("hit")
proc a9(a: int) =
  var o = O(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  p[][5] = a
  if a == 3: symexTarget("hit")
# a field of a `ref` object
proc r1(a: int) =
  let o = OR(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  p[][0] = a
  if o.xs[0] == 3: symexTarget("hit")
proc r2(a: int) =
  let o = OR(xs: @[1, 2, 3], n: a)
  let p = addr o.n
  p[] = a
  if o.n == 3: symexTarget("hit")
proc r3(a: int) =
  let o = OR(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  if p[].len == 3 and a == 3: symexTarget("hit")
proc r4(a: int) =
  let o = OR(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  p[].add(a)
  if o.xs.len == 4 and o.xs[3] == 3: symexTarget("hit")
proc r5(a: int) =
  let o = OR(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  o.xs = @[a]
  if p[][0] == 3: symexTarget("hit")

# a `var` ref may be re-pointed while the view lives: declined by name
proc r6(a: int) =
  var o = OR(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  p[][0] = a
  if o.xs[0] == 3: symexTarget("hit")
proc r7(a: int) =
  var o = OR(xs: @[1, 2, 3], n: a)
  let p = addr o.xs
  o = OR(xs: @[7], n: 0)
  p[][0] = a
  if o.xs[0] == 3: symexTarget("hit")

# -- PRC-13: a proc value against nil --
proc d1(a: int) =
  let f: Cl = if a > 0: inc1 else: nil
  if f != nil and a == 3: symexTarget("hit")
proc d2(a: int) =
  let f: Cl = inc1
  if f != nil and a == 3: symexTarget("hit")
proc d3(a: int) =
  let f: Cl = if a > 0: inc1 else: dbl
  if f == nil: symexTarget("hit")
proc d4(a: int) =
  var f: Cl
  if f == nil and a == 3: symexTarget("hit")
proc d5(a: int) =
  var f: Cl
  if a == 3: f = inc1
  if f.isNil: symexTarget("hit")
proc d6(a: int) =
  var f: Cl
  if a == 3: f = inc1
  if not f.isNil and a == 3: symexTarget("hit")
proc d7(a: int) =
  let f: Cl = proc (x: int): int = x + a
  if f == nil: symexTarget("hit")
proc d8(a: int) =
  let f: Cl = if a > 0: inc1 else: nil
  if f == nil: symexTarget("hit")
proc d9(a: int) =
  let f: Fn = if a > 0: inc1 else: nil
  if f != nil and a == 3: symexTarget("hit")
proc d10(a: int) =
  var f: Fn
  if a == 3: f = inc1
  if f.isNil: symexTarget("hit")
# a call through a proc variable bound to a named routine: PRC-13b, decided
# since walker 551 (`tsymex_0016_prc_call4`)
proc k1(a: int) =
  let f: Cl = if a > 0: inc1 else: nil
  if f != nil and f(a) == 4: symexTarget("hit")
proc k2(a: int) =
  let f: Cl = if a > 0: inc1 else: nil
  if f(a) == 4: symexTarget("hit")
proc d12(f: Cl; a: int) =
  if f != nil and a == 3: symexTarget("hit")

# -- PRC-11: len of an element of a nested seq --
proc c1(a: int) =
  let s = @[@[1, 2], @[a]]
  if s[1].len == 1 and a == 3: symexTarget("hit")
proc c2(a: int) =
  var s = @[@[1, 2], @[a]]
  s[0].add(a)
  if s[0].len == 3 and s[0][2] == 3: symexTarget("hit")
proc c3(a: int, i: int) =
  let s = @[@[1, 2], @[a]]
  if s[i].len == 1 and a == 3: symexTarget("hit")
proc c4(a: int) =
  let s = @[@[1, 2], @[a]]
  if s[2].len == 1: symexTarget("hit")
type H = ref object
  g: seq[seq[int]]
proc c5(a: int) =
  let h = H(g: @[@[1], @[a, a]])
  if h.g[1].len == 2 and a == 3: symexTarget("hit")
proc c6(s: seq[seq[int]]) =
  if s.len > 1 and s[1].len == 2: symexTarget("hit")
proc c6b(s: seq[seq[int]]) =
  if s[1].len == 2: symexTarget("hit")
proc mk(a: int): seq[seq[int]] = @[@[a], @[a, a]]
proc c7(a: int) =
  if mk(a)[1].len == 2 and a == 3: symexTarget("hit")
proc c8(a: int) =
  var s = newSeq[seq[int]](2)
  s[1].setLen(3)
  if s[1].len == 3 and s[0].len == 0 and a == 3: symexTarget("hit")
proc c9(a: int) =
  var s = @[@[1, 2], @[a]]
  s[1].add(a)
  s.add(@[a])
  if s[2].len == 1 and s[1].len == 2 and a == 3: symexTarget("hit")

let ptrCell = cellKey(axTypeClass, "ptr")
let procCell = cellKey(axTypeClass, "proc")
let nestRead = cellKey(axConstruct, "seq/nested/read")
let idom = sampled([0, 1, 3, 4])

suite "PRC-VIEWS part 1":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 540
  test "PRC-14: a pointer view of a field of a value":
    check pinExact(a1, ptrCell, domain = idom).status == sxSat
    check pinExact(a2, ptrCell, domain = idom).status == sxSat
    check pinExact(a3, ptrCell, domain = idom).status == sxSat
    check pinExact(a5, ptrCell, domain = idom).status == sxSat
    check pinExact(a6, ptrCell, domain = idom).status == sxSat
    check pinExact(a7, ptrCell, domain = idom).status == sxSat
    check pinExact(a8, ptrCell, domain = idom).status == sxUnsat
    check pinExact(a9, ptrCell, target = tRaisedExn("IndexDefect"),
                   domain = idom).status == sxRaised
  test "PRC-14: a pointer view of a field of a ref object":
    check pinExact(r1, ptrCell, domain = idom).status == sxSat
    check pinExact(r2, ptrCell, domain = idom).status == sxSat
    check pinExact(r3, ptrCell, domain = idom).status == sxSat
    check pinExact(r4, ptrCell, domain = idom).status == sxSat
    check pinExact(r5, ptrCell, domain = idom).status == sxSat
  test "PRC-14: a pointer view under a re-pointable ref declines by name":
    pinDecline(r6, ptrCell, heUnsafeCast)
    pinDecline(r7, ptrCell, heUnsafeCast)
  test "PRC-13: a proc value against nil":
    check pinExact(d1, procCell, domain = idom).status == sxSat
    check pinExact(d2, procCell, domain = idom).status == sxSat
    check pinExact(d3, procCell, domain = idom).status == sxUnsat
    check pinExact(d4, procCell, domain = idom).status == sxSat
    check pinExact(d5, procCell, domain = idom).status == sxSat
    check pinExact(d6, procCell, domain = idom).status == sxSat
    check pinExact(d7, procCell, domain = idom).status == sxUnsat
    check pinExact(d8, procCell, domain = idom).status == sxSat
    check pinExact(d9, procCell, domain = idom).status == sxSat
    check pinExact(d10, procCell, domain = idom).status == sxSat
  test "PRC-13: a proc-typed parameter declines; a call through a variable decides":
    pinDecline(d12, procCell, ceUnsupportedHof)
    check pinExact(k1, procCell, domain = idom).status == sxSat
    check pinExact(k2, procCell, domain = idom).status == sxSat
  test "PRC-11: len of a nested seq's element":
    check pinExact(c1, nestRead, domain = idom).status == sxSat
    check pinExact(c2, nestRead, domain = idom).status == sxSat
    check pinExact(c3, nestRead, domain = idom).status == sxSat
    check pinExact(c4, nestRead, target = tRaisedExn("IndexDefect"),
                   domain = idom).status == sxRaised
    check pinExact(c5, nestRead, domain = idom).status == sxSat
    check pinExact(c7, nestRead, domain = idom).status == sxSat
    check pinExact(c8, nestRead, domain = idom).status == sxSat
    check pinExact(c9, nestRead, domain = idom).status == sxSat
    check pinFind(c6, tLabel("hit")).status == sxSat
    check pinFind(c6b, tLabel("hit")).status == sxSat
