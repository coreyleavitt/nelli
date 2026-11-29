## RFC-0016 PRC-HEAPA part 1 (PRC-15, PRC-17, PRC-18). A raw-heap allocation
## of a typed pointer is `new`'s cell: `create(T)` and
## `cast[ptr T](alloc0(sizeof(T)))` are zeroed memory of exactly the pointee
## (`heapAllocShape`, lowered by `mkNewT`), `dealloc(p)` of such a pointer is
## nothing while no later statement can reach the cell. `createU`, `alloc`, a
## size other than the pointee's, `create(T, n)` and a use after `dealloc`
## decline by name. A `case` object in a heap cell reached through a global
## reads and writes through the same variant model as a value. Every shape
## goes through `symexFind`, pinned against the compiled program.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  K = enum ka, kb
  V = object
    case k: K
    of ka: x: int
    of kb: y: int
  J = enum ja, jb
  M = object
    case k: K
    of ka: x: int
    of kb: y: int
    case j: J
    of ja: p: int
    of jb: q: int
  P = object
    a, b: int

var gv: ref V
var gp: ptr V
var gm: ref M
var gEntry: ref V
var gEntryP: ref P

# -- PRC-15: a case object in a heap cell reached through a global --
proc g1(a: int) =
  gv = new(V)
  gv[] = V(k: ka, x: a)
  if gv.x == 3: symexTarget("hit")
proc g2(a: int) =
  gv = new(V)
  gv[] = V(k: ka, x: a)
  if gv.y == 3: symexTarget("hit")
proc g3(a: int) =
  var v = V(k: kb, y: a)
  gp = addr v
  if gp.y == 3: symexTarget("hit")
proc g4(a: int) =
  gv = new(V)
  gv.x = a
  if gv.x == 3: symexTarget("hit")
proc g5(a: int) =
  gv = new(V)
  gv.y = a
  if a == 3: symexTarget("hit")
proc g6(a: int) =
  gp = create(V)
  gp.x = a
  if gp.x == 3 and gp.k == ka: symexTarget("hit")
proc g7(a: int) =
  gp = create(V)
  gp.y = a
  if a == 3: symexTarget("hit")

proc g8(a: int) =
  gm = new(M)
  gm.x = a
  gm.p = a
  if gm.x == 3 and gm.p == 3: symexTarget("hit")
proc g9(a: int) =
  gm = new(M)
  gm.x = a
  if gm.y == 3: symexTarget("hit")
# the entry value of a global that reaches a heap cell: no model, any pointee
proc e1(a: int) =
  if not gEntry.isNil and gEntry.k == ka and gEntry.x == 3: symexTarget("hit")
proc e2(a: int) =
  if not gEntryP.isNil and gEntryP.a == 3: symexTarget("hit")

# -- PRC-17: alloc0 behind a cast --
proc a1(a: int) =
  let p = cast[ptr P](alloc0(sizeof(P)))
  if p.a == 0 and p.b == 0 and a == 3: symexTarget("hit")
  dealloc(p)
proc a2(a: int) =
  let p = cast[ptr P](alloc0(sizeof(P)))
  p.a = a
  if p.a == 3 and p.b == 0: symexTarget("hit")
  dealloc(p)
proc a3(a: int) =
  let p = cast[ptr P](alloc0(sizeof(P)))
  if p.a != 0 and a == 3: symexTarget("hit")
  dealloc(p)
proc a4(a: int) =
  var p: ptr P
  p = cast[ptr P](alloc0(sizeof(P)))
  p.b = a
  if p.b == 3: symexTarget("hit")
  dealloc(p)
proc a5(a: int) =
  let p = cast[ptr P](alloc(sizeof(P)))
  if p.a == 0 and a == 3: symexTarget("hit")
  dealloc(p)
proc a6(a: int) =
  let p = cast[ptr P](alloc0(2 * sizeof(P)))
  if p.a == 0 and a == 3: symexTarget("hit")
  dealloc(p)
proc a7(a: int) =
  let p = cast[ptr int](alloc0(sizeof(P)))
  if p[] == 0 and a == 3: symexTarget("hit")
  dealloc(p)

# -- PRC-18: create --
proc c1(a: int) =
  let p = create(P)
  if p.a == 0 and a == 3: symexTarget("hit")
  dealloc(p)
proc c2(a: int) =
  let p = create(P)
  p.b = a
  if p.b == 3 and p.a == 0: symexTarget("hit")
  dealloc(p)
proc c3(a: int) =
  let p = createU(P)
  if p.a == 0 and a == 3: symexTarget("hit")
  dealloc(p)
proc c4(a: int) =
  let p = create(int)
  p[] = a
  if p[] == 3: symexTarget("hit")
  dealloc(p)
proc c5(a: int) =
  let p = create(int)
  if p[] != 0 and a == 3: symexTarget("hit")
  dealloc(p)
proc c6(a: int) =
  let p = create(P, 2)
  if a == 3: symexTarget("hit")
  dealloc(p)

# -- dealloc and what follows it --
proc u1(a: int) =
  let p = create(P)
  p.a = a
  dealloc(p)
  if p.a == 3: symexTarget("hit")
proc u2(a: int) =
  let p = create(P)
  dealloc(p)
  dealloc(p)
  if a == 3: symexTarget("hit")
proc u3(a: int) =
  let p = create(P)
  for i in 0 ..< 2:
    p.a = a
    dealloc(p)
  if a == 3: symexTarget("hit")
proc u4(a: int) =
  for i in 0 ..< 2:
    let p = create(P)
    p.a = a
    if p.a == 3: symexTarget("hit")
    dealloc(p)

# -- PRC-HEAPA-1b: a freed cell with another name --
type
  Holder = object
    h: ptr P
  Node = ref object
    q: ptr P

var gAlias: ptr P
var gSeq: seq[ptr P]

proc keep(q: ptr P) = gAlias = q
proc peek(q: ptr P): int = q.a
proc grab(p: ptr P): ptr P = p
proc fill(q: var ptr P) = q = nil

proc b1(a: int) =
  let p = create(P)
  p.a = a
  let q = p
  dealloc(p)
  if q.a == 3: symexTarget("hit")
proc b2(a: int) =
  let p = create(P)
  p.a = a
  var h: Holder
  h.h = p
  dealloc(p)
  if h.h.a == 3: symexTarget("hit")
proc b3(a: int) =
  let p = create(P)
  p.a = a
  var s = @[p]
  dealloc(p)
  if s[0].a == 3: symexTarget("hit")
proc b4(a: int) =
  let p = create(P)
  p.a = a
  gAlias = p
  dealloc(p)
  if gAlias.a == 3: symexTarget("hit")
proc b5(a: int) =
  let p = create(P)
  p.a = a
  keep(p)
  dealloc(p)
  if gAlias.a == 3: symexTarget("hit")
proc b6r(a: int): ptr P =
  result = create(P)
  result.a = a
  dealloc(result)
proc b6(a: int) =
  if b6r(a).a == 3: symexTarget("hit")
proc b7(a: int) =
  let p = create(P)
  p.a = a
  let f = proc (): int = p.a
  dealloc(p)
  if f() == 3: symexTarget("hit")
proc b8(a: int) =
  let p = create(P)
  p.a = a
  let q = grab(p)
  dealloc(p)
  if q.a == 3: symexTarget("hit")
proc b9(a: int) =
  var p = create(P)
  p.a = a
  let q = addr p.a
  dealloc(p)
  if q[] == 3: symexTarget("hit")
proc b10(a: int) =
  var p = create(P)
  p.a = a
  let q = p
  p = create(P)
  dealloc(q)
  if a == 3: symexTarget("hit")
proc b11(a: int) =
  let p = create(P)
  p.a = a
  let n = Node(q: p)
  dealloc(p)
  if n.q.a == 3: symexTarget("hit")
proc b12(a: int) =
  var p = create(P)
  p = create(P)
  p.a = a
  dealloc(p)
  if a == 3: symexTarget("hit")
proc b14(a: int) =
  gp = create(V)
  gp.x = a
  dealloc(gp)
  if a == 3: symexTarget("hit")
proc b13p(p: ptr P) =
  dealloc(p)
proc b13(a: int) =
  let p = create(P)
  p.a = a
  b13p(p)
  if p.a == 3: symexTarget("hit")
proc k1(a: int) =
  let p = create(P)
  p.a = a
  p.b = p.a + 1
  if p.isNil: symexTarget("hit")
  if p != nil and p.b == 4: symexTarget("hit")
  dealloc(p)
proc k2(a: int) =
  let p = create(int)
  p[] = a
  if p[] == 3: symexTarget("hit")
  dealloc(p)
proc k3(a: int) =
  let p = create(P)
  p.a = a
  let v = p[]
  dealloc(p)
  if v.a == 3: symexTarget("hit")

let ptrCell = cellKey(axTypeClass, "ptr")
let objCell = cellKey(axTypeClass, "object")
let createCell = cellKey(faCallShape, "lifetime/create")
let idom = sampled([0, 1, 3, 4])

suite "PRC-HEAPA part 1: a typed raw-heap allocation is a zeroed cell":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 535
  test "PRC-15: a case object in a heap cell reached through a global":
    check pinExact(g1, objCell, domain = idom).status == sxSat
    check pinExact(g2, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(g3, objCell, domain = idom).status == sxSat
    check pinExact(g4, objCell, domain = idom).status == sxSat
    check pinExact(g5, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(g6, objCell, domain = idom).status == sxSat
    check pinExact(g7, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
    check pinExact(g8, objCell, domain = idom).status == sxSat
    check pinExact(g9, objCell, target = tRaisedExn("FieldDefect"), domain = idom).status == sxRaised
  test "a hit through the entry value of a global reaching a heap cell is exact":
    ## PRC-15b modelled the entry value (`feGlobalHavoc`); PRC-15c has the
    ## witness set the global, so the replay and the native judge reach the
    ## hit (`tsymex_0016_prc15c_globalentry`).
    for r in [pinFind(e1, tLabel("hit"), pinSettingsConst),
              pinFind(e2, tLabel("hit"), pinSettingsConst)]:
      check r.status == sxSat
      check r.trusted
  test "PRC-17: alloc0 behind a cast is zeroed":
    check pinExact(a1, ptrCell, domain = idom).status == sxSat
    check pinExact(a2, ptrCell, domain = idom).status == sxSat
    check pinExact(a3, ptrCell, domain = idom).status == sxUnsat
    check pinExact(a4, ptrCell, domain = idom).status == sxSat
  test "PRC-17: uninitialised or mis-sized memory declines by name":
    pinDecline(a5, ptrCell, feUnsupportedOp, needle = "uninitialised")
    pinDecline(a6, ptrCell, feUnsupportedOp, needle = "size")
    pinDecline(a7, ptrCell, feUnsupportedOp, needle = "size")
  test "PRC-18: create is zeroed":
    check pinExact(c1, createCell, domain = idom).status == sxSat
    check pinExact(c2, createCell, domain = idom).status == sxSat
    check pinExact(c4, createCell, domain = idom).status == sxSat
    check pinExact(c5, createCell, domain = idom).status == sxUnsat
  test "PRC-18: createU and a count declines by name":
    pinDecline(c3, createCell, feUnsupportedOp, needle = "createU")
    pinDecline(c6, createCell, feUnsupportedOp, needle = "create(T, n)")
  test "a use after dealloc declines by name":
    pinDecline(u1, createCell, feUnsupportedOp, needle = "use-after-free")
    pinDecline(u2, createCell, feUnsupportedOp, needle = "use-after-free")
    pinDecline(u3, createCell, feUnsupportedOp, needle = "use-after-free")
  test "a cell made and freed inside a loop is exact":
    check pinExact(u4, createCell, domain = idom).status == sxSat

suite "PRC-HEAPA-1b: a freed cell with another name declines":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 538
  test "an alias, a store, an argument, a return or a capture declines":
    pinDecline(b1, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b2, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b3, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b4, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b5, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b6, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b7, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b8, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b9, createCell, heUnsafeCast)  # `addr` is declined before the free
    pinDecline(b10, createCell, feUnsupportedOp, needle = "another name")
    pinDecline(b11, createCell, feUnsupportedOp, needle = "another name")
  test "a parameter pointer freed in a callee declines":
    pinDecline(b13, createCell, feUnsupportedOp, needle = "another name")
  test "a global pointer freed declines: any routine may name it":
    pinDecline(b14, createCell, feUnsupportedOp, needle = "another name")
  test "a reassigned pointer declines":
    pinDecline(b12, createCell, feUnsupportedOp, needle = "another name")
  test "field access, a nil test and a copy of the pointee stay exact":
    check pinExact(k1, createCell, domain = idom).status == sxSat
    check pinExact(k2, createCell, domain = idom).status == sxSat
    check pinExact(k3, createCell, domain = idom).status == sxSat
