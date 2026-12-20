## Shared shapes of the RFC-0016 PRC-39 cursor suites
## (`tsymex_0016_prc39_cursor_alias`, `_moves`, `_paths`): the types,
## routines and crash forms the three suites pin. Included, not imported,
## so each suite's pins read the routines at their own positions.
## Not a suite: it is registered nowhere and runs on its own in no leg.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers


let cur = cellKey(axPragma, "local/cursor")

template guardK(): untyped {.dirty.} =
  if k > 100 or k < -100 or k == 9 or k == 7: return

type
  Mix = object
    n: int
    s: seq[int]
  RR = ref object
    x: int
  RM = ref object
    s: seq[int]
  HolderR = object
    r: RR
    n: int
  Outer2 = object
    m: Mix
    t: int
  Pod = object
    a, b: int
  # RFC-0016 PRC-55b: aggregates holding managed memory
  NestM = object
    a: int
    m: Mix
  ArrM = object
    t: int
    q: array[2, seq[int]]
  StrM = object
    n: int
    name: string
  StrM2 = object
    n: int
    a, b: string
  UnkM = object
    s: seq[int]
    p: cstring
  PodNest = object
    p: Pod
    arr: array[2, int]
    ok: bool

  # RFC-0016 PRC-55c: scalar-only types with a user lifecycle hook
  HookCopy = object
    a: int
  HookDestroy = object
    a: int
  HookBump = object
    a: int
  HookHolder = object
    h: HookCopy
    n: int

proc `=copy`(d: var HookCopy; s: HookCopy) =
  d.a = s.a

proc `=copy`(d: var HookBump; s: HookBump) =
  d.a = s.a + 1

var gdestroyed = 0
var gcopies, gdestroys = 0
type
  Cnt = object
    a: int
  GenH[T] = object
    v: T
proc `=copy`(d: var Cnt; s: Cnt) =
  inc gcopies
  d.a = s.a
proc `=destroy`(x: Cnt) =
  inc gdestroys
proc `=copy`[T](d: var GenH[T]; s: GenH[T]) =
  d.v = s.v
proc `=destroy`[T](x: GenH[T]) =
  discard
proc `=destroy`(x: HookDestroy) =
  inc gdestroyed

var gs: seq[int]
var gstr: string
var gr: RR
var gp: ptr seq[int]

proc wg() = gs[0] = 9
proc wgGrow() = gs.add 1
proc wgWhole() = gs = @[7]
var gpod: Pod
proc wpod() = gpod.a = 9

# ---- exact: a seq -----------------------------------------------------------
proc lSeqSrc(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  s[0] = 9
  if c[0] == 9: symexTarget("hit")
proc lSeqSrcOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  s[0] = 9
  if c[0] == k: symexTarget("hit")
proc lSeqThrough(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  c[1] = 9
  if s[1] == 9: symexTarget("hit")
proc lSeqThroughOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  c[1] = 9
  if s[1] == k: symexTarget("hit")
proc gSeqSrc(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  gs[0] = 9
  if c[0] == 9: symexTarget("hit")
proc gSeqSrcOld(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  gs[0] = 9
  if c[0] == k: symexTarget("hit")
proc gSeqCallee(k: int) =
  ## a callee stores an element of the global the cursor aliases
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wg()
  if c[0] == 9: symexTarget("hit")
proc gSeqCalleeOld(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wg()
  if c[0] == k: symexTarget("hit")
proc lLetCursor(k: int) =
  guardK()
  var s = @[k]
  let c {.cursor.} = s
  s[0] = 9
  if c[0] == 9: symexTarget("hit")
proc lLetCursorOld(k: int) =
  guardK()
  var s = @[k]
  let c {.cursor.} = s
  s[0] = 9
  if c[0] == k: symexTarget("hit")
proc lSeqLen(k: int) =
  ## the cursor reads the source's length at each use
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  if c.len == 2 and c[1] == k: symexTarget("hit")
proc lSeqLenOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  if c.len == 3: symexTarget("hit")

# ---- a string (PRC-54): an alias on a heap payload, a copy on a literal's -----
# A string built at run time owns its payload: the cursor is one string under
# two names. A literal-backed one is copied at the first write through either
# name (`prepareMutation`), so the cursor holds the literal's bytes.
proc dStrSrc(k: int) =
  ## a write through the source shows in the cursor (heap payload)
  guardK()
  var s = "ab" & $k
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'J': symexTarget("hit")
proc dStrSrcOld(k: int) =
  guardK()
  var s = "ab" & $k
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'a': symexTarget("hit")
proc dStrThrough(k: int) =
  ## a write through the cursor shows in the source (heap payload)
  guardK()
  var s = "ab" & $k
  var c {.cursor.} = s
  c[1] = 'Z'
  if s[1] == 'Z': symexTarget("hit")
proc dStrThroughOld(k: int) =
  guardK()
  var s = "ab" & $k
  var c {.cursor.} = s
  c[1] = 'Z'
  if s[1] == 'b': symexTarget("hit")
proc dStrLit(k: int) =
  ## a write through the source leaves the cursor on the literal
  guardK()
  var s = "hello"
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'h' and k == 3: symexTarget("hit")
proc dStrLitOld(k: int) =
  guardK()
  var s = "hello"
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'J' and k == 3: symexTarget("hit")
proc dStrLitThrough(k: int) =
  ## a write through the cursor leaves the source on the literal
  guardK()
  var s = "hello"
  var c {.cursor.} = s
  c[0] = 'J'
  if s[0] == 'h' and c[0] == 'J' and k == 3: symexTarget("hit")
proc dStrLitThroughOld(k: int) =
  guardK()
  var s = "hello"
  var c {.cursor.} = s
  c[0] = 'J'
  if s[0] == 'J' and k == 3: symexTarget("hit")
proc dStrLitBoth(k: int) =
  ## each name copies at its own first write
  guardK()
  var s = "hello"
  var c {.cursor.} = s
  s[0] = 'J'
  c[1] = 'X'
  if s == "Jello" and c == "hXllo" and k == 3: symexTarget("hit")
proc dStrLitBothOld(k: int) =
  guardK()
  var s = "hello"
  var c {.cursor.} = s
  s[0] = 'J'
  c[1] = 'X'
  if s == "JXllo" and k == 3: symexTarget("hit")
proc dStrGlobal(k: int) =
  guardK()
  gstr = "ab" & $k
  var c {.cursor.} = gstr
  gstr[0] = 'J'
  if c[0] == 'J': symexTarget("hit")
proc dStrGlobalOld(k: int) =
  guardK()
  gstr = "ab" & $k
  var c {.cursor.} = gstr
  gstr[0] = 'J'
  if c[0] == 'a': symexTarget("hit")
proc dStrPath(k: int) =
  ## the provenance depends on the path: owned above 50, a literal below
  guardK()
  var s = "hello"
  if k > 50: s = "ab" & $k
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'J': symexTarget("hit")
proc dStrPathLit(k: int) =
  guardK()
  var s = "hello"
  if k > 50: s = "ab" & $k
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'h': symexTarget("hit")
proc dStrPathAliasLow(k: int) =
  ## a refuting twin: the alias cannot hold on the literal's path
  guardK()
  var s = "hello"
  if k > 50: s = "ab" & $k
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'J' and k <= 50: symexTarget("hit")
proc dStrPathCopyHigh(k: int) =
  guardK()
  var s = "hello"
  if k > 50: s = "ab" & $k
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'h' and k > 50: symexTarget("hit")
proc mkStr(k: int): string =
  if k > 0: "pos" else: "neg" & $k
proc dStrUnknown(k: int) =
  ## a call's result, a literal above zero and a built string below: the
  ## provenance is a term over the paths, and each path takes its own model
  guardK()
  var s = mkStr(k)
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'J': symexTarget("hit")
proc dStrAppend(k: int) =
  ## an append reallocates the owned payload: natively the cursor then reads
  ## the freed buffer (PRC-57)
  guardK()
  var s = "ab" & $k
  var c {.cursor.} = s
  s.add "0123456789012345678901234567890123456789"
  if c[0] == 'a': symexTarget("hit")
proc dStrCursorAppend(k: int) =
  guardK()
  var s = "ab" & $k
  var c {.cursor.} = s
  c.add 'x'
  if s.len == 3: symexTarget("hit")

# ---- exact: a ref -----------------------------------------------------------
proc lRefSrc(k: int) =
  guardK()
  var r = RR(x: k)
  var c {.cursor.} = r
  r.x = 9
  if c.x == 9: symexTarget("hit")
proc lRefSrcOld(k: int) =
  guardK()
  var r = RR(x: k)
  var c {.cursor.} = r
  r.x = 9
  if c.x == k: symexTarget("hit")
proc lRefThrough(k: int) =
  guardK()
  var r = RR(x: k)
  var c {.cursor.} = r
  c.x = 9
  if r.x == 9: symexTarget("hit")
proc lRefThroughOld(k: int) =
  guardK()
  var r = RR(x: k)
  var c {.cursor.} = r
  c.x = 9
  if r.x == k: symexTarget("hit")

# ---- exact: a cursor of a cursor, in a loop, unused, a scalar ----------------
proc lCursorOfCursor(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  var d {.cursor.} = c
  s[0] = 9
  d[1] = 8
  if d[0] == 9 and s[1] == 8: symexTarget("hit")
proc lCursorOfCursorOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  var d {.cursor.} = c
  s[0] = 9
  d[1] = 8
  if d[0] == k or s[1] == k: symexTarget("hit")
proc lCursorLoop(k: int) =
  guardK()
  var s = @[k, k, k]
  var tot = 0
  for i in 0 .. 2:
    var c {.cursor.} = s
    s[i] = 9
    tot += c[i]
  if tot == 27: symexTarget("hit")
proc lCursorLoopOld(k: int) =
  guardK()
  var s = @[k, k, k]
  var tot = 0
  for i in 0 .. 2:
    var c {.cursor.} = s
    s[i] = 9
    tot += c[i]
  if tot == 3 * k and k != 9: symexTarget("hit")
proc lUnused(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  s[0] = 9
  if s[0] == 9: symexTarget("hit")
proc lScalar(k: int) =
  ## no destructor: `{.cursor.}` is a plain copy
  guardK()
  var x = k
  var c {.cursor.} = x
  x = 9
  if c == k: symexTarget("hit")
proc lScalarOld(k: int) =
  guardK()
  var x = k
  var c {.cursor.} = x
  x = 9
  if c == 9: symexTarget("hit")

# ---- PRC-55a: an aggregate with no managed leaf is a plain copy ---------------
# A `Pod`, a tuple or an array of scalars has no destructor, so `{.cursor.}`
# changes nothing about its copy (probed natively on c and cpp, orc): the
# cursor is a snapshot, a write to either name stays in that name.
proc lPodSrc(k: int) =
  ## a write to the source does not reach the cursor
  guardK()
  var o = Pod(a: k, b: k)
  var c {.cursor.} = o
  o.a = 9
  if c.a == k and o.a == 9: symexTarget("hit")
proc lPodSrcOld(k: int) =
  guardK()
  var o = Pod(a: k, b: k)
  var c {.cursor.} = o
  o.a = 9
  if c.a == 9: symexTarget("hit")
proc lPodThrough(k: int) =
  ## a write through the cursor does not reach the source
  guardK()
  var o = Pod(a: k, b: k)
  var c {.cursor.} = o
  c.b = 7
  if o.b == k and c.b == 7: symexTarget("hit")
proc lPodThroughOld(k: int) =
  guardK()
  var o = Pod(a: k, b: k)
  var c {.cursor.} = o
  c.b = 7
  if o.b == 7: symexTarget("hit")
proc lArrSrc(k: int) =
  guardK()
  var a = [k, k, k]
  var c {.cursor.} = a
  a[1] = 9
  if c[1] == k and a[1] == 9: symexTarget("hit")
proc lArrSrcOld(k: int) =
  guardK()
  var a = [k, k, k]
  var c {.cursor.} = a
  a[1] = 9
  if c[1] == 9: symexTarget("hit")
proc lArrThrough(k: int) =
  guardK()
  var a = [k, k, k]
  var c {.cursor.} = a
  c[2] = 7
  if a[2] == k and c[2] == 7: symexTarget("hit")
proc lArrThroughOld(k: int) =
  guardK()
  var a = [k, k, k]
  var c {.cursor.} = a
  c[2] = 7
  if a[2] == 7: symexTarget("hit")
proc lTupSrc(k: int) =
  guardK()
  var t = (k, k + 1)
  var c {.cursor.} = t
  t[0] = 9
  if c[0] == k and c[1] == k + 1 and t[0] == 9: symexTarget("hit")
proc lTupSrcOld(k: int) =
  guardK()
  var t = (k, k + 1)
  var c {.cursor.} = t
  t[0] = 9
  if c[0] == 9: symexTarget("hit")
proc lPodNest(k: int) =
  ## a nested object and an array field are copied with the rest
  guardK()
  var o = PodNest(p: Pod(a: k, b: k), arr: [k, k], ok: true)
  var c {.cursor.} = o
  o.p.a = 9
  o.arr[1] = 8
  o.ok = false
  if c.p.a == k and c.arr[1] == k and c.ok: symexTarget("hit")
proc lPodNestOld(k: int) =
  guardK()
  var o = PodNest(p: Pod(a: k, b: k), arr: [k, k], ok: true)
  var c {.cursor.} = o
  o.p.a = 9
  o.arr[1] = 8
  if c.p.a == 9 or c.arr[1] == 8: symexTarget("hit")
proc lPodLet(k: int) =
  guardK()
  var o = Pod(a: k, b: k)
  let c {.cursor.} = o
  o.b = 9
  if c.b == k: symexTarget("hit")
proc lPodLetOld(k: int) =
  guardK()
  var o = Pod(a: k, b: k)
  let c {.cursor.} = o
  o.b = 9
  if c.b == 9: symexTarget("hit")
proc lPodGlobal(k: int) =
  ## a callee writes the global source; the cursor kept the old bytes
  guardK()
  gpod = Pod(a: k, b: k)
  var c {.cursor.} = gpod
  wpod()
  if c.a == k and gpod.a == 9: symexTarget("hit")
proc lPodGlobalOld(k: int) =
  guardK()
  gpod = Pod(a: k, b: k)
  var c {.cursor.} = gpod
  wpod()
  if c.a == 9: symexTarget("hit")
proc lPodField(k: int) =
  ## the source is a field of a larger object: the bind copies it once
  guardK()
  var o = PodNest(p: Pod(a: k, b: k), arr: [k, k], ok: true)
  var c {.cursor.} = o.p
  o.p.a = 9
  if c.a == k: symexTarget("hit")
proc lPodFieldOld(k: int) =
  guardK()
  var o = PodNest(p: Pod(a: k, b: k), arr: [k, k], ok: true)
  var c {.cursor.} = o.p
  o.p.a = 9
  if c.a == 9: symexTarget("hit")

# ---- declined: the shape is named ------------------------------------------
# PRC-55d. Natively the cursor is a bitwise copy that runs no hook (`=copy`
# adds nothing, `=destroy` does not run for the cursor). The rewrite keeps the
# cursor a plain local, so the walk binds it without a hook call. The walk
# never sees a lifetime hook (the compiler inserts those after semantic
# checking); a hook's body is read by the route scan (`routeScan`), and every
# global it writes, or every value when its copy is not the plain one, has no
# proof. So a read the hook cannot touch is exact; a read of what it may touch
# declines (`feGlobalRouteUnproved`), with or without the cursor. The source is
# written after the bind (or Nim infers the plain copy to be a cursor too).
proc lHookCopy(k: int) =
  guardK()
  var o = HookCopy(a: k)
  var c {.cursor.} = o
  o.a = 9
  if c.a == k and o.a == 9: symexTarget("hit")
proc lHookCopyOld(k: int) =
  guardK()
  var o = HookCopy(a: k)
  var c {.cursor.} = o
  o.a = 9
  if c.a == 9: symexTarget("hit")
proc lHookDestroy(k: int) =
  ## the `=destroy` writes a global this reads nothing of
  guardK()
  var o = HookDestroy(a: k)
  block:
    var c {.cursor.} = o
    o.a = 9
    if c.a == k and o.a == 9: symexTarget("hit")
proc lHookDestroyOld(k: int) =
  guardK()
  var o = HookDestroy(a: k)
  block:
    var c {.cursor.} = o
    o.a = 9
    if c.a == 9: symexTarget("hit")
proc lHookNested(k: int) =
  guardK()
  var o = HookHolder(h: HookCopy(a: k), n: 1)
  var c {.cursor.} = o
  o.h.a = 9
  if c.h.a == k and c.n == 1: symexTarget("hit")
proc lHookNestedOld(k: int) =
  guardK()
  var o = HookHolder(h: HookCopy(a: k), n: 1)
  var c {.cursor.} = o
  o.h.a = 9
  if c.h.a == 9: symexTarget("hit")
proc lHookArray(k: int) =
  guardK()
  var o = [HookCopy(a: k), HookCopy(a: k)]
  var c {.cursor.} = o
  o[0].a = 9
  if c[0].a == k and c[1].a == k: symexTarget("hit")
proc lHookArrayOld(k: int) =
  guardK()
  var o = [HookCopy(a: k), HookCopy(a: k)]
  var c {.cursor.} = o
  o[0].a = 9
  if c[0].a == 9: symexTarget("hit")
proc lHookTuple(k: int) =
  guardK()
  var o = (HookCopy(a: k), 5)
  var c {.cursor.} = o
  o[0].a = 9
  if c[0].a == k and c[1] == 5: symexTarget("hit")
proc lHookTupleOld(k: int) =
  guardK()
  var o = (HookCopy(a: k), 5)
  var c {.cursor.} = o
  o[0].a = 9
  if c[0].a == 9: symexTarget("hit")
proc lHookGen(k: int) =
  ## a generic instance with hooks
  guardK()
  var o = GenH[int](v: k)
  var c {.cursor.} = o
  o.v = 9
  if c.v == k and o.v == 9: symexTarget("hit")
proc lHookGenOld(k: int) =
  guardK()
  var o = GenH[int](v: k)
  var c {.cursor.} = o
  o.v = 9
  if c.v == 9: symexTarget("hit")
proc lHookBump(k: int) =
  ## the native cursor reads `k` (no `=copy`); a copy hook that is not the
  ## plain one leaves every read without a proof, so the walk declines
  guardK()
  var o = HookBump(a: k)
  var c {.cursor.} = o
  o.a = 9
  if c.a == k: symexTarget("hit")
proc lHookBumpPlain(k: int) =
  guardK()
  var o = HookBump(a: k)
  var c = o
  o.a = 9
  if c.a == k + 1: symexTarget("hit")
proc lHookCounts(k: int) =
  ## a cursor bind and scope exit run no `=copy` and no `=destroy`
  guardK()
  gcopies = 0
  gdestroys = 0
  var o = Cnt(a: k)
  block:
    var c {.cursor.} = o
    o.a = 9
    if c.a != k: return
  if gcopies == 0 and gdestroys == 0: symexTarget("hit")
proc lHookPlain(k: int) =
  ## the plain `var` twin: one `=copy` at the bind, one `=destroy` at exit
  guardK()
  gcopies = 0
  gdestroys = 0
  var o = Cnt(a: k)
  block:
    var c = o
    o.a = 9
    if c.a != k: return
  if gcopies == 1 and gdestroys == 1: symexTarget("hit")
proc lHookPlainOld(k: int) =
  guardK()
  gcopies = 0
  gdestroys = 0
  var o = Cnt(a: k)
  block:
    var c = o
    o.a = 9
    if c.a != k: return
  if gcopies == 0: symexTarget("hit")
# ---- PRC-55b: an aggregate holding managed memory ---------------------------
# A plain leaf is copied at the bind, a seq, ref or heap-owned string leaf is
# shared (probed natively, c and cpp, orc: P2, P3).
proc takesMix(m: Mix): int = m.n
proc mPlain(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  o.n = 9
  if c.n == k and o.n == 9 and c.s[0] == k: symexTarget("hit")
proc mPlainOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  o.n = 9
  if c.n == 9: symexTarget("hit")
proc mPlainW(k: int) =
  ## a write to the cursor's plain leaf stays in the cursor
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  c.n = 8
  if c.n == 8 and o.n == k: symexTarget("hit")
proc mPlainWOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  c.n = 8
  if o.n == 8: symexTarget("hit")
proc mSeqSrc(k: int) =
  ## a write through the source shows in the cursor's seq leaf
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  o.s[0] = 5
  if c.s[0] == 5 and c.s[1] == k and c.n == k: symexTarget("hit")
proc mSeqSrcOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  o.s[0] = 5
  if c.s[0] == k: symexTarget("hit")
proc mSeqThrough(k: int) =
  ## a write through the cursor's seq leaf shows in the source
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  c.s[1] = 6
  if o.s[1] == 6 and o.s[0] == k: symexTarget("hit")
proc mSeqThroughOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  c.s[1] = 6
  if o.s[1] == k: symexTarget("hit")
proc mSeqLen(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  if c.s.len == 2 and c.s.len == o.s.len: symexTarget("hit")
proc mSeqLenOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o
  if c.s.len == 3: symexTarget("hit")
proc mNest(k: int) =
  ## a nested object follows the rule per leaf
  guardK()
  var o = NestM(a: k, m: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = o
  o.a = 9
  o.m.n = 8
  o.m.s[0] = 5
  c.m.s[1] = 6
  if c.a == k and c.m.n == k and c.m.s[0] == 5 and o.m.s[1] == 6:
    symexTarget("hit")
proc mNestOld(k: int) =
  guardK()
  var o = NestM(a: k, m: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = o
  o.m.n = 8
  if c.m.n == 8: symexTarget("hit")
proc mNestOld2(k: int) =
  guardK()
  var o = NestM(a: k, m: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = o
  o.m.s[0] = 5
  if c.m.s[0] == k: symexTarget("hit")
proc mArr(k: int) =
  ## an `array[2, seq[int]]`: each element is a shared leaf
  guardK()
  var a = [@[k, k], @[k, k]]
  var c {.cursor.} = a
  a[1][0] = 5
  c[0][1] = 6
  if c[1][0] == 5 and a[0][1] == 6 and c[0][0] == k: symexTarget("hit")
proc mArrOld(k: int) =
  guardK()
  var a = [@[k, k], @[k, k]]
  var c {.cursor.} = a
  a[1][0] = 5
  if c[1][0] == k: symexTarget("hit")
proc mArrObj(k: int) =
  guardK()
  var o = ArrM(t: k, q: [@[k, k], @[k, k]])
  var c {.cursor.} = o
  o.t = 9
  o.q[1][0] = 5
  c.q[0][1] = 6
  if c.t == k and c.q[1][0] == 5 and o.q[0][1] == 6: symexTarget("hit")
proc mArrObjOld(k: int) =
  guardK()
  var o = ArrM(t: k, q: [@[k, k], @[k, k]])
  var c {.cursor.} = o
  o.t = 9
  if c.t == 9: symexTarget("hit")
proc mStrHeap(k: int) =
  ## a heap-owned string leaf is shared
  guardK()
  var o = StrM(n: k, name: "ab" & $k)
  var c {.cursor.} = o
  o.n = 9
  o.name[0] = 'J'
  if c.name[0] == 'J' and c.n == k: symexTarget("hit")
proc mStrHeapOld(k: int) =
  guardK()
  var o = StrM(n: k, name: "ab" & $k)
  var c {.cursor.} = o
  o.name[0] = 'J'
  if c.name[0] == 'a': symexTarget("hit")
proc mStrHeapThrough(k: int) =
  guardK()
  var o = StrM(n: k, name: "ab" & $k)
  var c {.cursor.} = o
  c.name[1] = 'Z'
  if o.name[1] == 'Z': symexTarget("hit")
proc mStrHeapThroughOld(k: int) =
  guardK()
  var o = StrM(n: k, name: "ab" & $k)
  var c {.cursor.} = o
  c.name[1] = 'Z'
  if o.name[1] == 'b': symexTarget("hit")
proc mStrLit(k: int) =
  ## a literal-backed string leaf is copied at the first write
  guardK()
  var o = StrM(n: k, name: "hello")
  var c {.cursor.} = o
  o.name[0] = 'J'
  if c.name[0] == 'h' and o.name[0] == 'J' and k == 3: symexTarget("hit")
proc mStrLitOld(k: int) =
  guardK()
  var o = StrM(n: k, name: "hello")
  var c {.cursor.} = o
  o.name[0] = 'J'
  if c.name[0] == 'J' and k == 3: symexTarget("hit")
proc mStrTwo(k: int) =
  ## two string leaves, one built and one a literal
  guardK()
  var o = StrM2(n: k, a: "ab" & $k, b: "hello")
  var c {.cursor.} = o
  o.a[0] = 'J'
  o.b[0] = 'K'
  if c.a[0] == 'J' and c.b[0] == 'h' and k == 3: symexTarget("hit")
proc mStrTwoOld(k: int) =
  guardK()
  var o = StrM2(n: k, a: "ab" & $k, b: "hello")
  var c {.cursor.} = o
  o.a[0] = 'J'
  o.b[0] = 'K'
  if c.b[0] == 'K' and k == 3: symexTarget("hit")
proc mRef(k: int) =
  ## a ref leaf is shared, its sibling plain leaf copied
  guardK()
  var o = HolderR(r: RR(x: k), n: k)
  var c {.cursor.} = o
  o.n = 9
  o.r.x = 5
  if c.r.x == 5 and c.n == k: symexTarget("hit")
proc mRefOld(k: int) =
  guardK()
  var o = HolderR(r: RR(x: k), n: k)
  var c {.cursor.} = o
  o.r.x = 5
  if c.r.x == k: symexTarget("hit")
proc dAggWhole(k: int) =
  ## passing the cursor itself is a whole use
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o
  if takesMix(c) == k: symexTarget("hit")
proc dAggWholeEq(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o
  if c == o: symexTarget("hit")
proc dAggPart(k: int) =
  ## a nested object used as a whole
  guardK()
  var o = NestM(a: k, m: Mix(n: k, s: @[k]))
  var c {.cursor.} = o
  var d = c.m
  if d.n == k: symexTarget("hit")
proc dAggGrow(k: int) =
  ## a resize of the shared leaf's source while the cursor lives
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o
  o.s.add 1
  if c.s[0] == k: symexTarget("hit")
proc dAggCursorGrow(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o
  c.s.add 1
  if o.s[0] == k: symexTarget("hit")
proc dAggMoved(k: int) =
  ## the source is reassigned while the cursor lives
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o
  o = Mix(n: 1, s: @[2])
  if c.s[0] == k: symexTarget("hit")
proc dAggUnknown(k: int) =
  guardK()
  var o = UnkM(s: @[k], p: nil)
  var c {.cursor.} = o
  if c.s[0] == k: symexTarget("hit")
# ---- PRC-56: a call result is owned by a temp that lives to scope end -------
proc mkSeq(k: int): seq[int] = @[k, k]
proc mkRef(k: int): RR = RR(x: k)
proc cpGs(): seq[int] = gs
proc varGs(): var seq[int] = gs
proc lentGs(): lent seq[int] = gs
proc rCallSeq(k: int) =
  guardK()
  var c {.cursor.} = mkSeq(k)
  c[0] = 9
  if c[0] == 9 and c[1] == k: symexTarget("hit")
proc rCallSeqOld(k: int) =
  guardK()
  var c {.cursor.} = mkSeq(k)
  c[0] = 9
  if c[0] == k: symexTarget("hit")
proc rCallRef(k: int) =
  guardK()
  var c {.cursor.} = mkRef(k)
  c.x = 9
  if c.x == 9: symexTarget("hit")
proc rCallRefOld(k: int) =
  guardK()
  var c {.cursor.} = mkRef(k)
  c.x = 9
  if c.x == k: symexTarget("hit")
proc rCtorSeq(k: int) =
  guardK()
  var c {.cursor.} = @[k, k]
  c[1] = 9
  if c[1] == 9 and c[0] == k: symexTarget("hit")
proc rCtorSeqOld(k: int) =
  guardK()
  var c {.cursor.} = @[k, k]
  c[1] = 9
  if c[0] == 9: symexTarget("hit")
proc rCallCopyOfGlobal(k: int) =
  ## the callee returns a copy of the global: a write reaches only the copy
  guardK()
  gs = @[k, k]
  var c {.cursor.} = cpGs()
  c[0] = 9
  if gs[0] == k and c[0] == 9: symexTarget("hit")
proc rCallCopyOfGlobalOld(k: int) =
  guardK()
  gs = @[k, k]
  var c {.cursor.} = cpGs()
  c[0] = 9
  if gs[0] == 9: symexTarget("hit")
proc dCallVar(k: int) =
  guardK()
  gs = @[k, k]
  var c {.cursor.} = varGs()
  c[0] = 9
  if gs[0] == 9: symexTarget("hit")
proc dCallLent(k: int) =
  guardK()
  gs = @[k, k]
  var c {.cursor.} = lentGs()
  gs[0] = 9
  if c[0] == 9: symexTarget("hit")

# ---- PRC-56: a field path, an element, a by-value formal --------------------
proc fSeqField(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o.s
  o.s[0] = 9
  if c[0] == 9 and c[1] == k: symexTarget("hit")
proc fSeqFieldOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o.s
  o.s[0] = 9
  if c[0] == k: symexTarget("hit")
proc fSeqSibling(k: int) =
  ## a write to an unrelated field moves nothing
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o.s
  o.n = 9
  if c[0] == k and o.n == 9: symexTarget("hit")
proc fSeqSiblingOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o.s
  o.n = 9
  if c[0] == 9: symexTarget("hit")
proc fSeqThrough(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o.s
  c[1] = 7
  if o.s[1] == 7 and o.s[0] == k: symexTarget("hit")
proc fSeqThroughOld(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k, k])
  var c {.cursor.} = o.s
  c[1] = 7
  if o.s[1] == k: symexTarget("hit")
proc fSeqNested(k: int) =
  guardK()
  var o = Outer2(m: Mix(n: 1, s: @[k, k]), t: 2)
  var c {.cursor.} = o.m.s
  o.m.n = 5
  o.t = 6
  o.m.s[0] = 9
  if c[0] == 9: symexTarget("hit")
proc fSeqNestedOld(k: int) =
  guardK()
  var o = Outer2(m: Mix(n: 1, s: @[k, k]), t: 2)
  var c {.cursor.} = o.m.s
  o.m.n = 5
  o.t = 6
  o.m.s[0] = 9
  if c[0] == k: symexTarget("hit")
proc fRefField(k: int) =
  guardK()
  var h = HolderR(r: RR(x: k), n: 1)
  var c {.cursor.} = h.r
  h.r.x = 9
  h.n = 2
  if c.x == 9: symexTarget("hit")
proc fRefFieldOld(k: int) =
  guardK()
  var h = HolderR(r: RR(x: k), n: 1)
  var c {.cursor.} = h.r
  h.r.x = 9
  if c.x == k: symexTarget("hit")
proc dFieldGrow(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o.s
  o.s.add 1
  if c[0] == k: symexTarget("hit")
proc dFieldWhole(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o.s
  o = Mix(n: 1, s: @[5])
  if c[0] == k: symexTarget("hit")
proc dFieldPrefix(k: int) =
  guardK()
  var o = Outer2(m: Mix(n: 1, s: @[k]), t: 2)
  var c {.cursor.} = o.m.s
  o.m = Mix(n: 1, s: @[5])
  if c[0] == k: symexTarget("hit")
proc dFieldRef(k: int) =
  guardK()
  var r = RM(s: @[k])
  var c {.cursor.} = r.s
  if c[0] == k: symexTarget("hit")
proc eElem(k: int) =
  guardK()
  var ss = @[@[k], @[k]]
  var c {.cursor.} = ss[1]
  ss[1][0] = 9
  if c[0] == 9 and ss[0][0] == k: symexTarget("hit")
proc eElemOld(k: int) =
  guardK()
  var ss = @[@[k], @[k]]
  var c {.cursor.} = ss[1]
  ss[1][0] = 9
  if c[0] == k: symexTarget("hit")
proc eElemIdx(k: int) =
  guardK()
  var ss = @[@[k], @[k]]
  var i = 1
  var c {.cursor.} = ss[i]
  ss[1][0] = 9
  if c[0] == 9: symexTarget("hit")
proc eElemIdxOld(k: int) =
  guardK()
  var ss = @[@[k], @[k]]
  var i = 1
  var c {.cursor.} = ss[i]
  ss[1][0] = 9
  if c[0] == k: symexTarget("hit")
proc eElemOther(k: int) =
  ## a store to another element's slot does not reach the cursor
  guardK()
  var ss = @[@[k], @[k]]
  var c {.cursor.} = ss[1]
  ss[0][0] = 9
  if c[0] == k: symexTarget("hit")
proc eElemOtherOld(k: int) =
  guardK()
  var ss = @[@[k], @[k]]
  var c {.cursor.} = ss[1]
  ss[0][0] = 9
  if c[0] == 9: symexTarget("hit")
proc eElemUnused(k: int) =
  ## the bind raises IndexDefect even when the cursor is never used
  guardK()
  var ss = @[@[k]]
  var c {.cursor.} = ss[3]
proc eElemUnusedOld(k: int) =
  guardK()
  var ss = @[@[k]]
  var c {.cursor.} = ss[0]
proc dElemReplace(k: int) =
  guardK()
  var ss = @[@[k], @[k]]
  var c {.cursor.} = ss[1]
  ss[1] = @[5]
  if c[0] == k: symexTarget("hit")
proc dElemGrow(k: int) =
  guardK()
  var ss = @[@[k], @[k]]
  var c {.cursor.} = ss[1]
  ss.add @[3]
  if c[0] == k: symexTarget("hit")
proc dElemIdxWritten(k: int) =
  guardK()
  var ss = @[@[k], @[3]]
  var i = 1
  var c {.cursor.} = ss[i]
  i = 0
  if c[0] == k: symexTarget("hit")
proc fvRead(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  result = c[0] == k
proc fvReadOld(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  result = c[0] == k + 1
proc fvCall(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  wg()
  result = c[0] == k
proc fvWrite(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  c[0] = 5
  result = c[0] == k
proc fFormal(k: int) =
  guardK()
  if fvRead(@[k, k], k): symexTarget("hit")
proc fFormalOld(k: int) =
  guardK()
  if fvReadOld(@[k, k], k): symexTarget("hit")
proc dFormalCall(k: int) =
  guardK()
  gs = @[0]
  if fvCall(@[k, k], k): symexTarget("hit")
proc dFormalWrite(k: int) =
  guardK()
  if fvWrite(@[k, k], k): symexTarget("hit")
# ---- exact: the source moves after the cursor's last use (PRC-57a) ---------
proc lLateGrow(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  let a = c[0]
  s.add 1
  if a == k and s.len == 2: symexTarget("hit")
proc lLateGrowOld(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  let a = c[0]
  s.add 1
  if a == k + 1 and s.len == 2: symexTarget("hit")
proc lLateWhole(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  let a = c[0]
  s = @[7]
  if a == k and s[0] == 7: symexTarget("hit")
proc lLateWholeOld(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  let a = c[0]
  s = @[7]
  if a == k and s[0] == k: symexTarget("hit")
proc lLateBranch(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  let a = c[0]
  if k > 3:
    s.add 1
  else:
    s = @[7]
  if a == k and s.len >= 1: symexTarget("hit")
proc lLateBranchOld(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  let a = c[0]
  if k > 3:
    s.add 1
  else:
    s = @[7]
  if a == k and s.len == 0: symexTarget("hit")
proc lUseInIf(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  var a = 0
  if k > 3:
    a = c[0]
  s.add 1
  if k > 3 and a == k and s.len == 2: symexTarget("hit")
proc lUseInIfOld(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  var a = 0
  if k > 3:
    a = c[0]
  s.add 1
  if k > 3 and a == k + 1 and s.len == 2: symexTarget("hit")
proc lLateRef(k: int) =
  guardK()
  var r = RR(x: k)
  var keep = r
  var c {.cursor.} = r
  let a = c.x
  r = RR(x: 9)
  if a == k and keep.x == k and r.x == 9: symexTarget("hit")
proc lLateRefOld(k: int) =
  guardK()
  var r = RR(x: k)
  var keep = r
  var c {.cursor.} = r
  let a = c.x
  r = RR(x: 9)
  if a == k and keep.x == k and r.x == k: symexTarget("hit")
# a move after a use is only a decline when the cursor is used again, or the
# move sits in a loop whose body uses the cursor
proc dLoopMove(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  var a = 0
  for i in 0 ..< 2:
    a += c[0]
    s.add 1
  if a == k: symexTarget("hit")
proc dMoveThenUse(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  let a = c[0]
  s.add 1
  if a == k and c.len == 1: symexTarget("hit")

proc dSourceGrow(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  s.add 1
  if c[0] == k: symexTarget("hit")
proc dSourceWhole(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  s = @[7]
  if c[0] == 7: symexTarget("hit")
proc dCursorAdd(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  c.add 1
  if s.len == 1: symexTarget("hit")
proc growVar(q: var seq[int]) = q.add 1
proc dCursorVarArg(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  growVar(c)
  if s.len == 1: symexTarget("hit")
proc gGlobalThrough(k: int) =
  ## a write through a cursor of a module-level seq (PRC-59)
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  c[0] = 9
  if gs[0] == 9: symexTarget("hit")
proc gGlobalThroughOld(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  c[0] = 9
  if gs[0] == k: symexTarget("hit")
proc wgCur() =
  var c {.cursor.} = gs
  c[0] = 9
proc wgCur2() = wgCur()
proc wgCurGrow() =
  var c {.cursor.} = gs
  c.add 1
proc gCalleeCursor(k: int) =
  ## the store is a cursor's, two calls deep: a store to the global
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wgCur2()
  if c[0] == 9 and gs[0] == 9: symexTarget("hit")
proc gCalleeCursorOld(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wgCur2()
  if c[0] == k: symexTarget("hit")
proc gCalleeCursorPlain(k: int) =
  ## a caller with no cursor of its own: the callee's cursor store is the
  ## global's (the summary reads the spelled body)
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wgCur()
  if gs[0] == 9: symexTarget("hit")
proc dCalleeCursorGrow(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wgCurGrow()
  if c.len == 1: symexTarget("hit")
let glA = @[1, 2]
proc xModLet(k: int) =
  ## a module-level `let` seq: natively a defined write into its heap buffer
  guardK()
  var c {.cursor.} = glA
  c[0] = k
  if glA[0] == k: symexTarget("hit")
proc xLet(k: int) =
  guardK()
  let s = @[k, k]
  var c {.cursor.} = s
  c[0] = 9
  if s[0] == 9 and s[1] == k: symexTarget("hit")
proc xLetOld(k: int) =
  guardK()
  let s = @[k, k]
  var c {.cursor.} = s
  c[0] = 9
  if s[0] == k: symexTarget("hit")
const cs = @[1, 2]
proc dConstSeq(k: int) =
  guardK()
  var c {.cursor.} = cs
  c[0] = k
  if k == 3: symexTarget("hit")
proc dConstSeqRead(k: int) =
  guardK()
  var c {.cursor.} = cs
  if c[0] == 1 and k == 3: symexTarget("hit")
proc dCalleeGrow(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wgGrow()
  if c.len == 1: symexTarget("hit")
proc dCalleeWhole(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  wgWhole()
  if c[0] == 7: symexTarget("hit")
proc gGlobalRef(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  gr.x = 9
  if c.x == 9: symexTarget("hit")
proc gGlobalRefOld(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  gr.x = 9
  if c.x == k: symexTarget("hit")
proc gGlobalRefThrough(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  c.x = 9
  if gr.x == 9: symexTarget("hit")
proc gGlobalRefThroughOld(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  c.x = 9
  if gr.x == k: symexTarget("hit")
proc bumpGr() = gr.x = 5
proc bumpGr2() = bumpGr()
proc gGlobalRefCallee(k: int) =
  ## a callee stores a field of the global's cell: the cell stays
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  bumpGr2()
  if c.x == 5: symexTarget("hit")
proc gGlobalRefCalleeOld(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  bumpGr2()
  if c.x == k: symexTarget("hit")
proc setGr() = gr = RR(x: 9)
proc setGr2() = setGr()
proc dGlobalRefAssign(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  setGr()
  if c.x == 9: symexTarget("hit")
proc dGlobalRefAssign2(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  setGr2()
  if c.x == 9: symexTarget("hit")
proc dGlobalRefKept(k: int) =
  ## a kept owner of the cell, then the global reassigned while the cursor
  ## lives: natively the cursor reads the kept cell (probe P10: `2 2`)
  guardK()
  gr = RR(x: k)
  var keep = gr
  var c {.cursor.} = gr
  c.x = 2
  gr = RR(x: 9)
  if c.x == 2 and keep.x == 2: symexTarget("hit")
proc setVarRR(q: var RR) = q = RR(x: 9)
proc setVarRR2(q: var RR) = setVarRR(q)
proc dVarActual(k: int) =
  ## `gr` passed as a `var` actual: the callee never names `gr`
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  setVarRR(gr)
  if c.x == 9: symexTarget("hit")
proc dVarActual2(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  setVarRR2(gr)
  if c.x == 9: symexTarget("hit")
proc viaVarActual() = setVarRR(gr)
proc dVarActualCallee(k: int) =
  ## the `var` actual is in a callee that names `gr`
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  viaVarActual()
  if c.x == 9: symexTarget("hit")
proc dVarActualParam(k: int) =
  guardK()
  var c {.cursor.} = gr
  setVarRR(gr)
  if c.x == 9: symexTarget("hit")
proc vVarActualAfter(k: int) =
  ## the move follows the cursor's last use: the live range ends first
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  let seen = c.x
  setVarRR(gr)
  if seen == k and gr.x == 9: symexTarget("hit")
proc vVarActualAfterOld(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  let seen = c.x
  setVarRR(gr)
  if seen == 9: symexTarget("hit")
proc dVarParamCursor(r: var RR; k: int) =
  guardK()
  var c {.cursor.} = r
  setVarRR(r)
  if c.x == 9: symexTarget("hit")
proc dRefReassign(k: int) =
  guardK()
  var r = RR(x: k)
  var keep = r
  var c {.cursor.} = r
  r = RR(x: 9)
  if c.x == k and keep.x == k: symexTarget("hit")
proc dNested(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  proc grow() = s.add 1
  grow()
  if c.len == 1: symexTarget("hit")

proc setFirst5(q: var seq[int]) = q[0] = 5
proc vElemArg(k: int) =
  ## an element-only callee: its store lands in the source's buffer
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  setFirst5(c)
  if s[0] == 5 and s[1] == k: symexTarget("hit")
proc vElemArgOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  setFirst5(c)
  if s[0] == k: symexTarget("hit")
proc vCopyVar(k: int) =
  ## `var d = c` is an independent copy
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  var d = c
  d[0] = 8
  if s[0] == k and d[0] == 8 and c[0] == k: symexTarget("hit")
proc vCopyVarOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  var d = c
  d[0] = 8
  if s[0] == 8: symexTarget("hit")
proc vCopyLet(k: int) =
  ## `let e = c` is a copy too: the source's later store does not reach it
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  let e = c
  s[0] = 2
  if e[0] == k and c[0] == 2: symexTarget("hit")
proc vCopyLetOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  let e = c
  s[0] = 2
  if e[0] == 2: symexTarget("hit")
proc vNestedFree(k: int) =
  ## a nested routine that names neither the cursor nor its source
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  proc twice(x: int): int = x * 2
  s[0] = twice(4)
  if c[0] == 8 and c[1] == k: symexTarget("hit")
proc vNestedFreeOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  proc twice(x: int): int = x * 2
  s[0] = twice(4)
  if c[0] == k: symexTarget("hit")
proc vNestedOther(k: int) =
  ## captures an unrelated local
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  var z = 3
  proc bump() = z += 4
  bump()
  s[1] = z
  if c[1] == 7 and c[0] == k: symexTarget("hit")
proc vNestedOtherOld(k: int) =
  guardK()
  var s = @[k, k]
  var c {.cursor.} = s
  var z = 3
  proc bump() = z += 4
  bump()
  s[1] = z
  if c[1] == 3: symexTarget("hit")
proc dNestedCursor(k: int) =
  guardK()
  var s = @[k]
  var c {.cursor.} = s
  proc touch() = c[0] = 1
  touch()
  if s[0] == 1: symexTarget("hit")
proc dGlobalGrow(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  proc g2() = gs.add 1
  g2()
  if c.len == 1: symexTarget("hit")

# ---- PRC-57b: a callee moves a global source after the cursor's last use ----
proc lcGrow(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  let a = c[0]
  wgGrow()
  if a == k and gs.len == 2: symexTarget("hit")
proc lcGrowOld(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  let a = c[0]
  wgGrow()
  if a == k + 1 and gs.len == 2: symexTarget("hit")
proc lcWhole(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  let a = c[0]
  wgWhole()
  if a == k and gs[0] == 7: symexTarget("hit")
proc lcWholeOld(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  let a = c[0]
  wgWhole()
  if a == k and gs[0] == 8: symexTarget("hit")
proc dCalleeBeforeUse(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  let a = c[0]
  wgGrow()
  if a == k and c.len == 1: symexTarget("hit")

# ---- PRC-59b: a store through a cursor of a `const` seq is the crash --------
proc cwStore(k: int) =
  guardK()
  var c {.cursor.} = cs
  c[0] = k
  symexTarget("hit")
proc cwAfterLabel(k: int) =
  guardK()
  if k != 3: return
  var c {.cursor.} = cs
  symexTarget("hit")
  c[0] = k
proc cwIdx(k: int) =
  if k < -5 or k > 5: return
  var c {.cursor.} = cs
  c[k] = 1
  symexTarget("hit")
proc cwElse(k: int) =
  guardK()
  var c {.cursor.} = cs
  if k == 3: c[1] = 0
  else: symexTarget("hit")
proc cwElseOld(k: int) =
  guardK()
  var c {.cursor.} = cs
  if k == 3: c[1] = 0
  elif k == 3: symexTarget("hit")
proc cwRead(k: int) =
  guardK()
  var c {.cursor.} = cs
  if c[0] == 1 and c.len == 2 and k == 3: symexTarget("hit")
proc cwReadOld(k: int) =
  guardK()
  var c {.cursor.} = cs
  if c[0] == 2 and k == 3: symexTarget("hit")
proc setE(x: var seq[int]) = x[0] = 4
proc dConstAdd(k: int) =
  guardK()
  var c {.cursor.} = cs
  c.add k
  if k == 3: symexTarget("hit")
proc dConstVar(k: int) =
  guardK()
  var c {.cursor.} = cs
  setE(c)
  if k == 3: symexTarget("hit")

# ---- PRC-56b ----------------------------------------------------------------
proc nrBind(k: int) =
  ## a field cursor through a nil ref: natively a SIGSEGV at the bind
  guardK()
  var r: RM
  var c {.cursor.} = r.s
  if c.len == k: symexTarget("hit")
proc nrTry(k: int) =
  ## the SIGSEGV is no exception: no `except` catches it
  guardK()
  var r: RM
  try:
    var c {.cursor.} = r.s
    if c.len == k: symexTarget("hit")
  except NilAccessDefect:
    symexTarget("caught")
proc ftRead(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  c[0] == k
proc ftReadOld(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  c[0] == k + 1
proc ftLocal(k: int): bool =
  var s = @[k, k]
  var c {.cursor.} = s
  s[0] = 9
  c[0] == 9
proc ftLocalOld(k: int): bool =
  var s = @[k, k]
  var c {.cursor.} = s
  s[0] = 9
  c[0] == k
proc fTrailFormal(k: int) =
  guardK()
  if ftRead(@[k, k], k): symexTarget("hit")
proc fTrailFormalOld(k: int) =
  guardK()
  if ftReadOld(@[k, k], k): symexTarget("hit")
proc fTrailLocal(k: int) =
  guardK()
  if ftLocal(k): symexTarget("hit")
proc fTrailLocalOld(k: int) =
  guardK()
  if ftLocalOld(k): symexTarget("hit")
proc aElem(k: int) =
  guardK()
  var arr = [@[k], @[k]]
  var c {.cursor.} = arr[1]
  arr[1][0] = 9
  if c[0] == 9 and arr[0][0] == k: symexTarget("hit")
proc aElemOld(k: int) =
  guardK()
  var arr = [@[k], @[k]]
  var c {.cursor.} = arr[1]
  arr[1][0] = 9
  if c[0] == k: symexTarget("hit")
proc dArrReplace(k: int) =
  guardK()
  var arr = [@[k], @[k]]
  var c {.cursor.} = arr[1]
  arr[1] = @[5]
  if c[0] == k: symexTarget("hit")
proc dArrWhole(k: int) =
  guardK()
  var arr = [@[k], @[k]]
  var c {.cursor.} = arr[1]
  arr = [@[5], @[5]]
  if c[0] == k: symexTarget("hit")
proc eExprIdx(k: int) =
  guardK()
  var ss = @[@[k], @[k], @[k]]
  var i = 1
  var c {.cursor.} = ss[i + 1]
  ss[2][0] = 9
  if c[0] == 9: symexTarget("hit")
proc eExprIdxOld(k: int) =
  guardK()
  var ss = @[@[k], @[k], @[k]]
  var i = 1
  var c {.cursor.} = ss[i + 1]
  ss[2][0] = 9
  if c[0] == k: symexTarget("hit")
proc eExprIdxOther(k: int) =
  guardK()
  var ss = @[@[k], @[k], @[k]]
  var i = 1
  var c {.cursor.} = ss[i * 2 - 1]
  ss[0][0] = 9
  ss[2][0] = 9
  if c[0] == k: symexTarget("hit")
proc eExprIdxOtherOld(k: int) =
  guardK()
  var ss = @[@[k], @[k], @[k]]
  var i = 1
  var c {.cursor.} = ss[i * 2 - 1]
  ss[0][0] = 9
  ss[2][0] = 9
  if c[0] == 9: symexTarget("hit")
proc dExprIdxWritten(k: int) =
  guardK()
  var ss = @[@[k], @[3], @[4]]
  var i = 1
  var c {.cursor.} = ss[i + 1]
  i = 0
  if c[0] == k: symexTarget("hit")
proc dExprIdxCall(k: int) =
  guardK()
  gs = @[1]
  var ss = @[@[k], @[3], @[4]]
  var c {.cursor.} = ss[gs[0]]
  if c[0] == k: symexTarget("hit")
proc pureTwice(a: int): int = a + 1
proc fvPure(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  let t = pureTwice(k)
  result = c[0] == t
proc fvPureOld(s: seq[int]; k: int): bool =
  var c {.cursor.} = s
  let t = pureTwice(k)
  result = c[0] == k
proc fFormalPure(k: int) =
  guardK()
  if fvPure(@[k + 1, k], k): symexTarget("hit")
proc fFormalPureOld(k: int) =
  guardK()
  if fvPureOld(@[k + 1, k], k): symexTarget("hit")

crashForms:
  case crashForm()
  of "nrBind": nrBind(3)
  of "nrTry": nrTry(3)
  of "cwStore": cwStore(3)
  of "cwAfterLabel": cwAfterLabel(3)
  else: discard

# ---- RFC-0016 PRC-55f: an aggregate cursor over a path, a built value, a formal
type
  WrapM = object
    t: int
    o: Mix
  WrapR = object
    t: int
    h: HolderR
proc mkMix(k: int): Mix = Mix(n: k, s: @[k, k])
proc fgSeqSrc(k: int) =
  ## a field path source: plain leaves snapshot, the seq leaf is shared
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = w.o
  w.o.n = 9
  w.o.s[0] = 5
  w.t = 1
  if c.n == k and c.s[0] == 5 and c.s[1] == k: symexTarget("hit")
proc fgSeqSrcOld(k: int) =
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = w.o
  w.o.n = 9
  if c.n == 9: symexTarget("hit")
proc fgSeqSrcOld2(k: int) =
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = w.o
  w.o.s[0] = 5
  if c.s[0] == k: symexTarget("hit")
proc fgSeqThrough(k: int) =
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = w.o
  c.s[1] = 6
  c.n = 8
  if w.o.s[1] == 6 and w.o.n == k and w.o.s[0] == k: symexTarget("hit")
proc fgSeqThroughOld(k: int) =
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = w.o
  c.n = 8
  if w.o.n == 8: symexTarget("hit")
proc fgRef(k: int) =
  guardK()
  var w = WrapR(t: k, h: HolderR(r: RR(x: k), n: k))
  var c {.cursor.} = w.h
  w.h.r.x = 5
  w.h.n = 9
  if c.r.x == 5 and c.n == k: symexTarget("hit")
proc fgRefOld(k: int) =
  guardK()
  var w = WrapR(t: k, h: HolderR(r: RR(x: k), n: k))
  var c {.cursor.} = w.h
  w.h.r.x = 5
  if c.r.x == k: symexTarget("hit")
proc dgGrow(k: int) =
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = w.o
  w.o.s.add 1
  if c.s[0] == k: symexTarget("hit")
proc dgReplace(k: int) =
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k, k]))
  var c {.cursor.} = w.o
  w.o = Mix(n: 1, s: @[1])
  if c.s[0] == k: symexTarget("hit")
proc dgWhole(k: int) =
  guardK()
  var w = WrapM(t: k, o: Mix(n: k, s: @[k]))
  var c {.cursor.} = w.o
  if takesMix(c) == k: symexTarget("hit")
proc fbSeq(k: int) =
  ## a call result is the cursor's own value
  guardK()
  var c {.cursor.} = mkMix(k)
  c.s[0] = 5
  c.n = 8
  if c.s[0] == 5 and c.s[1] == k and c.n == 8 and c.s.len == 2:
    symexTarget("hit")
proc fbSeqOld(k: int) =
  guardK()
  var c {.cursor.} = mkMix(k)
  c.n = 8
  if c.n == k: symexTarget("hit")
proc fbCons(k: int) =
  guardK()
  var c {.cursor.} = Mix(n: k, s: @[k])
  c.s[0] = 3
  if c.s[0] == 3 and c.s.len == 1 and c.n == k: symexTarget("hit")
proc fbConsOld(k: int) =
  guardK()
  var c {.cursor.} = Mix(n: k, s: @[k])
  c.s[0] = 3
  if c.s[0] == k: symexTarget("hit")
proc mkS1(k: int): seq[int] = @[k]
proc dfAddCons(k: int) =
  ## growth through a cursor over a constructor frees the temporary's buffer
  guardK()
  var c {.cursor.} = Mix(n: k, s: @[k])
  c.s.add 3
  if c.s.len == 2: symexTarget("hit")
proc dfAddCall(k: int) =
  guardK()
  var c {.cursor.} = mkMix(k)
  c.s.add 3
  if c.s.len == 3: symexTarget("hit")
proc dfReplace(k: int) =
  guardK()
  var c {.cursor.} = Mix(n: k, s: @[k])
  c.s = @[7, 8, 9]
  if c.s.len == 3: symexTarget("hit")
proc dfSeqAdd(k: int) =
  guardK()
  var c {.cursor.} = mkS1(k)
  c.add 3
  if c.len == 2: symexTarget("hit")
proc dfSeqRead(k: int) =
  ## a read and an element write through the cursor stay exact
  guardK()
  var c {.cursor.} = mkS1(k)
  c[0] = 4
  if c[0] == 4 and c.len == 1: symexTarget("hit")
proc dfSeqReadOld(k: int) =
  guardK()
  var c {.cursor.} = mkS1(k)
  c[0] = 4
  if c[0] == k: symexTarget("hit")
proc fgvRead(m: Mix; k: int): bool =
  var c {.cursor.} = m
  result = c.n == k and c.s[0] == k and c.s.len == 2
proc fgvReadOld(m: Mix; k: int): bool =
  var c {.cursor.} = m
  result = c.s[0] == k + 1
proc fgvWrite(m: Mix; k: int): bool =
  var c {.cursor.} = m
  c.s[0] = 5
  result = c.s[0] == k
proc fgvCall(m: Mix; k: int): bool =
  var c {.cursor.} = m
  wg()
  result = c.s[0] == k
proc fgFormal(k: int) =
  guardK()
  if fgvRead(Mix(n: k, s: @[k, k]), k): symexTarget("hit")
proc fgFormalOld(k: int) =
  guardK()
  if fgvReadOld(Mix(n: k, s: @[k, k]), k): symexTarget("hit")
proc dgFormalWrite(k: int) =
  guardK()
  if fgvWrite(Mix(n: k, s: @[k, k]), k): symexTarget("hit")
proc dgFormalCall(k: int) =
  guardK()
  gs = @[0]
  if fgvCall(Mix(n: k, s: @[k, k]), k): symexTarget("hit")
proc deElem(k: int) =
  guardK()
  var a = @[Mix(n: k, s: @[k])]
  var c {.cursor.} = a[0]
  if c.s[0] == k: symexTarget("hit")

