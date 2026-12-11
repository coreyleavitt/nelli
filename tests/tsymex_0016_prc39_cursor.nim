## RFC-0016 PRC-39: an exact local `{.cursor.}` model.
##
## A cursor local is a non-owning alias of its source's storage: no copy, no
## destroy. `var c {.cursor.} = gs; gs[0] = 9` reads 9 through `c`, and a
## write through `c` shows in the source (probed natively on c and cpp under
## orc, the verified build: `zz_p39_probe`, the table in the handoff; refc,
## refused at import, ignores the pragma on a seq). The walk spells a
## provable cursor as its source before it walks (`rewriteCursorLocals`), so
## every analysis reads the source by name. A source moved while a cursor is
## in scope (a resize, a reassignment) leaves the cursor dangling natively, so
## it declines by name, as does every shape the rewrite does not prove.
##
## Each exact shape has a sat twin and a refuting twin (`pinExact` judges both
## by the native replay); each shape not admitted is pinned as its precise
## decline (`feLocalPragma`, the message names the shape).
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

var gs: seq[int]
var gstr: string
var gr: RR
var gp: ptr seq[int]

proc wg() = gs[0] = 9
proc wgGrow() = gs.add 1
proc wgWhole() = gs = @[7]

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

# ---- declined: a string (a literal-backed payload is copied at a write) -----
proc dStrSrc(k: int) =
  guardK()
  var s = "ab" & $k
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'J': symexTarget("hit")
proc dStrLit(k: int) =
  guardK()
  var s = "hello"
  var c {.cursor.} = s
  s[0] = 'J'
  if c[0] == 'h' and k == 3: symexTarget("hit")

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

# ---- declined: the shape is named ------------------------------------------
proc dAggregate(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o
  o.n = 9
  if c.n == 9: symexTarget("hit")
proc dField(k: int) =
  guardK()
  var o = Mix(n: k, s: @[k])
  var c {.cursor.} = o.s
  o.s[0] = 9
  if c[0] == 9: symexTarget("hit")
proc dElem(k: int) =
  guardK()
  var s = @[@[k], @[k]]
  var c {.cursor.} = s[1]
  s[1][0] = 9
  if c[0] == 9: symexTarget("hit")
proc dFormal(s: seq[int]; k: int) =
  guardK()
  var c {.cursor.} = s
  if c.len == k: symexTarget("hit")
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
proc dGlobalThrough(k: int) =
  guardK()
  gs = @[k]
  var c {.cursor.} = gs
  c[0] = 9
  if gs[0] == 9: symexTarget("hit")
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
proc dGlobalRef(k: int) =
  guardK()
  gr = RR(x: k)
  var c {.cursor.} = gr
  gr.x = 9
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

suite "RFC-0016 PRC-39: an exact local cursor":
  test "the walker version floor":
    check parseInt(symexWalkerVersion) >= 879

  test "a seq cursor reads a write to its source":
    discard pinExact(lSeqSrc, cur)
    discard pinExact(lSeqSrcOld, cur)
    discard pinExact(gSeqSrc, cur)
    discard pinExact(gSeqSrcOld, cur)
    discard pinExact(lLetCursor, cur)
    discard pinExact(lLetCursorOld, cur)

  test "a write through a seq cursor shows in its source":
    discard pinExact(lSeqThrough, cur)
    discard pinExact(lSeqThroughOld, cur)

  test "a callee's element store to the source shows through the cursor":
    discard pinExact(gSeqCallee, cur)
    discard pinExact(gSeqCalleeOld, cur)

  test "the cursor reads the source's length":
    discard pinExact(lSeqLen, cur)
    discard pinExact(lSeqLenOld, cur)

  test "a string cursor declines by name (a literal payload is copied at a write)":
    pinDecline(dStrSrc, cur, feLocalPragma, needle = "cursor of a string")
    pinDecline(dStrLit, cur, feLocalPragma, needle = "cursor of a string")

  test "a ref cursor":
    discard pinExact(lRefSrc, cur)
    discard pinExact(lRefSrcOld, cur)
    discard pinExact(lRefThrough, cur)
    discard pinExact(lRefThroughOld, cur)

  test "a cursor of a cursor, in a loop, unused":
    discard pinExact(lCursorOfCursor, cur)
    discard pinExact(lCursorOfCursorOld, cur)
    discard pinExact(lCursorLoop, cur)
    discard pinExact(lCursorLoopOld, cur)
    discard pinExact(lUnused, cur)

  test "a scalar cursor is a plain copy":
    discard pinExact(lScalar, cur)
    discard pinExact(lScalarOld, cur)

  test "an aggregate, a field, an element and a formal decline by name":
    pinDecline(dAggregate, cur, feLocalPragma, needle = "aggregate")
    pinDecline(dField, cur, feLocalPragma, needle = "not a plain local")
    pinDecline(dElem, cur, feLocalPragma, needle = "not a plain local")
    pinDecline(dFormal, cur, feLocalPragma, needle = "not a plain local")

  test "a source moved while the cursor is in scope declines":
    pinDecline(dSourceGrow, cur, feLocalPragma, needle = "dangles")
    pinDecline(dSourceWhole, cur, feLocalPragma, needle = "dangles")
    pinDecline(dCalleeGrow, cur, feLocalPragma, needle = "reached by a callee")
    pinDecline(dCalleeWhole, cur, feLocalPragma, needle = "reached by a callee")
    pinDecline(dRefReassign, cur, feLocalPragma, needle = "dangles")

  test "a cursor itself resized or passed on as `var`, or a nested routine, declines":
    pinDecline(dCursorAdd, cur, feLocalPragma, needle = "cursor is resized")
    pinDecline(dCursorVarArg, cur, feLocalPragma, needle = "cursor is resized")
    pinDecline(dNested, cur, feLocalPragma, needle = "cursor is resized")

  test "a write through a cursor of a global declines":
    pinDecline(dGlobalThrough, cur, feLocalPragma, needle = "written through")

  test "a cursor of a module-level ref declines":
    pinDecline(dGlobalRef, cur, feLocalPragma, needle = "module-level ref")
