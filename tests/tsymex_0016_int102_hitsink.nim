## RFC-0016 INT-102: a callee that holds a label, handed a Table slot (PRC-52)
## or a heap location by `var`.
##
## A label (`symexTarget`) is nelli's marker runtime: it records the hit in the
## capture frame and, inside a replay's child, reports it through the global
## proc value `symexHitSink` (RFC-0005 S8ct). Neither touches any memory of the
## program. Before INT-102 the walk read `symexHitSink` as a closure the callee
## reaches through a global, and declined every such call ("the callee reaches
## a closure through `symexHitSink`"), so a label in the callee alone made the
## call unknown. Natively the copy-in/write-back is exact there.
##
## Every definite verdict is `pinFind`: the compiled run replays each sat; each
## shape has a refuting twin that must be exact `sxUnsat`. A callee that
## reaches a REAL program closure through a global, or that captures the table,
## still declines by name.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

proc bumpL(x: var int) =       # a label, and nothing else of the program
  inc x
  if x == 5: symexTarget("in")

type B = ref object
  x: int

var gcb: proc () {.nimcall.}   # a program proc value, reached by name

proc bumpCb(x: var int) =      # a label, and a call through `gcb`
  if gcb != nil: gcb()
  inc x
  if x == 5: symexTarget("in")

# --- a Table slot (PRC-52) ---
proc h1(a: int) =
  var t = {"a": a}.toTable
  bumpL(t["a"])
  if t["a"] == 4: symexTarget("hit")
proc h1d(a: int) =
  if a > 100 or a < -100: return
  var t = {"a": a}.toTable
  bumpL(t["a"])
  if t["a"] != a + 1: symexTarget("hit")
proc h2(a: int) =              # the label in the callee itself
  var t = {"a": a}.toTable
  bumpL(t.mgetOrPut("a", 0))
proc h2d(a: int) =
  if a > 100 or a < -100: return
  var t = {"a": a}.toTable
  if a == 4: return
  bumpL(t["a"])

# --- a heap location (S8au) ---
proc p1(a: int) =
  var p = B(x: a)
  bumpL(p.x)
  if p.x == 4: symexTarget("hit")
proc p1d(a: int) =
  if a > 100 or a < -100: return
  var p = B(x: a)
  bumpL(p.x)
  if p.x != a + 1: symexTarget("hit")

# --- kept declined, by name ---
proc d1(a: int) =              # a real closure through a global
  var t = {"a": a}.toTable
  bumpCb(t["a"])
  if t["a"] == 4: symexTarget("hit")
proc d2(a: int) =              # a label in a callee that captures the table
  var t = {"a": a}.toTable
  proc inner(x: var int) =
    t["b"] = 1
    inc x
    if x == 5: symexTarget("in")
  inner(t["a"])
  if t["a"] == 4: symexTarget("hit")

let slotCell = cellKey(faCallShape, "varReturnActual")

suite "INT-102: the marker runtime is no closure of the program":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 855

  test "a Table slot to a callee with a label":
    check pinFind(h1, tLabel("hit")).status == sxSat
    check pinFind(h1d, tLabel("hit")).status == sxUnsat
    check pinFind(h2, tLabel("in")).status == sxSat
    check pinFind(h2d, tLabel("in")).status == sxUnsat

  test "a heap location to a callee with a label":
    check pinFind(p1, tLabel("hit")).status == sxSat
    check pinFind(p1d, tLabel("hit")).status == sxUnsat

  test "kept declined, by name":
    pinDecline(d1, slotCell, feUnsupportedOp,
               needle = "the callee reaches a closure through `gcb`")
    pinDecline(d2, slotCell, feUnsupportedOp,
               needle = "the callee captures its table")
