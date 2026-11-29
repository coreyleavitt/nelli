## RFC-0016 PRC-CALL part 5 (PRC-52): a stdlib Table slot (`t["a"]`,
## `t.mgetOrPut(k, d)`) handed to a user routine's `var` formal or receiver.
## Nim passes the slot's address; the walk copies the slot in (KeyError at the
## actual for `[]`, the insert for `mgetOrPut`), binds the formal to a
## temporary, and writes `t[k] = tmp` back on every exit. That equals Nim's
## only while the callee cannot reach the slot another way, so a call where
## it might declines by name (each exclusion is pinned below).
## Every definite verdict is pinned against the compiled program's own run.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

proc bump(x: var int) = inc x
proc setTo(x: var int; v: int) = x = v
proc grow(s: var seq[int]) = s.add 1
var gi: int
proc nextK(): string =
  inc gi
  "a"

proc s1(a: int) =       # t[k] as a var actual
  var t = {"a": a}.toTable
  bump(t["a"])
  if t["a"] == 4: symexTarget("hit")
proc s1d(a: int) =
  if a > 100 or a < -100: return
  var t = {"a": a}.toTable
  bump(t["a"])
  if t["a"] == a: symexTarget("hit")
proc s2(a: int) =       # an assignment through the formal
  var t = {"a": a}.toTable
  setTo(t["a"], 7)
  if t["a"] == 7 and a == 2: symexTarget("hit")
proc s3(a: int) =       # a missing key: KeyError, as natively
  var t = {"a": a}.toTable
  bump(t["b"])
  symexTarget("hit")
proc s4(a: int) =       # a variable key
  var t = {1: 10, 2: 20}.toTable
  bump(t[a])
  if t[1] == 11 and a == 1: symexTarget("hit")
proc s5(a: int) =       # the other slot is untouched
  var t = {"a": a, "b": 5}.toTable
  bump(t["a"])
  if t["b"] == 5 and t["a"] == 6: symexTarget("hit")
proc s5d(a: int) =
  if a > 100 or a < -100: return
  var t = {"a": a, "b": 5}.toTable
  bump(t["a"])
  if t["b"] == 6: symexTarget("hit")
proc s7(a: int) =       # a method-style call
  var t = {"a": a}.toTable
  t["a"].bump()
  if t["a"] == 4: symexTarget("hit")
proc s8(a: int) =       # a value that is a seq
  var t = {"a": @[a]}.toTable
  grow(t["a"])
  if t["a"].len == 2 and a == 3: symexTarget("hit")
proc s9(a: int) =       # the key call runs once
  var t = {"a": a}.toTable
  gi = 0
  bump(t[nextK()])
  if gi == 1 and t["a"] == 4: symexTarget("hit")
proc s9d(a: int) =
  if a > 100 or a < -100: return
  var t = {"a": a}.toTable
  gi = 0
  bump(t[nextK()])
  if gi == 2: symexTarget("hit")
proc m1(a: int) =       # mgetOrPut absent: inserts the default, then bumps
  var t = initTable[string, int]()
  bump(t.mgetOrPut("a", a))
  if t["a"] == 4 and t.len == 1: symexTarget("hit")
proc m2(a: int) =       # present: the default is not used
  var t = {"a": a}.toTable
  bump(t.mgetOrPut("a", 100))
  if t["a"] == 4 and t.len == 1: symexTarget("hit")
proc m2d(a: int) =
  if a > 100 or a < -100: return
  var t = {"a": a}.toTable
  bump(t.mgetOrPut("a", 100))
  if t["a"] == 101 and a != 100: symexTarget("hit")
proc m3(a: int) =       # an assignment through the formal
  var t = initTable[string, int]()
  setTo(t.mgetOrPut("b", 0), a)
  if t["b"] == 3 and t.len == 1: symexTarget("hit")
proc m4(a: int) =       # a seq value
  var t = initTable[string, seq[int]]()
  grow(t.mgetOrPut("a", @[a]))
  if t["a"].len == 2 and a == 3: symexTarget("hit")
proc m5(a: int) =       # the key call runs once
  var t = initTable[string, int]()
  gi = 0
  bump(t.mgetOrPut(nextK(), a))
  if gi == 1 and t["a"] == 4: symexTarget("hit")

# The callee writes, then raises: the slot keeps the write natively.
proc setRaise(x: var int) =
  x = 9
  raise newException(ValueError, "boom")
proc r1(a: int) =
  var t = {"a": a}.toTable
  try: setRaise(t["a"])
  except ValueError: discard
  if t["a"] == 9 and a == 3: symexTarget("hit")
proc r1d(a: int) =
  var t = {"a": a}.toTable
  try: setRaise(t["a"])
  except ValueError: discard
  if t["a"] == a and a != 9: symexTarget("hit")
# The key variable is another actual's `var`: declined by name (the `var`
# actual `k` is also reached through the slot's key).
proc setKey(x: var int; k: var string) =
  x = 7
  k = "b"
proc k1(a: int) =
  var t = {"a": a, "b": 0}.toTable
  var k = "a"
  setKey(t[k], k)
  if t["a"] == 7 and t["b"] == 0 and k == "b": symexTarget("hit")
# Exclusions: the callee may reach the slot, or the table, another way.
proc rab(x: var int; t: var Table[string, int]; k: string): int =
  t[k] = 50
  x
proc al1(a: int) =      # the slot and its table both reach the callee
  var t = {"a": a}.toTable
  let r = rab(t["a"], t, "a")
  if r == 50: symexTarget("hit")
var gt = {"a": 1}.toTable
proc touchG(x: var int) =
  gt["zz"] = 1       # may resize the table the slot lives in
  inc x
proc x1(a: int) =       # a global table
  gt = {"a": a}.toTable
  touchG(gt["a"])
  if gt["a"] == 4: symexTarget("hit")
proc runIt(x: var int; f: proc ()) =
  f()
  inc x
proc x2(a: int) =       # a closure over the table is another actual
  var t = {"a": a}.toTable
  proc touch() = t["a"] = 50
  runIt(t["a"], touch)
  if t["a"] == 51: symexTarget("hit")
proc x3(a: int) =       # a nested callee that captures the table
  var t = {"a": a}.toTable
  proc inner(x: var int) =
    t["a"] = 50
    inc x
  inner(t["a"])
  if t["a"] == 51: symexTarget("hit")
proc x4(t: var Table[string, int]; a: int) =   # a var parameter: caller's own
  t["a"] = a
  bump(t["a"])
  if t["a"] == 4: symexTarget("hit")
proc x4w(a: int) =
  var t = initTable[string, int]()
  x4(t, a)

let slotCell = cellKey(faCallShape, "varReturnActual")

suite "PRC-52 table slot":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 549

  test "t[k] as a var actual":
    check pinFind(s1, tLabel("hit")).status == sxSat
    check pinFind(s1d, tLabel("hit")).status == sxUnsat
    check pinFind(s2, tLabel("hit")).status == sxSat
    check pinFind(s3, tRaisedExn("KeyError")).status == sxRaised
    check pinFind(s4, tLabel("hit")).status == sxSat
    check pinFind(s5, tLabel("hit")).status == sxSat
    check pinFind(s5d, tLabel("hit")).status == sxUnsat
    check pinFind(s7, tLabel("hit")).status == sxSat
    check pinFind(s8, tLabel("hit")).status == sxSat

  test "the key call runs once":
    check pinFind(s9, tLabel("hit")).status == sxSat
    check pinFind(s9d, tLabel("hit")).status == sxUnsat

  test "mgetOrPut as a var actual":
    check pinFind(m1, tLabel("hit")).status == sxSat
    check pinFind(m2, tLabel("hit")).status == sxSat
    check pinFind(m2d, tLabel("hit")).status == sxUnsat
    check pinFind(m3, tLabel("hit")).status == sxSat
    check pinFind(m4, tLabel("hit")).status == sxSat
    check pinFind(m5, tLabel("hit")).status == sxSat

  test "a callee that writes then raises leaves the write":
    check pinFind(r1, tLabel("hit")).status == sxSat
    check pinFind(r1d, tLabel("hit")).status == sxUnsat

  test "a key variable another actual passes by var declines":
    pinDecline(k1, slotCell, feUnsupportedOp)

  test "a callee that may reach the slot another way declines":
    pinDecline(al1, slotCell, feUnsupportedOp)
    pinDecline(x1, slotCell, feUnsupportedOp)
    pinDecline(x2, slotCell, feUnsupportedOp)
    pinDecline(x3, slotCell, feUnsupportedOp)
    pinDecline(x4w, slotCell, feUnsupportedOp)

