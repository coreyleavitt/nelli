## RFC-0016 PRC-05n step 4b. A key type whose `hash` is the program's own.
##
## Nim's `Table` hashes a key with the `hash` its key type resolves to where
## the Table's routines are instantiated (`genHashImpl`'s open `hash`): an
## overload the program declares for the key type, `int` and `char`
## included, wins over `hashes.nim`'s. `tableWalkSim` lays the Table out
## with the standard library's hashes, so it applies only where the routine
## the instantiated `[]=` / `del` / `pop` / `take` reaches is `hashes.nim`'s;
## otherwise the walk takes the free, replay-gated order
## (`feTableIterOrder`). Every `hash` here maps every key to 0: the keys sit
## in insertion order from slot 0. With the standard hashes (64 slots,
## `tsymex_0016_prc05n_backshift`), ordinal 4 is at slot 3, 5 at 6, 7 at 6
## (or 7 past a 5). Every definite verdict is `pinFind`ed against the
## compiled run.
import std/[unittest, strutils, tables, hashes]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05n_userhash")

type E = enum e0, e1, e2, e3, e4, e5, e6, e7

proc hash(x: E): Hash = 0
proc hash(x: char): Hash = 0
proc hash(x: int): Hash = 0
proc hash(x: string): Hash = 0
  # `int` and `string`: not reached by the Table instances (see the tests).

# Inserted 7 then 4: every key collides, 7 is yielded first. The standard
# hashes would put 4 first (slot 3, 7 at slot 6).
proc enumFirst(n: int) =
  var t = initTable[E, int]()
  t[e7] = n
  t[e4] = n
  for k, v in t:
    if k == e7: symexTarget("sevenFirst")
    if k == e4: symexTarget("fourFirst")
    break

proc charFirst(n: int) =
  var t = initTable[char, int]()
  t['\7'] = n
  t['\4'] = n
  for k, v in t:
    if k == '\7': symexTarget("sevenFirst")
    if k == '\4': symexTarget("fourFirst")
    break

proc intFirst(n: int) =
  var t = initTable[int, int]()
  t[7] = n
  t[4] = n
  for k in t.keys:
    if k == 7: symexTarget("sevenFirst")
    if k == 4: symexTarget("fourFirst")
    break

proc strFirst(n: int) =
  var t = initTable[string, int]()
  t["a"] = n
  t["b"] = n
  for k, v in t:
    if k == "b": symexTarget("bFirst")
    if k == "a": symexTarget("aFirst")
    break

# A key type with the library's hash and its own `==` (the same equality).
# The layout is the standard one (4 at slot 3, 7 at slot 6), but the
# instance compares keys with the program's `==`, which neither the
# simulation nor the walk's Table reads (step 4e: the walk holds keys by
# value, Nim's lookup only under the library's `==`): `[]=` declines.
type F = enum f0, f1, f2, f3, f4, f5, f6, f7

proc `==`(a, b: F): bool = ord(a) == ord(b)

proc eqFirst(n: int) =
  var t = initTable[F, int]()
  t[f7] = n
  t[f4] = n
  for k, v in t:
    if k == f7: symexTarget("sevenFirst")
    if k == f4: symexTarget("fourFirst")
    break

# An `mpairs` view: 5 then 4 inserted, both at slot 0 and 1. Nim yields 5,
# and its `del` backshifts 4 into the view's slot. The standard hashes would
# yield 4 (slot 3, 5 at slot 6) and leave its slot empty.
proc enumView(n: int) =
  if n == 0 or n == 1: return
  var t = initTable[E, int]()
  t[e5] = 1
  t[e4] = n
  for k, v in t.mpairs:
    t.del(k)
    if v == n: symexTarget("moved")
    if v == 0: symexTarget("emptied")
    break

suite "tsymex_0016_prc05n_userhash":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 757

  test "an enum key with its own hash":
    check pinFind(enumFirst, tLabel("sevenFirst")).status == sxSat
    pinDecline(enumFirst, declKey, feTableIterOrder, tLabel("fourFirst"))

  test "a char key with its own hash":
    check pinFind(charFirst, tLabel("sevenFirst")).status == sxSat
    pinDecline(charFirst, declKey, feTableIterOrder, tLabel("fourFirst"))

  test "an int key with a module-local hash the instance does not reach":
    # Nim instantiates `Table[int, int]`'s routines once, where they are
    # first needed (the generic instance cache), and this module's `hash`
    # is not visible there: the instance calls `hashes.nim`'s, natively
    # too, and the walk stays exact.
    check pinFind(intFirst, tLabel("fourFirst")).status == sxSat
    check pinFind(intFirst, tLabel("sevenFirst")).status == sxUnsat

  test "a string key with a module-local hash the instance does not reach":
    # As the int key's: `Table[string, int]`'s instance was made before
    # this module's `hash(string)` and calls `hashes.nim`'s.
    check pinFind(strFirst, tLabel("bFirst")).status == sxSat
    check pinFind(strFirst, tLabel("aFirst")).status == sxUnsat

  test "an enum key with its own == and the library's hash":
    pinDecline(eqFirst, declKey, feUnsupportedOp, tLabel("fourFirst"))
    pinDecline(eqFirst, declKey, feUnsupportedOp, tLabel("sevenFirst"))

  test "an mpairs view over an enum key with its own hash":
    check pinFind(enumView, tLabel("moved")).status == sxSat
    pinDecline(enumView, declKey, feTableIterOrder, tLabel("emptied"))
