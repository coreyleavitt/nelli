## RFC-0016 HRV-85h -- the remainder of HRV-85g.
## (1) An `OrderedTable` in a heap-held tuple (`b.q[0][k] = 1`, `b` a ref
## object whose field is `(OrderedTable[int, int], int)`; the same through a
## `ptr`): the tuple is a heap cell value, its table held leaf-split with
## its insertion order as a seq element's is.
## (2) A `var` formal aliasing a global its argument's own call writes.
## (3) A pointer to a global the call writes by name.
## Native order (Nim 2.2.10, c and cpp): the call's argument runs first, then
## the element is written through the chain as it stands, so the in-callee
## write to the global is seen through the formal or the pointer, and the
## key it wrote comes first in the table's insertion order.
## Each exact shape is a `pinFind` (a native run on c and cpp) with an
## `sxSat` twin and an `sxUnsat` twin.
import std/[unittest, strutils, tables]
import nelli/symex
import ./s8cu_helpers

type
  TupBox = ref object
    q: (OrderedTable[int, int], int)
  Pair = (OrderedTable[int, int], int)

template keysOf(t: untyped): int =
  (block:
    var x = 0
    for k in t.keys: x = x * 10 + k
    x)

var gv: Pair
var gpp: ptr Pair

proc gk(): int = 3
proc bumpGv(): int =
  gv[0][7] = 7
  3

# ---- (1) an OrderedTable in a ref-held tuple ----
proc boxPlain(n: int) =
  let b = TupBox()
  b.q[0][3] = 1
  b.q[0][n] = 2
  if keysOf(b.q[0]) == 38: symexTarget("hit")
proc boxPlainNo(n: int) =
  if n < 0 or n > 9: return
  let b = TupBox()
  b.q[0][3] = 1
  b.q[0][n] = 2
  if n != 3 and keysOf(b.q[0]) != 30 + n: symexTarget("hit")
proc boxKeyCall(n: int) =
  let b = TupBox()
  b.q[0][gk()] = 1
  b.q[0][n] = 2
  if keysOf(b.q[0]) == 38 and b.q[0][3] == 1 and b.q[0][8] == 2:
    symexTarget("hit")
proc boxKeyCallNo(n: int) =
  if n < 0 or n > 9: return
  let b = TupBox()
  b.q[0][gk()] = 1
  b.q[0][n] = 2
  if n != 3 and (keysOf(b.q[0]) != 30 + n or b.q[0][3] != 1 or
                 b.q[0][n] != 2): symexTarget("hit")
proc ptrHeld(n: int) =
  gv = (initOrderedTable[int, int](), 0)
  gpp = addr gv
  gpp[][0][3] = 1
  gpp[][0][n] = 2
  if keysOf(gv[0]) == 38: symexTarget("hit")
proc ptrHeldNo(n: int) =
  if n < 0 or n > 9: return
  gv = (initOrderedTable[int, int](), 0)
  gpp = addr gv
  gpp[][0][3] = 1
  gpp[][0][n] = 2
  if n != 3 and keysOf(gv[0]) != 30 + n: symexTarget("hit")

proc paramBox(b: TupBox) =
  if b != nil and b.q[0].len == 2 and keysOf(b.q[0]) == 52 and b.q[1] == 7:
    symexTarget("hit")
proc paramBoxNo(b: TupBox) =
  if b != nil and b.q[0].len == 2 and b.q[1] == 7 and
     b.q[0].len + b.q[1] != 9: symexTarget("hit")
proc oneKeyBox(b: TupBox; n: int) =
  if b != nil:
    b.q[0][n] = 1
    if b.q[0].len == 0: symexTarget("hit")

# ---- (2) a var formal aliasing a global the call writes ----
proc viaVar(x: var Pair; n: int) =
  x[0][bumpGv()] = n
proc varAlias(n: int) =
  gv = (initOrderedTable[int, int](), 0)
  viaVar(gv, n)
  if keysOf(gv[0]) == 73 and gv[0][3] == 4: symexTarget("hit")
proc varAliasNo(n: int) =
  gv = (initOrderedTable[int, int](), 0)
  viaVar(gv, n)
  if keysOf(gv[0]) != 73 or gv[0][3] != n or gv[0][7] != 7:
    symexTarget("hit")

# ---- (3) a pointer to a global the call writes by name ----
proc ptrWrite(n: int) =
  gv = (initOrderedTable[int, int](), 0)
  let p = addr gv
  p[][0][bumpGv()] = n
  if keysOf(gv[0]) == 73 and gv[0][3] == 4: symexTarget("hit")
proc ptrWriteNo(n: int) =
  gv = (initOrderedTable[int, int](), 0)
  let p = addr gv
  p[][0][bumpGv()] = n
  if keysOf(gv[0]) != 73 or gv[0][3] != n or gv[0][7] != 7:
    symexTarget("hit")

const key = cellKey(faGeneric, "hrv85h_aliasheap")

template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template satTrusted(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxSat
    check r.trusted

suite "RFC-0016 HRV-85h: native ground truth":
  test "the order and the aliasing":
    let b = TupBox()
    b.q[0][gk()] = 1
    b.q[0][8] = 2
    check keysOf(b.q[0]) == 38
    gv = (initOrderedTable[int, int](), 0)
    viaVar(gv, 4)
    check keysOf(gv[0]) == 73
    check gv[0][3] == 4
    gv = (initOrderedTable[int, int](), 0)
    let p = addr gv
    p[][0][bumpGv()] = 4
    check keysOf(gv[0]) == 73

suite "RFC-0016 HRV-85h: an OrderedTable in a heap-held tuple":
  test "a ref-held tuple, a constant key":
    satTrusted boxPlain
    unsat boxPlainNo
  test "a ref-held tuple, a calling key":
    satTrusted boxKeyCall
    unsat boxKeyCallNo
  test "a ptr to a tuple":
    satTrusted ptrHeld
    unsat ptrHeldNo

  test "a ref parameter's tuple: a witness":
    satTrusted paramBox
    unsat paramBoxNo
  test "a store makes the table non-empty":
    unsat oneKeyBox

suite "RFC-0016 HRV-85h: aliasing a global the call writes":
  test "a var formal":
    satTrusted varAlias
    unsat varAliasNo
  test "a ptr":
    satTrusted ptrWrite
    unsat ptrWriteNo

suite "RFC-0016 HRV-85h: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 903
