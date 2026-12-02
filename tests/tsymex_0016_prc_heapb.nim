## RFC-0016 PRC-HEAPB (W-42, W-44, W-45, W-46). Every shape goes through
## `symexFind`, pinned against the compiled program.
##
## W-44: a `Table[K, ref T]` value is a heap address (the element sort of a
## seq of refs), so a lookup yields an address and the reachable cells follow
## heap identity.
## W-45: `of` on a value object is the compiler's test of the value's tag.
## W-46: a set by value is a copy of its bits, whatever its size.
## W-42: a char view beside its string is decided (`tsymex_0016_prc_strview`).
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  B = object of RootObj
    x: int
  D = object of B
    y: int
  E = object of D
    z: int
  Cell = ref object
    v: int
  Node = ref object
    v: int
    next: Node

let objCell = cellKey(axTypeClass, "object")
let strCell = cellKey(axTypeClass, "string")

# -- W-46: a set by value --
proc s1(k: int) =
  var a: set[char] = {'a'}
  var b = a
  b.incl('z')
  if 'z' in a: symexTarget("hit")
proc s1b(k: int) =
  var a: set[char] = {'a'}
  var b = a
  b.incl('z')
  if 'z' in b and 'a' in a and k == 3: symexTarget("hit")
proc s2(k: int) =
  var a: set[0..63] = {1}
  var b = a
  b.incl(k and 63)
  if b != a and k == 2: symexTarget("hit")
# a set over 8 bytes, copied and then written
proc bigCopy(s: set[0..255]; x: int): bool =
  var c = s
  c.incl(x)
  x in c
proc bigAdd(s: var set[0..255]; x: int) = s.incl(x)
proc b1(k: int) =
  var a: set[0..255]
  a.incl(1)
  discard bigCopy(a, 3)
  if 3 in a and k == 3: symexTarget("hit")
proc b1b(k: int) =
  var a: set[0..255]
  a.incl(1)
  if bigCopy(a, 3) and k == 3: symexTarget("hit")
proc b2(k: int) =
  var a: set[0..255]
  a.incl(1)
  bigAdd(a, 3)
  if 3 in a and 1 in a and k == 3: symexTarget("hit")
proc b2d(k: int) =
  var a: set[0..255]
  a.incl(1)
  bigAdd(a, 3)
  if 1 notin a: symexTarget("hit")
proc b3(k: int) =
  var a: set[0..255]
  a.incl(200)
  var b = a
  b.incl(k and 255)
  if (k and 255) in a and k == 5: symexTarget("hit")

# -- W-45: value objects and `of` --
proc d1(k: int) =
  let d = D(x: k, y: 7)
  let b: B = d
  if b.x == 3 and k == 3: symexTarget("hit")
proc d2(k: int) =
  let d = D(x: k, y: 7)
  var b: B = d
  b.x = 9
  if d.x == 9 and k != 9: symexTarget("hit")
proc d3(k: int) =
  let d = D(x: k, y: 7)
  let b: B = d
  if b of D and k == 3: symexTarget("hit")
proc o1(k: int) =
  let d = D(x: k, y: 7)
  if d of B and k == 3: symexTarget("hit")
proc o1d(k: int) =
  let d = D(x: k, y: 7)
  if not (d of B): symexTarget("hit")
proc o2(k: int) =
  let d = D(x: k, y: 7)
  if d of D and k == 3: symexTarget("hit")
proc o3(k: int) =
  let e = E(x: k, y: 7, z: 1)
  if e of D and e of B and e of E and k == 3: symexTarget("hit")
proc o3d(k: int) =
  let e = E(x: k, y: 7, z: 1)
  if not (e of D) or not (e of B): symexTarget("hit")
proc o4(k: int) =
  let b = B(x: k)
  if b of B and k == 3: symexTarget("hit")
proc o5(k: int) =
  let d = D(x: k, y: 7)
  let b: B = d
  if b of B and k == 3: symexTarget("hit")
proc o6(k: int) =
  let e = E(x: k, y: 7, z: 1)
  let d: D = e
  if d of D and d of B and k == 3: symexTarget("hit")
# a descendant of the static type reads the tag a value assignment copies (W-45b)
proc o7(k: int) =
  let b = B(x: k)
  if b of D and k == 3: symexTarget("hit")

# -- W-44: a Table whose value is a ref --
proc t1(k: int) =
  var t = initTable[int, Cell]()
  let c = Cell(v: 1)
  t[1] = c
  t[2] = c
  t[1].v = k
  if t[2].v == 3 and k == 3: symexTarget("hit")
proc t1d(k: int) =
  var t = initTable[int, Cell]()
  t[1] = Cell(v: 1)
  t[2] = Cell(v: 1)
  t[1].v = k
  if t[2].v == 3: symexTarget("hit")
proc t2(k: int) =
  var t = initTable[string, Cell]()
  t["a"] = Cell(v: k)
  if t.hasKey("a") and t["a"].v == 3 and k == 3: symexTarget("hit")
proc t2d(k: int) =
  var t = initTable[string, Cell]()
  t["a"] = Cell(v: k)
  if t.hasKey("b"): symexTarget("hit")
proc t3(k: int) =
  var t = initTable[int, Cell]()
  t[1] = nil
  if t[1].isNil and k == 3: symexTarget("hit")
proc t3d(k: int) =
  var t = initTable[int, Cell]()
  t[1] = Cell(v: k)
  if t[1].isNil: symexTarget("hit")
# a copy of the table shares the cells its values name
proc t4(k: int) =
  var t = initTable[int, Cell]()
  t[1] = Cell(v: 1)
  var u = t
  u[1].v = k
  if t[1].v == 3 and k == 3: symexTarget("hit")
proc t4d(k: int) =
  var t = initTable[int, Cell]()
  t[1] = Cell(v: 1)
  var u = t
  u[1] = Cell(v: k)
  if t[1].v == 3: symexTarget("hit")
proc t5(k: int) =
  var t = initTable[int, Cell]()
  t[1] = Cell(v: k)
  t.del(1)
  if t.len == 0 and not t.hasKey(1) and k == 3: symexTarget("hit")
proc t5d(k: int) =
  var t = initTable[int, Cell]()
  t[1] = Cell(v: k)
  t.del(1)
  if t.hasKey(1): symexTarget("hit")
# a symbolic key
proc t6(k: int) =
  if k < 0 or k > 100: return
  var t = initTable[int, Cell]()
  let c = Cell(v: 1)
  t[k] = c
  t[k + 1] = Cell(v: 2)
  if t[k].v == 1 and t[k + 1].v == 2 and k == 3: symexTarget("hit")
proc t6d(k: int) =
  if k < 0 or k > 100: return
  var t = initTable[int, Cell]()
  t[k] = Cell(v: 1)
  t[k + 1] = Cell(v: 2)
  if t[k].v == 2: symexTarget("hit")
# a list through the table
proc t7(k: int) =
  var t = initTable[int, Node]()
  let n = Node(v: k, next: Node(v: 2))
  t[0] = n
  if t[0].next.v == 2 and t[0].v == 3 and k == 3: symexTarget("hit")
# a free table of refs is a named decline: no witness reader
proc tp(t: Table[int, Cell]; k: int) =
  if t.hasKey(1) and k == 3: symexTarget("hit")

# -- W-42: an element view beside the whole --
proc vs(c: var char; s: string) =
  c = 'z'
  if s[0] == 'z': symexTarget("hit")
proc mkS(): string =   # an owned string: a literal's bytes are read-only natively
  result = newStringOfCap(8)
  result.add "abc"
proc w1(k: int) =
  var s = mkS()
  vs(s[0], s)
proc w2(k: int) =
  var s = mkS()
  if k == 1: vs(s[0], s)

suite "PRC-HEAPB":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 546
  test "W-46: a set is a copy of its bits":
    check pinFind(s1, tLabel("hit")).status == sxUnsat
    check pinFind(s1b, tLabel("hit")).status == sxSat
    check pinFind(s2, tLabel("hit")).status == sxSat
  test "W-46: a set over 8 bytes passed by pointer":
    check pinFind(b1, tLabel("hit")).status == sxUnsat
    check pinFind(b1b, tLabel("hit")).status == sxSat
    check pinFind(b2, tLabel("hit")).status == sxSat
    check pinFind(b2d, tLabel("hit")).status == sxUnsat
    check pinFind(b3, tLabel("hit")).status == sxUnsat
  test "W-45: a value object keeps its fields and its own copy":
    check pinFind(d1, tLabel("hit")).status == sxSat
    check pinFind(d2, tLabel("hit")).status == sxUnsat
  test "W-45: of its own type or an ancestor is a fact of the type":
    check pinFind(o1, tLabel("hit")).status == sxSat
    check pinFind(o1d, tLabel("hit")).status == sxUnsat
    check pinFind(o2, tLabel("hit")).status == sxSat
    check pinFind(o3, tLabel("hit")).status == sxSat
    check pinFind(o3d, tLabel("hit")).status == sxUnsat
    check pinFind(o4, tLabel("hit")).status == sxSat
    check pinFind(o5, tLabel("hit")).status == sxSat
    check pinFind(o6, tLabel("hit")).status == sxSat
  test "W-45: of a descendant reads the tag the copy kept (W-45b)":
    check pinFind(d3, tLabel("hit")).status == sxSat
    check pinFind(o7, tLabel("hit")).status == sxUnsat
  test "W-44: a Table value of ref type is a heap address":
    check pinFind(t1, tLabel("hit")).status == sxSat
    check pinFind(t1d, tLabel("hit")).status == sxUnsat
    check pinFind(t2, tLabel("hit")).status == sxSat
    check pinFind(t2d, tLabel("hit")).status == sxUnsat
    check pinFind(t3, tLabel("hit")).status == sxSat
    check pinFind(t3d, tLabel("hit")).status == sxUnsat
  test "W-44: a copy of the table shares its cells":
    check pinFind(t4, tLabel("hit")).status == sxSat
    check pinFind(t4d, tLabel("hit")).status == sxUnsat
  test "W-44: del, symbolic keys and a chain through a value":
    check pinFind(t5, tLabel("hit")).status == sxSat
    check pinFind(t5d, tLabel("hit")).status == sxUnsat
    check pinFind(t6, tLabel("hit")).status == sxSat
    check pinFind(t6d, tLabel("hit")).status == sxUnsat
    check pinFind(t7, tLabel("hit")).status == sxSat
  test "W-44: a free table of refs declines by name":
    let r = symexFind(tp, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxUnknown
    check r.errors.named(feUnsupportedWitnessType)
  test "W-42: a char view beside its string is decided (PRC-STRVIEW)":
    check pinFind(w1, tLabel("hit")).status == sxSat
    check pinFind(w2, tLabel("hit")).status == sxSat
