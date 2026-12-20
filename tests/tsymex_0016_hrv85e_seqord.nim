## RFC-0016 HRV-85e -- the remainder of HRV-85d.
## (1) An `OrderedTable` returned by a call carries the insertion order the
## callee's body built: `s.add t31()` and `let t = t31()` iterate in that
## order, exact. A callee returning a table whose order is unknown (its own
## parameter's) keeps the free, replay-gated order (`feTableIterOrder`).
## (2) An insert into a seq-of-Table element through a field
## (`b.ys[0][k] = v`, `b` a ref or `o` a value object) is lowered as a local
## `s[0][k] = v` is: the element is read (its IndexDefect forked), the
## Table's `[]=` applied, and the element written back through the field.
## Each exact shape is a `pinFind` (a native run on c and cpp) with an
## `sxSat` (or `sxRaised`) twin and an `sxUnsat` twin.
import std/[unittest, strutils, tables]
import nelli/symex
import ./s8cu_helpers

type
  SO = object
    ys: seq[OrderedTable[int, int]]
    a: int
  OBox = ref object
    ys: seq[OrderedTable[int, int]]
    v: int
  TBox = ref object
    ts: seq[Table[int, int]]
    v: int
  Outer = ref object
    inner: SO

proc t31(): OrderedTable[int, int] =
  result = initOrderedTable[int, int]()
  result[3] = 1
  result[1] = 2

proc tSym(n: int): OrderedTable[int, int] =
  ## A symbolic key inserted first, 5 second.
  result[n] = 1
  result[5] = 2

proc tBranch(n: int): OrderedTable[int, int] =
  ## Two return paths, two orders.
  if n > 0:
    result[3] = 1
    result[1] = 2
  else:
    result[1] = 2
    result[3] = 1

proc tPass(t: OrderedTable[int, int]): OrderedTable[int, int] =
  ## Returns its parameter: the order the caller passed.
  result = t
  result[9] = 0

proc tParRet(t: OrderedTable[int, int]): OrderedTable[int, int] = t

template add31(s: untyped) =
  block:
    var t = initOrderedTable[int, int]()
    t[3] = 1
    t[1] = 2
    s.add t

# ---- (1) a call's result carries its order ----
proc callRes(n: int) =
  var s: seq[OrderedTable[int, int]]
  s.add t31()
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 31 and n == 1: symexTarget("hit")
proc callResNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  s.add t31()
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 13: symexTarget("hit")
proc callLet(n: int) =
  let t = t31()
  var x = 0
  for k in t.keys: x = x * 10 + k
  if x == 31 and n == 1: symexTarget("hit")
proc callLetNo(n: int) =
  let t = t31()
  var x = 0
  for k in t.keys: x = x * 10 + k
  if x == 13: symexTarget("hit")
proc callIns(n: int) =
  var t = t31()
  t[7] = 0
  var x = 0
  for k in t.keys: x = x * 10 + k
  if x == 317 and n == 1: symexTarget("hit")
proc callInsNo(n: int) =
  var t = t31()
  t[7] = 0
  var x = 0
  for k in t.keys: x = x * 10 + k
  if x != 317: symexTarget("hit")
proc callSym(n: int) =
  if n != 5:
    let t = tSym(n)
    var first = -1
    for k in t.keys:
      first = k
      break
    if first == n and n == 2: symexTarget("hit")
proc callSymNo(n: int) =
  if n != 5:
    let t = tSym(n)
    var first = -1
    for k in t.keys:
      first = k
      break
    if first == 5: symexTarget("hit")
proc callBranch(n: int) =
  let t = tBranch(n)
  var x = 0
  for k in t.keys: x = x * 10 + k
  if x == 13 and n == -2: symexTarget("hit")
proc callBranchNo(n: int) =
  let t = tBranch(n)
  var x = 0
  for k in t.keys: x = x * 10 + k
  if (x == 13 and n > 0) or (x == 31 and n <= 0): symexTarget("hit")
proc callPass(n: int) =
  var u = initOrderedTable[int, int]()
  u[4] = 0
  u[2] = 0
  let t = tPass(u)
  var x = 0
  for k in t.keys: x = x * 10 + k
  if x == 429 and n == 1: symexTarget("hit")
proc callPassNo(n: int) =
  var u = initOrderedTable[int, int]()
  u[4] = 0
  u[2] = 0
  let t = tPass(u)
  var x = 0
  for k in t.keys: x = x * 10 + k
  if x != 429: symexTarget("hit")
proc callSeqLit(n: int) =
  let s = @[t31()]
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 31 and n == 1: symexTarget("hit")
proc callSeqLitNo(n: int) =
  let s = @[t31()]
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 13: symexTarget("hit")
proc callField(n: int) =
  var o = SO(a: n)
  o.ys.add t31()
  var x = 0
  for k in o.ys[0].keys: x = x * 10 + k
  if x == 31 and n == 1: symexTarget("hit")
proc callFieldNo(n: int) =
  var o = SO(a: n)
  o.ys.add t31()
  var x = 0
  for k in o.ys[0].keys: x = x * 10 + k
  if x == 13: symexTarget("hit")
# a callee returning its parameter's table: the order is the parameter's,
# unknown (free); two keys have only two orders, so the refutation holds
# the fold masks each key: `x * 10 + k` over a free key also overflows
# natively (INT-113), which says nothing about the order under test
proc parRet(t: OrderedTable[int, int]) =
  let u = tParRet(t)
  if u.len == 2:
    var x = 0
    for k in u.keys: x = x * 10 + (k and 15)
    if x == 13: symexTarget("hit")
proc parRetWide(t: OrderedTable[int, int]) =
  let u = tParRet(t)
  if u.len == 2:
    var x = 0
    for k in u.keys: x = x * 10 + k
    if x == 13: symexTarget("hit")
proc parRetNo(t: OrderedTable[int, int]) =
  let u = tParRet(t)
  if u.len == 2 and u.hasKey(1) and u.hasKey(3):
    var x = 0
    for k in u.keys: x = x * 10 + k
    if x != 13 and x != 31: symexTarget("hit")

# RFC-0016 HRV-85e-b: a parameter's own keys {1, 3}, iterated in the free
# order; each order is a different target, so at most one of them is the
# order a witness inserting its keys in Nim's hash order would iterate. The
# witness inserts them in the order the model chose, so both replay.
proc parOrd(t: OrderedTable[int, int]; want: int) =
  if t.len == 2 and t.hasKey(1) and t.hasKey(3):
    var x = 0
    for k in t.keys: x = x * 10 + k
    if x == want: symexTarget("hit")
proc parOrd13(t: OrderedTable[int, int]) = parOrd(t, 13)
proc parOrd31(t: OrderedTable[int, int]) = parOrd(t, 31)
proc parOrd33(t: OrderedTable[int, int]) = parOrd(t, 33)
proc parRetOrd31(t: OrderedTable[int, int]) =
  let u = tParRet(t)
  if u.len == 2 and u.hasKey(1) and u.hasKey(3):
    var x = 0
    for k in u.keys: x = x * 10 + k
    if x == 31: symexTarget("hit")

# ---- (2) an indexed Table store through a field ----
proc boxIdx(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0][7] = 0
  if b.ys[0].len == 3 and b.ys[0][7] == 0 and n == 1: symexTarget("hit")
proc boxIdxNo(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0][7] = 0
  if b.ys[0].len != 3 or not b.ys[0].hasKey(7): symexTarget("hit")
proc boxIdxOrd(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0][7] = n
  var x = 0
  for k in b.ys[0].keys: x = x * 10 + k
  if x == 317 and b.ys[0][7] == 4: symexTarget("hit")
proc boxIdxOrdNo(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0][7] = n
  var x = 0
  for k in b.ys[0].keys: x = x * 10 + k
  if x == 731 or x == 371: symexTarget("hit")
proc boxIdxOver(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0][3] = 9
  var x = 0
  for k in b.ys[0].keys: x = x * 10 + k
  if x == 31 and b.ys[0][3] == 9 and n == 1: symexTarget("hit")
proc boxIdxOverNo(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0][3] = 9
  var x = 0
  for k in b.ys[0].keys: x = x * 10 + k
  if x == 13 or b.ys[0][3] != 9: symexTarget("hit")
proc boxDel(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0].del(3)
  b.ys[0][3] = 4
  var x = 0
  for k in b.ys[0].keys: x = x * 10 + k
  if x == 13 and n == 1: symexTarget("hit")
proc boxDelNo(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0].del(3)
  b.ys[0][3] = 4
  var x = 0
  for k in b.ys[0].keys: x = x * 10 + k
  if x == 31: symexTarget("hit")
# a symbolic index: out of range is the IndexDefect, before the store
proc boxSymIx(i: int) =
  let b = OBox(v: 1)
  add31(b.ys)
  b.ys[i][7] = 0
  if b.ys[0].len == 3: symexTarget("hit")
proc boxSymIxNo(i: int) =
  ## In range only: an out-of-range `i` raises (`sxRaised` outranks an
  ## unreached label), so the refutation guards it, the index still symbolic.
  let b = OBox(v: 1)
  add31(b.ys)
  if i >= 0 and i < b.ys.len:
    b.ys[i][7] = 0
    if b.ys[0].len != 3: symexTarget("hit")
proc boxSymIxRaise(i: int) =
  let b = OBox(v: 1)
  add31(b.ys)
  b.ys[i][7] = 0
proc boxSymIxRaiseNo(i: int) =
  let b = OBox(v: 1)
  add31(b.ys)
  if i == 0:
    b.ys[i][7] = 0
# a seq of plain Tables through a ref field
proc tboxIdx(n: int) =
  let b = TBox(v: n)
  b.ts.add initTable[int, int]()
  b.ts[0][7] = n
  if b.ts[0].len == 1 and b.ts[0][7] == 6: symexTarget("hit")
proc tboxIdxNo(n: int) =
  let b = TBox(v: n)
  b.ts.add initTable[int, int]()
  b.ts[0][7] = n
  if b.ts[0].len != 1 or b.ts[0][7] != n: symexTarget("hit")
# a value object's field, and a field of a field behind a ref
proc objIdx(n: int) =
  var o = SO(a: n)
  add31(o.ys)
  o.ys[0][7] = 0
  var x = 0
  for k in o.ys[0].keys: x = x * 10 + k
  if x == 317 and n == 1: symexTarget("hit")
proc objIdxNo(n: int) =
  var o = SO(a: n)
  add31(o.ys)
  o.ys[0][7] = 0
  var x = 0
  for k in o.ys[0].keys: x = x * 10 + k
  if x != 317: symexTarget("hit")
proc outerIdx(n: int) =
  let b = Outer()
  add31(b.inner.ys)
  b.inner.ys[0][7] = n
  if b.inner.ys[0].len == 3 and b.inner.ys[0][7] == 2: symexTarget("hit")
proc outerIdxNo(n: int) =
  let b = Outer()
  add31(b.inner.ys)
  b.inner.ys[0][7] = n
  if b.inner.ys[0].len != 3 or b.inner.ys[0][7] != n: symexTarget("hit")


template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template satTrusted(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxSat
    check r.trusted

suite "RFC-0016 HRV-85e: native ground truth":
  test "the orders the pins expect":
    var x = 0
    for k in t31().keys: x = x * 10 + k
    check x == 31
    var s: seq[OrderedTable[int, int]]
    s.add t31()
    x = 0
    for k in s[0].keys: x = x * 10 + k
    check x == 31
    x = 0
    for k in tBranch(-2).keys: x = x * 10 + k
    check x == 13
    var u = initOrderedTable[int, int]()
    u[4] = 0
    u[2] = 0
    x = 0
    for k in tPass(u).keys: x = x * 10 + k
    check x == 429
    let b = OBox(v: 1)
    add31(b.ys)
    b.ys[0][7] = 0
    b.ys[0][3] = 9
    x = 0
    for k in b.ys[0].keys: x = x * 10 + k
    check x == 317
    check b.ys[0][3] == 9
    b.ys[0].del(3)
    b.ys[0][3] = 4
    x = 0
    for k in b.ys[0].keys: x = x * 10 + k
    check x == 173
    expect IndexDefect:
      b.ys[1][7] = 0

suite "RFC-0016 HRV-85e: a call's result carries its order":
  test "added to a seq":
    satTrusted callRes
    unsat callResNo
  test "bound by let":
    satTrusted callLet
    unsat callLetNo
  test "inserted into after the call":
    satTrusted callIns
    unsat callInsNo
  test "a symbolic key the callee inserted first":
    satTrusted callSym
    unsat callSymNo
  test "two return paths, two orders":
    satTrusted callBranch
    unsat callBranchNo
  test "a callee returning its local-ordered argument":
    satTrusted callPass
    unsat callPassNo
  test "in a seq literal":
    satTrusted callSeqLit
    unsat callSeqLitNo
  test "added to an object's field":
    satTrusted callField
    unsat callFieldNo
  test "a callee returning a parameter's table keeps the free order":
    sat parRet
    unsat parRetNo
  test "a parameter's free order is the order its witness inserts":
    let r13 = pinFind(parOrd13, tLabel("hit"))
    check r13.status == sxSat
    let r31 = pinFind(parOrd31, tLabel("hit"))
    check r31.status == sxSat
    let rRet = pinFind(parRetOrd31, tLabel("hit"))
    check rRet.status == sxSat
    let r33 = pinFind(parOrd33, tLabel("hit"))
    check r33.status == sxUnsat
  test "an unmasked fold over a free key is hit or overflows, both native":
    # `x * 10 + k` overflows natively on two large keys (INT-113), and also
    # reaches 13 on others (1885799881131009, -18857998811310077): the walker
    # may report either, each replayed natively by pinFind
    check pinFind(parRetWide, tLabel("hit")).status in {sxSat, sxRaised}

suite "RFC-0016 HRV-85e: an indexed Table store through a field":
  test "a ref field, insert":
    sat boxIdx
    unsat boxIdxNo
  test "a ref field, insertion order":
    satTrusted boxIdxOrd
    unsat boxIdxOrdNo
  test "a ref field, overwrite keeps its place":
    sat boxIdxOver
    unsat boxIdxOverNo
  test "a ref field, del then re-insert":
    sat boxDel
    unsat boxDelNo
  test "a symbolic index":
    sat boxSymIx
    unsat boxSymIxNo
    check pinFind(boxSymIxRaise, tRaisedExn("IndexDefect")).status == sxRaised
    check pinFind(boxSymIxRaiseNo, tRaisedExn("IndexDefect")).status == sxUnsat
  test "a seq of plain Tables through a ref field":
    sat tboxIdx
    unsat tboxIdxNo
  test "a value object's field":
    sat objIdx
    unsat objIdxNo
  test "a field of a field behind a ref":
    sat outerIdx
    unsat outerIdxNo

suite "RFC-0016 HRV-85e: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 688
  test "the witness free-order floor (HRV-85e-b)":
    check parseInt(symexWalkerVersion) >= 987
