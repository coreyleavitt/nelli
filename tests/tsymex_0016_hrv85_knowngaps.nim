## RFC-0016 HRV-85 -- the 0.9.0 known-gap list, re-verified at walker 614 on c
## with one `symexFind` probe per item, no source change.
##
## Exact at head (each `pinFind` natively on c and cpp, with a refuting twin):
##  * a generic callee (`gid[T]`, by inference and explicit) and a generic ref
##    object (`Box[int]`, local and parameter): the 0.9.0 "decline" is gone
##    (Cluster G, S8e);
##  * `new` of a ref with a `HashSet` field, and of an int-only ref;
##  * reassigning an object construction (a proc-field object and one holding a
##    `seq[Table]`);
##  * a `seq` parameter of 200 elements and a string of 100 (both under the
##    `maxSeqLen` of 128 for strings; a seq's length is not capped by it);
##  * `for` over a `Table` / `OrderedTable`: the `feTableIterOrder` hint rides
##    a verdict that is replayed against the real order (PRC-42f);
##  * `newSeq` at a length under 2^20, `unsafeNew` at the pointee's size;
##  * `{.push checks: off.}` inside a routine body.
## Named declines kept (HRV-85b; the `seq[Table]` field of a `new` ref is exact
## since walker 671, `tsymex_0016_hrv85b_seqtab`): `beSolverUndef` past `maxSeqLen` (a budget), a seq
## constructor past 2^20 and an `unsafeNew` under the pointee's size
## (`feUnsupportedOp`, ceilings never go up). Recorded, not changed:
## `maxRecursiveValueDepth = 2` is a const by design; the setjmp nil
## dereference is `tsymex_rfc0005_s8cu_nil_setjmp`'s (scoped to a setjmp build).
import std/[unittest, strutils, tables, sets]
import nelli/symex
import nelli/smt/dsl_typebridge
import ./s8cu_helpers

const key = cellKey(faGeneric, "hrv85_knowngaps")

proc gid[T](x: T): T = x
proc gen(n: int) =
  if gid(n) == 3: symexTarget("hit")
proc genNo(n: int) =
  if gid(n) == 3 and n == 4: symexTarget("hit")
proc genExp(n: int) =
  if gid[int](n) == 3 and gid("a") == "a": symexTarget("hit")
proc genExpNo(n: int) =
  if gid[int](n) == 3 and gid("a") == "b": symexTarget("hit")

type Box[T] = ref object
  v: T
  w: T
proc boxLoc(n: int) =
  let b = Box[int](v: n, w: 1)
  if b.v == 3: symexTarget("hit")
proc boxNo(n: int) =
  let b = Box[int](v: n, w: 1)
  if b.v == 3 and b.w == 2: symexTarget("hit")
proc boxPar(b: Box[int]) =
  if not b.isNil and b.v == 3: symexTarget("hit")
proc boxParNo(b: Box[int]) =
  if not b.isNil and b.v == 3 and b.v == 4: symexTarget("hit")

type
  SBox = ref object
    hs: HashSet[int]
    k: int
  IBox = ref object
    x: int
proc newSet(n: int) =
  let b = SBox(k: n)
  if b.hs.len == 0 and n == 1: symexTarget("hit")
proc newSetNo(n: int) =
  let b = SBox(k: n)
  if b.hs.len != 0 and n == 1: symexTarget("hit")
proc newInt(n: int) =
  var b: IBox
  new(b)
  if b.x == 0 and n == 1: symexTarget("hit")
proc newIntNo(n: int) =
  var b: IBox
  new(b)
  if b.x != 0 and n == 1: symexTarget("hit")

type
  PO = object
    f: proc (x: int): int {.nimcall.}
    a: int
  SO = object
    ys: seq[Table[int, int]]
    a: int
proc fid(x: int): int = x
proc reassignP(n: int) =
  var o = PO(f: fid, a: n)
  o = PO(f: fid, a: n + 1)
  if o.a == 3: symexTarget("hit")
proc reassignPNo(n: int) =
  if n > -100 and n < 100:
    var o = PO(f: fid, a: n)
    o = PO(f: fid, a: n + 1)
    if o.a == 3 and n == 5: symexTarget("hit")
proc reassignS(n: int) =
  var o = SO(a: n)
  o = SO(a: n + 1)
  if o.a == 3: symexTarget("hit")
proc reassignSNo(n: int) =
  if n > -100 and n < 100:
    var o = SO(a: n)
    o = SO(a: n + 1)
    if o.a == 3 and n == 5: symexTarget("hit")

proc seqLen(s: seq[int]) =
  if s.len == 200: symexTarget("hit")
proc seqLenNo(s: seq[int]) =
  if s.len == 200 and s.len == 201: symexTarget("hit")
proc strOk(s: string) =
  if s.len == 100: symexTarget("hit")
proc strOkNo(s: string) =
  if s.len == 100 and s.len == 101: symexTarget("hit")
proc strLong(s: string) =
  if s.len == 200: symexTarget("hit")

proc tabIter(n: int) =
  var t = initTable[int, int]()
  t[1] = 10; t[2] = 20
  var s = 0
  for k, v in t: s += v
  if s == 30 and n == 1: symexTarget("hit")
proc tabIterNo(n: int) =
  var t = initTable[int, int]()
  t[1] = 10; t[2] = 20
  var s = 0
  for k, v in t: s += v
  if s == 31 and n == 1: symexTarget("hit")
proc ordFirst(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = 10; t[2] = 20
  for k, v in t:
    if k == 1 and n == 1: symexTarget("hit")
    break
proc ordFirstNo(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = 10; t[2] = 20
  for k, v in t:
    if k == 2 and n == 1: symexTarget("hit")
    break

proc seqSmall(n: int) =
  let s = newSeq[int](n)
  if n == 5 and s.len == 5: symexTarget("hit")
proc seqSmallNo(n: int) =
  if n == 5:
    let s = newSeq[int](n)
    if s.len == 6: symexTarget("hit")
proc seqBig(n: int) =
  if n == 2000000:
    let s = newSeq[int](n)
    if s.len == 2000000: symexTarget("hit")

proc unsafeOk(k: int) =
  var p: ref int
  unsafeNew(p, 8)
  if p != nil: symexTarget("hit")
proc unsafeOkNo(k: int) =
  var p: ref int
  unsafeNew(p, 8)
  if p == nil: symexTarget("hit")
proc unsafeSmall(k: int) =
  var p: ref int
  unsafeNew(p, 1)
  if p != nil: symexTarget("hit")

proc pushBody(n: int) =
  {.push checks: off.}
  let x = n + 1
  {.pop.}
  if x == 3: symexTarget("hit")
proc pushBodyNo(n: int) =
  if n > -100 and n < 100:
    {.push checks: off.}
    let x = n + 1
    {.pop.}
    if x == 3 and n == 5: symexTarget("hit")

type
  ZDist = object
    ys: seq[Table[int, int]]
    x: int
  ZBox = ref object
    items: ZDist
    v: int
proc newZeroSeqTab(n: int) =
  let b = ZBox(v: n)
  if b.items.x == 7 and n == 1: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-85: exact at head":
  test "a generic callee, inferred and explicit":
    sat gen
    unsat genNo
    sat genExp
    unsat genExpNo
  test "a generic ref object, local":
    sat boxLoc
    unsat boxNo
  test "a generic ref object parameter":
    check symexFind(boxPar, tLabel("hit")).status == sxSat
    check symexFind(boxParNo, tLabel("hit")).status == sxUnsat
  test "new of a ref with a HashSet field, and of an int-only ref":
    sat newSet
    unsat newSetNo
    sat newInt
    unsat newIntNo
  test "reassigning an object construction":
    sat reassignP
    unsat reassignPNo
    sat reassignS
    unsat reassignSNo
  test "a seq of 200 and a string of 100 (under the caps)":
    sat seqLen
    unsat seqLenNo
    sat strOk
    unsat strOkNo
  test "for over a Table is replay-gated, an OrderedTable is its insertion order":
    sat tabIter
    unsat tabIterNo
    sat ordFirst
    # a local OrderedTable's order is its insertion order (PRC-42h): the first
    # key is 1, so the refutation is exact
    unsat ordFirstNo
  test "newSeq under 2^20 and unsafeNew at the pointee's size":
    sat seqSmall
    unsat seqSmallNo
    sat unsafeOk
    unsat unsafeOkNo
  test "push in a routine body":
    sat pushBody
    unsat pushBodyNo

suite "RFC-0016 HRV-85: named declines kept (HRV-85b)":
  test "a field of seq[Table] type in a new ref (exact since HRV-85b)":
    unsat newZeroSeqTab
  test "a string past maxSeqLen is a budget":
    pinDecline(strLong, key, beSolverUndef, needle = "maxSeqLen")
  test "a seq constructor past 2^20":
    pinDecline(seqBig, key, feUnsupportedOp, needle = "1048576")
  test "unsafeNew under the pointee's size":
    pinDecline(unsafeSmall, key, feUnsupportedOp, needle = "unsafeNew")
  test "maxRecursiveValueDepth is a const":
    check maxRecursiveValueDepth == 2

suite "RFC-0016 HRV-85: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 614
