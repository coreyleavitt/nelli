## RFC-0016 HRV-85b -- a `seq[Table[K, V]]` is held leaf-split, as a seq of
## seqs is (`isTreeSeqElemTy`): one `Int -> leaf` array per leaf of the Table
## (data, present, len). Its zero is the empty seq, so a `new` of a ref (or an
## object) with such a field is no longer `heNewFieldZeroUnsupported`, and
## `len`, `add`, an indexed read, an indexed Table store, `pop`, `setLen`,
## `newSeq`, `for` and a Table copied into the seq (a value, not an alias)
## decide. Each exact shape is a `pinFind` (native run on c and cpp) with an
## `sxSat` and an `sxUnsat` twin. Kept declined by name: a `CountTable` element (a `HashSet` one is HRV-85c, an
## `OrderedTable` one HRV-85d; `seq[CountTable[int]]` is the shared unbacked carrier since HRV-85d).
## Recorded, not changed: the budgets (`maxSeqLen`, `seqQueryRLimit`,
## `maxModelledInitialSize`), `unsafeNew` under the pointee's size, and a
## parameter `Table`'s iteration order (`feTableIterOrder`).
import std/[unittest, strutils, tables, sets]
import nelli/symex
import nelli/smt/dsl_typebridge
import ./s8cu_helpers

const key = cellKey(faGeneric, "hrv85b_seqtab")

type
  SO = object
    ys: seq[Table[int, int]]
    a: int
  ZDist = object
    ys: seq[Table[int, int]]
    x: int
  ZBox = ref object
    items: ZDist
    v: int
  SBox = ref object
    ys: seq[Table[int, int]]
    v: int
  SBoxS = ref object
    ys: seq[Table[string, int]]
    v: int

proc locLen(n: int) =
  var s: seq[Table[int, int]]
  if s.len == 0 and n == 1: symexTarget("hit")
proc locLenNo(n: int) =
  var s: seq[Table[int, int]]
  if s.len != 0 and n == 1: symexTarget("hit")
proc locAdd(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[1] = n
  s.add t
  if s.len == 1 and s[0][1] == 5: symexTarget("hit")
proc locAddNo(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[1] = n
  s.add t
  if s.len == 1 and s[0][1] == 5 and n == 6: symexTarget("hit")
proc copySem(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[1] = 5
  s.add t
  t[1] = 9
  if s[0][1] == 5 and n == 1: symexTarget("hit")
proc copySemNo(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[1] = 5
  s.add t
  t[1] = 9
  if s[0][1] == 9 and n == 1: symexTarget("hit")
proc newSq(n: int) =
  if n > 0 and n < 4:
    var s = newSeq[Table[int, int]](n)
    if s.len == n and s[0].len == 0: symexTarget("hit")
proc newSqNo(n: int) =
  if n > 0 and n < 4:
    var s = newSeq[Table[int, int]](n)
    if s[0].len != 0: symexTarget("hit")
proc oob(n: int) =
  var s: seq[Table[int, int]]
  try:
    discard s[n]
  except IndexDefect:
    if n == 0: symexTarget("hit")
proc oobNo(n: int) =
  var s = newSeq[Table[int, int]](2)
  try:
    discard s[n]
  except IndexDefect:
    if n == 1: symexTarget("hit")
proc stor(n: int) =
  var s = newSeq[Table[int, int]](2)
  s[1][3] = n
  if s[1][3] == 7 and s[0].len == 0: symexTarget("hit")
proc storNo(n: int) =
  var s = newSeq[Table[int, int]](2)
  s[1][3] = n
  if s[1][3] == 7 and s[0].len == 1: symexTarget("hit")
proc two(n: int) =
  if n > 0 and n < 100:
    var s: seq[Table[int, int]]
    var t = initTable[int, int]()
    t[n] = 1
    s.add t
    t[n + 1] = 2
    s.add t
    if s.len == 2 and s[0].len == 1 and s[1].len == 2 and n == 4:
      symexTarget("hit")
proc twoNo(n: int) =
  if n > 0 and n < 100:
    var s: seq[Table[int, int]]
    var t = initTable[int, int]()
    t[n] = 1
    s.add t
    t[n + 1] = 2
    s.add t
    if s[0].len == 2 and n == 4: symexTarget("hit")
proc hk(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[n] = 1
  s.add t
  if s[0].hasKey(3) and n == 3: symexTarget("hit")
proc hkNo(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[n] = 1
  s.add t
  if s[0].hasKey(3) and n == 4: symexTarget("hit")
proc forIt(n: int) =
  if n > -100 and n < 100:
    var s: seq[Table[int, int]]
    var t = initTable[int, int]()
    t[1] = n
    s.add t
    s.add t
    var tot = 0
    for x in s: tot += x[1]
    if tot == 10: symexTarget("hit")
proc forItNo(n: int) =
  if n > -100 and n < 100:
    var s: seq[Table[int, int]]
    var t = initTable[int, int]()
    t[1] = n
    s.add t
    s.add t
    var tot = 0
    for x in s: tot += x[1]
    if tot == 10 and n == 4: symexTarget("hit")
proc popIt(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[1] = n
  s.add t
  let u = s.pop()
  if s.len == 0 and u[1] == 3: symexTarget("hit")
proc popItNo(n: int) =
  var s: seq[Table[int, int]]
  var t = initTable[int, int]()
  t[1] = n
  s.add t
  let u = s.pop()
  if s.len == 1 and u[1] == 3: symexTarget("hit")
proc setl(n: int) =
  var s: seq[Table[int, int]]
  s.setLen(2)
  if s.len == 2 and s[1].len == 0 and n == 1: symexTarget("hit")
proc setlNo(n: int) =
  var s: seq[Table[int, int]]
  s.setLen(2)
  if s.len == 2 and s[1].len == 1 and n == 1: symexTarget("hit")
proc strTab(n: int) =
  var s: seq[Table[string, int]]
  var t = initTable[string, int]()
  t["a"] = n
  s.add t
  if s[0]["a"] == 5: symexTarget("hit")
proc strTabNo(n: int) =
  var s: seq[Table[string, int]]
  var t = initTable[string, int]()
  t["a"] = n
  s.add t
  if s[0]["a"] == 5 and n == 6: symexTarget("hit")
# an object holding the seq, by value
proc objLen(n: int) =
  var o = SO(a: n)
  if o.ys.len == 0 and n == 1: symexTarget("hit")
proc objLenNo(n: int) =
  var o = SO(a: n)
  if o.ys.len != 0 and n == 1: symexTarget("hit")
proc objAdd(n: int) =
  var o = SO(a: n)
  var t = initTable[int, int]()
  t[1] = n
  o.ys.add t
  if o.ys.len == 1 and o.ys[0][1] == 5: symexTarget("hit")
proc objAddNo(n: int) =
  var o = SO(a: n)
  var t = initTable[int, int]()
  t[1] = n
  o.ys.add t
  if o.ys.len == 1 and o.ys[0][1] == 5 and n == 6: symexTarget("hit")
# a `new` ref holding it (the HRV-85b target)
proc zbX(n: int) =
  let b = ZBox(v: n)
  if b.items.x == 0 and b.items.ys.len == 0 and n == 1: symexTarget("hit")
proc zbXNo(n: int) =
  let b = ZBox(v: n)
  if b.items.x == 7 and n == 1: symexTarget("hit")
proc sbLen(n: int) =
  let b = SBox(v: n)
  if b.ys.len == 0 and n == 1: symexTarget("hit")
proc sbLenNo(n: int) =
  let b = SBox(v: n)
  if b.ys.len != 0 and n == 1: symexTarget("hit")
proc sbNew(n: int) =
  var b: SBox
  new(b)
  if b.ys.len == 0 and b.v == 0 and n == 1: symexTarget("hit")
proc sbNewNo(n: int) =
  var b: SBox
  new(b)
  if b.ys.len == 0 and b.v == 1 and n == 1: symexTarget("hit")
proc sbAdd(n: int) =
  let b = SBox(v: n)
  var t = initTable[int, int]()
  t[1] = n
  b.ys.add t
  if b.ys.len == 1 and b.ys[0][1] == 5: symexTarget("hit")
proc sbAddNo(n: int) =
  let b = SBox(v: n)
  var t = initTable[int, int]()
  t[1] = n
  b.ys.add t
  if b.ys.len == 1 and b.ys[0][1] == 5 and n == 6: symexTarget("hit")
proc sbAddS(n: int) =
  let b = SBoxS(v: n)
  var t = initTable[string, int]()
  t["a"] = n
  b.ys.add t
  if b.ys.len == 1 and b.ys[0]["a"] == 5: symexTarget("hit")
proc sbAddSNo(n: int) =
  let b = SBoxS(v: n)
  var t = initTable[string, int]()
  t["a"] = n
  b.ys.add t
  if b.ys.len == 1 and b.ys[0]["a"] == 5 and n == 6: symexTarget("hit")
proc sbRead(n: int) =
  let b = SBox(v: n)
  if b.ys.len > 0 and b.ys[0][1] == 5: symexTarget("hit")

# the element's own value kinds
proc tabSeqVal(n: int) =
  var s: seq[Table[int, seq[int]]]
  var t = initTable[int, seq[int]]()
  t[1] = @[n]
  s.add t
  if s[0][1][0] == 5: symexTarget("hit")
proc tabSeqValNo(n: int) =
  var s: seq[Table[int, seq[int]]]
  var t = initTable[int, seq[int]]()
  t[1] = @[n]
  s.add t
  if s[0][1][0] == 5 and n == 6: symexTarget("hit")
proc tabStrVal(n: int) =
  var s: seq[Table[int, string]]
  var t = initTable[int, string]()
  t[1] = "a"
  s.add t
  if s[0][1] == "a" and n == 1: symexTarget("hit")
proc tabStrValNo(n: int) =
  var s: seq[Table[int, string]]
  var t = initTable[int, string]()
  t[1] = "a"
  s.add t
  if s[0][1] == "b" and n == 1: symexTarget("hit")
proc tupSeq(n: int) =
  var s: seq[(Table[int, int], int)]
  var t = initTable[int, int]()
  t[1] = n
  s.add (t, 1)
  if s[0][0][1] == 5: symexTarget("hit")
proc tupSeqNo(n: int) =
  var s: seq[(Table[int, int], int)]
  var t = initTable[int, int]()
  t[1] = n
  s.add (t, 1)
  if s[0][0][1] == 5 and n == 6: symexTarget("hit")
# a ref parameter holding it: the elements are the model's, rendered by the
# heap snapshot
proc parLen(b: SBox) =
  if not b.isNil and b.ys.len == 2: symexTarget("hit")
proc parLenNo(b: SBox) =
  if not b.isNil and b.ys.len == 2 and b.ys.len == 3: symexTarget("hit")
# declines kept by name
proc parSeq(s: seq[Table[int, int]]) =
  if s.len == 2: symexTarget("hit")
proc parSeqNo(s: seq[Table[int, int]]) =
  if s.len == 2 and s.len == 3: symexTarget("hit")
proc parSeqC(s: seq[Table[int, int]]) =
  if s.len == 2 and s[0].len == 0 and s[1].hasKey(3) and s[1][3] == 7:
    symexTarget("hit")
proc parSeqCNo(s: seq[Table[int, int]]) =
  if s.len == 2 and s[1].hasKey(3) and s[1][3] == 7 and s[1][3] == 8:
    symexTarget("hit")
proc objPar(o: SO) =
  if o.ys.len == 2: symexTarget("hit")
proc objParNo(o: SO) =
  if o.ys.len == 2 and o.ys.len == 3: symexTarget("hit")
proc objParC(o: SO) =
  if o.ys.len == 1 and o.ys[0].hasKey(4) and o.ys[0][4] == 9 and o.a == 2:
    symexTarget("hit")
proc cntTab(n: int) =
  var s: seq[CountTable[int]]
  if s.len == 0 and n == 1: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-85b: seq[Table] exact":
  test "len of an empty local":
    sat locLen
    unsat locLenNo
  test "add and an indexed read":
    sat locAdd
    unsat locAddNo
  test "a Table added is a copy":
    sat copySem
    unsat copySemNo
  test "newSeq, an element is the empty table":
    sat newSq
    unsat newSqNo
  test "an out-of-bounds index raises":
    sat oob
    unsat oobNo
  test "an indexed Table store":
    sat stor
    unsat storNo
  test "two adds, a length per element":
    sat two
    unsat twoNo
  test "hasKey on an element":
    sat hk
    unsat hkNo
  test "for over the seq":
    sat forIt
    unsat forItNo
  test "pop":
    sat popIt
    unsat popItNo
  test "setLen":
    sat setl
    unsat setlNo
  test "a string-keyed element":
    sat strTab
    unsat strTabNo
  test "an object field, by value":
    sat objLen
    unsat objLenNo
    sat objAdd
    unsat objAddNo
  test "a field of a new ref (was heNewFieldZeroUnsupported)":
    sat zbX
    unsat zbXNo
    sat sbLen
    unsat sbLenNo
    sat sbNew
    unsat sbNewNo
    sat sbAdd
    unsat sbAddNo
    sat sbAddS
    unsat sbAddSNo
    unsat sbRead

suite "RFC-0016 HRV-85b: other value kinds":
  test "a Table of a seq value":
    sat tabSeqVal
    unsat tabSeqValNo
  test "a Table of a string value":
    sat tabStrVal
    unsat tabStrValNo
  test "a tuple element holding a Table":
    sat tupSeq
    unsat tupSeqNo
  test "a ref parameter":
    sat parLen
    unsat parLenNo
  # HRV-85b-fix: a plain Table element reads as a tree element (`readSeqAs`)
  test "a seq-of-Table parameter, its tables rendered":
    sat parSeq
    unsat parSeqNo
    sat parSeqC
    unsat parSeqCNo
  test "an object parameter holding one":
    sat objPar
    unsat objParNo
    sat objParC

suite "RFC-0016 HRV-85b: declines kept by name":
  test "a CountTable element is unbacked":
    # RFC-0016 HRV-85d: an OrderedTable element is backed now
    # (`tsymex_0016_hrv85d_seqord`); a CountTable one is the unbacked shape.
    pinDecline(cntTab, key, seNestedSeqUnsupported)
  # HRV-85c: a `seq[HashSet]` is backed now (`tsymex_0016_hrv85c_seqtabs`).

suite "RFC-0016 HRV-85b: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 652
