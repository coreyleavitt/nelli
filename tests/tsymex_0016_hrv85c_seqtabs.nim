## RFC-0016 HRV-85c -- a `seq[HashSet[T]]` is held leaf-split as a seq of
## Tables is (`isTreeSeqElemTy`: data and len per element) and its witness is
## read by `readSeqAs` (`readCellSet`). Its zero is the empty seq, so a `new`
## ref with such a field is no longer `heNewFieldZeroUnsupported`. Each exact
## shape is a `pinFind` (a native run on c and cpp) with an `sxSat` and an
## `sxUnsat` twin. A `seq[OrderedTable]` element was declined here; since
## HRV-85d it is backed with its insertion order (two order leaves per
## element, `tsymex_0016_hrv85d_seqord`), and `ordTab` / `ordBox` are exact
## pins with refuting twins.
import std/[unittest, strutils, tables, sets]
import nelli/symex
import nelli/smt/dsl_typebridge
import ./s8cu_helpers

const key = cellKey(faGeneric, "hrv85c_seqtabs")

type
  SO = object
    ys: seq[HashSet[int]]
    a: int
  SBox = ref object
    ys: seq[HashSet[int]]
    v: int
  SBoxS = ref object
    ys: seq[HashSet[string]]
    v: int
  OBox = ref object
    ys: seq[OrderedTable[int, int]]
    v: int

proc locLen(n: int) =
  var s: seq[HashSet[int]]
  if s.len == 0 and n == 1: symexTarget("hit")
proc locLenNo(n: int) =
  var s: seq[HashSet[int]]
  if s.len != 0 and n == 1: symexTarget("hit")
proc locAdd(n: int) =
  var s: seq[HashSet[int]]
  var t = initHashSet[int]()
  t.incl n
  s.add t
  if s.len == 1 and 5 in s[0]: symexTarget("hit")
proc locAddNo(n: int) =
  var s: seq[HashSet[int]]
  var t = initHashSet[int]()
  t.incl n
  s.add t
  if s.len == 1 and 5 in s[0] and n == 6: symexTarget("hit")
proc copySem(n: int) =
  var s: seq[HashSet[int]]
  var t = initHashSet[int]()
  t.incl 5
  s.add t
  t.incl 9
  if 9 notin s[0] and s[0].len == 1 and n == 1: symexTarget("hit")
proc copySemNo(n: int) =
  var s: seq[HashSet[int]]
  var t = initHashSet[int]()
  t.incl 5
  s.add t
  t.incl 9
  if 9 in s[0] and n == 1: symexTarget("hit")
proc newSq(n: int) =
  if n > 0 and n < 4:
    var s = newSeq[HashSet[int]](n)
    if s.len == n and s[0].len == 0: symexTarget("hit")
proc newSqNo(n: int) =
  if n > 0 and n < 4:
    var s = newSeq[HashSet[int]](n)
    if s[0].len != 0: symexTarget("hit")
proc oob(n: int) =
  var s: seq[HashSet[int]]
  try:
    discard s[n]
  except IndexDefect:
    if n == 0: symexTarget("hit")
proc oobNo(n: int) =
  var s = newSeq[HashSet[int]](2)
  try:
    discard s[n]
  except IndexDefect:
    if n == 1: symexTarget("hit")
proc stor(n: int) =
  var s = newSeq[HashSet[int]](2)
  s[1].incl n
  if 7 in s[1] and s[0].len == 0 and s[1].len == 1: symexTarget("hit")
proc storNo(n: int) =
  var s = newSeq[HashSet[int]](2)
  s[1].incl n
  if 7 in s[1] and s[0].len == 1: symexTarget("hit")
proc two(n: int) =
  if n > 0 and n < 100:
    var s: seq[HashSet[int]]
    var t = initHashSet[int]()
    t.incl n
    s.add t
    t.incl n + 1
    s.add t
    if s.len == 2 and s[0].len == 1 and s[1].len == 2 and n == 4:
      symexTarget("hit")
proc twoNo(n: int) =
  if n > 0 and n < 100:
    var s: seq[HashSet[int]]
    var t = initHashSet[int]()
    t.incl n
    s.add t
    t.incl n + 1
    s.add t
    if s[0].len == 2 and n == 4: symexTarget("hit")
proc forIt(n: int) =
  if n > -100 and n < 100:
    var s: seq[HashSet[int]]
    var t = initHashSet[int]()
    t.incl n
    s.add t
    s.add t
    var tot = 0
    for x in s: tot += x.len
    if tot == 2: symexTarget("hit")
proc forItNo(n: int) =
  if n > -100 and n < 100:
    var s: seq[HashSet[int]]
    var t = initHashSet[int]()
    t.incl n
    s.add t
    s.add t
    var tot = 0
    for x in s: tot += x.len
    if tot == 3: symexTarget("hit")
proc popIt(n: int) =
  var s: seq[HashSet[int]]
  var t = initHashSet[int]()
  t.incl n
  s.add t
  let u = s.pop()
  if s.len == 0 and 3 in u: symexTarget("hit")
proc popItNo(n: int) =
  var s: seq[HashSet[int]]
  var t = initHashSet[int]()
  t.incl n
  s.add t
  let u = s.pop()
  if s.len == 1 and 3 in u: symexTarget("hit")
proc setl(n: int) =
  var s: seq[HashSet[int]]
  s.setLen(2)
  if s.len == 2 and s[1].len == 0 and n == 1: symexTarget("hit")
proc setlNo(n: int) =
  var s: seq[HashSet[int]]
  s.setLen(2)
  if s.len == 2 and s[1].len == 1 and n == 1: symexTarget("hit")
proc strSet(n: int) =
  var s: seq[HashSet[string]]
  var t = initHashSet[string]()
  t.incl "a"
  s.add t
  if "a" in s[0] and "b" notin s[0] and n == 1: symexTarget("hit")
proc strSetNo(n: int) =
  var s: seq[HashSet[string]]
  var t = initHashSet[string]()
  t.incl "a"
  s.add t
  if "b" in s[0] and n == 1: symexTarget("hit")
# an object holding the seq, by value
proc objAdd(n: int) =
  var o = SO(a: n)
  var t = initHashSet[int]()
  t.incl n
  o.ys.add t
  if o.ys.len == 1 and 5 in o.ys[0]: symexTarget("hit")
proc objAddNo(n: int) =
  var o = SO(a: n)
  var t = initHashSet[int]()
  t.incl n
  o.ys.add t
  if o.ys.len == 1 and 5 in o.ys[0] and n == 6: symexTarget("hit")
# a `new` ref holding it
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
  var t = initHashSet[int]()
  t.incl n
  b.ys.add t
  if b.ys.len == 1 and 5 in b.ys[0]: symexTarget("hit")
proc sbAddNo(n: int) =
  let b = SBox(v: n)
  var t = initHashSet[int]()
  t.incl n
  b.ys.add t
  if b.ys.len == 1 and 5 in b.ys[0] and n == 6: symexTarget("hit")
proc sbAddS(n: int) =
  let b = SBoxS(v: n)
  var t = initHashSet[string]()
  t.incl "a"
  b.ys.add t
  if b.ys.len == 1 and "a" in b.ys[0] and n == 1: symexTarget("hit")
proc sbAddSNo(n: int) =
  let b = SBoxS(v: n)
  var t = initHashSet[string]()
  t.incl "a"
  b.ys.add t
  if b.ys.len == 1 and "b" in b.ys[0] and n == 1: symexTarget("hit")
# parameters: the witness is rendered and replayed natively
proc parLen(b: SBox) =
  if not b.isNil and b.ys.len == 2: symexTarget("hit")
proc parLenNo(b: SBox) =
  if not b.isNil and b.ys.len == 2 and b.ys.len == 3: symexTarget("hit")
proc parSeq(s: seq[HashSet[int]]) =
  if s.len == 2: symexTarget("hit")
proc parSeqNo(s: seq[HashSet[int]]) =
  if s.len == 2 and s.len == 3: symexTarget("hit")
proc parSeqC(s: seq[HashSet[int]]) =
  if s.len == 2 and s[0].len == 0 and 3 in s[1] and 4 notin s[1]:
    symexTarget("hit")
proc parSeqCNo(s: seq[HashSet[int]]) =
  if s.len == 2 and 3 in s[1] and 3 notin s[1]: symexTarget("hit")
proc objPar(o: SO) =
  if o.ys.len == 2: symexTarget("hit")
proc objParNo(o: SO) =
  if o.ys.len == 2 and o.ys.len == 3: symexTarget("hit")
proc objParC(o: SO) =
  if o.ys.len == 1 and 4 in o.ys[0] and o.a == 2: symexTarget("hit")
# RFC-0016 HRV-85d: an OrderedTable element, exact since (was declined)
proc ordTab(n: int) =
  var s: seq[OrderedTable[int, int]]
  if s.len == 0 and n == 1: symexTarget("hit")
proc ordTabNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  if s.len != 0 and n == 1: symexTarget("hit")
proc ordBox(n: int) =
  let b = OBox(v: n)
  if b.ys.len == 0 and n == 1: symexTarget("hit")
proc ordBoxNo(n: int) =
  let b = OBox(v: n)
  if b.ys.len != 0 and n == 1: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-85c: seq[HashSet] exact":
  test "len of an empty local":
    sat locLen
    unsat locLenNo
  test "add and a membership read":
    sat locAdd
    unsat locAddNo
  test "a set added is a copy":
    sat copySem
    unsat copySemNo
  test "newSeq, an element is the empty set":
    sat newSq
    unsat newSqNo
  test "an out-of-bounds index raises":
    sat oob
    unsat oobNo
  test "an indexed set store":
    sat stor
    unsat storNo
  test "two adds":
    sat two
    unsat twoNo
  test "for over the seq":
    sat forIt
    unsat forItNo
  test "pop":
    sat popIt
    unsat popItNo
  test "setLen":
    sat setl
    unsat setlNo
  test "a string element set":
    sat strSet
    unsat strSetNo
  test "an object field, by value":
    sat objAdd
    unsat objAddNo
  test "a field of a new ref":
    sat sbLen
    unsat sbLenNo
    sat sbNew
    unsat sbNewNo
    sat sbAdd
    unsat sbAddNo
    sat sbAddS
    unsat sbAddSNo
  test "a seq-of-HashSet parameter, its sets rendered":
    sat parLen
    unsat parLenNo
    sat parSeq
    unsat parSeqNo
    sat parSeqC
    unsat parSeqCNo
  test "an object parameter holding one":
    sat objPar
    unsat objParNo
    sat objParC

suite "RFC-0016 HRV-85c: OrderedTable elements, exact since HRV-85d":
  test "an OrderedTable element is backed":
    sat ordTab
    unsat ordTabNo
  test "a new ref field of OrderedTables is zeroed":
    sat ordBox
    unsat ordBoxNo

suite "RFC-0016 HRV-85c: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 654
