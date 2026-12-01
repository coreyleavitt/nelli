## RFC-0016 HRV-85d -- a `seq[OrderedTable[K, V]]` is held leaf-split as a
## seq of Tables is (`isTreeSeqElemTy`), with two more leaves per element: the
## insertion-order stamp array and the counter (PRC-42h's `tabOrdStamp` /
## `tabOrdNext`), so an element read back keeps its insertion order. An
## element stored with an unknown order (a parameter's, a join of two orders)
## is written with the counter -1, and a `for` over an element read back forks
## on it: a known counter is the exact, stamp-ordered iteration, an unknown
## one the free, replay-gated one (`feTableIterOrder`). Each exact shape is a
## `pinFind` (a native run on c and cpp) with an `sxSat` and an `sxUnsat`
## twin. A parameter's elements have a counter of a large constant, so their
## free stamps are their order, and the witness inserts each element's keys
## in model stamp order. Declined by name: an element stored from a call's
## result (PRC-42h: a call's result has no known order).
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

proc t31(): OrderedTable[int, int] =
  result = initOrderedTable[int, int]()
  result[3] = 1
  result[1] = 2

template add31(s: untyped) =
  ## A local table, keys 3 then 1, added: its order is known (a call's
  ## result is not, `callRes`).
  block:
    var t = initOrderedTable[int, int]()
    t[3] = 1
    t[1] = 2
    s.add t

# the empty seq
proc locLen(n: int) =
  var s: seq[OrderedTable[int, int]]
  if s.len == 0 and n == 1: symexTarget("hit")
proc locLenNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  if s.len != 0 and n == 1: symexTarget("hit")
# an element's iteration order is its insertion order
proc ord31(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = 1
  t[1] = 2
  s.add t
  var x = 0
  for k, v in s[0].pairs: x = x * 10 + k
  if x == 31 and n == 1: symexTarget("hit")
proc ord13(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = 1
  t[1] = 2
  s.add t
  var x = 0
  for k, v in s[0].pairs: x = x * 10 + k
  if x == 13: symexTarget("hit")
# two elements, two orders
proc two13(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = 1
  t[1] = 2
  s.add t
  var u = initOrderedTable[int, int]()
  u[1] = 1
  u[3] = 2
  s.add u
  var x = 0
  for k in s[1].keys: x = x * 10 + k
  var y = 0
  for k in s[0].keys: y = y * 10 + k
  if x == 13 and y == 31 and n == 1: symexTarget("hit")
proc two31(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = 1
  t[1] = 2
  s.add t
  var u = initOrderedTable[int, int]()
  u[1] = 1
  u[3] = 2
  s.add u
  var x = 0
  for k in s[1].keys: x = x * 10 + k
  if x == 31: symexTarget("hit")
# len and a lookup
proc look(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = n
  t[1] = 2
  s.add t
  if s[0].len == 2 and s[0][3] == 7 and s[0].hasKey(1): symexTarget("hit")
proc lookNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = n
  t[1] = 2
  s.add t
  if s[0][3] == 7 and (s[0].len != 2 or n != 7): symexTarget("hit")
# an element added is a copy: a later insert into the source is not seen
proc copySem(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = 1
  s.add t
  t[9] = 1
  if not s[0].hasKey(9) and s[0].len == 1 and n == 1: symexTarget("hit")
proc copySemNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  var t = initOrderedTable[int, int]()
  t[3] = 1
  s.add t
  t[9] = 1
  if s[0].hasKey(9): symexTarget("hit")
# an insert through an index appends to that element's order
proc idxIns(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  s[0][5] = 0
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 315 and n == 1: symexTarget("hit")
proc idxInsNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  s[0][5] = 0
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 531 or x == 351: symexTarget("hit")
# an overwrite through an index keeps the key's place
proc idxOver(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  s[0][3] = 8
  var x = 0
  for k, v in s[0].pairs: x = x * 10 + k
  if x == 31 and s[0][3] == 8 and n == 1: symexTarget("hit")
proc idxOverNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  s[0][3] = 8
  var x = 0
  for k, v in s[0].pairs: x = x * 10 + k
  if x == 13: symexTarget("hit")
# del then re-insert through an index goes to the end
proc idxDel(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  s[0].del(3)
  s[0][3] = 4
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 13 and n == 1: symexTarget("hit")
proc idxDelNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  s[0].del(3)
  s[0][3] = 4
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 31: symexTarget("hit")
# insertion after a seq copy: the copy's element orders on, the source's not
proc seqCopy(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  var c = s
  c[0][9] = 0
  var x = 0
  for k in c[0].keys: x = x * 10 + k
  var y = 0
  for k in s[0].keys: y = y * 10 + k
  if x == 319 and y == 31 and n == 1: symexTarget("hit")
proc seqCopyNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  var c = s
  c[0][9] = 0
  var x = 0
  for k in c[0].keys: x = x * 10 + k
  if x == 931 or x == 391 or s[0].hasKey(9): symexTarget("hit")
# a symbolic key sits at its insertion position
proc symKey(n: int) =
  if n != 5:
    var s: seq[OrderedTable[int, int]]
    var t = initOrderedTable[int, int]()
    t[n] = 1
    t[5] = 2
    s.add t
    var first = -1
    for k in s[0].keys:
      first = k
      break
    if first == n and n == 2: symexTarget("hit")
proc symKeyNo(n: int) =
  if n != 5:
    var s: seq[OrderedTable[int, int]]
    var t = initOrderedTable[int, int]()
    t[n] = 1
    t[5] = 2
    s.add t
    var first = -1
    for k in s[0].keys:
      first = k
      break
    if first == 5: symexTarget("hit")
# newSeq, setLen: the zero element is the empty OrderedTable
proc newSq(n: int) =
  var s = newSeq[OrderedTable[int, int]](2)
  s[1][4] = 1
  s[1][2] = 1
  var x = 0
  for k in s[1].keys: x = x * 10 + k
  if x == 42 and s[0].len == 0 and n == 1: symexTarget("hit")
proc newSqNo(n: int) =
  var s = newSeq[OrderedTable[int, int]](2)
  s[1][4] = 1
  s[1][2] = 1
  var x = 0
  for k in s[1].keys: x = x * 10 + k
  if x == 24 or s[0].len != 0: symexTarget("hit")
proc setl(n: int) =
  var s: seq[OrderedTable[int, int]]
  s.setLen(1)
  s[0][6] = 1
  s[0][2] = 1
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 62 and n == 1: symexTarget("hit")
proc setlNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  s.setLen(1)
  s[0][6] = 1
  s[0][2] = 1
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 26: symexTarget("hit")
# for over the seq, pop
proc forIt(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  add31(s)
  var tot = 0
  for e in s:
    for k in e.keys: tot = tot * 10 + k
  if tot == 3131 and n == 1: symexTarget("hit")
proc forItNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  add31(s)
  var tot = 0
  for e in s:
    for k in e.keys: tot = tot * 10 + k
  if tot == 1313 or tot == 1331: symexTarget("hit")
proc popIt(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  let u = s.pop()
  var x = 0
  for k in u.keys: x = x * 10 + k
  if s.len == 0 and x == 31 and n == 1: symexTarget("hit")
proc popItNo(n: int) =
  var s: seq[OrderedTable[int, int]]
  add31(s)
  let u = s.pop()
  var x = 0
  for k in u.keys: x = x * 10 + k
  if x == 13: symexTarget("hit")
# an object field, by value
proc objAdd(n: int) =
  var o = SO(a: n)
  add31(o.ys)
  var x = 0
  for k in o.ys[0].keys: x = x * 10 + k
  if x == 31 and o.ys.len == 1 and n == 1: symexTarget("hit")
proc objAddNo(n: int) =
  var o = SO(a: n)
  add31(o.ys)
  var x = 0
  for k in o.ys[0].keys: x = x * 10 + k
  if x == 13: symexTarget("hit")
# a field of a `new` ref
proc boxLen(n: int) =
  let b = OBox(v: n)
  if b.ys.len == 0 and n == 1: symexTarget("hit")
proc boxLenNo(n: int) =
  let b = OBox(v: n)
  if b.ys.len != 0 and n == 1: symexTarget("hit")
proc boxNew(n: int) =
  var b: OBox
  new(b)
  if b.ys.len == 0 and b.v == 0 and n == 1: symexTarget("hit")
proc boxNewNo(n: int) =
  var b: OBox
  new(b)
  if b.ys.len != 0 or b.v != 0: symexTarget("hit")
proc boxOrd(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  var u = initOrderedTable[int, int]()
  u[7] = 0
  u[2] = 0
  b.ys.add u
  var x = 0
  for k in b.ys[1].keys: x = x * 10 + k
  var y = 0
  for k in b.ys[0].keys: y = y * 10 + k
  if x == 72 and y == 31 and n == 1: symexTarget("hit")
proc boxOrdNo(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  var u = initOrderedTable[int, int]()
  u[7] = 0
  u[2] = 0
  b.ys.add u
  var x = 0
  for k in b.ys[1].keys: x = x * 10 + k
  if x == 27: symexTarget("hit")
# declined by name: an insert into an element through the ref's field
# (`b.ys[0][k] = v`) is not lowered (the stdlib body is walked)
proc boxIdx(n: int) =
  let b = OBox(v: n)
  add31(b.ys)
  b.ys[0][7] = 0
  if b.ys[0].len == 3: symexTarget("hit")
# parameters: len and lookups are exact, the witness renders the entries
proc parLen(s: seq[OrderedTable[int, int]]) =
  if s.len == 2: symexTarget("hit")
proc parLenNo(s: seq[OrderedTable[int, int]]) =
  if s.len == 2 and s.len == 3: symexTarget("hit")
proc parLook(s: seq[OrderedTable[int, int]]) =
  if s.len == 2 and s[0].len == 0 and s[1].hasKey(3) and s[1][3] == 4 and
     not s[1].hasKey(5):
    symexTarget("hit")
proc parLookNo(s: seq[OrderedTable[int, int]]) =
  if s.len == 1 and s[0].hasKey(3) and s[0].len == 0: symexTarget("hit")
proc objPar(o: SO) =
  if o.ys.len == 1 and o.ys[0].hasKey(4) and o.a == 2: symexTarget("hit")
proc objParNo(o: SO) =
  if o.ys.len == 1 and o.ys[0].hasKey(4) and o.ys[0].len == 0:
    symexTarget("hit")
# a parameter element with one entry iterates exactly (one order)
proc parOne(s: seq[OrderedTable[int, int]]) =
  if s.len == 1 and s[0].len == 1:
    var x = 0
    for k in s[0].keys: x = k
    if x == 6: symexTarget("hit")
proc parOneNo(s: seq[OrderedTable[int, int]]) =
  if s.len == 1 and s[0].len == 1 and not s[0].hasKey(6):
    var x = 0
    for k in s[0].keys: x = k
    if x == 6: symexTarget("hit")
# a parameter element's order: the witness inserts its keys in stamp order
proc parOrd(s: seq[OrderedTable[int, int]]) =
  if s.len == 1 and s[0].len == 2 and s[0].hasKey(3) and s[0].hasKey(1):
    var x = 0
    for k in s[0].keys: x = x * 10 + k
    if x == 31: symexTarget("hit")
proc parOrdNo(s: seq[OrderedTable[int, int]]) =
  if s.len == 1 and s[0].len == 2 and s[0].hasKey(3) and s[0].hasKey(1):
    var x = 0
    for k in s[0].keys: x = x * 10 + k
    if x == 33 or x == 11: symexTarget("hit")
# an insert into a parameter's element goes last
proc parIns(s: seq[OrderedTable[int, int]]) =
  if s.len != 1 or s[0].len != 1 or s[0].hasKey(5): return
  var c = s
  c[0][5] = 0
  var last = -1
  for k in c[0].keys: last = k
  if last == 5: symexTarget("hit")
proc parInsNo(s: seq[OrderedTable[int, int]]) =
  if s.len != 1 or s[0].len != 1 or s[0].hasKey(5): return
  var c = s
  c[0][5] = 0
  var first = -1
  for k in c[0].keys:
    first = k
    break
  if first == 5: symexTarget("hit")
# declined by name: a call's result has no known order (PRC-42h), so the
# element it is stored as iterates in the free, replay-gated order
proc callRes(n: int) =
  var s: seq[OrderedTable[int, int]]
  s.add t31()
  var x = 0
  for k in s[0].keys: x = x * 10 + k
  if x == 13: symexTarget("hit")

const key = cellKey(faGeneric, "hrv85d_seqord")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template satTrusted(f: untyped) =
  ## A trusted sat: the stamp-ordered path, not the replay-gated free order.
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxSat
    check r.trusted

suite "RFC-0016 HRV-85d: seq[OrderedTable] exact, order kept":
  test "len of an empty local":
    sat locLen
    unsat locLenNo
  test "an element's keys in insertion order":
    sat ord31
    unsat ord13
  test "two elements, two orders":
    sat two13
    unsat two31
  test "len and a lookup":
    sat look
    unsat lookNo
  test "an element added is a copy":
    sat copySem
    unsat copySemNo
  test "an insert through an index appends":
    sat idxIns
    unsat idxInsNo
  test "an overwrite through an index keeps its place":
    sat idxOver
    unsat idxOverNo
  test "del then re-insert through an index goes to the end":
    sat idxDel
    unsat idxDelNo
  test "insertion after a seq copy":
    sat seqCopy
    unsat seqCopyNo
  test "a symbolic key at its insertion position":
    sat symKey
    unsat symKeyNo
  test "newSeq and setLen zero elements":
    sat newSq
    unsat newSqNo
    sat setl
    unsat setlNo
  test "for over the seq, pop":
    sat forIt
    unsat forItNo
    sat popIt
    unsat popItNo
  test "an object field, by value":
    sat objAdd
    unsat objAddNo
  test "a field of a new ref":
    sat boxLen
    unsat boxLenNo
    sat boxNew
    unsat boxNewNo
    sat boxOrd
    unsat boxOrdNo

suite "RFC-0016 HRV-85d: parameters":
  test "a seq-of-OrderedTable parameter, len and lookups":
    sat parLen
    unsat parLenNo
    sat parLook
    unsat parLookNo
  test "an object parameter holding one":
    sat objPar
    unsat objParNo
  test "a one-entry parameter element iterates exactly":
    sat parOne
    unsat parOneNo
  test "a parameter element's order is carried by the witness":
    satTrusted parOrd
    unsat parOrdNo
  test "an insert into a parameter's element goes last":
    sat parIns
    unsat parInsNo

suite "RFC-0016 HRV-85d: declines kept by name":
  test "an element stored from a call's result has no known order":
    pinDecline(callRes, key, feTableIterOrder)
  test "an insert through a ref field's element is not lowered":
    pinDecline(boxIdx, key, feUnsupportedExprKind)

suite "RFC-0016 HRV-85d: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 684
