## RFC-0016 HRV-85f -- the remainder of HRV-85e.
## (1) A closure returning an `OrderedTable` (with or without a capture, one
## exit or several) hands back the insertion order its exits built: each
## value exit's order, selected by its guard.
## (2) A second call of a callee with several exits (a call-cache hit) binds
## each replayed exit to that exit's order, as the first, walked call does.
## (3) A mutation of a positional tuple element (`result[0][k] = v`,
## `p[0].add x`) is lowered as a field-chain write-back, not the stdlib body.
## Each exact shape is a `pinFind` (a native run on c and cpp) with an
## `sxSat` twin and an `sxUnsat` twin.
import std/[unittest, strutils, tables, sequtils]
import nelli/symex
import ./s8cu_helpers

type
  TupObj = object
    q: (OrderedTable[int, int], int)
    a: int
  TupBox = ref object
    q: (OrderedTable[int, int], int)

var gp: (OrderedTable[int, int], int)

proc gk(): int = 3
proc bump(): int =
  ## Writes the element the caller is inserting into, then names the key.
  gp[0][7] = 7
  3

proc tBranch(n: int): OrderedTable[int, int] =
  ## Two return paths, two orders.
  if n > 0:
    result[3] = 1
    result[1] = 2
  else:
    result[1] = 2
    result[3] = 1

proc tThree(n: int): OrderedTable[int, int] =
  ## Three exits, two of them explicit returns.
  if n > 10:
    result[9] = 0
    result[2] = 0
    return
  if n > 0:
    var t = initOrderedTable[int, int]()
    t[2] = 0
    t[9] = 0
    return t
  result[5] = 0

proc tupRes(): (OrderedTable[int, int], int) =
  result[0][3] = 1
  result[0][1] = 2
  result[1] = 7

template keysOf(t: untyped): int =
  (block:
    var x = 0
    for k in t.keys: x = x * 10 + k
    x)

# ---- (1) a closure's result carries its order ----
proc closRes(n: int) =
  let f = proc (): OrderedTable[int, int] =
    result[3] = 1
    result[1] = 2
  let t = f()
  if keysOf(t) == 31 and n == 1: symexTarget("hit")
proc closResNo(n: int) =
  let f = proc (): OrderedTable[int, int] =
    result[3] = 1
    result[1] = 2
  let t = f()
  if keysOf(t) == 13: symexTarget("hit")
proc closCap(n: int) =
  let f = proc (): OrderedTable[int, int] =
    result[n] = 1
    result[5] = 2
  let t = f()
  var first = -1
  for k in t.keys:
    first = k
    break
  if first == 7 and t.len == 2: symexTarget("hit")
proc closCapNo(n: int) =
  let f = proc (): OrderedTable[int, int] =
    result[n] = 1
    result[5] = 2
  let t = f()
  var first = -1
  for k in t.keys:
    first = k
    break
  if first == 5 and n != 5: symexTarget("hit")
proc closArg(n: int) =
  let f = proc (k: int): OrderedTable[int, int] =
    result[k] = 1
    result[2] = 2
  let t = f(n)
  if keysOf(t) == 42 and n == 4: symexTarget("hit")
proc closArgNo(n: int) =
  let f = proc (k: int): OrderedTable[int, int] =
    result[k] = 1
    result[2] = 2
  let t = f(n)
  if n == 4 and keysOf(t) != 42: symexTarget("hit")
proc closBr(n: int) =
  let f = proc (): OrderedTable[int, int] =
    if n > 0:
      result[3] = 1
      result[1] = 2
    else:
      result[1] = 2
      result[3] = 1
  let t = f()
  if keysOf(t) == 13 and n == -4: symexTarget("hit")
proc closBrNo(n: int) =
  let f = proc (): OrderedTable[int, int] =
    if n > 0:
      result[3] = 1
      result[1] = 2
    else:
      result[1] = 2
      result[3] = 1
  let t = f()
  if (keysOf(t) == 13 and n > 0) or (keysOf(t) == 31 and n <= 0):
    symexTarget("hit")
proc closRet(n: int) =
  let f = proc (): OrderedTable[int, int] =
    var a = initOrderedTable[int, int]()
    a[4] = 0
    a[6] = 0
    if n > 0: return a
    a.del 4
    a[4] = 0
    return a
  let t = f()
  if keysOf(t) == 64 and n == -1: symexTarget("hit")
proc closRetNo(n: int) =
  let f = proc (): OrderedTable[int, int] =
    var a = initOrderedTable[int, int]()
    a[4] = 0
    a[6] = 0
    if n > 0: return a
    a.del 4
    a[4] = 0
    return a
  let t = f()
  if (keysOf(t) == 64 and n > 0) or (keysOf(t) == 46 and n <= 0):
    symexTarget("hit")
proc closTup(n: int) =
  let f = proc (): (OrderedTable[int, int], int) =
    result[0][3] = 1
    result[0][1] = 2
    result[1] = n
  let p = f()
  if keysOf(p[0]) == 31 and p[1] == 8: symexTarget("hit")
proc closTupNo(n: int) =
  let f = proc (): (OrderedTable[int, int], int) =
    result[0][3] = 1
    result[0][1] = 2
    result[1] = n
  let p = f()
  if keysOf(p[0]) == 13 or p[1] != n: symexTarget("hit")

# ---- (2) a several-exit callee's cached result ----
proc brTwice(n: int) =
  let t = tBranch(n)
  let u = tBranch(n)
  if keysOf(u) == 31 and keysOf(t) == 31 and n == 2: symexTarget("hit")
proc brTwiceNo(n: int) =
  let t = tBranch(n)
  let u = tBranch(n)
  if (keysOf(u) == 13 and n > 0) or (keysOf(u) == 31 and n <= 0):
    symexTarget("hit")
proc brTwiceElse(n: int) =
  discard tBranch(n)
  let u = tBranch(n)
  if keysOf(u) == 13 and n == -3: symexTarget("hit")
proc threeTwice(n: int) =
  discard tThree(n)
  let u = tThree(n)
  if keysOf(u) == 29 and n == 5: symexTarget("hit")
proc threeTwiceNo(n: int) =
  discard tThree(n)
  let u = tThree(n)
  if (keysOf(u) == 92 and n <= 10) or (keysOf(u) == 29 and n > 10) or
     (keysOf(u) != 5 and n <= 0):
    symexTarget("hit")

# ---- (3) a positional tuple element mutated in place ----
proc tupHeld(n: int) =
  let p = tupRes()
  if keysOf(p[0]) == 31 and p[1] == 7 and n == 1: symexTarget("hit")
proc tupHeldNo(n: int) =
  let p = tupRes()
  if keysOf(p[0]) == 13 or p[1] != 7: symexTarget("hit")
proc tupLocal(n: int) =
  var p: (OrderedTable[int, int], int)
  p[0][n] = 1
  p[0][4] = 2
  p[1] = 3
  if p[0].len == 2 and p[0][n] == 1 and n == 9: symexTarget("hit")
proc tupLocalNo(n: int) =
  var p: (OrderedTable[int, int], int)
  p[0][n] = 1
  p[0][4] = 2
  p[1] = 3
  if n != 4 and (p[0].len != 2 or p[0][n] != 1 or p[1] != 3):
    symexTarget("hit")
proc tupSeq(n: int) =
  var p: (seq[int], int)
  p[0].add n
  p[0].add 5
  if p[0].len == 2 and p[0][0] == 8 and p[0][1] == 5: symexTarget("hit")
proc tupSeqNo(n: int) =
  var p: (seq[int], int)
  p[0].add n
  p[0].add 5
  if p[0].len != 2 or p[0][0] != n: symexTarget("hit")
proc tupDel(n: int) =
  var p = (initTable[int, int](), 0)
  p[0][1] = 1
  p[0][2] = 2
  p[0].del n
  if p[0].len == 1 and n == 2: symexTarget("hit")
proc tupDelNo(n: int) =
  var p = (initTable[int, int](), 0)
  p[0][1] = 1
  p[0][2] = 2
  p[0].del n
  if p[0].len == 1 and n != 1 and n != 2: symexTarget("hit")
proc objTup(n: int) =
  var o = TupObj(a: n)
  o.q[0][6] = 0
  o.q[0][2] = 0
  if keysOf(o.q[0]) == 62 and n == 3: symexTarget("hit")
proc objTupNo(n: int) =
  var o = TupObj(a: n)
  o.q[0][6] = 0
  o.q[0][2] = 0
  if keysOf(o.q[0]) != 62 or o.a != n: symexTarget("hit")

# an argument calling a routine: the element is read after it
proc tupKeyCall(n: int) =
  var p: (OrderedTable[int, int], int)
  p[0][gk()] = 1
  p[0][n] = 2
  if keysOf(p[0]) == 38: symexTarget("hit")
proc tupKeyCallNo(n: int) =
  var p: (OrderedTable[int, int], int)
  p[0][gk()] = 1
  p[0][n] = 2
  var first = -1
  for k in p[0].keys:
    first = k
    break
  if n != 3 and (first != 3 or p[0].len != 2): symexTarget("hit")
proc tupAddCall(n: int) =
  var p: (seq[int], int)
  p[0].add gk()
  if p[0].len == 1 and p[0][0] == 3 and n == 1: symexTarget("hit")
proc tupAddCallNo(n: int) =
  var p: (seq[int], int)
  p[0].add gk()
  if p[0].len != 1 or p[0][0] != 3: symexTarget("hit")
proc tupAlias(n: int) =
  gp = (initOrderedTable[int, int](), 0)
  gp[0][bump()] = n
  if keysOf(gp[0]) == 73 and gp[0][3] == 4: symexTarget("hit")
proc tupAliasNo(n: int) =
  gp = (initOrderedTable[int, int](), 0)
  gp[0][bump()] = n
  if keysOf(gp[0]) != 73 or gp[0][3] != n: symexTarget("hit")

# ---- declined by name (HRV-85g) ----
# through a ref step an argument's call could rebind the pointer Nim read
proc boxKeyCall(n: int) =
  let b = TupBox()
  b.q[0][gk()] = 1
  b.q[0][n] = 2
  if keysOf(b.q[0]) == 38: symexTarget("hit")

const key = cellKey(faGeneric, "hrv85f_ordcall")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template satTrusted(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxSat
    check r.trusted

suite "RFC-0016 HRV-85f: native ground truth":
  test "the orders the pins expect":
    let f = proc (n: int): OrderedTable[int, int] =
      if n > 0:
        result[3] = 1
        result[1] = 2
      else:
        result[1] = 2
        result[3] = 1
    check keysOf(f(1)) == 31
    check keysOf(f(-1)) == 13
    check keysOf(tBranch(2)) == 31
    check keysOf(tBranch(2)) == 31
    check keysOf(tBranch(-3)) == 13
    check keysOf(tThree(11)) == 92
    check keysOf(tThree(5)) == 29
    check keysOf(tThree(-5)) == 5
    check keysOf(tupRes()[0]) == 31
    var a = initOrderedTable[int, int]()
    a[4] = 0
    a[6] = 0
    a.del 4
    a[4] = 0
    check keysOf(a) == 64
    var o = TupObj(a: 3)
    o.q[0][6] = 0
    o.q[0][2] = 0
    check keysOf(o.q[0]) == 62
    var p: (seq[int], int)
    p[0].add 8
    p[0].add 5
    check p[0] == @[8, 5]
    gp = (initOrderedTable[int, int](), 0)
    gp[0][bump()] = 4
    check keysOf(gp[0]) == 73
    check gp[0][3] == 4

suite "RFC-0016 HRV-85f: a closure's result carries its order":
  test "no capture, one exit":
    satTrusted closRes
    unsat closResNo
  test "a captured key":
    satTrusted closCap
    unsat closCapNo
  test "an argument key":
    satTrusted closArg
    unsat closArgNo
  test "two exits, two orders":
    satTrusted closBr
    unsat closBrNo
  test "two explicit returns":
    satTrusted closRet
    unsat closRetNo
  test "a tuple-held table":
    satTrusted closTup
    unsat closTupNo

suite "RFC-0016 HRV-85f: a several-exit callee's cached result":
  test "two exits, the then order":
    satTrusted brTwice
    unsat brTwiceNo
  test "two exits, the else order":
    satTrusted brTwiceElse
  test "three exits":
    satTrusted threeTwice
    unsat threeTwiceNo

suite "RFC-0016 HRV-85f: a positional tuple element mutated in place":
  test "a callee's result":
    satTrusted tupHeld
    unsat tupHeldNo
  test "a local OrderedTable element":
    sat tupLocal
    unsat tupLocalNo
  test "a seq element, add":
    sat tupSeq
    unsat tupSeqNo
  test "a Table element, del":
    sat tupDel
    unsat tupDelNo
  test "an object's tuple field":
    satTrusted objTup
    unsat objTupNo
  test "a key calling a routine":
    satTrusted tupKeyCall
    unsat tupKeyCallNo
  test "an added value calling a routine":
    sat tupAddCall
    unsat tupAddCallNo
  test "a key's call writes the element first":
    satTrusted tupAlias
    unsat tupAliasNo

suite "RFC-0016 HRV-85f: declines kept by name (HRV-85g)":
  test "a ref-held tuple element with an argument calling a routine":
    pinDecline(boxKeyCall, key, feUnsupportedExprKind)

suite "RFC-0016 HRV-85f: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 727
