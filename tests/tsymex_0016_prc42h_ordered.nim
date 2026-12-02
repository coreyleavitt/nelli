## RFC-0016 PRC-42h (item 1): an `OrderedTable`'s insertion order. A local
## OrderedTable built on one path carries its order (a per-key stamp array and
## a counter beside the map: `[]=` of a new key appends, of a present key keeps
## its position, `del` removes the key so a re-insert goes to the end); a `for`
## over it visits the keys in stamp order and is exact, not replay-gated. The
## order FAILS CLOSED: a parameter table, a leaf rebuild, a path join of two
## different orders and any copy that changes the presence without carrying
## the order are unknown-order, which is the free, replay-gated iteration.
## Each definite verdict is pinned against the compiled program's own run
## (`pinFind`), with a sat twin and a refuting twin.
import std/[unittest, strutils, options, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

proc keysOf(o: OrderedTable[int, int]): int =
  for k in o.keys: result = result * 10 + k

# 3 then 1: the keys read 31, never 13
proc a13(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")
proc a31(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31: symexTarget("hit")
# a present key keeps its position
proc w31(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o[3] = 9
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31 and o.len == 2: symexTarget("hit")
proc w13(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o[3] = 9
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")
# del then re-insert goes to the end
proc d13(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o.del(3)
  o[3] = 5
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")
proc d31(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o.del(3)
  o[3] = 5
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31: symexTarget("hit")
# del of the first key, no re-insert
proc e1(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o.del(3)
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 1: symexTarget("hit")
proc e1d(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o.del(3)
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31 or s == 13: symexTarget("hit")
# clear empties the order
proc c13(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o.clear()
  o[1] = 1
  o[3] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")
proc c31(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  o[1] = 2
  o.clear()
  o[1] = 1
  o[3] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31: symexTarget("hit")
# the first entry of pairs, and a symbolic value beside a fixed order
proc f1(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = 10; t[2] = 20
  for k, v in t:
    if k == 1 and n == 1: symexTarget("hit")
    break
proc f2(n: int) =
  var t = initOrderedTable[int, int]()
  t[1] = 10; t[2] = 20
  for k, v in t:
    if k == 2 and n == 1: symexTarget("hit")
    break
proc v1(n: int) =
  # values in order; the first value is the symbolic one
  var t = initOrderedTable[int, int]()
  t[7] = n
  t[2] = 5
  var first = -1
  for v in t.values:
    first = v
    break
  if first == 4 and n == 4: symexTarget("hit")
proc v1d(n: int) =
  var t = initOrderedTable[int, int]()
  t[7] = n
  t[2] = 5
  var first = -1
  for v in t.values:
    first = v
    break
  if first == 5 and n != 5: symexTarget("hit")
# a symbolic key: the order is by insertion, not by the key
proc k1(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 1
  t[1000] = 2
  if n == 1000 or n < 0 or n > 5: return
  var last = -1
  for k in t.keys: last = k
  if last == 1000: symexTarget("hit")
proc k1d(n: int) =
  var t = initOrderedTable[int, int]()
  t[n] = 1
  t[1000] = 2
  if n == 1000 or n < 0 or n > 5: return
  var first = -1
  for k in t.keys:
    first = k
    break
  if first == 1000: symexTarget("hit")
# a string key
proc s1(n: int) =
  var t = initOrderedTable[string, int]()
  t["b"] = 1
  t["a"] = 2
  var s = ""
  for k in t.keys: s.add k
  if s == "ba": symexTarget("hit")
proc s1d(n: int) =
  var t = initOrderedTable[string, int]()
  t["b"] = 1
  t["a"] = 2
  var s = ""
  for k in t.keys: s.add k
  if s == "ab": symexTarget("hit")
# a guarded insert: the same order on both sides of the join
proc j1(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  if n > 0: o[3] = 2
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31: symexTarget("hit")
proc j1d(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 1
  if n > 0: o[3] = 2
  o[1] = 2
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")
# a short-circuit operand with a body joins the two paths (`mergeJoinPaths`)
proc ins(o: var OrderedTable[int, int]; k: int): bool =
  o[k] = 1
  true
proc rm(o: var OrderedTable[int, int]; k: int): bool =
  o.del(k)
  true
# the orders differ across that join: unknown
proc jd31(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 2
  if n > 0 and ins(o, 1): discard
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 31: symexTarget("hit")
proc jd13(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 2
  if n > 0 and ins(o, 1): discard
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")
# the same order across it (a guarded del): kept
proc jm1(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 2
  o[1] = 2
  if n > 0 and rm(o, 3): discard
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 1 and n > 0: symexTarget("hit")
proc jm13(n: int) =
  var o = initOrderedTable[int, int]()
  o[3] = 2
  o[1] = 2
  if n > 0 and rm(o, 3): discard
  var s = 0
  for k in o.keys: s = s * 10 + k
  if s == 13: symexTarget("hit")
# a parameter table: order unknown
proc pOrd(o: OrderedTable[int, int]) =
  if o.len != 1 or o.hasKey(5): return
  var o2 = o
  o2[5] = 0
  var first = -1
  for k in o2.keys:
    first = k
    break
  if first == 5: symexTarget("hit")

template sat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "PRC-42h: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 621

suite "PRC-42h: insertion order of a local OrderedTable":
  test "keys in insertion order":
    unsat(a13); sat(a31)
  test "a present key keeps its position":
    sat(w31); unsat(w13)
  test "del then re-insert goes to the end":
    sat(d13); unsat(d31)
  test "del without a re-insert":
    sat(e1); unsat(e1d)
  test "clear empties the order":
    sat(c13); unsat(c31)
  test "pairs, first entry":
    sat(f1); unsat(f2)
  test "values in order":
    sat(v1); unsat(v1d)
  test "a symbolic key sits at its insertion position":
    sat(k1); unsat(k1d)
  test "a string key":
    sat(s1); unsat(s1d)
  test "a join of one order keeps it":
    sat(j1); unsat(j1d)
  test "a join of one order across a guarded del keeps it":
    sat(jm1); unsat(jm13)

suite "PRC-42h: unknown order stays undecided":
  test "orders that differ across a join":
    let r = symexFind(jd13, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxUnknown
    check not r.trusted
    check "feTableIterOrder" in show(r.errors)
    # the order the real run has is replay-confirmed
    sat(jd31)
  test "a parameter table (its order is not known)":
    let r = symexFind(pOrd, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxUnknown
    check r.errors.named(feTableIterOrder)
    check not r.trusted
