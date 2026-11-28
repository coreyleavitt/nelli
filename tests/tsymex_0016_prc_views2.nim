## RFC-0016 PRC-VIEWS part 2 (PRC-12 with AUD-08, PRC-10). A `HashSet[string]`
## is modelled as a string-keyed table's present array: as a local, a field of
## a value object, and a field of a `ref` object reached through any alias.
## A non-int64 element of a set or a non-string key of a table was modelled
## already (AUD-08's premise was stale); pinned. PRC-10's `lastIdx` cap is
## the caller's `maxSeqLen` budget (default 128), not a model bound: the
## query is decided at the default and declines by name under a budget of 8.
## Every shape goes through `symexFind`, pinned against the compiled program.
import std/[unittest, strutils, sets, tables]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  RO = ref object
    s: HashSet[string]
    n: int
  VO = object
    s: HashSet[string]
    n: int

# -- PRC-12: a HashSet[string] --
proc a1(a: string) =
  var s = initHashSet[string]()
  s.incl(a)
  if "x" in s: symexTarget("hit")
proc a2(a: string) =
  var s = initHashSet[string]()
  s.incl(a)
  s.incl("y")
  if s.len == 2 and "y" in s: symexTarget("hit")
proc a3(a: string) =
  var s = initHashSet[string]()
  s.incl(a)
  s.incl("x")
  if s.len == 2: symexTarget("hit")
proc a4(a: string) =
  var s = initHashSet[string]()
  s.incl(a)
  s.excl("x")
  if "x" in s: symexTarget("hit")
proc a5(a: string) =
  var s = initHashSet[string]()
  s.incl(a)
  s.incl(a)
  if s.len == 1 and a == "q": symexTarget("hit")
proc a6(a: string) =
  var s = initHashSet[string]()
  var t = s
  s.incl(a)
  if "x" in t: symexTarget("hit")
# a field of a value object
proc v1(a: string) =
  var o = VO(s: initHashSet[string](), n: 0)
  o.s.incl(a)
  if "x" in o.s: symexTarget("hit")
proc v2(a: string) =
  var o = VO(s: initHashSet[string](), n: 0)
  var o2 = o
  o.s.incl(a)
  if "x" in o2.s: symexTarget("hit")
# a field of a ref object
proc r1(a: string) =
  let o = RO(s: initHashSet[string](), n: 0)
  o.s.incl(a)
  if "x" in o.s: symexTarget("hit")
proc r2(a: string) =
  let o = RO(s: initHashSet[string](), n: 0)
  let q = o
  q.s.incl(a)
  if "x" in o.s and o.s.len == 1: symexTarget("hit")
proc r3(a: string) =
  let o = RO(s: initHashSet[string](), n: 0)
  o.s.incl(a)
  o.s.excl("x")
  if "x" in o.s: symexTarget("hit")
proc r4(a: string) =
  let o = RO(s: initHashSet[string](), n: 0)
  let q = RO(s: initHashSet[string](), n: 0)
  o.s.incl(a)
  if "x" in q.s: symexTarget("hit")
proc r5(a: string) =
  let o = RO(s: initHashSet[string](), n: 0)
  o.s.incl(a)
  let p = addr o.s
  if "x" in p[]: symexTarget("hit")
# a ref parameter's set field, and a set parameter (its witness is not
# rendered: it declines by name)
proc w1(o: RO, a: string) =
  o.s.incl(a)
  if "x" in o.s: symexTarget("hit")
proc w2(s: HashSet[string]) =
  if "x" in s: symexTarget("hit")
proc w4(o: RO) =
  if "x" in o.s: symexTarget("hit")
proc w5(o: RO) =
  if o.s.len == 2: symexTarget("hit")
# `addr` of a local set is not kept equal to the variable
proc w3(a: string) =
  var s = initHashSet[string]()
  let p = addr s
  p[].incl(a)
  if "x" in s: symexTarget("hit")

# -- AUD-08: a non-int64 element or a non-string key was modelled already --
proc e1(a: int) =
  var s = initHashSet[int32]()
  s.incl(int32(a))
  if int32(3) in s: symexTarget("hit")
proc e2(a: char) =
  var s = initHashSet[char]()
  s.incl(a)
  if 'x' in s: symexTarget("hit")
proc e3(s: HashSet[int32]) =
  if int32(3) in s: symexTarget("hit")
proc e4(a: int) =
  var s = initHashSet[uint8]()
  s.incl(uint8(a))
  if uint8(3) in s: symexTarget("hit")
proc e5(a: int) =
  var t = initTable[int32, int]()
  t[int32(a)] = 1
  if t.getOrDefault(int32(3)) == 1: symexTarget("hit")
proc e6(a: char) =
  var t = initTable[char, int]()
  t[a] = 1
  if t.getOrDefault('x') == 1: symexTarget("hit")

# -- PRC-10: a query SAT only past the caller's length budget --
proc l1(s, t: string) =
  symexAssume(s == "abc")
  if t.len > 10 and s.rfind("bc") == 1: symexTarget("hit")

let setCell = cellKey(axTypeClass, "set")
let sdom = sampled(["", "x", "q", "ab"])
let idom = sampled([0, 1, 3, 4])
let cdom = sampled(['a', 'x', 'q'])

suite "PRC-VIEWS part 2":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 544
  test "PRC-12: a HashSet[string] local":
    check pinExact(a1, setCell, domain = sdom).status == sxSat
    check pinExact(a2, setCell, domain = sdom).status == sxSat
    check pinExact(a3, setCell, domain = sdom).status == sxSat
    check pinExact(a4, setCell, domain = sdom).status == sxUnsat
    check pinExact(a5, setCell, domain = sdom).status == sxSat
    check pinExact(a6, setCell, domain = sdom).status == sxUnsat
  test "PRC-12: a HashSet[string] field of a value object":
    check pinExact(v1, setCell, domain = sdom).status == sxSat
    check pinExact(v2, setCell, domain = sdom).status == sxUnsat
  test "PRC-12: a HashSet[string] field of a ref object":
    check pinExact(r1, setCell, domain = sdom).status == sxSat
    check pinExact(r2, setCell, domain = sdom).status == sxSat
    check pinExact(r3, setCell, domain = sdom).status == sxUnsat
    check pinExact(r4, setCell, domain = sdom).status == sxUnsat
    check pinExact(r5, setCell, domain = sdom).status == sxSat
  test "PRC-12: a witness holding a HashSet[string] declines by name":
    pinDecline(w2, setCell, feUnsupportedWitnessType)
  test "PRC-12: a ref parameter's HashSet[string] field is judged natively":
    check pinFind(w1, tLabel("hit")).status == sxSat
    check pinFind(w4, tLabel("hit")).status == sxSat
    check pinFind(w5, tLabel("hit")).status == sxSat
  test "PRC-12: addr of a local set declines by name":
    pinDecline(w3, setCell, feUnsupportedOp, needle = "`addr s`")
  test "AUD-08: a non-int64 element or a non-string key":
    check pinExact(e1, setCell, domain = idom).status == sxSat
    check pinExact(e2, setCell, domain = cdom).status == sxSat
    check pinFind(e3, tLabel("hit")).status == sxSat
    check pinExact(e4, setCell, domain = idom).status == sxSat
    check pinExact(e5, setCell, domain = idom).status == sxSat
    check pinExact(e6, setCell, domain = cdom).status == sxSat
  test "PRC-10: the length cap is the caller's budget":
    check pinFind(l1, tLabel("hit")).status == sxSat
    const cap128 = SymexSettings(budget: ResourceBudget(maxSeqLen: 128))
    check pinFind(l1, tLabel("hit"), cap128).status == sxSat
    const cap8 = SymexSettings(budget: ResourceBudget(maxSeqLen: 8))
    let r = pinFind(l1, tLabel("hit"), cap8)
    check r.status == sxUnknown
    var named = false
    for e in r.errors:
      if e.kind == beSolverUndef and "maxSeqLen" in e.msg: named = true
    check named
