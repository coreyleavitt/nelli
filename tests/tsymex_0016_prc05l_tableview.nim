## RFC-0016 PRC-05l. A by-value actual that is a slot of a Table the same call
## hands over by address: `rd(t["a"], t, "a")` with a record value.
##
## Nim passes a by-value formal by address when its type is over three words,
## an array, or an inheritable object (`ccgIntroducedPtr`); the formal is then
## the slot itself, and the callee's write to the Table at the key is read
## through it. A record of at most three words is copied at the call, and the
## write is not seen. Measured natively here on c and cpp (the input loop
## below): `sm`, `o3`, `t2` and `smf` read the old value; `o4`, `o4f`, `big`,
## `bigs`, `t4`, `a2` and `inh` read the callee's. The walk models the first
## as the copy it binds, and the second as a slot view
## (`cViewAliases.byAddr`, the `var` view's `syncAddrCells` entry), so the
## `var` view's rules carry over: another key added to a one-entry table
## leaves the slot where it is (no rehash below the minimum capacity), and
## the key removed from it empties the slot, which then reads zero.
## RFC-0016 PRC-05l-b: a view handed on to another callee's by-value formal,
## and an `mpairs` loop variable passed by value, follow the same rule at
## that call (`IRStmt.cFormalPass`): the slot again where Nim passes the
## formal by address, a copy where it copies it.
import std/[unittest, strutils, sets, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

var natHits: HashSet[string]

template nat(call: untyped) =
  block:
    symexCaptureBegin()
    try:
      call
    except CatchableError:
      discard
    for h in symexCaptureEnd(): natHits.incl h

template pin(fn: typed; lbl: static string; nativeHit: bool;
             want: SymexStatusKind) =
  ## Nim's own answer on the input loop below, then the walker's. Neither may
  ## contradict the other: `sxUnknown` is a named decline.
  block:
    let r = pinFind(fn, tLabel(lbl))
    var parts: seq[string]
    for e in r.errors: parts.add $e.kind & ": " & e.msg
    checkpoint lbl & " " & $r.status & " [" & parts.join(", ") & "]"
    check (lbl in natHits) == nativeHit
    check r.status == want
    check not (nativeHit and r.status == sxUnsat)
    check not (not nativeHit and r.status == sxSat)
    if want != sxUnknown: check r.trusted

template pinF(fn: typed; lbl: static string; nativeHit: bool;
              want: SymexStatusKind) =
  ## RFC-0016 PRC-05l-b. As `pin`, the definite verdict also reproduced
  ## natively from the walker's own witness (`pinFind`).
  block:
    let r = pinFind(fn, tLabel(lbl))
    var parts: seq[string]
    for e in r.errors: parts.add $e.kind & ": " & e.msg
    checkpoint lbl & " " & $r.status & " [" & parts.join(", ") & "]"
    check (lbl in natHits) == nativeHit
    check r.status == want
    check not (nativeHit and r.status == sxUnsat)
    check not (not nativeHit and r.status == sxSat)
    if want != sxUnknown: check r.trusted

type
  VSm = object
    a, b: int
  O3 = object
    a, b, c: int
  O4 = object
    a, b, c, d: int
  VBig = object
    a, b, c, d: int
    s: string
  T2 = tuple[a, b: int]
  T4 = tuple[a, b, c, d: int]
  A2 = array[2, int]
  Inh = object of RootObj
    a: int

template guardT(rd: untyped): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = rd
  if x == 5 or x == 0 or x > 100 or x < -100: return
  var t = t0

# ---- copied at the call: the callee's write is not seen ----------------------
proc rdSm(v: VSm; t: var Table[string, VSm]; k: string): int =
  t[k] = VSm(a: 5, b: 5)
  v.a
proc pSm(t0: Table[string, VSm]) =
  guardT(t0["a"].a)
  let r = rdSm(t["a"], t, "a")
  if r == 5: symexTarget("sm_w")
  if r == x: symexTarget("sm_x")

proc rdO3(v: O3; t: var Table[string, O3]; k: string): int =
  t[k] = O3(a: 5, b: 5)
  v.a
proc pO3(t0: Table[string, O3]) =
  guardT(t0["a"].a)
  let r = rdO3(t["a"], t, "a")
  if r == 5: symexTarget("o3_w")
  if r == x: symexTarget("o3_x")

proc rdT2(v: T2; t: var Table[string, T2]; k: string): int =
  t[k] = (a: 5, b: 5)
  v.a
proc pT2(t0: Table[string, T2]) =
  guardT(t0["a"].a)
  let r = rdT2(t["a"], t, "a")
  if r == 5: symexTarget("t2_w")
  if r == x: symexTarget("t2_x")

proc rdSmf(v: VSm; t: var Table[string, VSm]; k: string): int =
  t[k].a = 5
  v.a
proc pSmf(t0: Table[string, VSm]) =
  guardT(t0["a"].a)
  let r = rdSmf(t["a"], t, "a")
  if r == 5: symexTarget("smf_w")
  if r == x: symexTarget("smf_x")

# ---- passed by address: the formal is the slot -------------------------------
proc rdO4(v: O4; t: var Table[string, O4]; k: string): int =
  t[k] = O4(a: 5, b: 5)
  v.a
proc pO4(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdO4(t["a"], t, "a")
  if r == 5: symexTarget("o4_w")
  if r == x: symexTarget("o4_x")

proc rdO4f(v: O4; t: var Table[string, O4]; k: string): int =
  t[k].a = 5
  v.a
proc pO4f(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdO4f(t["a"], t, "a")
  if r == 5: symexTarget("o4f_w")
  if r == x: symexTarget("o4f_x")

proc rdBefore(v: O4; t: var Table[string, O4]; k: string): int =
  let b = v.a
  t[k] = O4(a: 5, b: 5)
  b
proc pBefore(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdBefore(t["a"], t, "a")
  if r == 5: symexTarget("before_w")
  if r == x: symexTarget("before_x")

proc rdBig(v: VBig; t: var Table[string, VBig]; k: string): int =
  t[k] = VBig(a: 5, s: "y")
  v.a
proc pBig(t0: Table[string, VBig]) =
  guardT(t0["a"].a)
  let r = rdBig(t["a"], t, "a")
  if r == 5: symexTarget("big_w")
  if r == x: symexTarget("big_x")

proc rdBigS(v: VBig; t: var Table[string, VBig]; k: string): bool =
  t[k].s = "yy"
  v.s == "yy"
proc pBigS(t0: Table[string, VBig]) =
  if t0.len != 1 or "a" notin t0 or t0["a"].s == "yy": return
  var t = t0
  if rdBigS(t["a"], t, "a"): symexTarget("bigs_w")
  else: symexTarget("bigs_x")

proc rdT4(v: T4; t: var Table[string, T4]; k: string): int =
  t[k] = (a: 5, b: 5, c: 5, d: 5)
  v.a
proc pT4(t0: Table[string, T4]) =
  guardT(t0["a"].a)
  let r = rdT4(t["a"], t, "a")
  if r == 5: symexTarget("t4_w")
  if r == x: symexTarget("t4_x")

proc rdA2(v: A2; t: var Table[string, A2]; k: string): int =
  t[k] = [5, 5]
  v[0]
proc pA2(t0: Table[string, A2]) =
  guardT(t0["a"][0])
  let r = rdA2(t["a"], t, "a")
  if r == 5: symexTarget("a2_w")
  if r == x: symexTarget("a2_x")

proc rdInh(v: Inh; t: var Table[string, Inh]; k: string): int =
  t[k] = Inh(a: 5)
  v.a
proc pInh(t0: Table[string, Inh]) =
  guardT(t0["a"].a)
  let r = rdInh(t["a"], t, "a")
  if r == 5: symexTarget("inh_w")
  if r == x: symexTarget("inh_x")

proc pKey(t0: Table[string, O4]; j: string) =
  guardT(t0["a"].a)
  if j notin t: return
  let r = rdO4(t[j], t, j)
  if r == 5: symexTarget("key_w")
  if r == x: symexTarget("key_x")

# ---- a key added or removed under the view; a view passed on ---------------
proc rdAdd(v: O4; t: var Table[string, O4]; k: string): int =
  t["b"] = O4(a: 5)
  v.a
proc pAdd(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdAdd(t["a"], t, "a")
  if r == 5: symexTarget("add_w")
  if r == x: symexTarget("add_x")

proc rdDel(v: O4; t: var Table[string, O4]; k: string): int =
  t.del(k)
  v.a
proc pDel(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdDel(t["a"], t, "a")
  if r == 0: symexTarget("del_z")
  if r == x: symexTarget("del_x")

proc rdNest(v: O4; t: var Table[string, O4]; k: string): int =
  rdO4(v, t, k)
proc pNest(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdNest(t["a"], t, "a")
  if r == 5: symexTarget("nest_w")
  if r == x: symexTarget("nest_x")

# ---- RFC-0016 PRC-05l-b: a view handed on ---------------------------------
proc rdNest2(v: O4; t: var Table[string, O4]; k: string): int =
  rdNest(v, t, k)
proc pNest2(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdNest2(t["a"], t, "a")
  if r == 5: symexTarget("nest2_w")
  if r == x: symexTarget("nest2_x")

proc rdLate(v: O4; t: var Table[string, O4]; k: string): int =
  ## Writes the Table, then reads the slot through its own formal: `v` here
  ## is the caller's `v`, the slot itself.
  discard rdO4(v, t, k)
  v.a
proc pLate(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdLate(t["a"], t, "a")
  if r == 5: symexTarget("late_w")
  if r == x: symexTarget("late_x")

proc rdIn(v: O4; t: var Table[string, O4]; k: string): int =
  t[k].a = 5
  v.a
proc rdMid(v: var O4; t: var Table[string, O4]; k: string): int =
  rdIn(v, t, k)
proc pMid(t0: Table[string, O4]) =
  ## The `mpairs` view as a `var` formal, handed on to a by-value one Nim
  ## passes by address.
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = rdMid(v, t, k)
  if r == 5: symexTarget("mid_w")
  if r == x: symexTarget("mid_x")

proc wrIn(v: var O4; t: var Table[string, O4]; k: string) =
  v.a = 5
proc wrMid(v: var O4; t: var Table[string, O4]; k: string) =
  wrIn(v, t, k)
proc pWrMid(t0: Table[string, O4]) =
  ## A write through the inner callee's formal is the Table's afterwards.
  guardT(t0["a"].a)
  for k, v in t.mpairs: wrMid(v, t, k)
  let r = t["a"].a
  if r == 5: symexTarget("wrmid_w")
  if r == x: symexTarget("wrmid_x")

proc rdInSm(v: VSm; t: var Table[string, VSm]; k: string): int =
  t[k].a = 5
  v.a
proc rdMidSm(v: var VSm; t: var Table[string, VSm]; k: string): int =
  rdInSm(v, t, k)
proc pMidSm(t0: Table[string, VSm]) =
  ## The same chain with a record Nim copies at the inner call: the write
  ## through the Table is not seen.
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = rdMidSm(v, t, k)
  if r == 5: symexTarget("midsm_w")
  if r == x: symexTarget("midsm_x")

proc rdNestSm(v: VSm; t: var Table[string, VSm]; k: string): int =
  rdSm(v, t, k)
proc pNestSm(t0: Table[string, VSm]) =
  guardT(t0["a"].a)
  let r = rdNestSm(t["a"], t, "a")
  if r == 5: symexTarget("nestsm_w")
  if r == x: symexTarget("nestsm_x")

proc rdKeep(v: O4; t: var Table[string, O4]; k: string): int = v.a
proc rdDelMid(v: O4; t: var Table[string, O4]; k: string): int =
  ## The key removed between the hops: the slot handed on is empty.
  t.del(k)
  rdKeep(v, t, k)
proc pDelMid(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  let r = rdDelMid(t["a"], t, "a")
  if r == 0: symexTarget("delmid_z")
  if r == x: symexTarget("delmid_x")

# ---- RFC-0016 PRC-05l-b: an `mpairs` view passed by value ------------------
proc pLoopO4(t0: Table[string, O4]) =
  ## Nim passes the by-value `O4` formal by address: the loop's slot.
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = rdO4(v, t, k)
  if r == 5: symexTarget("loopo4_w")
  if r == x: symexTarget("loopo4_x")

proc pLoopBefore(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = rdBefore(v, t, k)
  if r == 5: symexTarget("loopbefore_w")
  if r == x: symexTarget("loopbefore_x")

proc pLoopInh(t0: Table[string, Inh]) =
  guardT(t0["a"].a)
  var r = 0
  for v in t.mvalues: r = rdInh(v, t, "a")
  if r == 5: symexTarget("loopinh_w")
  if r == x: symexTarget("loopinh_x")

proc wrV(v: var O4; t: var Table[string, O4]; k: string): int =
  v.a = 5
  t[k].a
proc pLoopWr(t0: Table[string, O4]) =
  ## A `var` formal: the write through it is the Table's.
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = wrV(v, t, k)
  if r == 5: symexTarget("loopwr_w")
  if r == x: symexTarget("loopwr_x")

proc pLoopSm(t0: Table[string, VSm]) =
  ## A record Nim copies at the call: the Table's write is not seen.
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = rdSm(v, t, k)
  if r == 5: symexTarget("loopsm_w")
  if r == x: symexTarget("loopsm_x")

for a in [-3, 3, 7, 49]:
  nat(pSm({"a": VSm(a: a, b: 2)}.toTable))
  nat(pO3({"a": O3(a: a)}.toTable))
  nat(pT2({"a": (a: a, b: 0)}.toTable))
  nat(pSmf({"a": VSm(a: a, b: 2)}.toTable))
  nat(pO4({"a": O4(a: a)}.toTable))
  nat(pO4f({"a": O4(a: a)}.toTable))
  nat(pBefore({"a": O4(a: a)}.toTable))
  nat(pBig({"a": VBig(a: a, s: "x")}.toTable))
  nat(pBigS({"a": VBig(a: a, s: "x")}.toTable))
  nat(pT4({"a": (a: a, b: 0, c: 0, d: 0)}.toTable))
  nat(pA2({"a": [a, 0]}.toTable))
  nat(pInh({"a": Inh(a: a)}.toTable))
  for j in ["a", "b"]:
    nat(pKey({"a": O4(a: a)}.toTable, j))
  nat(pAdd({"a": O4(a: a)}.toTable))
  nat(pDel({"a": O4(a: a)}.toTable))
  nat(pNest({"a": O4(a: a)}.toTable))
  nat(pNest2({"a": O4(a: a)}.toTable))
  nat(pLate({"a": O4(a: a)}.toTable))
  nat(pMid({"a": O4(a: a)}.toTable))
  nat(pWrMid({"a": O4(a: a)}.toTable))
  nat(pMidSm({"a": VSm(a: a, b: 2)}.toTable))
  nat(pNestSm({"a": VSm(a: a, b: 2)}.toTable))
  nat(pDelMid({"a": O4(a: a)}.toTable))
  nat(pLoopO4({"a": O4(a: a)}.toTable))
  nat(pLoopBefore({"a": O4(a: a)}.toTable))
  nat(pLoopInh({"a": Inh(a: a)}.toTable))
  nat(pLoopWr({"a": O4(a: a)}.toTable))
  nat(pLoopSm({"a": VSm(a: a, b: 2)}.toTable))

suite "tsymex_0016_prc05l_tableview":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 754
    check parseInt(symexWalkerVersion) >= 759   ## RFC-0016 PRC-05l-b
    check parseInt(symexWalkerVersion) >= 1034  ## RFC-0016 WIN-F6: the int-result bridge

  test "a record of at most three words is copied at the call":
    pin(pSm, "sm_w", false, sxUnsat)
    pin(pSm, "sm_x", true, sxSat)
    pin(pO3, "o3_w", false, sxUnsat)
    pin(pO3, "o3_x", true, sxSat)
    pin(pT2, "t2_w", false, sxUnsat)
    pin(pT2, "t2_x", true, sxSat)
    pin(pSmf, "smf_w", false, sxUnsat)
    pin(pSmf, "smf_x", true, sxSat)

  test "a larger record, an array, an inheritable object: the slot itself":
    pin(pO4, "o4_w", true, sxSat)
    pin(pO4, "o4_x", false, sxUnsat)
    pin(pO4f, "o4f_w", true, sxSat)
    pin(pO4f, "o4f_x", false, sxUnsat)
    pin(pBefore, "before_w", false, sxUnsat)
    pin(pBefore, "before_x", true, sxSat)
    pin(pBig, "big_w", true, sxSat)
    pin(pBig, "big_x", false, sxUnsat)
    pin(pBigS, "bigs_w", true, sxSat)
    pin(pBigS, "bigs_x", false, sxUnsat)
    pin(pT4, "t4_w", true, sxSat)
    pin(pT4, "t4_x", false, sxUnsat)
    pin(pA2, "a2_w", true, sxSat)
    pin(pA2, "a2_x", false, sxUnsat)
    pin(pInh, "inh_w", true, sxSat)
    pin(pInh, "inh_x", false, sxUnsat)
    pin(pKey, "key_w", true, sxSat)
    pin(pKey, "key_x", false, sxUnsat)

  test "another key added, the key removed: the `var` view's rules":
    # RFC-0016 PRC-05m: a parameter's slot count is a solver term. A
    # one-entry table built by `initTable(0)` has 4 slots, and adding "b"
    # rehashes it (4 - 1 < 4), freeing the store `v` views: the read is
    # undefined there and declines. With 8 slots or more (the native
    # inputs here, `toTable`) it does not rehash and the slot is exact:
    # `add_x` is sat there, and `add_w` reachable only past the decline.
    pin(pAdd, "add_w", false, sxUnknown)
    pin(pAdd, "add_x", true, sxSat)
    pin(pDel, "del_z", true, sxSat)
    pin(pDel, "del_x", false, sxUnsat)
  test "a view passed on to another callee: the slot through both hops":
    # RFC-0016 PRC-05l-b: the inner by-value formal is passed by address
    # too (`O4`, over three words), so it is the slot `rdO4` writes.
    pinF(pNest, "nest_w", true, sxSat)
    pinF(pNest, "nest_x", false, sxUnsat)
    pinF(pNest2, "nest2_w", true, sxSat)
    pinF(pNest2, "nest2_x", false, sxUnsat)
    pinF(pLate, "late_w", true, sxSat)
    pinF(pLate, "late_x", false, sxUnsat)
    pinF(pMid, "mid_w", true, sxSat)
    pinF(pMid, "mid_x", false, sxUnsat)
    pinF(pWrMid, "wrmid_w", true, sxSat)
    pinF(pWrMid, "wrmid_x", false, sxUnsat)

  test "a view handed on to a formal Nim copies: the copy":
    pinF(pMidSm, "midsm_w", false, sxUnsat)
    pinF(pMidSm, "midsm_x", true, sxSat)
    pinF(pNestSm, "nestsm_w", false, sxUnsat)
    pinF(pNestSm, "nestsm_x", true, sxSat)

  test "the key removed between the hops: the empty slot handed on":
    pinF(pDelMid, "delmid_z", true, sxSat)
    pinF(pDelMid, "delmid_x", false, sxUnsat)

  test "an `mpairs` view passed by value: the slot or the copy":
    pinF(pLoopO4, "loopo4_w", true, sxSat)
    pinF(pLoopO4, "loopo4_x", false, sxUnsat)
    pinF(pLoopBefore, "loopbefore_w", false, sxUnsat)
    pinF(pLoopBefore, "loopbefore_x", true, sxSat)
    pinF(pLoopInh, "loopinh_w", true, sxSat)
    pinF(pLoopInh, "loopinh_x", false, sxUnsat)
    pinF(pLoopWr, "loopwr_w", true, sxSat)
    pinF(pLoopWr, "loopwr_x", false, sxUnsat)
    pinF(pLoopSm, "loopsm_w", false, sxUnsat)
    pinF(pLoopSm, "loopsm_x", true, sxSat)
