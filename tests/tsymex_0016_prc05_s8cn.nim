## RFC-0016 PRC-05: S8cn's declines, triaged one by one at walker 572.
##
## S8cn (`worker-reports/s8cn.md`, "Declines for RFC-0016") listed about
## eighteen shapes the walk declines instead of deciding: a `lent` loop with a
## write, a `let` cursor, a by-value actual reached by name, and the views of
## a Table. Each is probed here. What is exact is `pinFind`ed against the
## compiled run (c and cpp); what still declines is `pinDecline`d by its kind
## and message, and names the PRC-05a..PRC-05p row that owns the exact model.
##
## Fixed here: a by-value actual the callee reaches by name and only READS
## (`rdG(gsq)` with `gsq[0] + s[0]`): the callee writes nothing a global, a
## capture or the heap holds, so the formal and the name read the same
## bytes. A callee that writes an element (`wrG`) is exact since walker 574 (PRC-05c).
##
## The "ds, dt, dv forms" the row also names are not S8cn's: they are the
## labels `ds`, `dt` and `dv` of S8at (`tsymex_rfc0005_s8at_remainder_d`:
## a distinct-seq/tuple cast through a pointer) and S8ap, all decided at
## their own slices. Dropped from the row.
import std/[unittest, strutils, tables]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05_s8cn")

type
  VSm = object
    a, b: int
  VBig = object
    a, b, c, d: int
    s: string
  Obj2 = object
    a: int
    b: seq[int]
  VK = enum vkA, vkB
  VVar = object
    case kind: VK
    of vkA: a: int
    of vkB: b: int

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99: return

template guardT(): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = t0["a"]
  if x > 100 or x < -100: return

var gsq: seq[int]

# ---- exact at head: a record in a Table, no view ------------------------------
proc rec1(n: int) =
  var t = initTable[string, VSm]()
  t["k"] = VSm(a: n, b: 2)
  if t["k"].a == 7: symexTarget("hit")
proc rec1d(n: int) =
  var t = initTable[string, VSm]()
  t["k"] = VSm(a: n, b: 2)
  if t["k"].a == 7 and n != 7: symexTarget("hit")
proc rec2(n: int) =
  var t = initTable[string, VBig]()
  t["k"] = VBig(a: n, b: 2, s: "x")
  if t["k"].s == "x" and t["k"].a == 7: symexTarget("hit")

# ---- fixed: a by-value actual reached by name, only read ----------------------
proc rdG(s: seq[int]): int = gsq[0] + s[0]
proc rdOk(n: int) =
  guardN()
  gsq = @[n]
  if rdG(gsq) == 2 * n and n == 3: symexTarget("hit")
proc rdOkD(n: int) =
  guardN()
  gsq = @[n]
  if rdG(gsq) != 2 * n: symexTarget("hit")
proc rdGLen(s: seq[int]): int = gsq.len + s.len
proc rdOkLen(n: int) =
  guardN()
  gsq = @[n, n]
  if rdGLen(gsq) == 4: symexTarget("hit")

# ---- PRC-05c, exact at 574: the callee WRITES an element it reaches by name --
proc wrG(s: seq[int]): int =
  gsq[0] = 99
  s[0]
proc wrByName(n: int) =
  guardN()
  gsq = @[n]
  if wrG(gsq) == 99: symexTarget("hit")

# ---- PRC-05a: a `lent` loop with a possible write -----------------------------
proc lentItems(n: int) =
  guardN()
  var s = @[n]
  for x in s:
    s[0] = 99
    if x == 99: symexTarget("hit")
proc lentTabValues(t0: Table[string, int]) =
  guardT()
  var t = t0
  for v in t.values:
    t["a"] = 99
    if v == 99: symexTarget("hit")

# ---- PRC-05b: a `let` cursor --------------------------------------------------
proc letCursor(n: int) =
  guardN()
  var s = @[n]
  let c = s
  s[0] = 99
  if c[0] == 99: symexTarget("hit")

# ---- PRC-05d: non-scalar `pairs` and array `items` ----------------------------
proc nsPairs(n: int) =
  guardN()
  var s = @[Obj2(a: n, b: @[n])]
  for i, x in s:
    s[0].b[0] = 99
    if x.b[0] == 99: symexTarget("hit")
proc nsArrItems(n: int) =
  guardN()
  var a = [Obj2(a: n, b: @[n])]
  for x in a:
    a[0].b[0] = 99
    if x.b[0] == 99: symexTarget("hit")

# ---- PRC-05e: a `let` over a formal, a ptr write ------------------------------
proc letFormal(a: seq[int]; p: ptr seq[int]) =
  let c = a
  p[][0] = 99
  if c[0] == 99: symexTarget("hit")
proc letFormalCall(n: int) =
  guardN()
  var s = @[n]
  letFormal(s, addr s)

# ---- PRC-05f: a `var` proc value handed a view and its Table ------------------
proc rab(v: var int; t: Table[string, int]; k: string): int =
  v += 1
  t[k]
proc viaVarProc(t0: Table[string, int]) =
  guardT()
  var t = t0
  var f = rab
  for k, v in t.mpairs:
    let r = f(v, t, k)
    if r == x + 1: symexTarget("hit")

# ---- PRC-05g: by a global's name ----------------------------------------------
proc sqG(v: var int; i: int): int =
  v += 1
  gsq[i]
proc byGlobalName(n: int) =
  guardN()
  gsq = @[n]
  for i, x in gsq.mpairs:
    if sqG(x, i) == n + 1: symexTarget("hit")

# ---- PRC-05h: two elements of one seq, with the seq ---------------------------
proc f3(a, b: var int; s: var seq[int]) =
  a = 99
  if b == 99: symexTarget("hit")
proc twoSame(n: int) =
  guardN()
  var s = @[n, n]
  f3(s[0], s[0], s)
proc twoComputed(n, i: int) =
  guardN()
  if i < 0 or i > 1: return
  var s = @[n, n]
  f3(s[i], s[0], s)

# ---- PRC-05i: a pointer to the view, a call receiving the Table ---------------
type Hold = object
  w: ptr int
proc viaPtr(h: Hold; t: var Table[string, int]; k: string): int =
  h.w[] += 1
  t[k]
proc ptrAndTable(t0: Table[string, int]) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    let r = viaPtr(Hold(w: addr v), t, k)
    if r == x + 1: symexTarget("hit")

# ---- PRC-05j: a callee's mutated local copy of the Table ----------------------
proc tc2(v: var int; t: Table[string, int]; k: string): int =
  var c = t
  v = 77
  result = c[k]
  c[k] = 1
proc mutatedCopy(t0: Table[string, int]) =
  guardT()
  if x == 77: return
  var t = t0
  for k, v in t.mpairs:
    if tc2(v, t, k) == x: symexTarget("hit")

# PRC-05k (`clear` and `pop`, with and without a view) is exact since walker
# 584 and pinned in `tsymex_0016_prc05k_clearpop`.

# ---- exact: a Table value type with a variant arm -----------------------------
proc varVal(n: int) =
  var t = initTable[string, VVar]()
  t["k"] = VVar(kind: vkA, a: n)
  if t["k"].kind == vkA and t["k"].a == 7: symexTarget("hit")

# ---- PRC-05l: a non-scalar by-value actual that is a view ---------------------
proc rdv(v: VSm; t: var Table[string, VSm]; k: string): int =
  t[k] = VSm(a: 5, b: 5)
  v.a
proc byValView(t0: Table[string, VSm]) =
  if t0.len != 1 or "a" notin t0: return
  var t = t0
  if rdv(t["a"], t, "a") == 5: symexTarget("hit")

# ---- PRC-05m: the callee's write at a non-literal key -------------------------
proc wrRead(v: var int; t: var Table[string, int]; j: string): int =
  t[j] = v + 1
  v = v + 2
  if j == "a": t[j] else: v
proc otherKey(t0: Table[string, int]; j: string) =
  guardT()
  var t = t0
  for k, v in t.mpairs:
    let r = wrRead(v, t, j)
    if j == "a" and r == x + 3: symexTarget("nl2_same_live")
    if j != "a" and r == x + 2: symexTarget("nl2_other_live")
    if j == "a" and r == x + 1: symexTarget("nl2_same_dead")

# ---- PRC-05n: `del` of an entry in a two-entry table --------------------------
proc delTwo(t0: Table[string, int]) =
  if t0.len != 2: return
  var t = t0
  for k, v in t.mpairs:
    t.del(k)
    if v == 0: symexTarget("hit")
    break

# ---- PRC-05o: a pointer to the view, a key added -------------------------------
proc ptrGrow1(t0: Table[string, int]) =
  guardT()
  if x == 9: return
  var t = t0
  for k, v in t.mpairs:
    let p = addr v
    t["b"] = 1
    p[] = 9
    break
  if t["a"] != 9: symexTarget("hit")

type PNode = ref object
  val: int
  next: PNode
proc seqNodeWit(s: seq[PNode]) =
  if s.len == 2 and s[0] != nil and s[0].val == 4: symexTarget("hit")
proc plainEntry(x: int) = discard
proc genEntry[T](x: T) = discard

suite "PRC-05: S8cn's declines":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 572

  test "a record as a Table value, no view: exact":
    check pinFind(rec1, tLabel("hit")).status == sxSat
    check pinFind(rec1d, tLabel("hit")).status == sxUnsat
    check pinFind(rec2, tLabel("hit")).status == sxSat

  test "a by-value actual the callee reaches by name and only reads: exact":
    check pinFind(rdOk, tLabel("hit")).status == sxSat
    check pinFind(rdOkD, tLabel("hit")).status == sxUnsat
    check pinFind(rdOkLen, tLabel("hit")).status == sxSat

  test "PRC-05c: a by-value actual the callee reaches by name and writes":
    # Moved at walker 574: exact (tsymex_0016_prc05_cg has the rest).
    check pinFind(wrByName, tLabel("hit")).status == sxSat

  test "the callee's write at the view's own key is exact":
    check pinFind(otherKey, tLabel("nl2_same_live")).status == sxSat

  test "PRC-05a: a lent loop with a possible write":
    # Moved at walker 608 (PRC-05a): the loop variable is the element's
    # location, so the write is seen through it (`tsymex_0016_prc05a_lent`
    # has the rest). The write is read natively: sat.
    check pinFind(lentItems, tLabel("hit")).status == sxSat
    check pinFind(lentTabValues, tLabel("hit")).status == sxSat

  test "PRC-05b: a let cursor":
    # Moved at walker 768 (PRC-05b): under orc and arc a routine's `var`
    # written while `c` lives is never borrowed, so `c` is a copy at the
    # `let` and the write is not read through it: unsat
    # (`tsymex_0016_prc05b_orc`, `tsymex_0016_prc05b_arc` have the rest).
    check parseInt(symexWalkerVersion) >= 738
    check pinFind(letCursor, tLabel("hit")).status == sxUnsat

  test "PRC-05d: non-scalar pairs and array items":
    # Moved at walker 608 (PRC-05d): the loop variable is a copy, so the
    # body's write is not seen through it: unsat.
    check pinFind(nsPairs, tLabel("hit")).status == sxUnsat
    check pinFind(nsArrItems, tLabel("hit")).status == sxUnsat

  test "PRC-05e: a let over a formal with a ptr write":
    # Moved at walker 742 (PRC-05e): under orc and arc `c` is a cursor over
    # the formal, whose payload the pointer's element write reaches: read
    # through `c` natively, sat (`tsymex_0016_prc05e_orc`,
    # `tsymex_0016_prc05e_arc` have the rest).
    check parseInt(symexWalkerVersion) >= 742
    check pinFind(letFormalCall, tLabel("hit")).status == sxSat

  test "PRC-05f: a var proc value with a view and its Table (exact since PRC-05f)":
    check pinFind(viaVarProc, tLabel("hit")).status == sxSat

  test "PRC-05g: by a global's name":
    # Exact since walker 578 (PRC-05g): the element is a `slot` entry rooted
    # at the global (`tsymex_0016_prc05_g`).
    check pinFind(byGlobalName, tLabel("hit")).status == sxSat

  test "PRC-05h: two elements of one seq with the seq":
    # Exact since walker 771 (PRC-05h): one location where the indices are
    # equal (`tsymex_0016_prc05h_twoelems` has the rest). `a = 99` is read
    # through `b` natively: sat.
    check pinFind(twoSame, tLabel("hit")).status == sxSat
    check pinFind(twoComputed, tLabel("hit")).status == sxSat

  test "PRC-05i: a pointer to the view and a call receiving the Table":
    # Moved by PRC-05i (walker 745): the pointer's cell is the slot's cell in
    # the callee, so `h.w[] += 1; t[k]` reads x + 1 natively (c and cpp, orc
    # and arc): sat (`tsymex_0016_prc05i_ptrview` has the rest).
    check parseInt(symexWalkerVersion) >= 745
    check pinFind(ptrAndTable, tLabel("hit")).status == sxSat

  test "PRC-05j: a mutated local copy":
    # Moved at walker 743 (PRC-05j): `var c = t` is a copy on every setting,
    # so `c[k]` reads the value at the copy point, not the view's 77
    # (`tsymex_0016_prc05j_varcopy` has the rest): sat.
    check parseInt(symexWalkerVersion) >= 743
    check pinFind(mutatedCopy, tLabel("hit")).status == sxSat

  test "PRC-05l: a non-scalar by-value view":
    # Moved at walker 805 (PRC-05l): `VSm` is two words, copied at the call,
    # so the callee's write is not read through `v`: `v.a == 5` exactly when
    # the entry was 5, sat (`tsymex_0016_prc05l_tableview` has the rest, the
    # by-address sizes included).
    check parseInt(symexWalkerVersion) >= 754
    check pinFind(byValView, tLabel("hit")).status == sxSat

  test "PRC-05m: a callee's write at a non-literal key under a view":
    # Moved at walker 810 (PRC-05m): the parameter's slot count is a solver
    # term, so the key `j` added splits on whether it rehashed. Where it did
    # not (the native `toTable` input has 8 slots), the write through `v`
    # stays in the slot: `r == x + 2`, sat; at `j == "a"` nothing is added
    # and the write is seen at the key, so `x + 1` is dead and the length
    # check raises on the other key. The rehash fork declines only there.
    check parseInt(symexWalkerVersion) >= 755
    check pinFind(otherKey, tLabel("nl2_other_live")).status == sxSat
    check pinFind(otherKey, tLabel("nl2_same_dead")).status == sxRaised

  test "PRC-05n: del in a two-entry table":
    # Moved at walker 815 (PRC-05n): past the removal the view's slot holds
    # any present entry or none (replay-gated, `feTableIterOrder`); Nim's
    # layout empties it for the witness's keys, and the replay agrees.
    check parseInt(symexWalkerVersion) >= 757
    check pinFind(delTwo, tLabel("hit")).status == sxSat

  test "PRC-05o: a key added under a pointer to the view":
    pinDecline(ptrGrow1, declKey, feUnsupportedOp, needle = "a key added under")

  test "a variant as a Table value, no view: exact":
    check pinFind(varVal, tLabel("hit")).status == sxSat

  test "a seq of refs: the witness carries its elements and replays (HRV-75)":
    let r = symexFind(seqNodeWit, tLabel("hit"))
    check r.status == sxSat
    check r.trusted
    let w = r.witness[0]
    check w.len == 2
    check w[0] != nil and w[0].val == 4
    symexCaptureBegin()
    try: seqNodeWit(w)
    except Defect, CatchableError: discard
    let h = symexCaptureEnd()
    check "hit" in h

  test "PRC-05p: a generic routine as the entry of symexForAll is refused":
    check compiles(symexForAll(integers(0, 10), plainEntry,
                               inMemoryDatabase()))
    check not compiles(symexForAll(integers(0, 10), genEntry,
                                   inMemoryDatabase()))
