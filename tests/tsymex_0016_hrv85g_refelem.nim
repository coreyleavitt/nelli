## RFC-0016 HRV-85g -- the remainder of HRV-85f.
## A positional tuple element reached through a `ref`, a `ptr` or a `var`
## formal, mutated with an argument that calls a routine
## (`b.q[0][gk()] = 1`, `x[0][bump()] = 1`, `b.q[0].add gk()`).
## Native order (Nim 2.2.10, c and cpp, measured and read in the generated
## code): every argument that calls a routine is hoisted into a temporary
## first, then the whole address chain, dereferences included, is computed
## inline in the mutating call. So a call that rebinds the pointer leaves
## Nim writing the NEW object, and a call that writes the element is seen.
## The element is therefore read after the arguments, through the chain as
## it then stands. Each exact shape is a `pinFind` (a native run on c and
## cpp) with an `sxSat` twin and an `sxUnsat` twin. The OrderedTable-in-a-
## heap-tuple and global-aliasing shapes moved to
## `tsymex_0016_hrv85h_aliasheap`.
import std/[unittest, strutils, tables, sequtils]
import nelli/symex
import nelli/smt/soundness
import ./s8cu_helpers

type
  TupBox = ref object
    q: (OrderedTable[int, int], int)
  SeqBox = ref object
    q: (seq[int], int)
  Outer = ref object
    inner: TupBox
  SeqOuter = ref object
    inner: SeqBox
  SeqPair = (seq[int], int)
  Pair = (OrderedTable[int, int], int)

template keysOf(t: untyped): int =
  (block:
    var x = 0
    for k in t.keys: x = x * 10 + k
    x)

var gb: TupBox
var gs: SeqBox
var go: Outer
var gv: Pair
var gso: SeqOuter
var gt, gt2: SeqPair
var gtp: ptr SeqPair

proc gk(): int = 3
proc rebind(): int =
  ## Points `gb` at a fresh box, then names the key.
  gb = TupBox()
  3
proc writeThru(): int =
  ## Writes the element the caller is inserting into, then names the key.
  gb.q[0][7] = 7
  3
proc sWrite(): int =
  gs.q[0].add 9
  4
proc sRebind(): int =
  gs = SeqBox()
  4
proc oRebind(): int =
  go.inner = TupBox()
  3
proc bumpGv(): int =
  gv[0][7] = 7
  3
proc sGrow(): int =
  ## Appends to the seq the caller deletes from, then names index 0.
  gs.q[0].add 7
  0
proc soRebind(): int =
  gso.inner = SeqBox()
  4
proc pAdd(): int =
  ## Appends through the global pointer, then names the value.
  gtp[][0].add 9
  4
proc pRebind(): int =
  gtp = addr gt2
  4

# ---- a seq element through a ref, add ----
proc seqWrite(n: int) =
  gs = SeqBox()
  gs.q[0].add sWrite()
  if gs.q[0] == @[9, 4] and n == 1: symexTarget("hit")
proc seqWriteNo(n: int) =
  gs = SeqBox()
  gs.q[0].add sWrite()
  if gs.q[0] != @[9, 4]: symexTarget("hit")
proc seqRebind(n: int) =
  gs = SeqBox()
  let old = gs
  gs.q[0].add sRebind()
  if old.q[0].len == 0 and gs.q[0] == @[4] and n == 1: symexTarget("hit")
proc seqRebindNo(n: int) =
  gs = SeqBox()
  let old = gs
  gs.q[0].add sRebind()
  if old.q[0].len != 0 or gs.q[0] != @[4]: symexTarget("hit")

# ---- a `var` formal over a local (aliasing a global: HRV-85h) ----
proc viaVar(x: var Pair; n: int) =
  x[0][bumpGv()] = n
proc varLocal(n: int) =
  var p: Pair
  viaVar(p, n)
  if keysOf(p[0]) == 3 and p[0][3] == 4: symexTarget("hit")
proc varLocalNo(n: int) =
  var p: Pair
  viaVar(p, n)
  if keysOf(p[0]) != 3 or p[0][3] != n: symexTarget("hit")

# ---- an unwritten global's table written by a callee (986->987) ----
# The store observes nothing of the table it stores into: a hit that never
# reads `gv` is no read of its entry value (trusted); a later read is
# (`rsAmbient`: the witness does not carry an OrderedTable global).
proc writeOnlyGv(n: int) =
  discard bumpGv()
  if n == 4: symexTarget("hit")
proc writeOnlyGvNo(n: int) =
  discard bumpGv()
  if n == 4 and n != 4: symexTarget("hit")
proc writeThenReadGv(n: int) =
  discard bumpGv()
  if gv[0].len == 1 and n == 4: symexTarget("hit")

# ---- a seq element through a ref, the call's effect seen ----
proc boxSeqCall(n: int) =
  let b = SeqBox()
  b.q[0].add gk()
  b.q[0].add n
  if b.q[0] == @[3, 5] and b.q[1] == 0: symexTarget("hit")
proc boxSeqCallNo(n: int) =
  let b = SeqBox()
  b.q[0].add gk()
  b.q[0].add n
  if b.q[0] != @[3, n]: symexTarget("hit")
proc seqDelGrow(n: int) =
  gs = SeqBox(q: (@[1, 2], n))
  gs.q[0].del sGrow()
  if gs.q[0] == @[7, 2] and gs.q[1] == 4: symexTarget("hit")
proc seqDelGrowNo(n: int) =
  gs = SeqBox(q: (@[1, 2], n))
  gs.q[0].del sGrow()
  if gs.q[0] != @[7, 2] or gs.q[1] != n: symexTarget("hit")
proc seqOuterRebind(n: int) =
  gso = SeqOuter(inner: SeqBox())
  let old = gso.inner
  gso.inner.q[0].add soRebind()
  if old.q[0].len == 0 and gso.inner.q[0] == @[4] and n == 2:
    symexTarget("hit")
proc seqOuterRebindNo(n: int) =
  gso = SeqOuter(inner: SeqBox())
  let old = gso.inner
  gso.inner.q[0].add soRebind()
  if old.q[0].len != 0 or gso.inner.q[0] != @[4]: symexTarget("hit")

# ---- a ptr step: the call writes through the pointer, or moves it ----
proc ptrAdd(n: int) =
  gt = (@[1], n)
  gtp = addr gt
  gtp[][0].add pAdd()
  if gt[0] == @[1, 9, 4] and n == 3: symexTarget("hit")
proc ptrAddNo(n: int) =
  gt = (@[1], n)
  gtp = addr gt
  gtp[][0].add pAdd()
  if gt[0] != @[1, 9, 4]: symexTarget("hit")
proc ptrMove(n: int) =
  gt = (@[1], n)
  gt2 = (@[2], n)
  gtp = addr gt
  gtp[][0].add pRebind()
  if gt[0] == @[1] and gt2[0] == @[2, 4] and n == 3: symexTarget("hit")
proc ptrMoveNo(n: int) =
  gt = (@[1], n)
  gt2 = (@[2], n)
  gtp = addr gt
  gtp[][0].add pRebind()
  if gt[0] != @[1] or gt2[0] != @[2, 4]: symexTarget("hit")
proc ptrLocal(n: int) =
  var v: SeqPair
  let p = addr v
  p[][0].add gk()
  if v[0] == @[3] and n == 1: symexTarget("hit")
proc ptrLocalNo(n: int) =
  var v: SeqPair
  let p = addr v
  p[][0].add gk()
  if v[0] != @[3]: symexTarget("hit")


template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat
template satTrusted(f: untyped) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxSat
    check r.trusted

suite "RFC-0016 HRV-85g: native ground truth":
  test "the arguments run before the address chain":
    gb = TupBox()
    var old = gb
    gb.q[0][rebind()] = 6
    check old.q[0].len == 0
    check keysOf(gb.q[0]) == 3
    gb = TupBox()
    gb.q[0][writeThru()] = 4
    check keysOf(gb.q[0]) == 73
    gs = SeqBox()
    gs.q[0].add sWrite()
    check gs.q[0] == @[9, 4]
    gs = SeqBox()
    let olds = gs
    gs.q[0].add sRebind()
    check olds.q[0].len == 0
    check gs.q[0] == @[4]
    go = Outer(inner: TupBox())
    let oldi = go.inner
    go.inner.q[0][oRebind()] = 2
    check oldi.q[0].len == 0
    check keysOf(go.inner.q[0]) == 3
    gv = (initOrderedTable[int, int](), 0)
    viaVar(gv, 4)
    check keysOf(gv[0]) == 73
    gv = (initOrderedTable[int, int](), 0)
    let p = addr gv
    p[][0][bumpGv()] = 4
    check keysOf(gv[0]) == 73
    gs = SeqBox(q: (@[1, 2], 4))
    gs.q[0].del sGrow()
    check gs.q[0] == @[7, 2]
    gso = SeqOuter(inner: SeqBox())
    let oldso = gso.inner
    gso.inner.q[0].add soRebind()
    check oldso.q[0].len == 0
    check gso.inner.q[0] == @[4]
    gt = (@[1], 3)
    gtp = addr gt
    gtp[][0].add pAdd()
    check gt[0] == @[1, 9, 4]
    gt = (@[1], 3)
    gt2 = (@[2], 3)
    gtp = addr gt
    gtp[][0].add pRebind()
    check gt[0] == @[1]
    check gt2[0] == @[2, 4]

suite "RFC-0016 HRV-85g: a tuple element through a ref, ptr or var step":
  test "a local ref, a value calling a routine":
    satTrusted boxSeqCall
    unsat boxSeqCallNo
  test "the added value's call writes the element":
    satTrusted seqWrite
    unsat seqWriteNo
  test "the added value's call rebinds the ref":
    satTrusted seqRebind
    unsat seqRebindNo
  test "the deleted index's call grows the element":
    satTrusted seqDelGrow
    unsat seqDelGrowNo
  test "two ref steps, the inner rebound":
    satTrusted seqOuterRebind
    unsat seqOuterRebindNo
  test "a var formal over a local, the key calling a routine":
    satTrusted varLocal
    unsat varLocalNo
  test "a ptr step, the call writing through it":
    satTrusted ptrAdd
    unsat ptrAddNo
  test "a ptr step, the call moving it":
    satTrusted ptrMove
    unsat ptrMoveNo
  test "a local ptr":
    satTrusted ptrLocal
    unsat ptrLocalNo

suite "RFC-0016 HRV-85g: an unwritten global's table written, not read":
  test "a store into it is no read of its entry value":
    satTrusted writeOnlyGv
    unsat writeOnlyGvNo
  test "a later read of it still is":
    gv = default(Pair)   # the host's value is what the replay child holds
    let r = pinFind(writeThenReadGv, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)

suite "RFC-0016 HRV-85g: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 714
    # RFC-0016 HRV-85g (986->987): a table store observes nothing of its table.
    check parseInt(symexWalkerVersion) >= 987
