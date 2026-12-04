## RFC-0016 HRV-24f: the address-taken locals HRV-24e kept declined by name
## in the unchecked wrap scan (`abstraction.nim`), at walker 756
## (placeholder). The file builds with `-d:danger` (its `.nim.cfg`,
## `--opt:none`, as `tsymex_0016_hrv24e_interval`): every runtime check off,
## signed overflow undefined, the wrap scan on.
##
## `r.abstractions.len` counts the params promoted to an unbounded Int. Before
## (walker 722) each promotion pin below promoted nothing:
##   capLambda     `let c = addr n` captured by a lambda that stores through
##                 it: the lambda's body is summarized for `c` as a formal is
##                 (`summarizeName`), and its stores are `n`'s values
##   capNested     ... captured by a nested routine the walk inlines
##                 (`CallShape.capStores`)
##   rebindVar     the cell handed to a `var ptr int` formal the callee
##                 rebinds: what the formal holds after the call is either the
##                 cell or a pointer the callee reached some other way, so
##                 every store through it or the actual afterwards joins `n`'s
##                 values (an over-approximation: natively the later store
##                 writes another local)
## Each has a refuting twin that is exactly `sxUnsat` and a declining twin
## whose store may be `high(int)`, so `a + n` may leave int64 and nothing may
## promote (`capLambdaWide`, `capNestedWide`, `rebindWide`, and HRV-24e's
## `addrCapture`). Every `sxSat` and `sxUnsat` is judged natively by
## `pinFind`; each declining twin's hit path does not take the wide store.
##
## A routine value that is not called directly (`let f = k; f()`, a lambda
## alias, a nested routine or lambda handed to `callIt` / `applyI`, `@[k]`
## then `fs[0]()`, `xs.apply(k)`, a proc in a global, nested routines calling
## each other, a lambda calling a nested routine) never promotes `n`: the
## `v*` shapes (store `high(int)`, the hit needs `not b`) are `sxSat` and
## promote nothing; the `n*` twins (store -1000, a real witness at a = 5) are never
## sxUnsat and promote nothing; most are an exact trusted sxSat. Pinned in the last suite so no change starts promoting.
##
## Kept declined by name, one pin per escape kind (no name follows the
## pointer, so no store through it can be listed): stored in a global
## (`escGlobal`), in a heap cell (`escHeap`), handed to an opaque routine
## (`escOpaque`; its body is out of the walk by its pragma).
##
## RFC-0016 HRV-24g (walker 728, no verdict change): each of the three has a
## narrow twin (`escGlobalN`, `escHeapN`, `escOpaqueN`) whose store through the
## escape is -1000, natively reachable at a = 5. A promotion of `n` to its
## pre-store interval would be a false sxUnsat; each is pinned never sxUnsat
## with no abstraction naming `n`. Why the three stay declined is recorded in
## the HRV-24g row of `docs/rfc-data/0016-worklist.toml`.
##
## RFC-0016 HRV-24g item (1) (walker 761, placeholder): a `ptr` global every
## code that may read it is walked (`IRGlobal.readClosed`) keeps the cell it is
## given exact: every store through it joins the cell's values
## (`summarizePtrGlobals`). `escGlobalN` and `globP` promote; each hidden-read
## cause and each use the join does not follow is pinned declined.
##
## RFC-0016 HRV-24g heap item (walker 762, placeholder): a pointer kept in a
## field of a fresh local heap cell (`Box(p: addr n)`) or of a `var` object
## literal is followed through the field while no name holding the box
## escapes and the constructor is the field's only write (`settleHeld`):
## every `x.p[] = v` joins `n`'s values. `escHeapN` and `heapP` promote;
## `escHeap` (stores `high(int)`) still promotes 0; each way the box or its
## field reaches code the join does not follow is pinned declined.
import std/[unittest, strutils, sequtils, parseutils]
import nelli
import nelli/symex
import ./s8cu_helpers

static:
  doAssert defined(danger), "tsymex_0016_hrv24f_escape builds with -d:danger"

type Box = ref object
  p: ptr int

var gp: ptr int

proc keepP(p: ptr int) = gp = p
proc rebind(p: var ptr int) = p = gp
proc rebindIf(p: var ptr int, b: bool) =
  if b: p = gp
proc rebindSet(p: var ptr int) =
  p[] = -7
  p = gp
proc opq(p: ptr int) {.symexOpaque.} = p[] = high(int)
proc opqN(p: ptr int) {.symexOpaque.} = p[] = -1000

# ---- (1) a closure or a nested routine captures the pointer ------------------

proc capLambda(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = -1000
  if b: k()
  if a - n == 1005 and b: symexTarget("hit")
proc capLambdaTwin(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = -1000
  if b: k()
  if a - n == 1101: symexTarget("hit")          ## n is s.len or -1000
proc capLambdaWide(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = high(int)
  if b: k()
  if a + n == 9 and not b: symexTarget("hit")
proc capNested(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = -1000
  if b: k()
  if a - n == 1005 and b: symexTarget("hit")
proc capNestedTwin(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = -1000
  if b: k()
  if a - n == 1101: symexTarget("hit")
proc capNestedWide(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = high(int)
  if b: k()
  if a + n == 9 and not b: symexTarget("hit")

# ---- (2) a `var` formal the callee rebinds -----------------------------------

proc rebindVar(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  var m = 0
  gp = addr m
  var c = addr n
  rebind(c)
  c[] = -1000                                   ## writes `m`, not `n`
  if a - n == 5: symexTarget("hit")
proc rebindVarTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  var m = 0
  gp = addr m
  var c = addr n
  rebind(c)
  c[] = -1000
  if a - n == 1101: symexTarget("hit")          ## n is s.len natively
proc rebindSetVar(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  var m = 0
  gp = addr m
  var c = addr n
  rebindSet(c)                                  ## n = -7, then c is gp
  if a - n == 12: symexTarget("hit")
proc rebindSetTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  var m = 0
  gp = addr m
  var c = addr n
  rebindSet(c)
  if a - n == 108: symexTarget("hit")           ## n == -7: a == 101
proc rebindWide(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var m = 0
  gp = addr m
  var c = addr n
  rebindIf(c, b)
  c[] = high(int)                               ## `n` unless b
  if a + n == 9 and b: symexTarget("hit")

# ---- (3) kept: no name follows the pointer -----------------------------------

proc escGlobal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepP(addr n)
  if b: gp[] = high(int)
  if a + n == 9 and not b: symexTarget("hit")
proc escHeap(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  if b: x.p[] = high(int)
  if a + n == 9 and not b: symexTarget("hit")
proc escOpaque(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  if b: opq(addr n)
  if a + n == 9 and not b: symexTarget("hit")

# HRV-24g. The narrow twins: the store through the escape is -1000, so the hit
# (`a - n == 1005 and b`) is natively reachable at a = 5. Promoting `n` to its
# pre-store interval (`s.len`, never negative) would refute it: a false
# sxUnsat. Each stays declined: never sxUnsat, nothing names `n`.
proc escGlobalN(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepP(addr n)
  if b: gp[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc escHeapN(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  if b: x.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc escOpaqueN(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  if b: opqN(addr n)
  if a - n == 1005 and b: symexTarget("hit")

# ---- (3b) HRV-24g: a pointer global every read of which is walked -----------
# `gq` is named only by routines the entry calls by name, so every store
# through it is in the walked program (`summarizePtrGlobals`): the cell it is
# given holds its own values or one of those stores. Each decline names one
# way code outside the walk may read the global and store through it unseen.

var gq: ptr int
var gx {.exportc: "nelliHrv24gGx".}: ptr int
var gpv: proc () {.nimcall.}

proc keepQ(p: ptr int) = gq = p
proc keepX(p: ptr int) = gx = p
proc storeQ() = gq[] = -1000              ## called by name: walked
proc opqQ() {.symexOpaque.} = gq[] = -1000
proc cbQ(x: var int) = gq[] = -1000       ## only a stdlib callback calls it
proc valQ() = gq[] = -1000                ## only a routine value calls it
proc useQ(p: ptr int) = p[] = -1000
gpv = valQ

proc globP(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  if b: storeQ()
  if a - n == 1005 and b: symexTarget("hit")
proc globTwin(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  if b: storeQ()
  if a - n == 1101: symexTarget("hit")          ## n is s.len or -1000
proc globWide(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  if b: gq[] = high(int)
  if a + n == 9 and not b: symexTarget("hit")
proc globTwoCells(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var m = 0
  keepQ(addr m)
  keepQ(addr n)
  if b: gq[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc globOpaque(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  if b: opqQ()
  if a - n == 1005 and b: symexTarget("hit")
proc globCallback(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  var xs = @[1]
  if b: xs.apply(cbQ)
  if a - n == 1005 and b: symexTarget("hit")
proc globValue(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  let f = valQ
  if b: f()
  if a - n == 1005 and b: symexTarget("hit")
proc globProcVar(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  if b: gpv()
  if a - n == 1005 and b: symexTarget("hit")
proc globExport(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepX(addr n)
  if b: gx[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc globNested(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  proc k() = gq[] = -1000
  if b: k()
  if a - n == 1005 and b: symexTarget("hit")
proc globLambda(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  let k = proc () = gq[] = -1000
  if b: k()
  if a - n == 1005 and b: symexTarget("hit")
proc globCopy(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  let q = gq
  if b: q[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc globArg(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepQ(addr n)
  if b: useQ(gq)
  if a - n == 1005 and b: symexTarget("hit")

# ---- (4) a routine value that is not called directly ---------------------

proc callIt(g: proc ()) = g()
proc applyI(g: proc (x: var int)) =
  var z = 0
  g(z)

var gf: proc ()

# ---- (3c) HRV-24g: a pointer kept in a field of a local heap cell -----------
# `Box(p: addr n)` allocates a fresh cell whose field `p` holds `n`'s address.
# While no name holding the box escapes (copied out, passed, captured, stored,
# returned, its address taken, rebound) and `p` is written only by the
# constructor, every `x.p[] = v` is a store into `n` (`settleHeld`). A `var`
# object with the same rules keeps it too. Each decline names one way the
# box or its field reaches code the join does not follow.

type
  VBox = object
    p: ptr int
  Holder = ref object
    b: Box

var gbox: Box

proc storeBox(bx: Box) = bx.p[] = -1000
proc mkBox(p: ptr int): Box = Box(p: p)
proc storeVia(q: ptr Box) = q[].p[] = -1000

proc heapP(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  if b: x.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc heapTwin(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  if b: x.p[] = -1000
  if a - n == 1101: symexTarget("hit")          ## n is s.len or -1000
proc heapPtrLocal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let x = Box(p: c)
  if b: x.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc heapCopy(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  let y = x                                     ## a local copy: followed
  if b: y.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc heapVar(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var x = VBox(p: addr n)
  if b: x.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc heapVarTwin(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var x = VBox(p: addr n)
  if b: x.p[] = -1000
  if a - n == 1101: symexTarget("hit")
proc heapVarWide(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var x = VBox(p: addr n)
  if b: x.p[] = high(int)
  if a + n == 9 and not b: symexTarget("hit")

proc hArg(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  if b: storeBox(x)
  if a - n == 1005 and b: symexTarget("hit")
proc hLambda(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  let k = proc () = x.p[] = -1000
  if b: k()
  if a - n == 1005 and b: symexTarget("hit")
proc hNested(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  proc k() = x.p[] = -1000
  if b: k()
  if a - n == 1005 and b: symexTarget("hit")
proc hNestedValue(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  proc k() = x.p[] = -1000
  if b: callIt(k)
  if a - n == 1005 and b: symexTarget("hit")
proc hStore(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  let h = Holder(b: x)
  if b: h.b.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc hGlobal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  gbox = x
  if b: gbox.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc hReturn(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = mkBox(addr n)                         ## the box is a callee's result
  if b: x.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc hFieldOut(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let x = Box(p: addr n)
  if b: opqN(x.p)                               ## `x.p` read bare, out of the walk
  if a - n == 1005 and b: symexTarget("hit")
proc hFieldSet(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var m = 0
  let x = Box(p: addr n)
  if b: x.p[] = -1000
  x.p = addr m                                  ## `p` written again
  if a - n == 1005 and b: symexTarget("hit")
proc heapAddrFold(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var x = Box(p: addr n)
  let px = addr x                               ## the parser folds `px[]` to
  if b: px[].p[] = -1000                        ## `x`: no address is taken
  if a - n == 1005 and b: symexTarget("hit")
proc hAddr(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var x = Box(p: addr n)
  if b: storeVia(addr x)                        ## its address handed on
  if a - n == 1005 and b: symexTarget("hit")
proc hRebind(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var m = 0
  var x = Box(p: addr n)
  if b: x.p[] = -1000
  x = Box(p: addr m)                            ## the name rebound
  if a - n == 1005 and b: symexTarget("hit")
proc hVarCopy(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var x = VBox(p: addr n)
  let y = x                                     ## a value copy keeps `p`
  if b: y.p[] = -1000
  if a - n == 1005 and b: symexTarget("hit")
proc hVarArg(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var x = VBox(p: addr n)
  if b: useQ(x.p)
  if a - n == 1005 and b: symexTarget("hit")

###: the routine value stores high(int) through c when b; the hit path
## is not b, so a sat witness exists; any promotion is too narrow.
proc vAlias(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = high(int)
  let f = k
  if b: f()
  if a + n == 9 and not b: symexTarget("hit")
proc vLamAlias(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = high(int)
  let f = k
  if b: f()
  if a + n == 9 and not b: symexTarget("hit")
proc vHigher(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = high(int)
  if b: callIt(k)
  if a + n == 9 and not b: symexTarget("hit")
proc vHigherLam(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  if b: callIt(proc () = c[] = high(int))
  if a + n == 9 and not b: symexTarget("hit")
proc vSeq(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = high(int)
  let fs = @[k]
  if b: fs[0]()
  if a + n == 9 and not b: symexTarget("hit")
proc vApply(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k(x: var int) = c[] = high(int)
  var xs = @[1]
  if b: xs.apply(k)
  if a + n == 9 and not b: symexTarget("hit")
proc vApplyI(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k(x: var int) = c[] = high(int)
  if b: applyI(k)
  if a + n == 9 and not b: symexTarget("hit")
proc vGlobal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = high(int)
  gf = k
  if b: gf()
  if a + n == 9 and not b: symexTarget("hit")
proc vTrans(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k2() = c[] = high(int)
  proc k1() = k2()
  if b: k1()
  if a + n == 9 and not b: symexTarget("hit")
proc vTransVal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k2() = c[] = high(int)
  proc k1() = callIt(k2)
  if b: k1()
  if a + n == 9 and not b: symexTarget("hit")
proc vLamCallsNested(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k2() = c[] = high(int)
  let k = proc () = k2()
  if b: k()
  if a + n == 9 and not b: symexTarget("hit")
proc vLamVal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = high(int)
  if b: callIt(k)
  if a + n == 9 and not b: symexTarget("hit")

proc nAlias(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = -1000
  let f = k
  if b: f()
  if a - n == 1005 and b: symexTarget("hit")
proc nLamAlias(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = -1000
  let f = k
  if b: f()
  if a - n == 1005 and b: symexTarget("hit")
proc nHigher(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = -1000
  if b: callIt(k)
  if a - n == 1005 and b: symexTarget("hit")
proc nHigherLam(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  if b: callIt(proc () = c[] = -1000)
  if a - n == 1005 and b: symexTarget("hit")
proc nSeq(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = -1000
  let fs = @[k]
  if b: fs[0]()
  if a - n == 1005 and b: symexTarget("hit")
proc nApply(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k(x: var int) = c[] = -1000
  var xs = @[1]
  if b: xs.apply(k)
  if a - n == 1005 and b: symexTarget("hit")
proc nApplyI(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k(x: var int) = c[] = -1000
  if b: applyI(k)
  if a - n == 1005 and b: symexTarget("hit")
proc nGlobal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k() = c[] = -1000
  gf = k
  if b: gf()
  if a - n == 1005 and b: symexTarget("hit")
proc nTrans(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k2() = c[] = -1000
  proc k1() = k2()
  if b: k1()
  if a - n == 1005 and b: symexTarget("hit")
proc nTransVal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k2() = c[] = -1000
  proc k1() = callIt(k2)
  if b: k1()
  if a - n == 1005 and b: symexTarget("hit")
proc nLamCallsNested(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  proc k2() = c[] = -1000
  let k = proc () = k2()
  if b: k()
  if a - n == 1005 and b: symexTarget("hit")
proc nLamVal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = -1000
  if b: callIt(k)
  if a - n == 1005 and b: symexTarget("hit")

# ---- native: what each shape writes ------------------------------------------

proc natLambda(s: string): int =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = -1000
  k()
  n
proc natNested(s: string): int =
  var n = s.len
  let c = addr n
  proc k() = c[] = -1000
  k()
  n
proc natRebind(s: string): (int, int) =
  var n = s.len
  var m = 0
  gp = addr m
  var c = addr n
  rebindSet(c)
  c[] = -1000
  (n, m)
proc natGlobal(s: string): int =
  var n = s.len
  keepP(addr n)
  gp[] = high(int)
  n
proc natHeap(s: string): int =
  var n = s.len
  let x = Box(p: addr n)
  x.p[] = high(int)
  n
proc natGlobalN(s: string): int =
  var n = s.len
  keepP(addr n)
  gp[] = -1000
  n
proc natHeapN(s: string): int =
  var n = s.len
  let x = Box(p: addr n)
  x.p[] = -1000
  n
proc natOpaqueN(s: string): int =
  var n = s.len
  opqN(addr n)
  n

template natShape(name, body: untyped) =
  proc name(s: string): int =
    var n {.inject.} = s.len
    let c {.inject.} = addr n
    body
    n
natShape(natAlias):
  proc k() = c[] = high(int)
  let f = k
  f()
natShape(natLamAlias):
  let k = proc () = c[] = high(int)
  let f = k
  f()
natShape(natHigher):
  proc k() = c[] = high(int)
  callIt(k)
natShape(natHigherLam):
  callIt(proc () = c[] = high(int))
natShape(natSeq):
  proc k() = c[] = high(int)
  let fs = @[k]
  fs[0]()
natShape(natApply):
  proc k(x: var int) = c[] = high(int)
  var xs = @[1]
  xs.apply(k)
natShape(natApplyI):
  proc k(x: var int) = c[] = high(int)
  applyI(k)
natShape(natGlobalFn):
  proc k() = c[] = high(int)
  gf = k
  gf()
natShape(natTrans):
  proc k2() = c[] = high(int)
  proc k1() = k2()
  k1()
natShape(natTransVal):
  proc k2() = c[] = high(int)
  proc k1() = callIt(k2)
  k1()
natShape(natLamCallsNested):
  proc k2() = c[] = high(int)
  let k = proc () = k2()
  k()
natShape(natLamVal):
  let k = proc () = c[] = high(int)
  callIt(k)

template natG(name, body: untyped) =
  proc name(s: string): int =
    var n {.inject.} = s.len
    body
    n
natG(natGlobP):
  keepQ(addr n)
  storeQ()
natG(natGlobTwoCells):
  var m = 0
  keepQ(addr m)
  keepQ(addr n)
  gq[] = -1000
natG(natGlobOpaque):
  keepQ(addr n)
  opqQ()
natG(natGlobCallback):
  keepQ(addr n)
  var xs = @[1]
  xs.apply(cbQ)
natG(natGlobValue):
  keepQ(addr n)
  let f = valQ
  f()
natG(natGlobProcVar):
  keepQ(addr n)
  gpv()
natG(natGlobExport):
  keepX(addr n)
  gx[] = -1000
natG(natGlobNested):
  keepQ(addr n)
  proc k() = gq[] = -1000
  k()
natG(natGlobLambda):
  keepQ(addr n)
  let k = proc () = gq[] = -1000
  k()
natG(natGlobCopy):
  keepQ(addr n)
  let q = gq
  q[] = -1000
natG(natGlobArg):
  keepQ(addr n)
  useQ(gq)


template natH(name, body: untyped) =
  proc name(s: string): int =
    var n {.inject.} = s.len
    var m {.inject.} = 0
    body
    discard m
    n
natH(natHeapP):
  let x = Box(p: addr n)
  x.p[] = -1000
natH(natHeapPtrLocal):
  let c = addr n
  let x = Box(p: c)
  x.p[] = -1000
natH(natHeapCopy):
  let x = Box(p: addr n)
  let y = x
  y.p[] = -1000
natH(natHeapVar):
  var x = VBox(p: addr n)
  x.p[] = -1000
natH(natHArg):
  let x = Box(p: addr n)
  storeBox(x)
natH(natHLambda):
  let x = Box(p: addr n)
  let k = proc () = x.p[] = -1000
  k()
natH(natHNested):
  let x = Box(p: addr n)
  proc k() = x.p[] = -1000
  k()
natH(natHNestedValue):
  let x = Box(p: addr n)
  proc k() = x.p[] = -1000
  callIt(k)
natH(natHStore):
  let x = Box(p: addr n)
  let h = Holder(b: x)
  h.b.p[] = -1000
natH(natHGlobal):
  let x = Box(p: addr n)
  gbox = x
  gbox.p[] = -1000
natH(natHReturn):
  let x = mkBox(addr n)
  x.p[] = -1000
natH(natHFieldOut):
  let x = Box(p: addr n)
  opqN(x.p)
natH(natHFieldSet):
  let x = Box(p: addr n)
  x.p[] = -1000
  x.p = addr m
natH(natHeapAddrFold):
  var x = Box(p: addr n)
  let px = addr x
  px[].p[] = -1000
natH(natHAddr):
  var x = Box(p: addr n)
  storeVia(addr x)
natH(natHRebind):
  var x = Box(p: addr n)
  x.p[] = -1000
  x = Box(p: addr m)
natH(natHVarCopy):
  var x = VBox(p: addr n)
  let y = x
  y.p[] = -1000
natH(natHVarArg):
  var x = VBox(p: addr n)
  useQ(x.p)
proc natHeapVarWide(s: string): int =
  var n = s.len
  var x = VBox(p: addr n)
  x.p[] = high(int)
  n

template sat(fn: untyped): untyped =
  let r = pinFind(fn, tLabel("hit"))
  check r.status == sxSat
  check r.trusted
  r

template unsat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"))
  checkpoint astToStr(fn)
  check r.status == sxUnsat

template promotes(fn: untyped; n: int) =
  let r = sat(fn)
  checkpoint astToStr(fn)
  for e in r.abstractions: checkpoint e.name & ": " & e.derivation
  check r.abstractions.len == n

template vShape(fn: untyped) =
  promotes(fn, 0)

template nShape(fn: untyped) =
  # The store of -1000 makes the hit reachable (a = 5): a promotion of `n`
  # to its pre-store interval would refute it, a false sxUnsat. Sound is any
  # verdict but sxUnsat with no abstraction of `n`; a trusted sxSat is exact.
  let r = pinFind(fn, tLabel("hit"))
  checkpoint astToStr(fn) & ": " & $r.status & " trusted=" & $r.trusted
  check r.status != sxUnsat
  if r.status == sxSat: check r.trusted
  for e in r.abstractions:
    var id: string
    discard parseIdent(e.name, id)
    check id != "n" and not id.startsWith("n_")

suite "HRV-24f: the pointer is captured or rebound":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 726

  test "the build is unchecked, so the wrap scan runs":
    check buildSemantics.danger

  test "natively each shape writes through the pointer":
    check natLambda("abc") == -1000
    check natNested("abc") == -1000
    check natRebind("abc") == (-7, -1000)       ## the later store is `m`'s
    check natGlobal("abc") == high(int)
    check natHeap("abc") == high(int)

  test "a lambda captures the pointer":
    promotes(capLambda, 1)
    unsat(capLambdaTwin)
    promotes(capLambdaWide, 0)

  test "a nested routine captures the pointer":
    promotes(capNested, 1)
    unsat(capNestedTwin)
    promotes(capNestedWide, 0)

  test "a var formal the callee rebinds":
    promotes(rebindVar, 1)
    unsat(rebindVarTwin)
    promotes(rebindSetVar, 1)
    unsat(rebindSetTwin)
    promotes(rebindWide, 0)

suite "HRV-24f: kept declined by name: no name follows the pointer":
  test "a global (escape kind: global store)":
    promotes(escGlobal, 0)

  test "a heap cell (escape kind: heap store)":
    promotes(escHeap, 0)

  test "an opaque routine (escape kind: opaque callee)":
    promotes(escOpaque, 0)

suite "HRV-24g: the escapes stay declined: a narrow store is never refuted":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 728

  test "natively each narrow store reaches n (the hit at a = 5)":
    check natGlobalN("") == -1000
    check natHeapN("") == -1000
    check natOpaqueN("") == -1000
    check 5'i64 - natGlobalN("") == 1005

  test "a global: never sxUnsat, n never promoted":
    nShape(escGlobalN)

  test "a heap cell: never sxUnsat, n never promoted":
    nShape(escHeapN)

  test "an opaque routine: never sxUnsat, n never promoted":
    nShape(escOpaqueN)

template gDecline(fn: untyped) =
  # A hidden read or a use of the global the join does not follow: `n` has
  # no interval, so `a - n` bans `a`. Never sxUnsat (the hit is real at
  # a = 5), nothing promoted.
  nShape(fn)
  let rd = pinFind(fn, tLabel("hit"))
  check rd.abstractions.len == 0

suite "HRV-24g: a pointer global every read of which is walked":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 761

  test "natively each store through the global reaches n":
    for r in [natGlobP(""), natGlobTwoCells(""), natGlobOpaque(""),
              natGlobCallback(""), natGlobValue(""), natGlobProcVar(""),
              natGlobExport(""), natGlobNested(""), natGlobLambda(""),
              natGlobCopy(""), natGlobArg("")]:
      check r == -1000
    check natGlobP("abc") == -1000
    check 5'i64 - natGlobP("") == 1005

  test "the stores through the global join the cell's values":
    promotes(globP, 1)
    unsat(globTwin)
    promotes(globWide, 0)
    promotes(globTwoCells, 1)

  test "the narrow twin of escGlobal is an exact trusted sxSat":
    promotes(escGlobalN, 1)
    promotes(escGlobal, 0)

  test "a hidden read keeps the escape declined":
    gDecline(globOpaque)      ## an opaque routine names the global
    gDecline(globCallback)    ## a stdlib callback names it
    gDecline(globValue)       ## a routine value names it
    gDecline(globProcVar)     ## a routine-typed global: unknown target
    gDecline(globExport)      ## `{.exportc.}`: foreign code may read it
    gDecline(globNested)      ## a nested routine names it
    gDecline(globLambda)      ## a lambda names it

  test "a use of the global the join does not follow":
    gDecline(globCopy)        ## copied into a local
    gDecline(globArg)         ## handed to a routine


suite "HRV-24g: a pointer kept in a field of a local heap cell":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 762

  test "natively each store through the field reaches n":
    for r in [natHeapP(""), natHeapPtrLocal(""), natHeapCopy(""),
              natHeapVar(""), natHArg(""), natHLambda(""), natHNested(""),
              natHNestedValue(""), natHStore(""), natHGlobal(""),
              natHReturn(""), natHFieldOut(""), natHFieldSet(""),
              natHAddr(""), natHeapAddrFold(""), natHRebind(""), natHVarCopy(""), natHVarArg("")]:
      check r == -1000
    check natHeapP("abc") == -1000
    check natHeapVarWide("abc") == high(int)
    check 5'i64 - natHeapP("") == 1005

  test "the stores through the field join the cell's values":
    promotes(heapP, 1)
    unsat(heapTwin)
    promotes(heapPtrLocal, 1)
    promotes(heapCopy, 1)
    promotes(heapAddrFold, 1)   ## `addr x` folded away by the parser

  test "the narrow twin of escHeap is an exact trusted sxSat":
    promotes(escHeapN, 1)
    promotes(escHeap, 0)

  test "a var object with the same rules":
    promotes(heapVar, 1)
    unsat(heapVarTwin)
    promotes(heapVarWide, 0)

  test "the box or its field reaches code the join does not follow":
    gDecline(hArg)            ## the box handed to a routine
    gDecline(hLambda)         ## captured by a lambda
    gDecline(hNested)         ## captured by a nested routine
    gDecline(hNestedValue)    ## ... called through a routine value
    gDecline(hStore)          ## stored in another heap cell
    gDecline(hGlobal)         ## copied into a global
    gDecline(hReturn)         ## returned by the routine that built it
    gDecline(hFieldOut)       ## `x.p` read bare (handed to opaque code)
    gDecline(hFieldSet)       ## `x.p` written again
    gDecline(hAddr)           ## its address taken
    gDecline(hRebind)         ## the name rebound
    gDecline(hVarCopy)        ## a `var` object copied
    gDecline(hVarArg)         ## a `var` object's field handed to a routine

suite "HRV-24f: a pointer captured by a routine value":
  test "natively each shape stores high(int) through the pointer":
    for r in [natAlias("abc"), natLamAlias("abc"), natHigher("abc"),
              natHigherLam("abc"), natSeq("abc"), natApply("abc"),
              natApplyI("abc"), natGlobalFn("abc"), natTrans("abc"),
              natTransVal("abc"), natLamCallsNested("abc"), natLamVal("abc")]:
      check r == high(int)

  test "store high(int): sxSat, trusted, nothing promoted":
    vShape(vAlias)
    vShape(vLamAlias)
    vShape(vHigher)
    vShape(vHigherLam)
    vShape(vSeq)
    vShape(vApply)
    vShape(vApplyI)
    vShape(vGlobal)
    vShape(vTrans)
    vShape(vTransVal)
    vShape(vLamCallsNested)
    vShape(vLamVal)

  test "store -1000: never sxUnsat, n not promoted":
    nShape(nAlias)
    nShape(nLamAlias)
    nShape(nHigher)
    nShape(nHigherLam)
    nShape(nSeq)
    nShape(nApply)
    nShape(nApplyI)
    nShape(nGlobal)
    nShape(nTrans)
    nShape(nTransVal)
    nShape(nLamCallsNested)
    nShape(nLamVal)
