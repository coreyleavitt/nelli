## RFC-0016 PRC-05g-b: an element of a module-level variable passed as a `var`
## actual to a callee that also reaches the variable by name, past PRC-05g's
## scalar element of a seq the walk holds.
##
## Native (c and cpp, orc): the formal is the element's own cell in every
## shape below, so the callee's by-name access and its formal are one
## location. Each definite verdict is `pinFind`ed against the compiled run.
##
## * a helper writing an element by name (`helperW()`): the formal reads the
##   helper's write (native `40`). The callee's effect summary (its body and
##   every user routine it calls, by name or by a `var` actual) writes no part
##   of the seq's header, so the seq's changed term is an element store.
## * the formal passed on to a callee that reaches the global (`passOn`): the
##   inner formal is the same cell (native `2`).
## * a global array: the element is the array's cell; a whole assignment is a
##   copy into the same storage, which the formal sees (native `8`).
## * an object element, a seq element of a seq of seqs: the element's cell
##   (native `2`, `33`, `2`, `3`, `3`).
## * a global unwritten in the walk: its entry value, shared by every read.
##
## Declined by name: a header write of the seq (`add`, `setLen`, a whole
## assignment) while the formal holds the element (the formal keeps the old
## payload, which Nim may free: undefined natively), and a string element
## (natively the formal's write into a literal's payload is a SIGSEGV, and a
## by-name write after a literal-sharing assignment detaches the payload the
## formal still points at: native `a` where the cell model reads `q`).
##
## (6) The summary's soundness: nothing else the callee does may move the
## storage. A dereference of a pointer that may be `addr` of the seq (set at
## module init or by an earlier call; `gp[].add 9` is a use-after-realloc
## natively, with no name of the seq in the callee) declines the call by name.
## PRC-05g-c narrowed that to a dereference whose pointee may be or hold the
## seq (its type, an object, tuple or array holding it by value, an
## inheritable object, an untyped `pointer`, a cast): a `ptr int` or a `ptr`
## of an object without the seq leaves the call exact (native `40`).
## A method, a proc value in a global, a lifetime hook, `defer`, `finally`, a
## user iterator, an `mitems` loop body, and `del`/`insert`/`swap`/`move`/
## `reset` in a helper were each probed: every one declines by name.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

let declKey = cellKey(faGeneric, "prc05_gb")

template guardN(): untyped {.dirty.} =
  if n > 100 or n < -100 or n == 99 or n == 7: return

type O = object
  a, b: int

var gsq: seq[int]
var ga: array[3, int]
var gs: string
var go: seq[O]
var gss: seq[seq[int]]
var gu = @[5, 6]

# ---- (1) a helper that writes an element by name ----------------------------
proc helperW() = gsq[0] = 40
proc viaHelperW(v: var int): int =
  helperW()
  v
proc helperCall(n: int) =
  guardN()
  gsq = @[n]
  if viaHelperW(gsq[0]) == 40: symexTarget("hit")
proc helperCallNot(n: int) =
  guardN()
  gsq = @[n]
  if viaHelperW(gsq[0]) == n and n != 40: symexTarget("hit")

proc helperDeep() = helperW()
proc helperVar(s: var seq[int]) = s[0] += 2
proc viaDeep(v: var int): int =   # two levels, then a `var` actual
  v += 1
  helperDeep()
  helperVar(gsq)
  v
proc deepCall(n: int) =
  guardN()
  gsq = @[n]
  if viaDeep(gsq[0]) == 42: symexTarget("hit")
proc deepCallNot(n: int) =
  guardN()
  gsq = @[n]
  if viaDeep(gsq[0]) != 42: symexTarget("hit")

# ---- (2) a header write while the element is held: declined by name ---------
proc helperGrow() = gsq.add 1
proc viaHelperGrow(v: var int): int =
  helperGrow()
  v
proc helperGrowCall(n: int) =
  guardN()
  gsq = @[n]
  if viaHelperGrow(gsq[0]) == n: symexTarget("hit")
proc grow(v: var int): int =
  gsq.add 1
  v += 1
  gsq[0]
proc growCall(n: int) =
  guardN()
  gsq = @[n]
  if grow(gsq[0]) == n + 1: symexTarget("hit")
proc whole(v: var int): int =
  gsq = @[8]
  v += 1
  gsq[0]
proc wholeCall(n: int) =
  guardN()
  gsq = @[n]
  if whole(gsq[0]) == 8: symexTarget("hit")
proc shrink(v: var int): int =
  gsq.setLen 1
  v
proc shrinkCall(n: int) =
  guardN()
  gsq = @[n, n]
  if shrink(gsq[0]) == n: symexTarget("hit")

# ---- (3) the formal passed on to a callee that reaches the global -----------
proc inner(v: var int): int =
  v += 1
  gsq[0]
proc passOn(v: var int): int = inner(v)
proc passOnCall(n: int) =
  guardN()
  gsq = @[n]
  if passOn(gsq[0]) == n + 1: symexTarget("hit")
proc passOnNot(n: int) =
  guardN()
  gsq = @[n]
  if passOn(gsq[0]) == n: symexTarget("hit")
proc innerW(v: var int): int =
  gsq[0] = 30
  v
proc passOnW(v: var int): int =
  result = innerW(v) + v
proc passOnWCall(n: int) =
  guardN()
  gsq = @[n]
  if passOnW(gsq[0]) == 60: symexTarget("hit")
proc passOnWNot(n: int) =
  guardN()
  gsq = @[n]
  if passOnW(gsq[0]) != 60: symexTarget("hit")

# ---- (4) an array, an object element, a seq of seqs, a string ---------------
proc arrF(v: var int; i: int): int =
  v += 1
  ga[i]
proc arrCall(n: int) =
  guardN()
  ga = [n, n, n]
  if arrF(ga[1], 1) == n + 1: symexTarget("hit")
proc arrCallNot(n: int) =
  guardN()
  ga = [n, n, n]
  if arrF(ga[1], 1) == n: symexTarget("hit")
proc arrW(v: var int): int =
  ga = [7, 8, 9]
  v
proc arrWCall(n: int) =
  guardN()
  ga = [n, n, n]
  if arrW(ga[1]) == 8: symexTarget("hit")
proc arrWNot(n: int) =
  guardN()
  ga = [n, n, n]
  if arrW(ga[1]) != 8: symexTarget("hit")

proc objF(v: var O; i: int): int =
  v.a += 1
  go[i].a
proc objCall(n: int) =
  guardN()
  go = @[O(a: n, b: 2)]
  if objF(go[0], 0) == n + 1: symexTarget("hit")
proc objCallNot(n: int) =
  guardN()
  go = @[O(a: n, b: 2)]
  if objF(go[0], 0) == n: symexTarget("hit")
proc objN(v: var O): int =
  go[0].b = 33
  v.b
proc objNCall(n: int) =
  guardN()
  go = @[O(a: 1, b: n)]
  if objN(go[0]) == 33: symexTarget("hit")
proc objNNot(n: int) =
  guardN()
  go = @[O(a: 1, b: n)]
  if objN(go[0]) == n and n != 33: symexTarget("hit")

proc ssF(v: var seq[int]; i: int): int =
  v[0] += 1
  gss[i][0]
proc ssCall(n: int) =
  guardN()
  gss = @[@[n, 2]]
  if ssF(gss[0], 0) == n + 1: symexTarget("hit")
proc ssCallNot(n: int) =
  guardN()
  gss = @[@[n, 2]]
  if ssF(gss[0], 0) == n: symexTarget("hit")
proc ssAdd(v: var seq[int]): int =
  v.add 5
  gss[0].len
proc ssAddCall(n: int) =
  guardN()
  gss = @[@[n, 2]]
  if ssAdd(gss[0]) == 3: symexTarget("hit")
proc ssAddNot(n: int) =
  guardN()
  gss = @[@[n, 2]]
  if ssAdd(gss[0]) != 3: symexTarget("hit")
proc ssN(v: var seq[int]): int =
  gss[0] = @[9, 9, 9]
  v.len
proc ssNCall(n: int) =
  guardN()
  gss = @[@[n]]
  if ssN(gss[0]) == 3: symexTarget("hit")
proc ssNNot(n: int) =
  guardN()
  gss = @[@[n]]
  if ssN(gss[0]) != 3: symexTarget("hit")

proc strF(v: var char; i: int): char =
  v = 'z'
  gs[i]
proc strCall(n: int) =
  guardN()
  gs = "abc"
  if strF(gs[0], 0) == 'z': symexTarget("hit")

# ---- (5) a global unwritten in the walk -------------------------------------
proc sqU(v: var int; i: int): int =
  v += 1
  gu[i]
proc unwr(n: int) =
  guardN()
  if gu.len < 1: return
  let b = gu[0]
  if b > 100 or b < -100: return
  if sqU(gu[0], 0) == b + 1 + n - n: symexTarget("hit")
proc unwrNot(n: int) =
  guardN()
  if gu.len < 1: return
  let b = gu[0]
  if b > 100 or b < -100: return
  if sqU(gu[0], 0) == b + n - n: symexTarget("hit")

# ---- (6) the effect summary's soundness: what else may move the storage -----
# (a) a pointer the module set to `addr` of the seq, at module init or by an
# earlier call: `gp[].add 9` moves the payload the formal holds (natively a
# use-after-realloc: undefined), with no name of the seq in the callee. Any
# dereference of a pointer in the summary declines the call by name; an
# element store through it (`gp2[][0] = 40`) declines with it.
var gpa: seq[int]
var gp: ptr seq[int]
gp = addr gpa
proc viaPtr(v: var int): int =
  gp[].add 9
  v
proc ptrCall(n: int) =
  guardN()
  gpa = @[n]
  if viaPtr(gpa[0]) == n: symexTarget("hit")
proc viaPtrE(v: var int): int =
  gp[][0] = 40
  v
proc ptrECall(n: int) =
  guardN()
  gpa = @[n]
  if viaPtrE(gpa[0]) == 40: symexTarget("hit")
var gpb: seq[int]
var gp2: ptr seq[int]
proc setP(s: var seq[int]) = gp2 = addr s
proc viaPtr2(v: var int): int =
  gp2[].add 9
  v
proc ptr2Call(n: int) =
  guardN()
  gpb = @[n]
  setP(gpb)
  if viaPtr2(gpb[0]) == n: symexTarget("hit")

proc viaPtr2E(v: var int): int =
  gp2[][0] = 40
  v
proc ptr2ECall(n: int) =
  guardN()
  gpb = @[n]
  setP(gpb)
  if viaPtr2E(gpb[0]) == 40: symexTarget("hit")

# PRC-05g-c: a dereference that cannot name the seq (a `ptr int`, a `ptr` of
# an object holding no seq) leaves the summary exact; a `ptr` of an object
# holding a seq by value may, and declines.
proc viaPI(v: var int): int =
  var x = 3
  let p = addr x
  p[] = 5
  helperW()
  v + x - 5
proc piCall(n: int) =
  guardN()
  gsq = @[n]
  if viaPI(gsq[0]) == 40: symexTarget("hit")
proc piNot(n: int) =
  guardN()
  gsq = @[n]
  if viaPI(gsq[0]) == n and n != 40: symexTarget("hit")
proc viaPO(v: var int): int =
  var o = O(a: 1, b: 2)
  let q = addr o
  q[].a = 7
  helperW()
  v + o.a - 7
proc poCall(n: int) =
  guardN()
  gsq = @[n]
  if viaPO(gsq[0]) == 40: symexTarget("hit")
proc poNot(n: int) =
  guardN()
  gsq = @[n]
  if viaPO(gsq[0]) != 40: symexTarget("hit")
type HS = object
  s: seq[int]
var ghs: HS
var gphs: ptr HS
gphs = addr ghs
proc viaPH(v: var int): int =
  gphs[].s.add 1
  helperW()
  v
proc phCall(n: int) =
  guardN()
  gsq = @[n]
  if viaPH(gsq[0]) == 40: symexTarget("hit")

# (b) a method whose override resizes by name (the registry may not list it)
var gsm: seq[int]
type B = ref object of RootObj
type D = ref object of B
method m(b: B) {.base.} = discard
method m(d: D) = gsm.add 1
proc viaM(v: var int; b: B): int =
  b.m()
  v
proc mCall(n: int) =
  guardN()
  gsm = @[n]
  let b: B = D()
  if viaM(gsm[0], b) == n: symexTarget("hit")

# (c) a proc value in a global
var gsc: seq[int]
var gcl: proc () {.nimcall.}
proc addG() = gsc.add 1
gcl = addG
proc viaCl(v: var int): int =
  gcl()
  v
proc clCall(n: int) =
  guardN()
  gsc = @[n]
  if viaCl(gsc[0]) == n: symexTarget("hit")

# (d) a hook / defer / finally
var gsd: seq[int]
type Dh = object
  x: int
proc `=destroy`(d: Dh) =
  if d.x == 1: gsd.add 1
proc viaHook(v: var int): int =
  block:
    let d = Dh(x: 1)
    discard d.x
  v
proc hookCall(n: int) =
  guardN()
  gsd = @[n]
  if viaHook(gsd[0]) == n: symexTarget("hit")
proc viaDefer(v: var int): int =
  # `result =`, not a trailing `v`: the cpp backend emits an uninitialised
  # `NI&` temporary for a `var` formal returned as an expression under `defer`.
  defer: gsd.add 1
  v += 1
  result = v
proc deferCall(n: int) =
  guardN()
  gsd = @[n]
  if viaDefer(gsd[0]) == n + 1: symexTarget("hit")
proc viaFin(v: var int): int =
  try:
    v += 1
  finally:
    gsd.add 1
  v
proc finCall(n: int) =
  guardN()
  gsd = @[n]
  if viaFin(gsd[0]) == n + 1: symexTarget("hit")

# (e) an iterator whose body resizes
var gse: seq[int]
iterator itG(): int =
  gse.add 1
  yield 1
proc viaIt(v: var int): int =
  for x in itG(): discard x
  v
proc itCall(n: int) =
  guardN()
  gse = @[n]
  if viaIt(gse[0]) == n: symexTarget("hit")
var gother = @[1, 2]
proc viaMit(v: var int): int =
  for x in mitems(gother):
    x += 1
    gse.add 1
  v
proc mitCall(n: int) =
  guardN()
  gse = @[n]
  if viaMit(gse[0]) == n: symexTarget("hit")

# (f) del / insert / swap / move / reset in a helper
var gsf: seq[int]
var gsf2: seq[int]
proc hDel() = gsf.del(0)
proc hIns() = gsf.insert(5, 0)
proc hSwap() = swap(gsf, gsf2)
proc hMove() = gsf2 = move(gsf)
proc hReset() = reset(gsf)
proc viaDel(v: var int): int = (hDel(); v)
proc viaIns(v: var int): int = (hIns(); v)
proc viaSwap(v: var int): int = (hSwap(); v)
proc viaMove(v: var int): int = (hMove(); v)
proc viaReset(v: var int): int = (hReset(); v)
proc delCall(n: int) =
  guardN()
  gsf = @[n]
  if viaDel(gsf[0]) == n: symexTarget("hit")
proc insCall(n: int) =
  guardN()
  gsf = @[n]
  if viaIns(gsf[0]) == n: symexTarget("hit")
proc swapCall(n: int) =
  guardN()
  gsf = @[n]
  gsf2 = @[3]
  if viaSwap(gsf[0]) == n: symexTarget("hit")
proc moveCall(n: int) =
  guardN()
  gsf = @[n]
  if viaMove(gsf[0]) == n: symexTarget("hit")
proc resetCall(n: int) =
  guardN()
  gsf = @[n]
  if viaReset(gsf[0]) == n: symexTarget("hit")

suite "PRC-05g-b: an element of a global passed as var, past the scalar seq":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 800

  test "(1) a helper writes an element by name: exact":
    check pinFind(helperCall, tLabel("hit")).status == sxSat
    check pinFind(helperCallNot, tLabel("hit")).status == sxUnsat
    check pinFind(deepCall, tLabel("hit")).status == sxSat
    check pinFind(deepCallNot, tLabel("hit")).status == sxUnsat

  test "(2) a header write while the element is held: declined by name":
    pinDecline(helperGrowCall, declKey, feUnsupportedOp, needle = "resized or assigned whole")
    pinDecline(growCall, declKey, feUnsupportedOp, needle = "resized or assigned whole")
    pinDecline(wholeCall, declKey, feUnsupportedOp, needle = "resized or assigned whole")
    pinDecline(shrinkCall, declKey, feUnsupportedOp, needle = "resized or assigned whole")

  test "(3) the formal passed on to a callee that reaches the global: exact":
    check pinFind(passOnCall, tLabel("hit")).status == sxSat
    check pinFind(passOnNot, tLabel("hit")).status == sxUnsat
    check pinFind(passOnWCall, tLabel("hit")).status == sxSat
    check pinFind(passOnWNot, tLabel("hit")).status == sxUnsat

  test "(4) an array, an object element, a seq of seqs: exact":
    check pinFind(arrCall, tLabel("hit")).status == sxSat
    check pinFind(arrCallNot, tLabel("hit")).status == sxUnsat
    check pinFind(arrWCall, tLabel("hit")).status == sxSat
    check pinFind(arrWNot, tLabel("hit")).status == sxUnsat
    check pinFind(objCall, tLabel("hit")).status == sxSat
    check pinFind(objCallNot, tLabel("hit")).status == sxUnsat
    check pinFind(objNCall, tLabel("hit")).status == sxSat
    check pinFind(objNNot, tLabel("hit")).status == sxUnsat
    check pinFind(ssCall, tLabel("hit")).status == sxSat
    check pinFind(ssCallNot, tLabel("hit")).status == sxUnsat
    check pinFind(ssAddCall, tLabel("hit")).status == sxSat
    check pinFind(ssAddNot, tLabel("hit")).status == sxUnsat
    check pinFind(ssNCall, tLabel("hit")).status == sxSat
    check pinFind(ssNNot, tLabel("hit")).status == sxUnsat

  test "(4) a string element: declined by name":
    pinDecline(strCall, declKey, feUnsupportedOp)

  test "(5) a global unwritten in the walk: its entry value":
    check pinFind(unwr, tLabel("hit")).status == sxSat
    check pinFind(unwrNot, tLabel("hit")).status == sxUnsat

  test "(6) PRC-05g-c: a dereference that cannot name the seq: exact":
    check pinFind(piCall, tLabel("hit")).status == sxSat
    check pinFind(piNot, tLabel("hit")).status == sxUnsat
    check pinFind(poCall, tLabel("hit")).status == sxSat
    check pinFind(poNot, tLabel("hit")).status == sxUnsat

  test "(6) what else may move the storage: declined by name":
    const deref = "dereferences a pointer that may name the seq"
    const resized = "resized or assigned whole"
    # (a) a pointer to the seq: undefined natively (the formal's payload freed)
    pinDecline(ptrCall, declKey, feUnsupportedOp, needle = deref)
    pinDecline(ptr2Call, declKey, feUnsupportedOp, needle = deref)
    pinDecline(ptr2ECall, declKey, feUnsupportedOp, needle = deref)
    pinDecline(ptrECall, declKey, feUnsupportedOp, needle = deref)
    pinDecline(phCall, declKey, feUnsupportedOp, needle = deref)
    # (b) a method, (c) a proc value in a global
    pinDecline(mCall, declKey, feUnsupportedOp, needle = resized)
    pinDecline(clCall, declKey, feUnsupportedOp, needle = resized)
    # (d) a lifetime hook, `defer`, `finally`
    pinDecline(hookCall, declKey, feGlobalRouteUnproved)
    pinDecline(deferCall, declKey, feUnsupportedOp)
    pinDecline(finCall, declKey, feUnsupportedOp, needle = resized)
    # (e) a user iterator, an `mitems` loop body
    pinDecline(itCall, declKey, feUnsupportedOp, needle = resized)
    pinDecline(mitCall, declKey, feUnsupportedOp, needle = resized)
    # (f) `del`, `insert`, `swap`, `move`, `reset` in a helper
    pinDecline(delCall, declKey, feUnsupportedOp, needle = resized)
    pinDecline(insCall, declKey, feUnsupportedOp, needle = resized)
    pinDecline(swapCall, declKey, feUnsupportedOp, needle = resized)
    pinDecline(moveCall, declKey, feUnsupportedOp, needle = resized)
    pinDecline(resetCall, declKey, feUnsupportedOp, needle = resized)
