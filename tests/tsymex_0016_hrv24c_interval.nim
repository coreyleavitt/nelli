## RFC-0016 HRV-24c: what HRV-24b kept declined by name in the unchecked wrap
## scan (`abstraction.nim`), at walker 690 (717 before landing). The file builds with `-d:danger`
## (its `.nim.cfg`, `--opt:none`, as `tsymex_0016_hrv24b_interval`): every
## runtime check off, signed overflow undefined, the wrap scan on.
##
## `r.abstractions.len` counts the params promoted to an unbounded Int. Before
## (walker 688) each promotion pin below promoted nothing:
##   selfAdd       a local that reads itself (`n = n + 1`): the flow pass
##                 evaluates each assignment where it stands
##   loopCount     a loop counter: widening at the head, narrowing by the
##                 guard (`i < 3`) brings it back to [0, 3]
##   loopBreak     ... the guard is an `if ...: break`
##   byValue       a local passed to a routine by value: the callee cannot
##                 write it (only its `var` actuals and captures, `CallShape`)
##   closureOther  a body with a lambda: only what the lambda captures is
##                 traced through the heap, not every int param
##   nestedOther   a body calling a nested routine: likewise, its captures
##   fieldClosure  (HRV-24b's decline) a field node beside a lambda
## Each has a refuting twin that is exactly `sxUnsat`, and a declining twin
## where the interval must NOT be claimed (the value wraps, or code the body
## does not name writes the local): those keep the param a bit-vector. Every
## `sxSat` is replayed natively by `pinFind`.
##
## Kept by name (HRV-24d): a local whose address escapes (`addrCall`), `q.len + a`
## over a seq (`seqLenPlus`), an unsafe cast keeps the whole-program ban.
## HRV-24d (walker 728, placeholder) lifted `addrCall`: `setP` only stores
## through its `ptr` formal, so `n` holds its values or -1000 (promotes 1;
## `tsymex_0016_hrv24d_interval` pins its twins). `seqLenPlus` stays (HRV-24e).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

static:
  doAssert defined(danger), "tsymex_0016_hrv24c_interval builds with -d:danger"

type Pair = object
  f: int

proc useN(x: int): int = x + 1
proc setN(x: var int) = x = -1000
proc setP(p: ptr int) = p[] = -1000

# ---- (b) a local that reads itself -------------------------------------------

proc selfAdd(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  n = n + 1                                     ## [1, 2^62]
  if a - n == 5: symexTarget("hit")
proc selfAddTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  n = n + 1
  if a - n == 100: symexTarget("hit")           ## n >= 1
proc selfMul(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  n = n * 3                                     ## 3 * (2^62 - 1) leaves int64
  if a - n == 5: symexTarget("hit")

proc loopCount(a: range[0'i64..100'i64]) =
  var i = 0
  while i < 3:
    i = i + 1
  if a + i == 8: symexTarget("hit")
proc loopCountTwin(a: range[0'i64..100'i64]) =
  var i = 0
  while i < 3:
    i = i + 1
  if a + i == 104: symexTarget("hit")           ## i == 3 at the exit
proc loopBreak(a: range[0'i64..100'i64]) =
  var i = 0
  while true:
    i = i + 2
    if i >= 4: break
  if a + i == 9: symexTarget("hit")
proc loopBreakTwin(a: range[0'i64..100'i64]) =
  var i = 0
  while true:
    i = i + 2
    if i >= 4: break
  if a + i == 105: symexTarget("hit")           ## i == 4 at the exit
proc loopWrap(a: range[0'i64..100'i64], k: string) =
  ## No guard bounds `i`: the widened head is the type's window, `i * 2`
  ## leaves it (natively it wraps after 63 rounds), so `i` has no interval.
  ## (`k` is a string so that `a` is the only int param to count.)
  var i = 1
  var j = 0
  while j < k.len:
    i = i * 2
    j = j + 1
  if a + i == 9: symexTarget("hit")

# ---- (c) a local passed to a call --------------------------------------------

proc byValue(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  let u = useN(n)
  if a - n == 5 and u > 0: symexTarget("hit")
proc byValueTwin(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  let u = useN(n)
  if a - n == 101 and u > 0: symexTarget("hit")
proc byVar(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  setN(n)                                       ## n = -1000
  if a - n == 1005: symexTarget("hit")
proc addrLocal(s: string, a: range[0'i64..100'i64]) =
  ## The parser resolves the store through `p` to `n = -1000` (an
  ## assignment), so `n` has the hull [-1000, 2^62]: no escape at all.
  var n = s.len
  let p = addr n
  p[] = -1000
  if a - n == 1005: symexTarget("hit")
proc addrLocalTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  let p = addr n
  p[] = -1000
  if a - n == 1101: symexTarget("hit")          ## n == -1000 here
proc addrCall(s: string, a: range[0'i64..100'i64]) =
  ## The address reaches a callee that only stores -1000 through it
  ## (HRV-24d: `CallShape.ptrStores`), so `n` keeps the hull [-1000, 2^62].
  var n = s.len
  setP(addr n)
  if a - n == 1005: symexTarget("hit")

# ---- (a) a lambda or a nested routine ----------------------------------------

proc closureOther(s: string, a: range[0'i64..100'i64]) =
  var m = 0
  let n = s.len
  let bump = proc () = m = m + 1
  bump()
  if a - n == 5 and m == 1: symexTarget("hit")
proc closureOtherTwin(s: string, a: range[0'i64..100'i64]) =
  var m = 0
  let n = s.len
  let bump = proc () = m = m + 1
  bump()
  if a - n == 101 and m == 1: symexTarget("hit")
proc closureWrites(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  let bump = proc () = n = -1000                ## a by-reference capture
  bump()
  if a - n == 1005: symexTarget("hit")
proc closureReads(safeP: range[0'i64..1000'i64], o: Pair) =
  ## The lambda captures `safeP`: its result depends on it (through the
  ## heap), so the unprovable product over the result bans it.
  let k = proc (x: int): int = x + int(safeP)
  let u = k(o.f) * k(o.f)
  if safeP + 1 == 5 and u == 25: symexTarget("hit")

proc nestedOther(s: string, a: range[0'i64..100'i64]) =
  var m = 0
  let n = s.len
  proc bumpM() = m = m + 1
  bumpM()
  if a - n == 5 and m == 1: symexTarget("hit")
proc nestedOtherTwin(s: string, a: range[0'i64..100'i64]) =
  var m = 0
  let n = s.len
  proc bumpM() = m = m + 1
  bumpM()
  if a - n == 101 and m == 1: symexTarget("hit")
proc nestedWrites(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  proc setIt() = n = -1000
  setIt()
  if a - n == 1005: symexTarget("hit")

proc fieldClosure(safeP: range[0'i64..1000'i64], o: Pair) =
  let k = proc (x: int): int = x + 1
  let u = o.f * o.f
  if safeP + 1 == 5 and u == 4 and k(1) == 2: symexTarget("hit")
proc fieldClosureTwin(safeP: range[0'i64..1000'i64], o: Pair) =
  let k = proc (x: int): int = x + 1
  if o.f < 1000 and o.f > -1000:
    let u = o.f * o.f
    if safeP + 1 == 5 and u == 4 and k(1) == 2 and safeP == 7:
      symexTarget("hit")

# ---- (d) a seq length plus a value -------------------------------------------

proc seqLenPlus(q: seq[int], a: range[0'i64..100'i64]) =
  if q.len + a == 5: symexTarget("hit")        ## [0, high(int)]: unprovable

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

suite "HRV-24c: flow-sensitive local intervals":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 690

  test "the build is unchecked, so the wrap scan runs":
    check buildSemantics.danger

  test "a local that reads itself":
    promotes(selfAdd, 1)
    unsat(selfAddTwin)
    promotes(selfMul, 0)

  test "a loop counter: widening, then the guard narrows it":
    promotes(loopCount, 1)
    unsat(loopCountTwin)
    promotes(loopBreak, 1)
    unsat(loopBreakTwin)
    promotes(loopWrap, 0)

suite "HRV-24c: only what a call or a closure can reach loses its interval":
  test "a local passed by value keeps its interval":
    promotes(byValue, 1)
    unsat(byValueTwin)
    promotes(byVar, 0)
    promotes(addrLocal, 1)
    unsat(addrLocalTwin)

  test "a lambda's captures, not the whole body":
    promotes(closureOther, 1)
    unsat(closureOtherTwin)
    promotes(closureWrites, 0)
    promotes(closureReads, 0)
    promotes(fieldClosure, 1)
    unsat(fieldClosureTwin)

  test "a nested routine's captures, not the whole body":
    promotes(nestedOther, 1)
    unsat(nestedOtherTwin)
    promotes(nestedWrites, 0)

suite "HRV-24c: kept declined by name (HRV-24d)":
  test "a local whose address reaches a storing call (lifted by HRV-24d)":
    promotes(addrCall, 1)

  test "a seq length has only the type's window":
    promotes(seqLenPlus, 0)
