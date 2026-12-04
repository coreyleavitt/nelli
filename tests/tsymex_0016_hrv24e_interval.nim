## RFC-0016 HRV-24e: what HRV-24d kept declined by name in the unchecked wrap
## scan (`abstraction.nim`), at walker 743 (placeholder). The file builds with
## `-d:danger` (its `.nim.cfg`, `--opt:none`, as `tsymex_0016_hrv24d_interval`):
## every runtime check off, signed overflow undefined, the wrap scan on.
##
## `r.abstractions.len` counts the params promoted to an unbounded Int. Before
## (walker 707) each promotion pin below promoted nothing:
##   addrRet       `let q = retP(addr n); q[] = -1000`: the callee returns its
##                 pointer formal bare, so the call's result is one more name
##                 for `n`'s cell (`PtrStores.returned`), and its stores are
##                 `n`'s values (`aliasClassOf`)
##   addrRetSet    ... a callee that stores through the formal, then returns
##                 it through `result`
##   addrCopy      `let c = addr n; let q = c; q[] = -1000`: a bare copy
##   addrCmp       the callee compares its pointer with `nil` first
##   addrVarFormal the cell handed to a `var ptr int` formal the callee never
##                 rebinds (the call writes back the value it was given)
##   nestedOpaque  a call to a nested `{.symexOpaque.}` routine: the opaque arm
##                 (its effect summary), never a whole-program ban
##   nestedOpaqueWrites  (soundness of the scan) an inert opaque routine's
##                 effect summary (`opaqueHavoc`) now puts what it writes in
##                 `otherWrites`: before, it was read only on the non-inert
##                 arm, where it is empty, and `n` kept its `let`s' hull
## Each has a refuting twin that is exactly `sxUnsat`, and a declining twin
## where an over-tight interval would be claimed if the alias were missed:
## the store through the other name may be `high(int)`, so `a + n` may leave
## int64 and nothing may promote (`addrRetWide`, `addrCopyWide`,
## `addrVarWide`, `nestedOpaqueWrites`). Every `sxSat` is replayed natively
## by `pinFind`; each declining twin's hit path does not take the wide store.
##
## Kept by name (HRV-24f): the pointer stored where no name follows it (a
## global: `addrGlobal`), captured by a closure (`addrCapture`), handed to an
## opaque routine (`addrOpaque`). `addrRebind` (a `var` formal the callee
## rebinds) was kept here and promotes 1 since HRV-24f: the rebound formal's
## later stores join `n`'s values. And `q.len + a` over a seq: the type's window is exact,
## not a gap: natively a `seq[int]` reaches `len == high(int)` under
## `-d:danger` (`setLenUninit`, `newSeqUninit`: the payload size wraps
## unchecked and nothing is written per element), pinned below.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

static:
  doAssert defined(danger), "tsymex_0016_hrv24e_interval builds with -d:danger"

var gp: ptr int

proc retP(p: ptr int): ptr int = p
proc retSet(p: ptr int, c: bool): ptr int =
  if c: p[] = -7
  result = p
proc setPNN(p: ptr int) =
  if p != nil: p[] = -1000
proc setPV(p: var ptr int) = p[] = -1000
proc keepP(p: ptr int) = gp = p
proc rebind(p: var ptr int) = p = gp
proc opq(p: ptr int) {.symexOpaque.} = p[] = high(int)
proc setPVMax(p: var ptr int) = p[] = high(int)

# ---- (1) the address follows a returned or copied pointer --------------------

proc addrRet(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  let q = retP(addr n)
  q[] = -1000
  if a - n == 1005: symexTarget("hit")
proc addrRetTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  let q = retP(addr n)
  q[] = -1000
  if a - n == 1101: symexTarget("hit")          ## n == -1000 here
proc addrRetWide(s: string, a: range[0'i64..100'i64], c: bool) =
  var n = s.len
  let q = retP(addr n)
  if c: q[] = high(int)
  if a + n == 9 and not c: symexTarget("hit")
proc addrRetSet(s: string, a: range[0'i64..100'i64], c: bool) =
  var n = s.len
  let q = retSet(addr n, c)
  if c: q[] = -1000
  if a - n == 12 and not c and s.len == 3: symexTarget("hit")
proc addrRetSetTwin(s: string, a: range[0'i64..100'i64], c: bool) =
  var n = s.len
  let q = retSet(addr n, c)
  if c: q[] = -1000
  if a - n == 1101: symexTarget("hit")          ## n is s.len or -1000
proc addrCopy(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  let c = addr n
  let q = c
  q[] = -1000
  if a - n == 1005: symexTarget("hit")
proc addrCopyTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  let c = addr n
  let q = c
  q[] = -1000
  if a - n == 1101: symexTarget("hit")
proc addrCopyWide(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let q = c
  if b: q[] = high(int)
  if a + n == 9 and not b: symexTarget("hit")
proc addrCmp(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  setPNN(addr n)
  if a - n == 1005: symexTarget("hit")
proc addrCmpTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  setPNN(addr n)
  if a - n == 1101: symexTarget("hit")
proc addrVarFormal(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  var c = addr n
  setPV(c)
  if a - n == 1005: symexTarget("hit")
proc addrVarFormalTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  var c = addr n
  setPV(c)
  if a - n == 1101: symexTarget("hit")
proc addrVarWide(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  var c = addr n
  if b: setPVMax(c)
  if a + n == 9 and not b: symexTarget("hit")

# ---- (2) kept: the address reaches code no name follows ----------------------

proc addrGlobal(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  keepP(addr n)
  if b: gp[] = high(int)
  if a + n == 9 and not b: symexTarget("hit")
proc addrCapture(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  let c = addr n
  let k = proc () = c[] = high(int)
  if b: k()
  if a + n == 9 and not b: symexTarget("hit")
proc addrOpaque(s: string, a: range[0'i64..100'i64], b: bool) =
  var n = s.len
  if b: opq(addr n)
  if a + n == 9 and not b: symexTarget("hit")
proc addrRebind(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  var m = 0
  gp = addr m
  var c = addr n
  rebind(c)
  c[] = -1000                                   ## writes `m`, not `n`
  if a - n == 5: symexTarget("hit")

# ---- (3) an opaque nested routine --------------------------------------------

proc nestedOpaque(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  proc note() {.symexOpaque.} = discard
  note()
  if a - n == 5: symexTarget("hit")
proc nestedOpaqueTwin(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  proc note() {.symexOpaque.} = discard
  note()
  if a - n == 101: symexTarget("hit")
proc nestedOpaqueHavoc(s: string, a: range[0'i64..100'i64]) =
  ## It writes `m`, not `n`: `m` is havocked (`feGlobalHavoc`), `n` keeps
  ## its interval.
  let n = s.len
  var m = 0
  proc bump() {.symexOpaque.} = m += 1
  bump()
  if a - n == 5: symexTarget("hit")
proc nestedOpaqueWrites(s: string, a: range[0'i64..100'i64], b: bool) =
  ## It writes `n` (its effect summary lists it): `n` has no interval.
  ## Before HRV-24e the summary was read only for a non-inert call, where
  ## it is empty, so `n` kept the hull of its `let`s and `a` promoted.
  var n = s.len
  proc wide() {.symexOpaque.} = n = high(int)
  if b: wide()
  if a + n == 9 and not b: symexTarget("hit")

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

suite "HRV-24e: the address follows a returned or copied pointer":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 717

  test "the build is unchecked, so the wrap scan runs":
    check buildSemantics.danger

  test "a callee returning its pointer formal":
    promotes(addrRet, 1)
    unsat(addrRetTwin)
    promotes(addrRetSet, 1)
    unsat(addrRetSetTwin)

  test "a bare copy, an address comparison, a var formal":
    promotes(addrCopy, 1)
    unsat(addrCopyTwin)
    promotes(addrCmp, 1)
    unsat(addrCmpTwin)
    promotes(addrVarFormal, 1)
    unsat(addrVarFormalTwin)

  test "the store through the other name may wrap: no interval":
    promotes(addrRetWide, 0)
    promotes(addrCopyWide, 0)
    promotes(addrVarWide, 0)

suite "HRV-24e: an opaque nested routine bans nothing more":
  test "the opaque arm, not a whole-program ban":
    promotes(nestedOpaque, 1)
    unsat(nestedOpaqueTwin)
    ## The hit lies past the havoc, so its `sxSat` is replayed, not trusted
    ## outright.
    let r = pinFind(nestedOpaqueHavoc, tLabel("hit"))
    check r.status == sxSat
    check r.errors.named(feGlobalHavoc)
    check r.abstractions.len == 1

  test "what it writes has no interval":
    promotes(nestedOpaqueWrites, 0)

suite "HRV-24e: kept declined by name (HRV-24f)":
  test "the address reaches code no name follows":
    promotes(addrGlobal, 0)
    promotes(addrCapture, 0)
    promotes(addrOpaque, 0)
    promotes(addrRebind, 1)                     ## HRV-24f: a rebinding `var` formal now promotes (hrv24f `rebindVar`)

  test "a seq length reaches high(int) natively: the type's window is exact":
    var q: seq[int]
    q.setLenUninit(high(int))
    check q.len == high(int)
    let w = newSeqUninit[int](high(int))
    check w.len == high(int)
