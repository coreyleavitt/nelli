## RFC-0016 PRC-03. S8cr's three open holes: a store through a `ptr`
## parameter that may address a module-level global the property only read
## (directly, in a callee, through a proc value). The walk binds the global at
## its entry value (`ptrTargets`), so the hit is `feGlobalHavoc`; the replay
## aims the witness pointer at the global's own storage (`@aim:<global>`,
## `ptrAimsAt`), so the compiled program takes the hit and the verdict is a
## trusted `sxSat`. Never `sxUnsat`: Nim reaches each label. A witness that
## cannot be realised stays untrusted (the unaimable twin).
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

var gDirect, gCallee, gValue, gOther, gNoAim = 1

proc setPtr(p: ptr int; x: int) = p[] = x

proc hDirect(p: ptr int) =
  if p == nil: return
  let a = gDirect
  p[] = 7
  if gDirect != a: symexTarget("hit")

proc hCallee(p: ptr int) =
  if p == nil: return
  let a = gCallee
  setPtr(p, 7)
  if gCallee != a: symexTarget("hit")

proc hValue(p: ptr int) =
  if p == nil: return
  let a = gValue
  let f = setPtr
  f(p, 7)
  if gValue != a: symexTarget("hit")

# the store reaches the global only when the pointer addresses it
proc hOther(p: ptr int) =
  if p == nil: return
  let a = gOther
  p[] = 7
  if gOther != a and p != addr gOther: symexTarget("hit")   # contradiction

# a store of the value already there: no change is observable
proc hSame(p: ptr int) =
  if p == nil: return
  let a = gNoAim
  p[] = a
  if gNoAim != a: symexTarget("hit")

proc show(errs: seq[SymexErrorInfo]): string =
  for e in errs: result.add $e.kind & ": " & e.msg[0 ..< min(e.msg.len, 60)] & " | "

template satTrusted(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors)
  check r.status == sxSat
  check r.trusted

suite "PRC-03: a witness pointer aimed at a global":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 591
  test "the store is direct":
    satTrusted(hDirect)
  test "the store is in a callee":
    satTrusted(hCallee)
  test "the store is in a proc value":
    satTrusted(hValue)
  test "never unsat: Nim reaches each label (each global is put back at 1)":
    ## A native run that leaves a global at 7 makes the next replay a no-op
    ## (the store changes nothing): the oracle restores what it set.
    gDirect = 1
    hDirect(addr gDirect)
    check gDirect == 7
    gDirect = 1
    gCallee = 1
    hCallee(addr gCallee)
    check gCallee == 7
    gCallee = 1
    gValue = 1
    hValue(addr gValue)
    check gValue == 7
    gValue = 1
  test "a hit the aimed global contradicts is never sat":
    let r = symexFind(hOther, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " & show(r.errors)
    check not (r.status == sxSat and r.trusted)
  test "a store of the value already there hits nowhere":
    let r = symexFind(hSame, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " & show(r.errors)
    check not (r.status == sxSat and r.trusted)
