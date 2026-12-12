## RFC-0016 INT-135 -- a string's ownership behind a `ref` is known only for
## the cells a modelled store recorded. The first record of a heap started
## from a free constant, so the bit of ANY OTHER cell of that heap (a
## parameter's ref, a ref made before the store) read as an unconstrained
## term the solver could set either way: it could pick the literal side (the
## native crash verdict) for a string whose provenance the walk does not
## know. Now the heaps carry a third array, `known`, beside the bits; a read
## answers only where the path's own term proves `known[r]`, else the
## ownership is unknown, which is a decline (`feUnsupportedOp`). Where the
## cell is the recorded one the verdict is as before (exact, or the crash for
## a literal's bytes). A body that makes the first record on one side of a
## short-circuit join still joins (a side with no record is `known` nowhere).
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Obj = object
    f: string
  RObj = ref Obj

proc bump(c: var char) = inc c

# --- a second ref of a heap one store recorded ----------------------------------
proc pInc(a, b: RObj; n: int) =
  ## `b` is a parameter's ref, a different one from `a`: no crash is possible
  if a.isNil or b.isNil or n != 0 or a == b: return
  a.f = "xy"
  if b.f.len < 1 or b.f[0] != 'm': return
  inc(b.f[n])
  symexTarget("pInc_ok")
proc pBump(a, b: RObj; n: int) =
  if a.isNil or b.isNil or n != 0 or a == b: return
  a.f = "xy"
  if b.f.len < 1 or b.f[0] != 'm': return
  bump(b.f[n])
  symexTarget("pBump_ok")
proc pIncOwn(a, b: RObj; n: int) =
  ## the recorded cell holds an owned string
  if a.isNil or b.isNil or n != 0 or a == b: return
  a.f = "xy"
  a.f[1] = 'z'
  if b.f.len < 1 or b.f[0] != 'm': return
  inc(b.f[n])
  symexTarget("pIncOwn_ok")
proc pMay(a, b: RObj; n: int) =
  ## `b` may be `a`: the crash is real on that path and natively
  if a.isNil or b.isNil or n != 0: return
  a.f = "xy"
  if b.f.len < 1 or b.f[0] != 'm': return
  inc(b.f[n])
  symexTarget("pMay_ok")
proc eInc(n: int) =
  ## `b` is made before the store, and its string is never stored by the walk
  if n != 0: return
  var b = RObj()
  b.f.setLen(1)
  var a = RObj(f: "ab")
  a.f = "xy"
  inc(b.f[n])
  symexTarget("eInc_ok")
proc eBump(n: int) =
  if n != 0: return
  var b = RObj()
  b.f.setLen(1)
  var a = RObj(f: "ab")
  a.f = "xy"
  bump(b.f[n])
  symexTarget("eBump_ok")

# --- the recorded cell itself ---------------------------------------------------
proc sameLit(n: int) =
  if n != 0: return
  let a = RObj(f: "ab")
  a.f = "xy"
  inc(a.f[n])
  symexTarget("sameLit_ok")
proc sameOwn(n: int) =
  if n != 0: return
  let a = RObj(f: "ab")
  a.f = "xy"
  a.f[1] = 'z'
  inc(a.f[n])
  if a.f == "yz": symexTarget("sameOwn_new")
  if a.f == "xz": symexTarget("sameOwn_old")
proc aliasLit(a, b: RObj; n: int) =
  ## the path proves `b` is `a`
  if a.isNil or b.isNil or n != 0 or a != b: return
  a.f = "xy"
  inc(b.f[n])
  symexTarget("aliasLit_ok")

crashForms:
  case crashForm()
  of "sameLit": sameLit(0)
  else: discard

suite "INT-135: ownership of a cell no modelled store wrote is unknown":
  let k = cellKey(faGeneric, "int135_ownknown")
  test "walker 894 or later":
    check parseInt(symexWalkerVersion) >= 894
  test "a parameter's second ref declines":
    pinDecline(pInc, k, feUnsupportedOp, tLabel("pInc_ok"))
    pinDecline(pBump, k, feUnsupportedOp, tLabel("pBump_ok"))
    pinDecline(pIncOwn, k, feUnsupportedOp, tLabel("pIncOwn_ok"))
  test "a ref made before the store declines":
    pinDecline(eInc, k, feUnsupportedOp, tLabel("eInc_ok"))
    pinDecline(eBump, k, feUnsupportedOp, tLabel("eBump_ok"))
  test "neither is a crash verdict":
    check pinFind(pInc, tNilAccess()).status != sxRaised
    check pinFind(pBump, tNilAccess()).status != sxRaised
    check pinFind(eInc, tNilAccess()).status != sxRaised
  test "a parameter's ref that may be the recorded cell: a crash, or unknown":
    let r = pinFind(pMay, tNilAccess())
    checkpoint show(r.errors)
    check r.status in {sxRaised, sxUnknown}
  test "the recorded cell keeps its verdict":
    check pinExact(sameLit, k, tLabel("sameLit_ok")).status == sxRaised
    check pinExact(sameOwn, k, tLabel("sameOwn_new")).status == sxSat
    check pinExact(sameOwn, k, tLabel("sameOwn_old")).status == sxUnsat
  test "a path that proves the alias reads the recorded cell":
    check pinFind(aliasLit, tNilAccess()).status == sxRaised
  test "each crash form dies natively":
    let c = runCrashForm("sameLit")
    checkpoint c.output
    check nativeCrashIs(c.rc, c.output, ceSegv)
