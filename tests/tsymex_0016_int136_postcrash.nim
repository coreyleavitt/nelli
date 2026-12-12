## RFC-0016 INT-136 -- a crash the path reaches AFTER the target marks the
## witness unsafe. The explore walk stops at the label, so a write into a
## literal's read-only bytes (INT-116, INT-118: `crashRaise`) that follows it
## was never seen: the label was a trusted `sxSat` whose witness hits the
## target and then dies natively with SIGSEGV. The whole-run gate's second
## walk (`verifyTailDefined`, past the label under the witness's pins) now
## reports a crash a feasible path reaches (`WalkCtx.tailCrash`), and the
## claim is `witnessUnsafe`: no consumer runs the witness in its own process.
## An owned string's write is no crash, and the claim stays trusted.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

proc fW(c: var char) = c = 'z'
proc fR(c: var char; k: int) = (if c == 'a' and k == 3: symexTarget("hit"))
proc fRTw(c: var char; k: int) = (fR(c, k); fW(c))

type
  Obj = object
    f: string
  RObj = ref Obj

# the strlit_view_c `t4` shape: the callee hits the target, then writes
proc tCallee(k: int) = (var s = "abc"; fRTw(s[0], k))
# a direct `inc` of a literal's element after the target
proc tInc(k: int) =
  if k != 3: return
  var s = "abc"
  symexTarget("inc_hit")
  inc(s[0])
# a ref-held literal
proc tRef(k: int) =
  if k != 3: return
  var o = RObj(f: "abc")
  symexTarget("ref_hit")
  fW(o.f[0])
# a write through a `var char` after the target, in the caller
proc tVarChar(k: int) =
  if k != 3: return
  var s = "abc"
  symexTarget("vc_hit")
  fW(s[1])
# the target is behind a branch the pins rule out of the run's path
proc tOtherArm(k: int) =
  var s = "abc"
  if k == 3: symexTarget("arm_hit")
  if k == 4: inc(s[0])
# owned controls: the same writes, no crash
proc oInc(k: int) =
  if k != 3: return
  var s = $k & "bc"
  symexTarget("oinc_hit")
  inc(s[0])
proc oCallee(k: int) = (var s = "a" & $k; fRTw(s[0], k))
proc oRef(k: int) =
  if k != 3: return
  var o = RObj(f: $k & "bc")
  symexTarget("oref_hit")
  fW(o.f[0])
proc oAfterLit(k: int) =
  if k != 3: return
  var s = "abc"
  s[0] = 'a'
  symexTarget("oal_hit")
  inc(s[0])

crashForms:
  case crashForm()
  of "callee": tCallee(3)
  of "inc": tInc(3)
  of "ref": tRef(3)
  of "varchar": tVarChar(3)
  else: discard

template unsafeHit(f: untyped; lbl: string) =
  let r = pinFind(f, tLabel(lbl))
  checkpoint show(r.errors)
  checkpoint $r.soundness
  check r.status == sxSat
  check r.soundness.witnessUnsafe
  check not r.soundness.hostRunnable

suite "INT-136: a crash after the target marks the witness unsafe":
  let k = cellKey(faGeneric, "int136_postcrash")
  test "walker 896 or later":
    check parseInt(symexWalkerVersion) >= 786
  test "a callee that hits the target and then writes a literal's byte":
    unsafeHit(tCallee, "hit")
  test "a direct inc of a literal's element after the target":
    unsafeHit(tInc, "inc_hit")
  test "a ref-held literal written after the target":
    unsafeHit(tRef, "ref_hit")
  test "a var char write in the caller after the target":
    unsafeHit(tVarChar, "vc_hit")
  test "a crash on an arm the witness does not take leaves it safe":
    let r = pinFind(tOtherArm, tLabel("arm_hit"))
    check r.status == sxSat
    check not r.soundness.witnessUnsafe
  test "an owned string's write after the target is no crash":
    check pinExact(oInc, k, tLabel("oinc_hit")).status == sxSat
    check pinExact(oRef, k, tLabel("oref_hit")).status == sxSat
    check pinExact(oAfterLit, k, tLabel("oal_hit")).status == sxSat
    let r = pinFind(oCallee, tLabel("hit"))
    check r.status == sxSat
    check r.trusted
    check not r.soundness.witnessUnsafe
  test "each shape does die natively with SIGSEGV":
    for f in ["callee", "inc", "ref", "varchar"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
