## RFC-0016 INT-118 -- whose memory a string behind a `ref` / `ptr` holds
## follows the heap value through the paths that change the heap, not only
## the store that recorded it. A string written by a callee, a string after
## the arms of an `if` assigned it differently, and a string the other side
## of a join left alone each step exactly when owned (`inc(p[][n])`, the
## byte read back) and are the native SIGSEGV when a literal's (the crash
## verdict, `sxRaised(NilAccessDefect)`). Both origins are judged against
## native by `pinExact` / `pinFind`.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

# --- a callee's write ---------------------------------------------------------
proc wholeThenChar(p: ptr string) =
  p[] = "xy"
  p[][1] = 'z'
proc wholeLit(p: ptr string) =
  p[] = "xy"
proc charOnly(p: ptr string) =
  p[][1] = 'q'
proc nothing(p: ptr string) =
  discard p

proc cwOwn(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  wholeThenChar(p)
  inc(p[][n])
  if p[] == "yz": symexTarget("cwOwn_new")
  if p[] == "xz": symexTarget("cwOwn_old")
proc cwLit(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  wholeLit(p)
  inc(p[][n])
  symexTarget("cwLit_ok")
proc cwChar(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  charOnly(p)
  inc(p[][n])
  if p[] == "bq": symexTarget("cwChar_new")
  if p[] == "aq": symexTarget("cwChar_old")
proc cwCharLit(n: int) =
  ## the callee's character store is what unshares a literal's string
  if n != 0: return
  var s = "ab"
  let p = addr s
  charOnly(p)
  inc(p[][n])
  if p[] == "bq": symexTarget("cwCharLit_new")
proc cwLitUntouched(n: int) =
  ## a callee that writes nothing leaves the literal a literal
  if n != 0: return
  var s = "ab"
  let p = addr s
  nothing(p)
  inc(p[][n])
  symexTarget("cwLitUntouched_ok")
proc cwOwnUntouched(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  nothing(p)
  inc(p[][n])
  if p[] == "bz": symexTarget("cwOwnUntouched_new")
  if p[] == "az": symexTarget("cwOwnUntouched_old")

# --- a merge of heaps ----------------------------------------------------------
proc mBothOwn(n: int) =
  if n < 0 or n > 1: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  if n == 0: p[][0] = 'a' else: p[][1] = 'y'
  inc(p[][n])
  if n == 0 and p[] == "bz": symexTarget("mBothOwn_new0")
  if n == 1 and p[] == "az": symexTarget("mBothOwn_new1")
proc mBothLit(n: int) =
  if n < 0 or n > 1: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  if n == 0: p[] = "xy" else: p[] = "zw"
  inc(p[][n])
  symexTarget("mBothLit_ok")
proc mMixed(n: int) =
  ## one side owned, the other a literal: the literal side is the crash
  if n < 0 or n > 1: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  if n == 0: p[][0] = 'a' else: p[] = "zw"
  inc(p[][n])
  symexTarget("mMixed_ok")
proc mMixedOwnSide(n: int) =
  ## the same, past the literal side: the owned side is exact
  if n < 0 or n > 1: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  if n == 0: p[][0] = 'a' else: p[] = "zw"
  if n != 0: return
  inc(p[][n])
  if p[] == "bz": symexTarget("mMixedOwnSide_new")
  if p[] == "az": symexTarget("mMixedOwnSide_old")
proc mOneArm(n: int) =
  ## one arm writes, the other leaves an owned string alone
  if n < 0 or n > 1: return
  var s = "ab"
  s[1] = 'z'
  let p = addr s
  if n == 0: p[][0] = 'a'
  inc(p[][n])
  if n == 0 and p[] == "bz": symexTarget("mOneArm_new0")
  if n == 1 and p[] == "a{": symexTarget("mOneArm_new1")
proc mOneArmLit(n: int) =
  ## one arm owns it, the other leaves a literal alone: the idle side crashes
  if n < 0 or n > 1: return
  var s = "ab"
  let p = addr s
  if n == 0: p[][0] = 'a'
  inc(p[][n])
  symexTarget("mOneArmLit_ok")
proc mCallee(n: int) =
  ## the merge is of a callee's writes
  if n < 0 or n > 1: return
  var s = "ab"
  let p = addr s
  if n == 0: charOnly(p) else: wholeLit(p)
  inc(p[][n])
  symexTarget("mCallee_ok")

# --- `$` of a string is the identity: the result shares the argument's bytes --
proc dLit(n: int) =
  if n != 0: return
  let s = "ab"
  var t = $s
  inc(t[n])
  symexTarget("dLit_ok")
proc dOwn(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  var t = $s
  inc(t[n])
  if t == "bz": symexTarget("dOwn_new")
  if t == "az": symexTarget("dOwn_old")

crashForms:
  case crashForm()
  of "dLit": dLit(0)
  of "cwLit": cwLit(0)
  of "cwLitUntouched": cwLitUntouched(0)
  of "mBothLit": mBothLit(0)
  of "mMixed": mMixed(1)
  of "mOneArmLit": mOneArmLit(1)
  of "mCallee": mCallee(1)
  else: discard

suite "INT-118: ownership follows the heap through a callee's write":
  let k = cellKey(faGeneric, "int118_heapown")
  test "walker 893 or later":
    check parseInt(symexWalkerVersion) >= 893
  test "a callee's whole write then character store: owned, exact":
    check pinExact(cwOwn, k, tLabel("cwOwn_new")).status == sxSat
    check pinExact(cwOwn, k, tLabel("cwOwn_old")).status == sxUnsat
  test "a callee's whole write of a literal: the crash":
    check pinExact(cwLit, k, tLabel("cwLit_ok")).status == sxRaised
    check pinFind(cwLit, tNilAccess()).status == sxRaised
  test "a callee's character store: owned, exact, also of a literal's string":
    check pinExact(cwChar, k, tLabel("cwChar_new")).status == sxSat
    check pinExact(cwChar, k, tLabel("cwChar_old")).status == sxUnsat
    check pinExact(cwCharLit, k, tLabel("cwCharLit_new")).status == sxSat
  test "a callee that writes nothing keeps the caller's ownership":
    check pinExact(cwLitUntouched, k, tLabel("cwLitUntouched_ok")).status == sxRaised
    check pinExact(cwOwnUntouched, k, tLabel("cwOwnUntouched_new")).status == sxSat
    check pinExact(cwOwnUntouched, k, tLabel("cwOwnUntouched_old")).status == sxUnsat

suite "INT-118: ownership follows the heap through a merge of heaps":
  let k = cellKey(faGeneric, "int118_heapown_merge")
  test "both arms owned: owned, exact":
    check pinExact(mBothOwn, k, tLabel("mBothOwn_new0")).status == sxSat
    check pinExact(mBothOwn, k, tLabel("mBothOwn_new1")).status == sxSat
  test "both arms a literal: the crash":
    check pinExact(mBothLit, k, tLabel("mBothLit_ok")).status == sxRaised
    check pinFind(mBothLit, tNilAccess()).status == sxRaised
  test "one arm a literal, one owned: the literal side crashes, the owned is exact":
    check pinFind(mMixed, tNilAccess()).status == sxRaised
    check pinExact(mMixedOwnSide, k, tLabel("mMixedOwnSide_new")).status == sxSat
    check pinExact(mMixedOwnSide, k, tLabel("mMixedOwnSide_old")).status == sxUnsat
  test "one arm writes, the other leaves the string alone":
    check pinExact(mOneArm, k, tLabel("mOneArm_new0")).status == sxSat
    check pinExact(mOneArm, k, tLabel("mOneArm_new1")).status == sxSat
    check pinFind(mOneArmLit, tNilAccess()).status == sxRaised
  test "a merge of callees' writes":
    check pinFind(mCallee, tNilAccess()).status == sxRaised

suite "INT-118: `$` of a string is the identity":
  let k = cellKey(faGeneric, "int118_heapown_dollar")
  test "`$` of a literal's string shares its bytes: the crash":
    check pinExact(dLit, k, tLabel("dLit_ok")).status == sxRaised
  test "`$` of an owned string is owned":
    check pinExact(dOwn, k, tLabel("dOwn_new")).status == sxSat
    check pinExact(dOwn, k, tLabel("dOwn_old")).status == sxUnsat

suite "INT-118: each crash form dies natively":
  test "SIGSEGV":
    for f in ["dLit", "cwLit", "cwLitUntouched", "mBothLit", "mMixed", "mOneArmLit",
              "mCallee"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
