## RFC-0016 INT-116 -- a write through a `var char` (or `inc` / `dec` of a
## character, or a `var char` formal that is stepped) into a string still on a
## literal's read-only bytes is the process end it is natively: a SIGSEGV
## (rc 139 on POSIX, an access violation on Windows, `nativeCrashIs`), which
## no `except` and no `finally` sees. The walk takes it as the
## nil-dereference crash (`crashRaise`, `sxRaised(NilAccessDefect)`, never
## replayed in-process; the native death is judged in a child, `runCrashForm`)
## where it declined `feUnsupportedOp`. A label behind the write is never
## reached: the crash is found on the way. A string of unknown provenance, and
## a callee that only may write, still decline.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Obj = object
    f: string
  RObj = ref Obj

proc bump(c: var char) = inc c
proc bump2(c: var char) = bump(c)
proc bumpDec(c: var char) = dec c
proc bumpSet(c: var char) = c = 'z'
proc bumpMaybe(c: var char) =
  if c == 'a': inc c
proc bumpEarly(c: var char) =
  if c == 'a': return
  inc c
proc bumpThenRaise(c: var char) =
  inc c
  raise newException(ValueError, "after")
proc stepFormal(s: var string) = inc(s[0])

# a `var char` actual of a literal's element
proc lBump(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  bump(h[k])
  symexTarget("lBump_ok")
proc lBumpNested(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  bump2(h[k])
  symexTarget("lBumpNested_ok")
proc lBumpDec(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  bumpDec(h[k])
  symexTarget("lBumpDec_ok")
proc lBumpSet(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  bumpSet(h[k])
  symexTarget("lBumpSet_ok")
proc lBumpOvf(k: int) =
  ## the step's own defect comes before the write
  if k != 0: return
  var h = "\xff"
  bump(h[k])
  symexTarget("lBumpOvf_ok")
# the same on a string that owns its memory: exact, no crash
proc oBump(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  bump(h[k])
  if h[k] == "ab"[k]: symexTarget("oBump_old")
  else: symexTarget("oBump_new")
proc oBumpOld(k: int) =
  if k < 0 or k > 1: return
  var h = "ab"
  h[0] = 'a'
  bump(h[k])
  if h[k] == "ab"[k]: symexTarget("oBumpOld_old")
# `inc(s[0])` of a literal through a `var string` formal
proc lFormal(n: int) =
  if n != 0: return
  var s = "ab"
  stepFormal(s)
  symexTarget("lFormal_ok")
proc lFormalOwn(n: int) =
  if n != 0: return
  var s = "ab"
  s[1] = 'z'
  stepFormal(s)
  if s == "bz": symexTarget("lFormalOwn_new")
# a literal in a field
proc fBump(k: int) =
  if k < 0 or k > 1: return
  var o = Obj(f: "ab")
  bump(o.f[k])
  symexTarget("fBump_ok")
proc fInc(n: int) =
  if n != 0: return
  var o = Obj(f: "ab")
  inc(o.f[n])
  symexTarget("fInc_ok")
proc rBump(k: int) =
  if k < 0 or k > 1: return
  var o = RObj(f: "ab")
  bump(o.f[k])
  symexTarget("rBump_ok")
proc fBumpOwn(k: int) =
  if k < 0 or k > 1: return
  var o = Obj(f: "ab")
  o.f[0] = 'a'
  bump(o.f[k])
  if o.f[k] != "ab"[k]: symexTarget("fBumpOwn_new")
# crash is no handler's
proc tryBump(k: int) =
  if k != 0: return
  var h = "ab"
  try:
    bump(h[k])
  except Defect:
    symexTarget("tryBump_caught")
  finally:
    symexTarget("tryBump_fin")
# the write does not always happen: the walk does not know
proc maybeLit(k: int) =
  if k != 0: return
  var h = "ab"
  bumpMaybe(h[k])
  symexTarget("maybeLit_ok")
proc earlyLit(k: int) =
  if k != 0: return
  var h = "ab"
  bumpEarly(h[k])
  symexTarget("earlyLit_ok")
proc thenRaiseLit(k: int) =
  if k != 0: return
  var h = "ab"
  bumpThenRaise(h[k])
  symexTarget("thenRaiseLit_ok")
# a path that does not write: no crash
proc noWrite(k: int) =
  if k != 1: return
  var h = "ab"
  if k == 0: bump(h[k])
  symexTarget("noWrite_ok")
# unknown provenance
proc paramBump(s: string; k: int) =
  var h = s
  if k < 0 or k > 1 or h.len < 2: return
  bump(h[k])
  symexTarget("paramBump_ok")

crashForms:
  case crashForm()
  of "bump": lBump(0)
  of "nested": lBumpNested(0)
  of "dec": lBumpDec(0)
  of "set": lBumpSet(0)
  of "formal": lFormal(0)
  of "field": fBump(0)
  of "field_inc": fInc(0)
  of "ref": rBump(0)
  of "try": tryBump(0)
  else: discard

template crashes(f: untyped) =
  let r = pinFind(f, tNilAccess())
  checkpoint show(r.errors)
  check r.status == sxRaised

suite "INT-116: a write into a literal's read-only bytes is the crash":
  let k = cellKey(faGeneric, "int116_litwrite")
  test "walker 892 or later":
    check parseInt(symexWalkerVersion) >= 892
  test "a `var char` actual of a literal's element":
    crashes(lBump)
    crashes(lBumpNested)
    crashes(lBumpDec)
    crashes(lBumpSet)
    let r = pinFind(lBump, tLabel("lBump_ok"))
    checkpoint show(r.errors)
    check r.status == sxRaised
    check pinFind(lBumpNested, tLabel("lBumpNested_ok")).status == sxRaised
  test "the step's own defect is found first":
    check pinFind(lBumpOvf, tRaisedExn("OverflowDefect")).status == sxRaised
  test "an owned string is exact, with no crash":
    check pinExact(oBump, k, tLabel("oBump_new")).status == sxSat
    check pinExact(oBumpOld, k, tLabel("oBumpOld_old")).status == sxUnsat
    check pinFind(oBump, tNilAccess()).status == sxUnsat
  test "`inc(s[0])` of a literal through a `var string` formal":
    let r = pinFind(lFormal, tNilAccess())
    checkpoint show(r.errors)
    check r.status == sxRaised
    check pinFind(lFormal, tLabel("lFormal_ok")).status == sxRaised
    check pinExact(lFormalOwn, k, tLabel("lFormalOwn_new")).status == sxSat
  test "a literal in a field, a ref's field":
    crashes(fBump)
    crashes(fInc)
    crashes(rBump)
    check pinFind(fBump, tLabel("fBump_ok")).status == sxRaised
    check pinExact(fBumpOwn, k, tLabel("fBumpOwn_new")).status == sxSat
    check pinFind(fBumpOwn, tNilAccess()).status == sxUnsat
  test "no except and no finally sees it":
    check pinFind(tryBump, tNilAccess()).status == sxRaised
    check pinFind(tryBump, tLabel("tryBump_caught")).status == sxRaised
    check pinFind(tryBump, tLabel("tryBump_fin")).status == sxRaised
  test "a path with no write is no crash":
    check pinFind(noWrite, tNilAccess()).status == sxUnsat
  test "a callee that may not write, and one of unknown provenance, decline":
    pinDecline(maybeLit, k, feUnsupportedOp, tLabel("maybeLit_ok"))
    pinDecline(earlyLit, k, feUnsupportedOp, tLabel("earlyLit_ok"))
    pinDecline(thenRaiseLit, k, feUnsupportedOp, tLabel("thenRaiseLit_ok"))
    pinDecline(paramBump, k, feUnsupportedOp, tLabel("paramBump_ok"))
  test "each crash form dies natively with SIGSEGV":
    for f in ["bump", "nested", "dec", "set", "formal", "field", "field_inc",
              "ref", "try"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
