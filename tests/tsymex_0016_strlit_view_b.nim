## RFC-0016 SND-STRLIT-B (SND-17b). The rest of SND-17: a `var char` of a
## string, or `addr s[i]` of one, reached through a carrier other than a
## plain local. Natively (c and cpp, ORC) a write through it into a string
## still on a literal's read-only buffer is a SIGSEGV (rc 139) from every
## carrier: a field of an object behind a ref, an element of a `seq[string]`
## (built from literals, by `add "abc"`, or copied), a string field of a
## seq's object or tuple element, a tuple field, an array's element, a
## module-level string, and through `addr s[i]`; the same programs on an
## owned string (`$k`, `add`) and a read-only callee are fine. The walk
## decided every one of the array, tuple, seq-of-object and `addr` shapes
## as an owned string (a trusted `sxSat`). Now a string the walk does not
## know owns its memory declines by name (`bindVarLocs`, mode `strchar`)
## from every carrier; an array's and an object's owned strings stay exact.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

let strCell = cellKey(axTypeClass, "string")
const why = "may be a literal's"

type
  Rf = ref object
    s: string
    n: int
  Box = object
    name: string

proc fW(c: var char) = c = 'z'
proc fP(p: ptr char) = p[] = 'z'
var gs = "abc"

template hitZ() = (if k == 3: symexTarget("hit"))
template hitIf(c: char) = (if k == 3 and c == 'z': symexTarget("hit"))

# literal-backed or unknown: declined by name
proc a_lit(k: int) = (var a = ["abc", "def"]; fW(a[0][0]); hitZ())
proc a_lit_ix(k: int) = (var a = ["abc", "def"]; fW(a[k and 1][0]); hitZ())
proc a_lit_other(k: int) = (var a = ["abc", "def"]; a[1].add 'x'; fW(a[0][0]); hitZ())
proc a_addr_lit(k: int) = (var a = ["abc", "def"]; fP(addr a[0][0]); hitZ())
proc a_copy_lit(k: int) = (var a = ["abc", "def"]; var b = a; b[0].add 'x'; fW(a[0][0]); hitZ())
proc t_lit(k: int) = (var t = ("abc", 1); fW(t[0][0]); hitZ())
proc t_addr_lit(k: int) = (var t = ("abc", 1); fP(addr t[0][0]); hitZ())
proc o_addr_lit(k: int) = (var b = Box(name: "abc"); fP(addr b.name[0]); hitZ())
proc s_addr_lit(k: int) = (var s = "abc"; fP(addr s[0]); hitZ())
proc s_addr_lit2(k: int) = (var s = "abc"; var t = s; fP(addr t[0]); hitZ())
proc sb_lit(k: int) = (var ss = @[Box(name: "abc")]; fW(ss[0].name[0]); hitZ())
proc sb_addr_lit(k: int) = (var ss = @[Box(name: "abc")]; fP(addr ss[0].name[0]); hitZ())
proc st_lit(k: int) = (var ss = @[("abc", 1)]; fW(ss[0][0][0]); hitZ())
proc r_addr_lit(k: int) = (let r = Rf(s: "abc"); fP(addr r.s[0]); hitZ())
proc r_lit(k: int) = (let r = Rf(s: "abc"); fW(r.s[0]); hitZ())
# `gs` is a carried witness input (K9d-gN): its entry value is free, so the
# unguarded shapes index the empty string the witness chooses and raise
# `IndexDefect` before any write (a trusted, replay-confirmed raise, pinned
# below with its native run). The guarded shapes write only into a non-empty
# `gs`, whose buffer the walk does not know it owns: they decline by name.
proc g_lit(k: int) = (fW(gs[0]); hitZ())
proc g_addr_lit(k: int) = (fP(addr gs[0]); hitZ())
proc g_lit_ne(k: int) =
  if gs.len == 0: return
  fW(gs[0])
  hitZ()
proc g_addr_lit_ne(k: int) =
  if gs.len == 0: return
  fP(addr gs[0])
  hitZ()

# a callee that only reads the var char: native fine, exact
proc fR(c: var char; k: int) = (if c == 'a' and k == 3: symexTarget("hit"))
proc fRd(c: var char; k: int) = (if c == 'z' and k == 3: symexTarget("hit"))
proc rdv(c: char; k: int) = (if c == 'a' and k == 3: symexTarget("hit"))
proc fRR(c: var char; k: int) = rdv(c, k)
proc fCond(c: var char; k: int) = (if k > 5: c = 'z')
proc fAddr(c: var char; k: int) = (let p = addr c; if k > 5: p[] = 'z')
proc fPass(c: var char; k: int) = fW(c)
proc ro1(k: int) = (var s = "abc"; fR(s[0], k))
proc ro1d(k: int) = (var s = "abc"; fRd(s[0], k))
proc ro2(k: int) = (var a = ["abc", "def"]; fR(a[0][0], k))
proc ro2d(k: int) = (var a = ["abc", "def"]; fRd(a[0][0], k))
proc ro3(k: int) = (var s = "abc"; fRR(s[0], k))
proc ro5(k: int) = (var b = Box(name: "abc"); fR(b.name[0], k))
proc ro_then_w(k: int) = (var s = "abc"; fRd(s[0], k); fW(s[1]); hitZ())
proc c1(k: int) = (var s = "abc"; fCond(s[0], k); hitZ())
proc c2(k: int) = (var s = "abc"; fAddr(s[0], k); hitZ())
proc c3(k: int) = (var s = "abc"; fPass(s[0], k); hitZ())

# owned: exact
proc a_own(k: int) = (var a = ["abc", "def"]; a[0].add 'd'; fW(a[0][0]); hitIf(a[0][0]))
proc a_ownd(k: int) = (var a = ["abc", "def"]; a[0].add 'd'; fW(a[0][0]); hitIf(a[1][0]))
proc a_own_dollar(k: int) = (var a = [$k & "bc", "def"]; fW(a[0][0]); hitIf(a[0][0]))
proc a_addr_own(k: int) = (var a = ["abc", "def"]; a[0].add 'd'; fP(addr a[0][0]); hitIf(a[0][0]))
proc a_addr_ownd(k: int) = (var a = ["abc", "def"]; a[0].add 'd'; fP(addr a[0][0]); hitIf(a[1][0]))
proc o_addr_own(k: int) = (var b = Box(name: "abc"); b.name.add 'd'; fP(addr b.name[0]); hitIf(b.name[0]))
proc o_addr_ownd(k: int) = (var b = Box(name: "abc"); b.name.add 'd'; fP(addr b.name[0]); hitIf(b.name[1]))
proc s_addr_own(k: int) = (var s = "abc"; s.add 'd'; fP(addr s[0]); hitIf(s[0]))
proc s_addr_ownd(k: int) = (var s = "abc"; s.add 'd'; fP(addr s[0]); hitIf(s[1]))

# RFC-0016 INT-116: a write into a literal's read-only bytes is the native
# crash. A case that was a decline is now `sxRaised(NilAccessDefect)`, judged
# against the crash-isolated native child (`crashForms`, `runCrashForm`).
crashForms:
  case crashForm()
  of "a_lit": a_lit(3)
  of "a_lit_ix": a_lit_ix(3)
  of "a_lit_other": a_lit_other(3)
  of "a_copy_lit": a_copy_lit(3)
  of "t_lit": t_lit(3)
  of "sb_lit": sb_lit(3)
  of "st_lit": st_lit(3)
  of "r_lit": r_lit(3)
  of "ro_then_w": ro_then_w(3)
  of "c3": c3(3)
  of "g_lit_ne": g_lit_ne(3)
  of "g_addr_lit_ne": g_addr_lit_ne(3)
  of "g_lit_entry": (gs = ""; g_lit(3))
  of "g_addr_lit_entry": (gs = ""; g_addr_lit(3))
  else: discard

template crashes(f: untyped) =
  let cr = pinFind(f, tLabel("hit"))
  checkpoint show(cr.errors)
  check cr.status == sxRaised

suite "SND-STRLIT-B":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 556
    check parseInt(symexWalkerVersion) >= 979   # K9d-gN5b: `gs` is carried
  test "a var char into a literal-backed string of any carrier is the native crash, a global's declines":
    crashes(a_lit)
    crashes(a_lit_ix)
    crashes(a_lit_other)
    crashes(a_copy_lit)
    crashes(t_lit)
    crashes(sb_lit)
    crashes(st_lit)
    crashes(r_lit)
    pinDecline(g_lit_ne, strCell, feUnsupportedOp, needle = why)
  test "an addr of a character of a literal-backed string declines":
    pinDecline(a_addr_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(t_addr_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(o_addr_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(s_addr_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(s_addr_lit2, strCell, feUnsupportedOp, needle = why)
    pinDecline(sb_addr_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(r_addr_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(g_addr_lit_ne, strCell, feUnsupportedOp, needle = why)
  test "a carried global's empty entry value is a trusted, replay-confirmed IndexDefect":
    # k9d-witness: a raise, not a SAT; the carried entry value is read back
    # through entryApply and the global is checked restored.
    block:
      let r = symexFind(g_lit, tLabel("hit"), pinSettingsConst)
      var entry = "unset"
      if r.entryApply.apply != nil:
        r.entryApply.apply()
        entry = gs
        r.entryApply.restore()
      check r.status == sxRaised
      check r.trusted
      check r.soundness.replay == rsConfirmed
      if r.status == sxRaised:
        check r.raisedTypeId.endsWith("IndexDefect")
      check entry == ""
      check gs == "abc"
    block:
      let r = symexFind(g_addr_lit, tLabel("hit"), pinSettingsConst)
      var entry = "unset"
      if r.entryApply.apply != nil:
        r.entryApply.apply()
        entry = gs
        r.entryApply.restore()
      check r.status == sxRaised
      check r.trusted
      check r.soundness.replay == rsConfirmed
      if r.status == sxRaised:
        check r.raisedTypeId.endsWith("IndexDefect")
      check entry == ""
      check gs == "abc"
  test "a callee that only reads the var char is exact; one that writes last is the native crash, one that may write declines":
    check pinFind(ro1, tLabel("hit")).status == sxSat
    check pinFind(ro1d, tLabel("hit")).status == sxUnsat
    check pinFind(ro2, tLabel("hit")).status == sxSat
    check pinFind(ro2d, tLabel("hit")).status == sxUnsat
    check pinFind(ro3, tLabel("hit")).status == sxSat
    check pinFind(ro5, tLabel("hit")).status == sxSat
    crashes(ro_then_w)
    pinDecline(c1, strCell, feUnsupportedOp, needle = why)
    pinDecline(c2, strCell, feUnsupportedOp, needle = why)
    crashes(c3)
  test "an owned string of an array or an object stays exact":
    check pinFind(a_own, tLabel("hit")).status == sxSat
    check pinFind(a_ownd, tLabel("hit")).status == sxUnsat
    check pinFind(a_own_dollar, tLabel("hit")).status == sxSat
    check pinFind(a_addr_own, tLabel("hit")).status == sxSat
    check pinFind(a_addr_ownd, tLabel("hit")).status == sxUnsat
    check pinFind(o_addr_own, tLabel("hit")).status == sxSat
    check pinFind(o_addr_ownd, tLabel("hit")).status == sxUnsat
    check pinFind(s_addr_own, tLabel("hit")).status == sxSat
    check pinFind(s_addr_ownd, tLabel("hit")).status == sxUnsat

suite "strlit_view_b: native crash":
  test "each literal write dies natively with SIGSEGV":
    for f in ["a_lit", "a_lit_ix", "a_lit_other", "a_copy_lit", "t_lit", "sb_lit", "st_lit", "r_lit", "ro_then_w", "c3", "g_lit_ne", "g_addr_lit_ne"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
  test "a carried global at its empty entry value dies natively with IndexDefect":
    for f in ["g_lit_entry", "g_addr_lit_entry"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceDefect)
      check "IndexDefect" in c.output
