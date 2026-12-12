## RFC-0016 SND-STRLIT-C. The precision remainder of SND-17b: a `var char`
## actual `s[i]` (or `addr s[i]`) of a string held in a `seq[string]` element
## or a tuple field, and a read-only callee that hands the formal on or takes
## it as a `ptr char`. Natively (c and cpp, ORC) a write through the char
## into a string still on a literal's read-only buffer is a SIGSEGV (rc 139):
## a copy of a literal, a seq element from `@["abc"]` or `add "abc"`, a ref
## field, a tuple field, a module-level string. An owned string (`$k`, `& ""`,
## after `add`, `setLen`, `newString`, or a write through `[]=`) is fine.
## The walk decided the owned shapes by declining ("may be a literal's"); now
## it keeps whose memory each string is, per carrier, and decides them.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

let strCell = cellKey(axTypeClass, "string")
const why = "may be a literal's"

proc fW(c: var char) = c = 'z'
proc fP(p: ptr char) = p[] = 'z'
template hitZ() = (if k == 3: symexTarget("hit"))
template hitIf(c: char) = (if k == 3 and c == 'z': symexTarget("hit"))

# a seq of strings
proc sq_dollar(k: int) = (var ss = @[$k & "bc"]; fW(ss[0][0]); hitIf(ss[0][0]))
proc sq_dollar_d(k: int) = (var ss = @[$k & "bc", $k & "de"]; fW(ss[1][0]); hitIf(ss[0][0]))
proc sq_add(k: int) = (var ss: seq[string]; ss.add $k & "bc"; fW(ss[0][0]); hitIf(ss[0][0]))
proc sq_add2(k: int) = (var ss: seq[string]; ss.add $k & "bc"; ss.add $k & "de"; fW(ss[1][0]); hitIf(ss[1][0]))
proc sq_add2_d(k: int) = (var ss: seq[string]; ss.add $k & "bc"; ss.add $k & "de"; fW(ss[1][0]); hitIf(ss[0][0]))
proc sq_set(k: int) = (var ss = newSeq[string](1); ss[0] = $k & "bc"; fW(ss[0][0]); hitIf(ss[0][0]))
proc sq_set_ix(k: int) = (var ss = newSeq[string](2); ss[k and 1] = $k & "bc"; ss[1 - (k and 1)] = $k & "de"; fW(ss[0][0]); hitIf(ss[0][0]))
proc sq_addr(k: int) = (var ss: seq[string]; ss.add $k & "bc"; fP(addr ss[0][0]); hitIf(ss[0][0]))
proc sq_cw(k: int) = (var ss = newSeq[string](1); ss[0] = $k & "bc"; var t = ss; fW(t[0][0]); hitIf(t[0][0]))
proc sq_cw_src(k: int) = (var ss = newSeq[string](1); ss[0] = $k & "bc"; var t = ss; fW(t[0][0]); hitIf(ss[0][0]))
# not owned: a literal element
proc sq_lit(k: int) = (var ss = @["abc"]; fW(ss[0][0]); hitZ())
proc sq_addlit(k: int) = (var ss: seq[string]; ss.add "abc"; fW(ss[0][0]); hitZ())
proc sq_mixed(k: int) = (var ss: seq[string]; ss.add $k & "bc"; ss.add "abc"; fW(ss[0][0]); hitZ())   # SND-17d: exact (element 0 is owned)
proc sq_setlit(k: int) = (var ss = newSeq[string](1); ss[0] = "abc"; fW(ss[0][0]); hitZ())
proc sq_addr_lit(k: int) = (var ss = @["abc"]; fP(addr ss[0][0]); hitZ())
proc sq_cw_lit(k: int) = (var ss = @["abc"]; var t = ss; t[0][0] = 'x'; fW(ss[0][0]); hitZ())
proc sq_branch(k: int) = (var ss: seq[string]; (if k > 2: ss.add $k & "bc" else: ss.add "abc"); fW(ss[0][0]); (if k == 1: symexTarget("hit")))

# SND-STRLIT-D: a literal first, then overwritten, and a ref's string are exact
proc sq_lit_then_set(k: int) = (var ss = @["abc"]; ss[0] = $k & "bc"; fW(ss[0][0]); hitZ())
type Rf = ref object
  s: string
proc rf_own(k: int) = (let r = Rf(s: $k & "bc"); fW(r.s[0]); hitZ())

# a tuple
proc tp_own(k: int) = (var t = ($k & "bc", 1); fW(t[0][0]); hitIf(t[0][0]))
proc tp_set(k: int) = (var t = ("abc", 1); t[0] = $k & "bc"; fW(t[0][0]); hitIf(t[0][0]))
proc tp_addr(k: int) = (var t = ($k & "bc", 1); fP(addr t[0][0]); hitIf(t[0][0]))
proc tp_named(k: int) = (var t = (name: $k & "bc", n: 1); fW(t.name[0]); hitIf(t.name[0]))
proc tp_lit(k: int) = (var t = ("abc", 1); fW(t[0][0]); hitZ())
proc tp_setlit(k: int) = (var t = ($k & "bc", 1); t[0] = "abc"; fW(t[0][0]); hitZ())

# RFC-0016 INT-116: a write into a literal's read-only bytes is the native
# crash. A case that was a decline is now `sxRaised(NilAccessDefect)`, judged
# against the crash-isolated native child (`crashForms`, `runCrashForm`).
proc t6(k: int)
proc q6(k: int)
proc t4(k: int)
crashForms:
  case crashForm()
  of "t4": t4(3)
  of "sq_lit": sq_lit(3)
  of "sq_addlit": sq_addlit(3)
  of "sq_setlit": sq_setlit(3)
  of "sq_cw_lit": sq_cw_lit(3)
  of "sq_branch": sq_branch(1)
  of "tp_lit": tp_lit(3)
  of "tp_setlit": tp_setlit(3)
  of "t6": t6(3)
  of "q6": q6(3)
  else: discard

template crashes(f: untyped) =
  let cr = pinFind(f, tLabel("hit"))
  checkpoint show(cr.errors)
  check cr.status == sxRaised

suite "SND-STRLIT-C":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 557
  test "an owned seq of strings is exact":
    check pinFind(sq_dollar, tLabel("hit")).status == sxSat
    check pinFind(sq_dollar_d, tLabel("hit")).status == sxUnsat
    check pinFind(sq_add, tLabel("hit")).status == sxSat
    check pinFind(sq_add2, tLabel("hit")).status == sxSat
    check pinFind(sq_add2_d, tLabel("hit")).status == sxUnsat
    check pinFind(sq_set, tLabel("hit")).status == sxSat
    check pinFind(sq_set_ix, tLabel("hit")).status == sxSat
    check pinFind(sq_addr, tLabel("hit")).status == sxSat
    check pinFind(sq_cw, tLabel("hit")).status == sxSat
    check pinFind(sq_cw_src, tLabel("hit")).status == sxUnsat
    # SND-STRLIT-D: element 0 owns its memory, the literal one is element 1
    check pinFind(sq_mixed, tLabel("hit")).status == sxSat
  test "a seq of strings with a literal element is the native crash, an addr of one declines":
    crashes(sq_lit)
    crashes(sq_addlit)
    crashes(sq_setlit)
    pinDecline(sq_addr_lit, strCell, feUnsupportedOp, needle = why)
    crashes(sq_cw_lit)
    crashes(sq_branch)
  test "a seq overwritten, a ref's string: exact since SND-17d":
    check pinFind(sq_lit_then_set, tLabel("hit")).status == sxSat
    check pinFind(rf_own, tLabel("hit")).status == sxSat
  test "an owned tuple string is exact":
    check pinFind(tp_own, tLabel("hit")).status == sxSat
    check pinFind(tp_set, tLabel("hit")).status == sxSat
    check pinFind(tp_addr, tLabel("hit")).status == sxSat
    check pinFind(tp_named, tLabel("hit")).status == sxSat
  test "a literal tuple string is the native crash":
    crashes(tp_lit)
    crashes(tp_setlit)

# a read-only callee handing the formal on, or a `ptr char` formal
proc fR(c: var char; k: int) = (if c == 'a' and k == 3: symexTarget("hit"))
proc fRd(c: var char; k: int) = (if c == 'z' and k == 3: symexTarget("hit"))
proc fRT(c: var char; k: int) = fR(c, k)
proc fRT2(c: var char; k: int) = fRT(c, k)
proc fRTd(c: var char; k: int) = fRd(c, k)
proc fRTw(c: var char; k: int) = (fR(c, k); fW(c))
proc fRTm(c: var char; k: int) = (if k > 5: fW(c) else: fRT(c, k))
proc fRec(c: var char; k: int) = (if k > 100: fRec(c, k - 1) else: fR(c, k))
proc fMb(c: var char; k: int)
proc fMa(c: var char; k: int) = (if k > 100: fMb(c, k - 1) else: fR(c, k))
proc fMb(c: var char; k: int) = fMa(c, k)
proc pR(p: ptr char; k: int) = (if p[] == 'a' and k == 3: symexTarget("hit"))
proc pRd(p: ptr char; k: int) = (if p[] == 'z' and k == 3: symexTarget("hit"))
proc pRT(p: ptr char; k: int) = pR(p, k)
proc pRTw(p: ptr char; k: int) = (pR(p, k); fP(p))
proc pWr(p: ptr char; k: int) = (if k > 5: p[] = 'z')
proc pEsc(p: ptr char; k: int) = (let q = p; if k > 5: q[] = 'z')
proc t1(k: int) = (var s = "abc"; fRT(s[0], k))
proc t1d(k: int) = (var s = "abc"; fRTd(s[0], k))
proc t2(k: int) = (var s = "abc"; fRT2(s[0], k))
proc t3(k: int) = (var s = "abc"; fRTm(s[0], k); hitZ())
proc t4(k: int) = (var s = "abc"; fRTw(s[0], k); hitZ())
proc t5(k: int) = (var a = ["abc", "def"]; fRT(a[0][0], k))
proc t6(k: int) = (var s = "abc"; fRTd(s[0], k); fW(s[1]); hitZ())
proc t7(k: int) = (var s = "abc"; fRec(s[0], k))
proc t8(k: int) = (var s = "abc"; fMa(s[0], k))
proc q1(k: int) = (var s = "abc"; pR(addr s[0], k))
proc q1d(k: int) = (var s = "abc"; pRd(addr s[0], k))
proc q2(k: int) = (var s = "abc"; pRT(addr s[0], k))
proc q3(k: int) = (var s = "abc"; pRTw(addr s[0], k); hitZ())
proc q4(k: int) = (var s = "abc"; pWr(addr s[0], k); hitZ())
proc q5(k: int) = (var s = "abc"; pEsc(addr s[0], k); hitZ())
proc q6(k: int) = (var s = "abc"; pRd(addr s[0], k); fW(s[1]); hitZ())
proc q7(k: int) = (var a = ["abc", "def"]; pR(addr a[0][0], k))
proc q8(k: int) = (var b = (name: "abc", n: 1); pR(addr b.name[0], k))

# a `func` callee is a routine like a `proc` (static audit gates A: the
# read-only analysis once gated on a proc-only symbol kind)
func gRd(c: var char): bool = c == 'a'
func gRdz(c: var char): bool = c == 'z'
func gWr(c: var char): bool = (c = 'z'; true)
proc g1(k: int) = (var s = "abc"; if gRd(s[0]) and k == 3: symexTarget("hit"))
proc g1d(k: int) = (var s = "abc"; if gRdz(s[0]) and k == 3: symexTarget("hit"))
proc g2(k: int) = (var s = "abc"; discard gWr(s[0]); hitZ())

suite "SND-STRLIT-C readonly":
  test "a read-only callee that hands the formal on is exact":
    check pinFind(t1, tLabel("hit")).status == sxSat
    check pinFind(t1d, tLabel("hit")).status == sxUnsat
    check pinFind(t2, tLabel("hit")).status == sxSat
    check pinFind(t5, tLabel("hit")).status == sxSat
    check pinFind(t7, tLabel("hit")).status == sxSat
    check pinFind(t8, tLabel("hit")).status == sxSat
  test "t3":
    pinDecline(t3, strCell, feUnsupportedOp, needle = why)
  test "t4: a callee that hands the formal on and writes last is the native crash":
    # the label is reached (k == 3, in `fR`) before the write, and the
    # process then dies natively: the label is a sxSat whose witness is
    # unsafe (RFC-0016 INT-136), the crash itself a sxRaised
    check pinFind(t4, tNilAccess()).status == sxRaised
    let r = pinFind(t4, tLabel("hit"))
    check r.status == sxSat
    check r.soundness.witnessUnsafe
  test "t6: a write after a read-only callee, into a literal, is the native crash":
    crashes(t6)
  test "a ptr char formal that only reads is exact":
    check pinFind(q1, tLabel("hit")).status == sxSat
    check pinFind(q1d, tLabel("hit")).status == sxUnsat
    check pinFind(q2, tLabel("hit")).status == sxSat
    check pinFind(q7, tLabel("hit")).status == sxSat
    check pinFind(q8, tLabel("hit")).status == sxSat
  test "q3":
    pinDecline(q3, strCell, feUnsupportedOp, needle = why)
  test "q4":
    pinDecline(q4, strCell, feUnsupportedOp, needle = why)
  test "q5":
    # the pointer escapes into a `let`: the existing heap decline, not ours
    pinDecline(q5, strCell, heUnsafeCast)
  test "q6: a write after a read-only ptr callee, into a literal, is the native crash":
    crashes(q6)
  test "a read-only func callee is exact, a writing one declines":
    check parseInt(symexWalkerVersion) >= 666
    check pinFind(g1, tLabel("hit")).status == sxSat
    check pinFind(g1d, tLabel("hit")).status == sxUnsat
    pinDecline(g2, strCell, feUnsupportedOp, needle = why)

suite "strlit_view_c: native crash":
  test "each literal write dies natively with SIGSEGV":
    for f in ["t4", "sq_lit", "sq_addlit", "sq_setlit", "sq_cw_lit", "sq_branch", "tp_lit", "tp_setlit", "t6", "q6"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
