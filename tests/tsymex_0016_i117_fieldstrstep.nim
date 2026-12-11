## RFC-0016 INT-117 (walker 886, placeholder) -- `inc` / `dec` / `swap` of a
## character of a string held in an object field (`inc(o.f[i])`) or in a seq
## element (`inc(q[k][i])`). `readWriteTarget` takes the shape; the step is
## INT-112's: made only on a string the walk knows owns its memory
## (`iekStrOwned`, which reads the field's ownership (`Path.strOwn`) or the
## element's (`seqOwn`)); a literal-backed string is the native SIGSEGV and
## declines by name, as does a string of unknown provenance.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Obj = object
    f: string
    g: int
  RObj = ref Obj
  Inner = object
    s: string
  Outer = object
    i: Inner

# owned field
proc fInc(n: int) =
  if n != 0: return
  var o = Obj(f: "ab")
  o.f[0] = 'a'
  inc(o.f[n])
  if o.f == "bb": symexTarget("fInc_new")
  if o.f == "ab": symexTarget("fInc_old")
proc fDec(n: int) =
  if n != 0: return
  var o = Obj(f: "bb")
  o.f[1] = 'b'
  dec(o.f[n])
  if o.f == "ab": symexTarget("fDec_new")
  if o.f == "bb": symexTarget("fDec_old")
proc fIncVar(n: int) =
  if n < 0 or n > 1: return
  var o = Obj(f: "ab")
  o.f[0] = 'a'
  inc(o.f[n], 2)
  if o.f[n] == char(ord("ab"[n]) + 2): symexTarget("fIncVar_new")
  if o.f[n] == "ab"[n]: symexTarget("fIncVar_old")
proc fIncOob(n: int) =
  if n < 0 or n > 2: return
  var o = Obj(f: "ab")
  o.f[0] = 'a'
  inc(o.f[n])
  symexTarget("fIncOob_ok")
proc fIncOvf(n: int) =
  if n < 0 or n > 3: return
  var o = Obj(f: "x")
  o.f[0] = char(255 - n)
  inc(o.f[0], 2)
  symexTarget("fIncOvf_ok")
proc fIncOther(n: int) =
  ## only the stepped field changes
  if n != 0: return
  var o = Obj(f: "ab", g: 7)
  o.f[0] = 'a'
  inc(o.f[1])
  if o.f == "ac" and o.g == 7: symexTarget("fIncOther_new")
  if o.f == "ab" or o.g != 7: symexTarget("fIncOther_old")
proc fSwap(n: int) =
  if n != 0: return
  var o = Obj(f: "ab")
  swap(o.f[0], o.f[1])
  if o.f == "ba": symexTarget("fSwap_new")
  if o.f == "ab": symexTarget("fSwap_old")
proc rIncOwn(n: int) =
  ## a field of a ref object
  if n != 0: return
  let o = RObj(f: "ab")
  o.f[0] = 'a'
  inc(o.f[n])
  if o.f == "bb": symexTarget("rIncOwn_new")
  if o.f == "ab": symexTarget("rIncOwn_old")
proc nIncOwn(n: int) =
  ## a nested field
  if n != 0: return
  var o = Outer(i: Inner(s: "ab"))
  o.i.s[0] = 'a'
  inc(o.i.s[n])
  if o.i.s == "bb": symexTarget("nIncOwn_new")
  if o.i.s == "ab": symexTarget("nIncOwn_old")
# literal-backed field: the native SIGSEGV
proc fIncLit(n: int) =
  if n != 0: return
  var o = Obj(f: "ab")
  inc(o.f[n])
  symexTarget("fIncLit_ok")
proc fDecLit(n: int) =
  if n != 0: return
  var o = Obj(f: "ab")
  dec(o.f[n])
  symexTarget("fDecLit_ok")
proc fIncLitAssigned(n: int) =
  if n != 0: return
  var o: Obj
  o.f = "ab"
  inc(o.f[n])
  symexTarget("fIncLitAssigned_ok")
proc rIncLit(n: int) =
  if n != 0: return
  let o = RObj(f: "ab")
  inc(o.f[n])
  symexTarget("rIncLit_ok")
proc fIncAgain(n: int) =
  ## a literal assigned over an owned field is a literal's again
  if n != 0: return
  var o = Obj(f: "ab")
  o.f[0] = 'a'
  o.f = "cd"
  inc(o.f[n])
  symexTarget("fIncAgain_ok")
proc fIncCopy(n: int) =
  ## a field copied from a literal shares its bytes
  if n != 0: return
  var o = Obj(f: "ab")
  var p = o
  p.f[0] = 'x'
  inc(o.f[n])
  symexTarget("fIncCopy_ok")
# unknown provenance: a parameter's field
proc fIncParam(o: Obj) =
  var p = o
  if p.f.len == 0 or p.f[0] == '\255': return
  inc(p.f[0])
  symexTarget("fIncParam_ok")
# seq element
proc qInc(n: int) =
  if n != 0: return
  var q = @["ab", "cd"]
  q[1][0] = 'c'
  inc(q[1][n])
  if q[1] == "dd": symexTarget("qInc_new")
  if q[1] == "cd": symexTarget("qInc_old")
proc qDec(n: int) =
  if n != 0: return
  var q = @["ab", "cd"]
  q[0][1] = 'b'
  dec(q[0][1])
  if q[0] == "aa": symexTarget("qDec_new")
  if q[0] == "ab": symexTarget("qDec_old")
proc qIncVar(n: int) =
  if n < 0 or n > 1: return
  var q = @["ab", "cd"]
  q[0][0] = 'a'
  inc(q[0][n])
  if q[0][n] == char(ord("ab"[n]) + 1): symexTarget("qIncVar_new")
  if q[0][n] == "ab"[n]: symexTarget("qIncVar_old")
proc qIncOther(n: int) =
  ## the sibling element is untouched
  if n != 0: return
  var q = @["ab", "cd"]
  q[0][0] = 'a'
  inc(q[0][1])
  if q[0] == "ac" and q[1] == "cd": symexTarget("qIncOther_new")
  if q[0] == "ab" or q[1] != "cd": symexTarget("qIncOther_old")
proc qIncOob(n: int) =
  if n < 0 or n > 2: return
  var q = @["ab"]
  q[0][0] = 'a'
  inc(q[0][n])
  symexTarget("qIncOob_ok")
proc qIncKOob(k: int) =
  if k < 0 or k > 2: return
  var q = @["ab", "cd"]
  q[0][0] = 'a'
  inc(q[k][0])
  symexTarget("qIncKOob_ok")
# INT-126: a SYMBOLIC seq element index
proc qIncSymIdx(k: int) =
  if k < 0 or k > 1: return
  var q = @["ab", "cd"]
  q[k][0] = q[k][0]
  let old = q[k][0]
  inc(q[k][0])
  if q[k][0] == char(ord(old) + 1): symexTarget("qIncSymIdx_new")
  if q[k][0] == old: symexTarget("qIncSymIdx_old")
# INT-126 siblings: a char stored over a char read from a stepped string, and a
# seq of objects' string field at a symbolic element index
proc qStackSym(k: int) =
  if k < 0 or k > 1: return
  var q = @["ab", "cd"]
  q[k][0] = 'z'
  q[k][0] = char(ord(q[k][0]) + 1)
  if q[k][0] == '{': symexTarget("qStackSym_new")
  if q[k][0] == 'z': symexTarget("qStackSym_old")
proc oSeqSymIdx(k: int) =
  if k < 0 or k > 1: return
  var o = @[Obj(f: "ab"), Obj(f: "cd")]
  o[k].f[0] = o[k].f[0]
  let old = o[k].f[0]
  inc(o[k].f[0])
  if o[k].f[0] == char(ord(old) + 1): symexTarget("oSeqSymIdx_new")
  if o[k].f[0] == old: symexTarget("oSeqSymIdx_old")
proc qSwap(n: int) =
  if n != 0: return
  var q = @["ab", "cd"]
  swap(q[1][0], q[1][1])
  if q[1] == "dc": symexTarget("qSwap_new")
  if q[1] == "cd": symexTarget("qSwap_old")
# literal-backed seq element
proc qIncLit(n: int) =
  if n != 0: return
  var q = @["ab", "cd"]
  inc(q[0][n])
  symexTarget("qIncLit_ok")
proc qDecLit(n: int) =
  if n != 0: return
  var q = @["ab", "cd"]
  dec(q[1][n])
  symexTarget("qDecLit_ok")
proc qIncSibling(n: int) =
  ## element 0 was stored to; element 1 is still a literal's
  if n != 0: return
  var q = @["ab", "cd"]
  q[0][0] = 'a'
  inc(q[1][n])
  symexTarget("qIncSibling_ok")
proc qIncStoredLit(n: int) =
  ## an owned element replaced by a literal
  if n != 0: return
  var q = @["ab", "cd"]
  q[0][0] = 'a'
  q[0] = "zz"
  inc(q[0][n])
  symexTarget("qIncStoredLit_ok")
proc qIncParam(q: seq[string]) =
  ## unknown provenance
  var p = q
  if p.len == 0 or p[0].len == 0 or p[0][0] == '\255': return
  inc(p[0][0])
  symexTarget("qIncParam_ok")
crashForms:
  case crashForm()
  of "field_inc": fIncLit(0)
  of "field_dec": fDecLit(0)
  of "field_assigned": fIncLitAssigned(0)
  of "ref_inc": rIncLit(0)
  of "field_again": fIncAgain(0)
  of "field_copy": fIncCopy(0)
  of "seq_inc": qIncLit(0)
  of "seq_dec": qDecLit(0)
  of "seq_sibling": qIncSibling(0)
  of "seq_stored_lit": qIncStoredLit(0)
  else: discard

suite "INT-117: a character of a string in a field or a seq element":
  let k = cellKey(faGeneric, "int117_fieldstrstep")
  test "walker 886 or later":
    check parseInt(symexWalkerVersion) >= 774
  test "a field that owns its memory is stepped exactly":
    check pinExact(fInc, k, tLabel("fInc_new")).status == sxSat
    check pinExact(fInc, k, tLabel("fInc_old")).status == sxUnsat
    check pinExact(fDec, k, tLabel("fDec_new")).status == sxSat
    check pinExact(fDec, k, tLabel("fDec_old")).status == sxUnsat
    check pinExact(fIncVar, k, tLabel("fIncVar_new")).status == sxSat
    check pinExact(fIncVar, k, tLabel("fIncVar_old")).status == sxUnsat
    check pinExact(fIncOther, k, tLabel("fIncOther_new")).status == sxSat
    check pinExact(fIncOther, k, tLabel("fIncOther_old")).status == sxUnsat
    check pinExact(fSwap, k, tLabel("fSwap_new")).status == sxSat
    check pinExact(fSwap, k, tLabel("fSwap_old")).status == sxUnsat
  test "a ref object's field and a nested field":
    check pinExact(rIncOwn, k, tLabel("rIncOwn_new")).status == sxSat
    check pinExact(rIncOwn, k, tLabel("rIncOwn_old")).status == sxUnsat
    check pinExact(nIncOwn, k, tLabel("nIncOwn_new")).status == sxSat
    check pinExact(nIncOwn, k, tLabel("nIncOwn_old")).status == sxUnsat
  test "the index is checked and the step's overflow is the defect":
    check pinExact(fIncOob, k, tLabel("fIncOob_ok")).status == sxSat
    check pinExact(fIncOvf, k, tLabel("fIncOvf_ok")).status == sxSat
  test "a seq element that owns its memory is stepped exactly":
    check pinExact(qInc, k, tLabel("qInc_new")).status == sxSat
    check pinExact(qInc, k, tLabel("qInc_old")).status == sxUnsat
    check pinExact(qDec, k, tLabel("qDec_new")).status == sxSat
    check pinExact(qDec, k, tLabel("qDec_old")).status == sxUnsat
    check pinExact(qIncVar, k, tLabel("qIncVar_new")).status == sxSat
    check pinExact(qIncVar, k, tLabel("qIncVar_old")).status == sxUnsat
    check pinExact(qIncOther, k, tLabel("qIncOther_new")).status == sxSat
    check pinExact(qIncOther, k, tLabel("qIncOther_old")).status == sxUnsat
    check pinExact(qSwap, k, tLabel("qSwap_new")).status == sxSat
    check pinExact(qSwap, k, tLabel("qSwap_old")).status == sxUnsat
  test "the seq's indices are checked":
    check pinExact(qIncOob, k, tLabel("qIncOob_ok")).status == sxSat
    check pinExact(qIncKOob, k, tLabel("qIncKOob_ok")).status == sxSat
  test "INT-126: a symbolic seq element index is stepped exactly":
    check pinExact(qIncSymIdx, k, tLabel("qIncSymIdx_new")).status == sxSat
    check pinExact(qIncSymIdx, k, tLabel("qIncSymIdx_old")).status == sxUnsat
    check pinExact(qStackSym, k, tLabel("qStackSym_new")).status == sxSat
    check pinExact(qStackSym, k, tLabel("qStackSym_old")).status == sxUnsat
    check pinExact(oSeqSymIdx, k, tLabel("oSeqSymIdx_new")).status == sxSat
    check pinExact(oSeqSymIdx, k, tLabel("oSeqSymIdx_old")).status == sxUnsat
  test "a literal-backed field is the native SIGSEGV: declined":
    pinDecline(fIncLit, k, feUnsupportedOp, tLabel("fIncLit_ok"),
               needle = "literal's")
    pinDecline(fDecLit, k, feUnsupportedOp, tLabel("fDecLit_ok"),
               needle = "literal's")
    pinDecline(fIncLitAssigned, k, feUnsupportedOp,
               tLabel("fIncLitAssigned_ok"), needle = "literal's")
    pinDecline(rIncLit, k, feUnsupportedOp, tLabel("rIncLit_ok"),
               needle = "literal's")
    pinDecline(fIncAgain, k, feUnsupportedOp, tLabel("fIncAgain_ok"),
               needle = "literal's")
    pinDecline(fIncCopy, k, feUnsupportedOp, tLabel("fIncCopy_ok"),
               needle = "literal's")
  test "a literal-backed seq element is declined, an owned sibling is not":
    pinDecline(qIncLit, k, feUnsupportedOp, tLabel("qIncLit_ok"),
               needle = "literal's")
    pinDecline(qDecLit, k, feUnsupportedOp, tLabel("qDecLit_ok"),
               needle = "literal's")
    pinDecline(qIncSibling, k, feUnsupportedOp, tLabel("qIncSibling_ok"),
               needle = "literal's")
    pinDecline(qIncStoredLit, k, feUnsupportedOp,
               tLabel("qIncStoredLit_ok"), needle = "literal's")
  test "unknown provenance declines by name":
    pinDecline(fIncParam, k, feUnsupportedOp, tLabel("fIncParam_ok"),
               needle = "literal's")
    pinDecline(qIncParam, k, feUnsupportedOp, tLabel("qIncParam_ok"),
               needle = "literal's")
  test "the declined shapes are native crashes":
    for f in ["field_inc", "field_dec", "field_assigned", "ref_inc",
              "field_again", "field_copy", "seq_inc", "seq_dec",
              "seq_sibling", "seq_stored_lit"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
