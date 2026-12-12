## RFC-0016 SND-STRLIT-H (SND-17h). An owned string of a seq element, then a
## literal stored to another string of the same element. Natively (c and cpp,
## ORC) a write through a `var char` actual into a string still on a
## literal's read-only buffer is a SIGSEGV (rc 139); an owned string is fine.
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

type
  B = object
    a: string
    b: string
  T3 = object
    a: string
    b: string
    c: string
    n: int

# owned first, then a literal to the sibling (SND-17h)
proc o_lit(k: int) = (var ss = newSeq[B](1); ss[0].a = $k & "x"; ss[0].b = "lit"; fW(ss[0].a[0]); hitIf(ss[0].a[0]))
proc o_lit_b(k: int) = (var ss = newSeq[B](1); ss[0].b = $k & "x"; ss[0].a = "lit"; fW(ss[0].b[0]); hitIf(ss[0].b[0]))
proc o_lit_addr(k: int) = (var ss = newSeq[B](1); ss[0].a = $k & "x"; ss[0].b = "lit"; fP(addr ss[0].a[0]); hitIf(ss[0].a[0]))
# the reverse order
proc l_own(k: int) = (var ss = newSeq[B](1); ss[0].b = "lit"; ss[0].a = $k & "x"; fW(ss[0].a[0]); hitIf(ss[0].a[0]))
# three or more fields
proc t3_a(k: int) = (var ss = newSeq[T3](1); ss[0].a = $k & "x"; ss[0].b = "lit"; ss[0].c = "lit2"; fW(ss[0].a[0]); hitIf(ss[0].a[0]))
proc t3_mid(k: int) = (var ss = newSeq[T3](1); ss[0].b = $k & "x"; ss[0].a = "lit"; ss[0].c = "lit2"; fW(ss[0].b[0]); hitIf(ss[0].b[0]))
proc t3_two(k: int) = (var ss = newSeq[T3](1); ss[0].a = $k & "x"; ss[0].b = "lit"; ss[0].c = $k & "y"; fW(ss[0].c[0]); hitIf(ss[0].c[0]))
proc t3_two_a(k: int) = (var ss = newSeq[T3](1); ss[0].a = $k & "x"; ss[0].b = "lit"; ss[0].c = $k & "y"; fW(ss[0].a[0]); hitIf(ss[0].a[0]))
# an array element of a seq
proc ar_own(k: int) = (var ss = newSeq[array[4, string]](1); ss[0][1] = $k & "x"; ss[0][2] = "lit"; fW(ss[0][1][0]); hitIf(ss[0][1][0]))
proc ar_own_3(k: int) = (var ss = newSeq[array[4, string]](1); ss[0][3] = $k & "x"; ss[0][0] = "lit"; ss[0][1] = $k & "y"; fW(ss[0][3][0]); hitIf(ss[0][3][0]))
# a tuple element
proc tu_own(k: int) = (var ss = newSeq[(string, string)](1); ss[0][0] = $k & "x"; ss[0][1] = "lit"; fW(ss[0][0][0]); hitIf(ss[0][0][0]))
# symbolic indices
proc s_idx(k: int) = (var ss = newSeq[B](2); let i = k and 1; ss[i].a = $k & "x"; ss[i].b = "lit"; fW(ss[i].a[0]); hitIf(ss[i].a[0]))
proc s_other(k: int) = (var ss = newSeq[B](2); ss[0].a = $k & "x"; ss[1].b = "lit"; fW(ss[0].a[0]); hitIf(ss[0].a[0]))
proc s_two(k: int) = (var ss = newSeq[B](2); let i = k and 1; ss[0].a = $k & "x"; ss[i].b = "lit"; fW(ss[0].a[0]); hitIf(ss[0].a[0]))
# literals decline
proc lit_read(k: int) = (var ss = newSeq[B](1); ss[0].a = $k & "x"; ss[0].b = "lit"; fW(ss[0].b[0]); hitZ())
proc lit_t3(k: int) = (var ss = newSeq[T3](1); ss[0].a = $k & "x"; ss[0].b = "lit"; ss[0].c = "lit2"; fW(ss[0].c[0]); hitZ())
proc lit_ar(k: int) = (var ss = newSeq[array[4, string]](1); ss[0][1] = $k & "x"; ss[0][2] = "lit"; fW(ss[0][2][0]); hitZ())
proc lit_over(k: int) = (var ss = newSeq[B](1); ss[0].a = "lit"; ss[0].a = $k & "x"; ss[0].b = "lit"; fW(ss[0].b[0]); hitZ())
proc lit_sym(k: int) = (var ss = newSeq[B](2); let i = k and 1; ss[0].a = $k & "x"; ss[i].a = "lit"; fW(ss[0].a[0]); hitZ())

# RFC-0016 INT-116: a write into a literal's read-only bytes is the native
# crash. A case that was a decline is now `sxRaised(NilAccessDefect)`, judged
# against the crash-isolated native child (`crashForms`, `runCrashForm`).
crashForms:
  case crashForm()
  of "lit_sym": lit_sym(2)
  of "lit_read": lit_read(3)
  of "lit_t3": lit_t3(3)
  of "lit_ar": lit_ar(3)
  of "lit_over": lit_over(3)
  else: discard

template crashes(f: untyped) =
  let cr = pinFind(f, tLabel("hit"))
  checkpoint show(cr.errors)
  check cr.status == sxRaised

suite "SND-STRLIT-H a literal stored beside an owned string of a seq element":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 565
  test "an owned string is exact":
    check pinFind(o_lit, tLabel("hit")).status == sxSat
    check pinFind(o_lit_b, tLabel("hit")).status == sxSat
    check pinFind(o_lit_addr, tLabel("hit")).status == sxSat
    check pinFind(l_own, tLabel("hit")).status == sxSat
    check pinFind(t3_a, tLabel("hit")).status == sxSat
    check pinFind(t3_mid, tLabel("hit")).status == sxSat
    check pinFind(t3_two, tLabel("hit")).status == sxSat
    check pinFind(t3_two_a, tLabel("hit")).status == sxSat
    check pinFind(ar_own, tLabel("hit")).status == sxSat
    check pinFind(ar_own_3, tLabel("hit")).status == sxSat
    check pinFind(tu_own, tLabel("hit")).status == sxSat
    check pinFind(s_idx, tLabel("hit")).status == sxSat
    check pinFind(s_other, tLabel("hit")).status == sxSat
    check pinFind(s_two, tLabel("hit")).status == sxSat
  test "a literal is the native crash; a literal on one path only is exact on the other and the crash on its own":
    crashes(lit_read)
    crashes(lit_t3)
    crashes(lit_ar)
    crashes(lit_over)
    check pinFind(lit_sym, tLabel("hit")).status == sxSat
    check pinFind(lit_sym, tNilAccess()).status == sxRaised

suite "strlit_view_h: native crash":
  test "each literal write dies natively with SIGSEGV":
    for f in ["lit_sym", "lit_read", "lit_t3", "lit_ar", "lit_over"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
