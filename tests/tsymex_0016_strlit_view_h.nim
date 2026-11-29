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
  test "a literal declines":
    pinDecline(lit_read, strCell, feUnsupportedOp, needle = why)
    pinDecline(lit_t3, strCell, feUnsupportedOp, needle = why)
    pinDecline(lit_ar, strCell, feUnsupportedOp, needle = why)
    pinDecline(lit_over, strCell, feUnsupportedOp, needle = why)
    pinDecline(lit_sym, strCell, feUnsupportedOp, needle = why)
