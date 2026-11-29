## RFC-0016 SND-STRLIT-F (SND-17f). Whose memory a string is when it is an
## element of an `array[N, string]`: a local array, an array field of an
## object, an array element of a seq, and `addr a[i][j]`. Natively (c and
## cpp, ORC) a write through a `var char` actual into a string still on a
## literal's read-only buffer is a SIGSEGV (rc 139); an owned string is fine.
## An array copy is a value copy: `var b = a; b[0] = $k` leaves `a[0]` a
## literal.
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

# 1. an array local
proc a_own(k: int) = (var a = [$k & "bc", $k & "x"]; fW(a[0][0]); hitIf(a[0][0]))
proc a_second(k: int) = (var a = [$k & "bc", $k & "x"]; fW(a[1][0]); hitIf(a[1][0]))
proc a_set(k: int) = (var a = ["abc", "def"]; a[0] = $k & "bc"; fW(a[0][0]); hitIf(a[0][0]))
proc a_add(k: int) = (var a = ["abc", "def"]; a[1].add "g"; fW(a[1][0]); hitIf(a[1][0]))
proc a_sym(k: int) = (var a = [$k & "a", $k & "b"]; let i = k and 1; fW(a[i][0]); hitIf(a[i][0]))
proc a_sym_set(k: int) = (var a = ["abc", "def"]; let i = k and 1; a[i] = $k & "bc"; fW(a[i][0]); hitIf(a[i][0]))
proc a_addr(k: int) = (var a = [$k & "bc", "d"]; fP(addr a[0][0]); hitIf(a[0][0]))
proc a_cond(k: int) = (var a = ["abc", "def"]; (if k > 5: a[0] = $k & "bc"); fW(a[0][0]); (if k == 7: symexTarget("hit")))
proc a_cp(k: int) = (var a = [$k & "bc", "d"]; var b = a; fW(b[0][0]); hitIf(b[0][0]))
proc a_cp_set(k: int) = (var a = ["abc", "d"]; var b = a; b[0] = $k & "bc"; fW(b[0][0]); hitIf(b[0][0]))
# literal shapes
proc a_lit(k: int) = (var a = ["abc", "def"]; fW(a[0][0]); hitZ())
proc a_mixed(k: int) = (var a = ["abc", $k & "x"]; fW(a[0][0]); hitZ())
proc a_set_other(k: int) = (var a = ["abc", "def"]; a[0] = $k & "bc"; fW(a[1][0]); hitZ())
proc a_cp_src(k: int) = (var a = ["abc", "d"]; var b = a; b[0] = $k & "bc"; fW(a[0][0]); hitZ())
proc a_sym_lit(k: int) = (var a = ["abc", "def"]; let i = k and 1; fW(a[i][0]); hitZ())
proc a_cond_crash(k: int) = (var a = ["abc", "def"]; (if k > 5: a[0] = $k & "bc"); fW(a[0][0]); hitZ())
proc a_addr_lit(k: int) = (var a = ["abc", "d"]; fP(addr a[0][0]); hitZ())

suite "SND-STRLIT-F array local":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 564
  test "an owned element is exact":
    check pinFind(a_own, tLabel("hit")).status == sxSat
    check pinFind(a_second, tLabel("hit")).status == sxSat
    check pinFind(a_set, tLabel("hit")).status == sxSat
    check pinFind(a_add, tLabel("hit")).status == sxSat
    check pinFind(a_sym, tLabel("hit")).status == sxSat
    check pinFind(a_sym_set, tLabel("hit")).status == sxSat
    check pinFind(a_addr, tLabel("hit")).status == sxSat
    check pinFind(a_cond, tLabel("hit")).status == sxSat
    check pinFind(a_cp, tLabel("hit")).status == sxSat
    check pinFind(a_cp_set, tLabel("hit")).status == sxSat
  test "a literal element declines":
    pinDecline(a_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(a_mixed, strCell, feUnsupportedOp, needle = why)
    pinDecline(a_set_other, strCell, feUnsupportedOp, needle = why)
    pinDecline(a_cp_src, strCell, feUnsupportedOp, needle = why)
    pinDecline(a_sym_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(a_cond_crash, strCell, feUnsupportedOp, needle = why)
    pinDecline(a_addr_lit, strCell, feUnsupportedOp, needle = why)

# 2. an array field of an object, by value and behind a ref
type
  Hold = object
    names: array[2, string]
    n: int
  RHold = ref object
    names: array[2, string]
    n: int
proc h_own(k: int) = (var h = Hold(names: [$k & "bc", $k & "x"], n: 1); fW(h.names[0][0]); hitIf(h.names[0][0]))
proc h_set(k: int) = (var h = Hold(names: ["abc", "def"], n: 1); h.names[1] = $k & "bc"; fW(h.names[1][0]); hitIf(h.names[1][0]))
proc h_addr(k: int) = (var h = Hold(names: [$k & "bc", "d"], n: 1); fP(addr h.names[0][0]); hitIf(h.names[0][0]))
proc h_lit(k: int) = (var h = Hold(names: ["abc", "def"], n: 1); fW(h.names[0][0]); hitZ())
proc h_set_other(k: int) = (var h = Hold(names: ["abc", "def"], n: 1); h.names[0] = $k & "bc"; fW(h.names[1][0]); hitZ())
proc r_own(k: int) = (let h = RHold(names: [$k & "bc", $k & "x"], n: 1); fW(h.names[0][0]); hitIf(h.names[0][0]))
proc r_set(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); h.names[1] = $k & "bc"; fW(h.names[1][0]); hitIf(h.names[1][0]))
proc r_lit(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); fW(h.names[0][0]); hitZ())
proc r_addr(k: int) = (let h = RHold(names: [$k & "bc", "d"], n: 1); fP(addr h.names[0][0]); hitIf(h.names[0][0]))
proc r_sym(k: int) = (let h = RHold(names: [$k & "bc", $k & "x"], n: 1); let i = k and 1; fW(h.names[i][0]); hitIf(h.names[i][0]))
proc r_sym_set(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); let i = k and 1; h.names[i] = $k & "bc"; fW(h.names[i][0]); hitIf(h.names[i][0]))
proc r_alias(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); let q = h; q.names[0] = $k & "bc"; fW(h.names[0][0]); hitIf(h.names[0][0]))
proc r_param(h: RHold, k: int) = (if h != nil: (h.names[0] = $k & "bc"; fW(h.names[0][0]); hitIf(h.names[0][0])))
proc r_cond(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); (if k > 5: h.names[0] = $k & "bc"); fW(h.names[0][0]); (if k == 7: symexTarget("hit")))
proc r_set_other(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); h.names[0] = $k & "bc"; fW(h.names[1][0]); hitZ())
proc r_sym_lit(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); let i = k and 1; fW(h.names[i][0]); hitZ())
proc r_cond_crash(k: int) = (let h = RHold(names: ["abc", "def"], n: 1); (if k > 5: h.names[0] = $k & "bc"); fW(h.names[0][0]); hitZ())
proc r_addr_lit(k: int) = (let h = RHold(names: ["abc", "d"], n: 1); fP(addr h.names[0][0]); hitZ())

suite "SND-STRLIT-F array field":
  test "an owned element of an array field is exact":
    check pinFind(h_own, tLabel("hit")).status == sxSat
    check pinFind(h_set, tLabel("hit")).status == sxSat
    check pinFind(h_addr, tLabel("hit")).status == sxSat
    check pinFind(r_own, tLabel("hit")).status == sxSat
    check pinFind(r_set, tLabel("hit")).status == sxSat
    check pinFind(r_addr, tLabel("hit")).status == sxSat
    check pinFind(r_sym, tLabel("hit")).status == sxSat
    check pinFind(r_sym_set, tLabel("hit")).status == sxSat
    check pinFind(r_alias, tLabel("hit")).status == sxSat
    check pinFind(r_param, tLabel("hit")).status == sxSat
    check pinFind(r_cond, tLabel("hit")).status == sxSat
  test "a literal element declines":
    pinDecline(h_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(h_set_other, strCell, feUnsupportedOp, needle = why)
    pinDecline(r_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(r_set_other, strCell, feUnsupportedOp, needle = why)
    pinDecline(r_sym_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(r_cond_crash, strCell, feUnsupportedOp, needle = why)
    pinDecline(r_addr_lit, strCell, feUnsupportedOp, needle = why)

# 3. an array element of a seq
proc q_own(k: int) = (var ss = @[[$k & "bc", $k & "x"]]; fW(ss[0][0][0]); hitIf(ss[0][0][0]))
proc q_set(k: int) = (var ss = @[["abc", "def"]]; ss[0][1] = $k & "bc"; fW(ss[0][1][0]); hitIf(ss[0][1][0]))
proc q_whole(k: int) = (var ss = @[["abc", "def"]]; ss[0] = [$k & "a", $k & "b"]; fW(ss[0][1][0]); hitIf(ss[0][1][0]))
proc q_add(k: int) = (var ss: seq[array[2, string]]; ss.add [$k & "a", $k & "b"]; fW(ss[0][1][0]); hitIf(ss[0][1][0]))
proc q_addr(k: int) = (var ss = @[[$k & "bc", "d"]]; fP(addr ss[0][0][0]); hitIf(ss[0][0][0]))
proc q_sym(k: int) = (var ss = @[[$k & "a", $k & "b"]]; let i = k and 1; fW(ss[0][i][0]); hitIf(ss[0][i][0]))
proc q_cp(k: int) = (var ss = @[[$k & "a", $k & "b"]]; var t = ss; fW(t[0][1][0]); hitIf(t[0][1][0]))
proc q_set_other(k: int) = (var ss = @[["abc", "def"]]; ss[0][1] = $k & "bc"; fW(ss[0][0][0]); hitZ())
proc q_add_lit(k: int) = (var ss: seq[array[2, string]]; ss.add ["abc", $k & "b"]; fW(ss[0][1][0]); hitIf(ss[0][1][0]))
proc q_add_lit0(k: int) = (var ss: seq[array[2, string]]; ss.add ["abc", $k & "b"]; fW(ss[0][0][0]); hitZ())
proc q_sym_lit(k: int) = (var ss = @[["abc", $k & "b"]]; let i = k and 1; fW(ss[0][i][0]); hitZ())
proc q_lit(k: int) = (var ss = @[["abc", "def"]]; fW(ss[0][0][0]); hitZ())

suite "SND-STRLIT-F array of a seq":
  test "an owned string of an array element":
    check pinFind(q_own, tLabel("hit")).status == sxSat
    check pinFind(q_set, tLabel("hit")).status == sxSat
    check pinFind(q_whole, tLabel("hit")).status == sxSat
    check pinFind(q_add, tLabel("hit")).status == sxSat
    check pinFind(q_addr, tLabel("hit")).status == sxSat
    check pinFind(q_sym, tLabel("hit")).status == sxSat
    check pinFind(q_cp, tLabel("hit")).status == sxSat
    check pinFind(q_add_lit, tLabel("hit")).status == sxSat
  test "a literal declines":
    pinDecline(q_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(q_set_other, strCell, feUnsupportedOp, needle = why)
    pinDecline(q_add_lit0, strCell, feUnsupportedOp, needle = why)
    pinDecline(q_sym_lit, strCell, feUnsupportedOp, needle = why)
