## RFC-0016 SND-STRLIT-G (SND-17g). Whose memory a string is in the two
## corners SND-17f left: an array of arrays of strings behind a ref
## (`h.grid[i][j][0]`), and an array field of more than 64 strings in a seq
## element. Natively (c and cpp, ORC) a write through a `var char` actual
## into a string still on a literal's read-only buffer is a SIGSEGV (rc 139);
## an owned string is fine.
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

# 1. an array of arrays of strings behind a ref
type
  GRef = ref object
    grid: array[2, array[2, string]]
    n: int
  G3 = ref object
    cube: array[2, array[2, array[2, string]]]
    n: int
proc g_own(k: int) = (let h = GRef(grid: [[$k & "bc", $k & "x"], [$k & "y", $k & "z"]], n: 1); fW(h.grid[1][0][0]); hitIf(h.grid[1][0][0]))
proc g_set(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); h.grid[1][0] = $k & "bc"; fW(h.grid[1][0][0]); hitIf(h.grid[1][0][0]))
proc g_addr(k: int) = (let h = GRef(grid: [[$k & "bc", "d"], ["e", "f"]], n: 1); fP(addr h.grid[0][0][0]); hitIf(h.grid[0][0][0]))
proc g_sym(k: int) = (let h = GRef(grid: [[$k & "bc", $k & "x"], [$k & "y", $k & "z"]], n: 1); let i = k and 1; let j = (k shr 1) and 1; fW(h.grid[i][j][0]); hitIf(h.grid[i][j][0]))
proc g_sym_set(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); let i = k and 1; let j = (k shr 1) and 1; h.grid[i][j] = $k & "bc"; fW(h.grid[i][j][0]); hitIf(h.grid[i][j][0]))
proc g_alias(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); let q = h; q.grid[1][1] = $k & "bc"; fW(h.grid[1][1][0]); hitIf(h.grid[1][1][0]))
proc g_param(h: GRef, k: int) = (if h != nil: (h.grid[1][0] = $k & "bc"; fW(h.grid[1][0][0]); hitIf(h.grid[1][0][0])))
proc g_cond(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); (if k > 5: h.grid[0][1] = $k & "bc"); fW(h.grid[0][1][0]); (if k == 7: symexTarget("hit")))
proc g_row(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); h.grid[1] = [$k & "a", $k & "b"]; fW(h.grid[1][1][0]); hitIf(h.grid[1][1][0]))
proc g3_own(k: int) = (let h = G3(n: 1); h.cube[1][0][1] = $k & "bc"; fW(h.cube[1][0][1][0]); hitIf(h.cube[1][0][1][0]))
# literals
proc g_lit(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); fW(h.grid[1][0][0]); hitZ())
proc g_set_other(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); h.grid[1][0] = $k & "bc"; fW(h.grid[1][1][0]); hitZ())
proc g_sym_lit(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); let i = k and 1; fW(h.grid[i][0][0]); hitZ())
proc g_cond_crash(k: int) = (let h = GRef(grid: [["abc", "def"], ["ghi", "jkl"]], n: 1); (if k > 5: h.grid[0][1] = $k & "bc"); fW(h.grid[0][1][0]); hitZ())
proc g_addr_lit(k: int) = (let h = GRef(grid: [["abc", "d"], ["e", "f"]], n: 1); fP(addr h.grid[0][0][0]); hitZ())

suite "SND-STRLIT-G array of arrays behind a ref":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 565
  test "an owned string is exact":
    check pinFind(g_own, tLabel("hit")).status == sxSat
    check pinFind(g_set, tLabel("hit")).status == sxSat
    check pinFind(g_addr, tLabel("hit")).status == sxSat
    check pinFind(g_sym, tLabel("hit")).status == sxSat
    check pinFind(g_sym_set, tLabel("hit")).status == sxSat
    check pinFind(g_alias, tLabel("hit")).status == sxSat
    check pinFind(g_param, tLabel("hit")).status == sxSat
    check pinFind(g_cond, tLabel("hit")).status == sxSat
    check pinFind(g_row, tLabel("hit")).status == sxSat
    check pinFind(g3_own, tLabel("hit")).status == sxSat
  test "a literal declines":
    pinDecline(g_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(g_set_other, strCell, feUnsupportedOp, needle = why)
    pinDecline(g_sym_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(g_cond_crash, strCell, feUnsupportedOp, needle = why)
    pinDecline(g_addr_lit, strCell, feUnsupportedOp, needle = why)

# 2. an array field of more than 64 strings in a seq element
type
  Big = object
    names: array[70, string]
    n: int
proc b_own(k: int) = (var ss = newSeq[Big](1); ss[0].names[69] = $k & "bc"; fW(ss[0].names[69][0]); hitIf(ss[0].names[69][0]))
proc b_first(k: int) = (var ss = newSeq[Big](1); ss[0].names[0] = $k & "bc"; fW(ss[0].names[0][0]); hitIf(ss[0].names[0][0]))
proc b_sym(k: int) = (var ss = newSeq[Big](1); let i = 60 + (k and 7); ss[0].names[i] = $k & "bc"; fW(ss[0].names[i][0]); hitIf(ss[0].names[i][0]))
proc b_addr(k: int) = (var ss = newSeq[Big](1); ss[0].names[66] = $k & "bc"; fP(addr ss[0].names[66][0]); hitIf(ss[0].names[66][0]))
proc b_lit(k: int) = (var ss = newSeq[Big](1); ss[0].names[69] = "abc"; fW(ss[0].names[69][0]); hitZ())
proc b_set_other(k: int) = (var ss = newSeq[Big](1); ss[0].names[68] = $k & "bc"; ss[0].names[69] = "abc"; fW(ss[0].names[69][0]); hitZ())
type
  Huge = object
    names: array[1000, string]
    n: int
proc u_own(k: int) = (var ss = newSeq[Huge](1); ss[0].names[999] = $k & "bc"; fW(ss[0].names[999][0]); hitIf(ss[0].names[999][0]))
proc u_lit(k: int) = (var ss = newSeq[Huge](1); ss[0].names[999] = "abc"; fW(ss[0].names[999][0]); hitZ())
# 81 strings by two levels
proc m_own(k: int) = (var ss = newSeq[array[9, array[9, string]]](1); ss[0][8][8] = $k & "bc"; fW(ss[0][8][8][0]); hitIf(ss[0][8][8][0]))
proc m_lit(k: int) = (var ss = newSeq[array[9, array[9, string]]](1); ss[0][8][8] = "abc"; fW(ss[0][8][8][0]); hitZ())
# over `ownLeafCap`: declined by name, an owned string too
type
  Over = object
    names: array[1100, string]
    n: int
proc o_own(k: int) = (var ss = newSeq[Over](1); ss[0].names[0] = $k & "bc"; fW(ss[0].names[0][0]); hitIf(ss[0].names[0][0]))
# found: an owned store, then a literal stored to another string of the same
# seq element (`seqOwn` after `locSet`), declines though the read is owned (no
# array or cap involved: a two-string object does the same). Pinned, SND-17h
proc x_after(k: int) = (var ss = newSeq[Big](1); ss[0].names[69] = $k & "bc"; ss[0].names[0] = "abc"; fW(ss[0].names[69][0]); hitIf(ss[0].names[69][0]))
proc x_before(k: int) = (var ss = newSeq[Big](1); ss[0].names[0] = "abc"; ss[0].names[69] = $k & "bc"; fW(ss[0].names[69][0]); hitIf(ss[0].names[69][0]))
proc a_own(k: int) = (var ss = newSeq[array[70, string]](1); ss[0][69] = $k & "bc"; fW(ss[0][69][0]); hitIf(ss[0][69][0]))
proc a_lit(k: int) = (var ss = newSeq[array[70, string]](1); ss[0][69] = "abc"; fW(ss[0][69][0]); hitZ())

suite "SND-STRLIT-G array field of more than 64 strings in a seq element":
  test "an owned string is exact":
    check pinFind(b_own, tLabel("hit")).status == sxSat
    check pinFind(b_first, tLabel("hit")).status == sxSat
    check pinFind(b_sym, tLabel("hit")).status == sxSat
    check pinFind(b_addr, tLabel("hit")).status == sxSat
    check pinFind(a_own, tLabel("hit")).status == sxSat
    check pinFind(u_own, tLabel("hit")).status == sxSat
    check pinFind(m_own, tLabel("hit")).status == sxSat
    check pinFind(x_before, tLabel("hit")).status == sxSat
  test "a literal declines":
    pinDecline(u_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(m_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(b_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(b_set_other, strCell, feUnsupportedOp, needle = why)
    pinDecline(a_lit, strCell, feUnsupportedOp, needle = why)
  test "more than ownLeafCap strings in an element declines by name":
    pinDecline(o_own, strCell, feUnsupportedOp, needle = why)
  test "an owned store then a literal sibling declines (SND-17h)":
    pinDecline(x_after, strCell, feUnsupportedOp, needle = why)
