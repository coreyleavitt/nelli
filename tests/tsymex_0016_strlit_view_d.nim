## RFC-0016 SND-STRLIT-D. The precision remainder of SND-17c: whose memory a
## string is, per element of a seq of strings, per cell behind a ref, and per
## string of a seq of objects or tuples. Natively (c and cpp, ORC) a write
## through a `var char` actual `s[i]` (or `addr s[i]`) into a string still on
## a literal's read-only buffer is a SIGSEGV (rc 139); an owned string (`$k`,
## `& ""`, `add`, `setLen`, `newString`, a `[]=` write) is fine. A seq of
## strings used to carry one bit for all its elements; it now carries one per
## element, as a term, so a literal element overwritten by an owned string is
## decided, and an ownership that depends on the path forks.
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

# a seq of strings: a literal element overwritten by an owned string
proc sq_lit_set(k: int) = (var ss = @["abc"]; ss[0] = $k & "bc"; fW(ss[0][0]); hitIf(ss[0][0]))
proc sq_lit_set2(k: int) = (var ss = @["abc", "def"]; ss[0] = $k & "bc"; fW(ss[0][0]); hitIf(ss[0][0]))
proc sq_lit_set2_o(k: int) = (var ss = @["abc", "def"]; ss[0] = $k & "bc"; fW(ss[1][0]); hitZ())
proc sq_lit_set_both(k: int) = (var ss = @["abc", "def"]; ss[0] = $k & "bc"; ss[1] = $k & "de"; fW(ss[1][0]); hitIf(ss[1][0]))
proc sq_sym_ix(k: int) = (var ss = @["abc", "def"]; let i = k and 1; ss[i] = $k & "bc"; fW(ss[i][0]); hitIf(ss[i][0]))
proc sq_sym_ix_o(k: int) = (var ss = @["abc", "def"]; let i = k and 1; ss[i] = $k & "bc"; fW(ss[1 - i][0]); hitZ())
proc sq_relit(k: int) = (var ss = @["abc"]; ss[0] = $k & "bc"; ss[0] = "xyz"; fW(ss[0][0]); hitZ())
proc sq_add_over(k: int) = (var ss = @["abc"]; ss.add $k & "bc"; fW(ss[1][0]); hitIf(ss[1][0]))
proc sq_add_over_o(k: int) = (var ss = @["abc"]; ss.add $k & "bc"; fW(ss[0][0]); hitZ())
# an ownership that depends on the path: the owned side is decided, the other is the native crash
proc sq_cond(k: int) = (var ss = @["abc"]; (if k > 5: ss[0] = $k & "bc"); fW(ss[0][0]); (if k == 7: symexTarget("hit")))
proc sq_cond_crash(k: int) = (var ss = @["abc"]; (if k > 5: ss[0] = $k & "bc"); fW(ss[0][0]); (if k == 3: symexTarget("hit")))
# a copy owns what its source does, not the later writes to the source
proc sq_cp(k: int) = (var ss = @["abc"]; ss[0] = $k & "bc"; var t = ss; fW(t[0][0]); hitIf(t[0][0]))
proc sq_cp_lit(k: int) = (var ss = @["abc"]; var t = ss; ss[0] = $k & "bc"; fW(t[0][0]); hitZ())

# RFC-0016 INT-116: a write into a literal's read-only bytes is the native
# crash. A case that was a decline is now `sxRaised(NilAccessDefect)`, judged
# against the crash-isolated native child (`crashForms`, `runCrashForm`).
proc r_lit(k: int)
proc r_alias_lit(k: int)
proc r_nest_lit(k: int)
proc o_lit(k: int)
proc t_lit(k: int)
crashForms:
  case crashForm()
  of "sq_lit_set2_o": sq_lit_set2_o(3)
  of "sq_sym_ix_o": sq_sym_ix_o(3)
  of "sq_relit": sq_relit(3)
  of "sq_add_over_o": sq_add_over_o(3)
  of "sq_cp_lit": sq_cp_lit(3)
  of "sq_cond_crash": sq_cond_crash(3)
  of "r_lit": r_lit(3)
  of "r_alias_lit": r_alias_lit(3)
  of "r_nest_lit": r_nest_lit(3)
  of "o_lit": o_lit(3)
  of "t_lit": t_lit(3)
  else: discard

template crashes(f: untyped) =
  let cr = pinFind(f, tLabel("hit"))
  checkpoint show(cr.errors)
  check cr.status == sxRaised

suite "SND-STRLIT-D":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 558
  test "a seq element overwritten by an owned string is exact":
    check pinFind(sq_lit_set, tLabel("hit")).status == sxSat
    check pinFind(sq_lit_set2, tLabel("hit")).status == sxSat
    check pinFind(sq_lit_set_both, tLabel("hit")).status == sxSat
    check pinFind(sq_sym_ix, tLabel("hit")).status == sxSat
    check pinFind(sq_add_over, tLabel("hit")).status == sxSat
    check pinFind(sq_cp, tLabel("hit")).status == sxSat
  test "the other literal elements are the native crash":
    crashes(sq_lit_set2_o)
    crashes(sq_sym_ix_o)
    crashes(sq_relit)
    crashes(sq_add_over_o)
    crashes(sq_cp_lit)
  test "an ownership that depends on the path forks: the owned side exact, the literal side the native crash":
    check pinFind(sq_cond, tLabel("hit")).status == sxSat
    crashes(sq_cond_crash)

# a string behind a ref: the cell holds the string's ownership, aliases share it
type
  Rf = ref object
    s: string
  Inner = ref object
    name: string
  Outer = ref object
    b: Inner
proc r_own(k: int) = (let r = Rf(s: $k & "bc"); fW(r.s[0]); hitIf(r.s[0]))
proc r_set(k: int) = (let r = Rf(s: "abc"); r.s = $k & "bc"; fW(r.s[0]); hitIf(r.s[0]))
proc r_alias(k: int) = (let r = Rf(s: "abc"); let q = r; q.s = $k & "bc"; fW(r.s[0]); hitIf(r.s[0]))
proc r_addr(k: int) = (let r = Rf(s: $k & "bc"); fP(addr r.s[0]); hitIf(r.s[0]))
proc r_add(k: int) = (let r = Rf(s: "abc"); r.s.add "d"; fW(r.s[0]); hitIf(r.s[0]))
proc r_param_own(r: Rf, k: int) = (if r != nil: (r.s = $k & "bc"; fW(r.s[0]); hitIf(r.s[0])))
proc r_nest(k: int) = (let o = Outer(b: Inner(name: $k & "bc")); fW(o.b.name[0]); hitIf(o.b.name[0]))
proc r_nest_set(k: int) = (let o = Outer(b: Inner(name: "abc")); o.b.name = $k & "bc"; fW(o.b.name[0]); hitIf(o.b.name[0]))
# not owned
proc r_lit(k: int) = (let r = Rf(s: "abc"); fW(r.s[0]); hitZ())
proc r_alias_lit(k: int) = (let r = Rf(s: $k & "bc"); let q = r; q.s = "abc"; fW(r.s[0]); hitZ())
type Ob = object
  name: string
  n: int
proc o_own(k: int) = (var ss = @[Ob(name: $k & "bc", n: 1)]; fW(ss[0].name[0]); hitIf(ss[0].name[0]))
proc o_lit(k: int) = (var ss = @[Ob(name: "abc", n: 1)]; fW(ss[0].name[0]); hitZ())
proc t_own(k: int) = (var ss = @[($k & "bc", 1)]; fW(ss[0][0][0]); hitIf(ss[0][0][0]))
proc t_lit(k: int) = (var ss = @[("abc", 1)]; fW(ss[0][0][0]); hitZ())
proc r_nest_lit(k: int) = (let o = Outer(b: Inner(name: "abc")); fW(o.b.name[0]); hitZ())

suite "SND-STRLIT-D ref":
  test "an owned string behind a ref is exact":
    check pinFind(r_own, tLabel("hit")).status == sxSat
    check pinFind(r_set, tLabel("hit")).status == sxSat
    check pinFind(r_alias, tLabel("hit")).status == sxSat
    check pinFind(r_addr, tLabel("hit")).status == sxSat
    check pinFind(r_add, tLabel("hit")).status == sxSat
    check pinFind(r_param_own, tLabel("hit")).status == sxSat
  test "a literal behind a ref is the native crash, through an alias too":
    crashes(r_lit)
    crashes(r_alias_lit)
  test "SND-17e (closed in tsymex_0016_strlit_view_e): owned is exact, a literal is the native crash":
    check pinFind(r_nest, tLabel("hit")).status == sxSat
    check pinFind(r_nest_set, tLabel("hit")).status == sxSat
    check pinFind(o_own, tLabel("hit")).status == sxSat
    check pinFind(t_own, tLabel("hit")).status == sxSat
    crashes(r_nest_lit)
    crashes(o_lit)
    crashes(t_lit)

suite "strlit_view_d: native crash":
  test "each literal write dies natively with SIGSEGV":
    for f in ["sq_lit_set2_o", "sq_sym_ix_o", "sq_relit", "sq_add_over_o", "sq_cp_lit", "sq_cond_crash", "r_lit", "r_alias_lit", "r_nest_lit", "o_lit", "t_lit"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
