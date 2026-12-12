## RFC-0016 SND-STRLIT-E. The remainder of SND-17d: whose memory a string is
## when it is two refs deep (`o.b.name[0]`), when it is a string of an object
## or tuple that is an element of a seq (`ss[0].name[0]`, `ss[0][0][0]`), at a
## closure call site, and behind an index that is not stable (`ss[k and 1][0]`).
## Natively (c and cpp, ORC) a write through a `var char` actual into a string
## still on a literal's read-only buffer is a SIGSEGV (rc 139); an owned string
## is fine.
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

# 1. two refs deep
type
  Inner = ref object
    name: string
    n: int
  Outer = ref object
    b: Inner
  Deep = ref object
    o: Outer
proc n_own(k: int) = (let o = Outer(b: Inner(name: $k & "bc")); fW(o.b.name[0]); hitIf(o.b.name[0]))
proc n_set(k: int) = (let o = Outer(b: Inner(name: "abc")); o.b.name = $k & "bc"; fW(o.b.name[0]); hitIf(o.b.name[0]))
proc n_alias(k: int) = (let o = Outer(b: Inner(name: "abc")); let q = o.b; q.name = $k & "bc"; fW(o.b.name[0]); hitIf(o.b.name[0]))
proc n_addr(k: int) = (let o = Outer(b: Inner(name: $k & "bc")); fP(addr o.b.name[0]); hitIf(o.b.name[0]))
proc n_add(k: int) = (let o = Outer(b: Inner(name: "abc")); o.b.name.add "d"; fW(o.b.name[0]); hitIf(o.b.name[0]))
proc n_param(o: Outer, k: int) = (if o != nil and o.b != nil: (o.b.name = $k & "bc"; fW(o.b.name[0]); hitIf(o.b.name[0])))
proc n_three(k: int) = (let d = Deep(o: Outer(b: Inner(name: $k & "bc"))); fW(d.o.b.name[0]); hitIf(d.o.b.name[0]))
proc n_lit(k: int) = (let o = Outer(b: Inner(name: "abc")); fW(o.b.name[0]); hitZ())
proc n_alias_lit(k: int) = (let o = Outer(b: Inner(name: $k & "bc")); let q = o.b; q.name = "abc"; fW(o.b.name[0]); hitZ())
proc n_three_lit(k: int) = (let d = Deep(o: Outer(b: Inner(name: "abc"))); fW(d.o.b.name[0]); hitZ())
proc n_cond(k: int) = (let o = Outer(b: Inner(name: "abc")); (if k > 5: o.b.name = $k & "bc"); fW(o.b.name[0]); (if k == 7: symexTarget("hit")))
proc n_cond_crash(k: int) = (let o = Outer(b: Inner(name: "abc")); (if k > 5: o.b.name = $k & "bc"); fW(o.b.name[0]); hitZ())

# RFC-0016 INT-116: a write into a literal's read-only bytes is the native
# crash. A case that was a decline is now `sxRaised(NilAccessDefect)`, judged
# against the crash-isolated native child (`crashForms`, `runCrashForm`).
proc o_lit(k: int)
proc o_set_other(k: int)
proc o_two_lit(k: int)
proc o_add_lit(k: int)
proc o_cond_crash(k: int)
proc t_lit(k: int)
proc t_two_lit(k: int)
proc t_nested_lit(k: int)
proc u_lit(k: int)
proc u_cond(k: int)
crashForms:
  case crashForm()
  of "n_lit": n_lit(3)
  of "n_alias_lit": n_alias_lit(3)
  of "n_three_lit": n_three_lit(3)
  of "n_cond_crash": n_cond_crash(3)
  of "o_lit": o_lit(3)
  of "o_set_other": o_set_other(3)
  of "o_two_lit": o_two_lit(3)
  of "o_add_lit": o_add_lit(3)
  of "o_cond_crash": o_cond_crash(3)
  of "t_lit": t_lit(3)
  of "t_two_lit": t_two_lit(3)
  of "t_nested_lit": t_nested_lit(3)
  of "u_lit": u_lit(3)
  of "u_cond": u_cond(3)
  else: discard

template crashes(f: untyped) =
  let cr = pinFind(f, tLabel("hit"))
  checkpoint show(cr.errors)
  check cr.status == sxRaised

suite "SND-STRLIT-E two refs deep":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 559
  test "an owned string two refs deep is exact":
    check pinFind(n_own, tLabel("hit")).status == sxSat
    check pinFind(n_set, tLabel("hit")).status == sxSat
    check pinFind(n_alias, tLabel("hit")).status == sxSat
    check pinFind(n_addr, tLabel("hit")).status == sxSat
    check pinFind(n_add, tLabel("hit")).status == sxSat
    check pinFind(n_param, tLabel("hit")).status == sxSat
    check pinFind(n_three, tLabel("hit")).status == sxSat
    check pinFind(n_cond, tLabel("hit")).status == sxSat
  test "a literal two refs deep is the native crash":
    crashes(n_lit)
    crashes(n_alias_lit)
    crashes(n_three_lit)
    crashes(n_cond_crash)

# 2. a seq of objects or tuples
type Ob = object
  name: string
  alt: string
  n: int
type Nest = object
  o: Ob
  tag: string
proc o_own(k: int) = (var ss = @[Ob(name: $k & "bc", alt: $k & "x", n: 1)]; fW(ss[0].name[0]); hitIf(ss[0].name[0]))
proc o_lit(k: int) = (var ss = @[Ob(name: "abc", alt: $k & "x", n: 1)]; fW(ss[0].name[0]); hitZ())
proc o_alt_own(k: int) = (var ss = @[Ob(name: "abc", alt: $k & "x", n: 1)]; fW(ss[0].alt[0]); hitIf(ss[0].alt[0]))
proc o_set(k: int) = (var ss = @[Ob(name: "abc", alt: "def", n: 1)]; ss[0].name = $k & "bc"; fW(ss[0].name[0]); hitIf(ss[0].name[0]))
proc o_set_other(k: int) = (var ss = @[Ob(name: "abc", alt: "def", n: 1)]; ss[0].name = $k & "bc"; fW(ss[0].alt[0]); hitZ())
proc o_whole(k: int) = (var ss = @[Ob(name: "abc", alt: "def", n: 1)]; ss[0] = Ob(name: $k & "bc", alt: $k & "x", n: 2); fW(ss[0].alt[0]); hitIf(ss[0].alt[0]))
proc o_two(k: int) = (var ss = @[Ob(name: "abc", alt: "def", n: 1), Ob(name: $k & "bc", alt: "g", n: 2)]; fW(ss[1].name[0]); hitIf(ss[1].name[0]))
proc o_two_lit(k: int) = (var ss = @[Ob(name: "abc", alt: "def", n: 1), Ob(name: $k & "bc", alt: "g", n: 2)]; fW(ss[0].name[0]); hitZ())
proc o_add(k: int) = (var ss: seq[Ob]; ss.add Ob(name: $k & "bc", alt: "g", n: 2); fW(ss[0].name[0]); hitIf(ss[0].name[0]))
proc o_add_lit(k: int) = (var ss: seq[Ob]; ss.add Ob(name: "abc", alt: "g", n: 2); fW(ss[0].name[0]); hitZ())
proc o_addr(k: int) = (var ss = @[Ob(name: $k & "bc", alt: "x", n: 1)]; fP(addr ss[0].name[0]); hitIf(ss[0].name[0]))
proc o_cond(k: int) = (var ss = @[Ob(name: "abc", alt: "d", n: 1)]; (if k > 5: ss[0].name = $k & "bc"); fW(ss[0].name[0]); (if k == 7: symexTarget("hit")))
proc o_cond_crash(k: int) = (var ss = @[Ob(name: "abc", alt: "d", n: 1)]; (if k > 5: ss[0].name = $k & "bc"); fW(ss[0].name[0]); hitZ())
proc o_cp(k: int) = (var ss = @[Ob(name: $k & "bc", alt: "d", n: 1)]; var t = ss; fW(t[0].name[0]); hitIf(t[0].name[0]))
proc o_sym_ix(k: int) = (var ss = @[Ob(name: "abc", alt: "d", n: 1), Ob(name: "abc", alt: "d", n: 1)]; let i = k and 1; ss[i].name = $k & "bc"; fW(ss[i].name[0]); hitIf(ss[i].name[0]))
proc t_own(k: int) = (var ss = @[($k & "bc", 1)]; fW(ss[0][0][0]); hitIf(ss[0][0][0]))
proc t_lit(k: int) = (var ss = @[("abc", 1)]; fW(ss[0][0][0]); hitZ())
proc t_two(k: int) = (var ss = @[("abc", $k & "x")]; fW(ss[0][1][0]); hitIf(ss[0][1][0]))
proc t_two_lit(k: int) = (var ss = @[("abc", $k & "x")]; fW(ss[0][0][0]); hitZ())
proc t_set(k: int) = (var ss = @[("abc", 1)]; ss[0][0] = $k & "bc"; fW(ss[0][0][0]); hitIf(ss[0][0][0]))
proc t_nested_own(k: int) = (var ss = @[Nest(o: Ob(name: $k & "bc", alt: "d", n: 1), tag: "t")]; fW(ss[0].o.name[0]); hitIf(ss[0].o.name[0]))
proc t_nested_lit(k: int) = (var ss = @[Nest(o: Ob(name: $k & "bc", alt: "d", n: 1), tag: "t")]; fW(ss[0].tag[0]); hitZ())

suite "SND-STRLIT-E seq of objects and tuples":
  test "an owned string of an element is exact":
    check pinFind(o_own, tLabel("hit")).status == sxSat
    check pinFind(o_alt_own, tLabel("hit")).status == sxSat
    check pinFind(o_set, tLabel("hit")).status == sxSat
    check pinFind(o_whole, tLabel("hit")).status == sxSat
    check pinFind(o_two, tLabel("hit")).status == sxSat
    check pinFind(o_add, tLabel("hit")).status == sxSat
    check pinFind(o_addr, tLabel("hit")).status == sxSat
    check pinFind(o_cond, tLabel("hit")).status == sxSat
    check pinFind(o_cp, tLabel("hit")).status == sxSat
    check pinFind(o_sym_ix, tLabel("hit")).status == sxSat
    check pinFind(t_own, tLabel("hit")).status == sxSat
    check pinFind(t_two, tLabel("hit")).status == sxSat
    check pinFind(t_set, tLabel("hit")).status == sxSat
    check pinFind(t_nested_own, tLabel("hit")).status == sxSat
  test "a literal string of an element is the native crash":
    crashes(o_lit)
    crashes(o_set_other)
    crashes(o_two_lit)
    crashes(o_add_lit)
    crashes(o_cond_crash)
    crashes(t_lit)
    crashes(t_two_lit)
    crashes(t_nested_lit)

# 4. an index that is not stable
proc u_set(k: int) = (var ss = @["abc", "def"]; ss[k and 1] = $k & "bc"; fW(ss[k and 1][0]); hitIf(ss[k and 1][0]))
proc u_own(k: int) = (var ss = @[$k & "a", $k & "b"]; fW(ss[k and 1][0]); hitIf(ss[k and 1][0]))
proc u_lit(k: int) = (var ss = @["abc", "def"]; fW(ss[k and 1][0]); hitZ())
proc u_arr(k: int) = (var a = [$k & "a", $k & "b"]; fW(a[k and 1][0]); hitIf(a[k and 1][0]))
proc u_cond(k: int) = (var ss = @["abc", "def"]; ss[0] = $k & "bc"; fW(ss[k and 1][0]); hitZ())

suite "SND-STRLIT-E unstable index":
  test "an index expression is evaluated once":
    check pinFind(u_set, tLabel("hit")).status == sxSat
    check pinFind(u_own, tLabel("hit")).status == sxSat
    # an owned array of strings is exact (SND-STRLIT-F)
    check pinFind(u_arr, tLabel("hit")).status == sxSat
  test "a literal is the native crash":
    crashes(u_lit)
    crashes(u_cond)

# 3. a closure call site
proc c_own(k: int) = (var s = $k & "bc"; var n = 0; let f = proc(c: var char) = (c = 'z'; inc n); f(s[0]); hitIf(s[0]))
proc c_lit(k: int) = (var s = "abc"; var n = 0; let f = proc(c: var char) = (c = 'z'; inc n); f(s[0]); hitZ())
proc c_two(k: int) = (var s = $k & "bc"; var n = 0; let g = proc(c: var char) = (c = 'y'; inc n); let h = proc(c: var char) = (c = 'z'; inc n); let f = (if k > 2: g else: h); f(s[0]); (if k == 3 and s[0] == 'y': symexTarget("hit")))
proc c_two_lit(k: int) = (var s = "abc"; var n = 0; let g = proc(c: var char) = (c = 'y'; inc n); let h = proc(c: var char) = (c = 'z'; inc n); let f = (if k > 2: g else: h); f(s[0]); hitZ())
proc c_cond(k: int) = (var ss = @["abc"]; (if k > 5: ss[0] = $k & "bc"); var n = 0; let g = proc(c: var char) = (c = 'y'; inc n); let h = proc(c: var char) = (c = 'z'; inc n); let f = (if k > 2: g else: h); f(ss[0][0]); (if k == 7 and ss[0][0] == 'y': symexTarget("hit")))
proc c_cond_crash(k: int) = (var ss = @["abc"]; (if k > 5: ss[0] = $k & "bc"); var n = 0; let g = proc(c: var char) = (c = 'y'; inc n); let h = proc(c: var char) = (c = 'z'; inc n); let f = (if k > 2: g else: h); f(ss[0][0]); hitZ())
proc c_ref(k: int) = (let r = Outer(b: Inner(name: "abc")); (if k > 5: r.b.name = $k & "bc"); var n = 0; let g = proc(c: var char) = (c = 'y'; inc n); let h = proc(c: var char) = (c = 'z'; inc n); let f = (if k > 2: g else: h); f(r.b.name[0]); (if k == 7 and r.b.name[0] == 'y': symexTarget("hit")))
proc c_ref_crash(k: int) = (let r = Outer(b: Inner(name: "abc")); (if k > 5: r.b.name = $k & "bc"); var n = 0; let g = proc(c: var char) = (c = 'y'; inc n); let h = proc(c: var char) = (c = 'z'; inc n); let f = (if k > 2: g else: h); f(r.b.name[0]); hitZ())

suite "SND-STRLIT-E closure call":
  test "an owned string, and one whose ownership forks, at a closure call":
    check pinFind(c_own, tLabel("hit")).status == sxSat
    check pinFind(c_two, tLabel("hit")).status == sxSat
    check pinFind(c_cond, tLabel("hit")).status == sxSat
    check pinFind(c_ref, tLabel("hit")).status == sxSat
  test "a literal at a closure call declines":
    pinDecline(c_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(c_two_lit, strCell, feUnsupportedOp, needle = why)
    pinDecline(c_cond_crash, strCell, feUnsupportedOp, needle = why)
    pinDecline(c_ref_crash, strCell, feUnsupportedOp, needle = why)

suite "strlit_view_e: native crash":
  test "each literal write dies natively with SIGSEGV":
    for f in ["n_lit", "n_alias_lit", "n_three_lit", "n_cond_crash", "o_lit", "o_set_other", "o_two_lit", "o_add_lit", "o_cond_crash", "t_lit", "t_two_lit", "t_nested_lit", "u_lit", "u_cond"]:
      let c = runCrashForm(f)
      checkpoint f & ": rc=" & $c.rc & "\n" & c.output
      check not c.timedOut
      check nativeCrashIs(c.rc, c.output, ceSegv)
