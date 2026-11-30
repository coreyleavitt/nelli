## RFC-0016 HRV-11: witness rendering gaps, re-verified at head (walker 617).
## The row was harvested at walker 272; S8ap/S8ar/S8at/S8bc landed the heap
## renderers since. Every shape below is `sxSat` pinned natively (`pinFind`
## replays the witness and judges the hit) on c and cpp, with the heap
## snapshot rendering what the model holds, and a refuting `sxUnsat` twin.
import std/[unittest, strutils, tables, sets, options]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  PN = object
    n: int
  Chain = ref object
    n: int
    nx: Chain
  K = enum kA, kB, kC
  Node = ref object
    val: int
  Inner = object
    a: int
    b: string
  V = object
    case k: K
    of kA: x: int
    of kB: y: bool
    of kC: z: string
  HF = ref object
    xs: seq[int]
    tbl: Table[string, int]
    inner: Inner
    v: V
    tup: (int, string)
    arr: array[3, int]
    rs: seq[Node]
    ss: seq[string]
    si: seq[Inner]
    sp: seq[(string, string)]
    sv: seq[V]
    nx: Chain
    pt: (int, Node)
    pp: ptr PN

proc s1(s: seq[Node]) =
  if s.len == 2 and s[0] != nil and s[1] != nil and s[0].val == 3 and
     s[1].val == 5: symexTarget("hit")
proc s1d(s: seq[Node]) =
  if s.len == 2 and s[0] != nil and s[0].val == 3 and s[0].val == 4:
    symexTarget("hit")
proc h1(h: HF) =
  if h != nil and h.xs.len == 2 and h.xs[1] == 7: symexTarget("hit")
proc h1d(h: HF) =
  if h != nil and h.xs.len == 2 and h.xs[1] == 7 and h.xs[1] == 8:
    symexTarget("hit")
proc h2(h: HF) =
  if h != nil and h.tbl.len == 1 and h.tbl.hasKey("a") and h.tbl["a"] == 4:
    symexTarget("hit")
proc h3(h: HF) =
  if h != nil and h.inner.a == 3 and h.inner.b == "xy": symexTarget("hit")
proc h4(h: HF) =
  if h != nil and h.v.k == kB and h.v.y: symexTarget("hit")
proc h4s(h: HF) =
  if h != nil and h.v.k == kC and h.v.z == "q": symexTarget("hit")
proc h5(h: HF) =
  if h != nil and h.tup[0] == 6 and h.tup[1] == "t": symexTarget("hit")
proc h6(h: HF) =
  if h != nil and h.arr[1] == 8 and h.arr[2] == 9: symexTarget("hit")
proc h7(h: HF) =
  if h != nil and h.rs.len == 1 and h.rs[0] != nil and h.rs[0].val == 9:
    symexTarget("hit")
proc h8(h: HF) =
  if h != nil and h.ss.len == 2 and h.ss[1] == "zz": symexTarget("hit")
proc p1(s: seq[(string, string)]) =
  if s.len == 2 and s[0][0] == "a" and s[1][1] == "zz": symexTarget("hit")
proc p1d(s: seq[(string, string)]) =
  if s.len == 2 and s[0][0] == "a" and s[0][0] == "b": symexTarget("hit")

proc h9(h: HF) =
  if h != nil and h.si.len == 2 and h.si[1].a == 4 and h.si[1].b == "ab": symexTarget("hit")
proc h10(h: HF) =
  if h != nil and h.sp.len == 1 and h.sp[0][0] == "k" and h.sp[0][1] == "v": symexTarget("hit")
proc h11(h: HF) =
  if h != nil and h.sv.len == 2 and h.sv[1].k == kC and h.sv[1].z == "w": symexTarget("hit")
proc h12(h: HF) =
  if h != nil and h.nx != nil and h.nx.nx != nil and h.nx.nx.nx != nil and
     h.nx.nx.nx.nx != nil and h.nx.nx.nx.nx.n == 5: symexTarget("hit")
proc h13(h: HF) =
  if h != nil and h.pt[0] == 2 and h.pt[1] != nil and h.pt[1].val == 3: symexTarget("hit")
proc p2(s: seq[Chain]) =
  if s.len == 1 and s[0] != nil and s[0].nx != nil and s[0].nx.n == 3: symexTarget("hit")


proc h14(h: HF) =
  if h != nil and h.nx != nil and h.nx.nx != nil and h.nx.nx.nx != nil and
     h.nx.nx.nx.nx != nil and h.nx.nx.nx.nx.nx != nil and
     h.nx.nx.nx.nx.nx.nx != nil and h.nx.nx.nx.nx.nx.nx.nx != nil and
     h.nx.nx.nx.nx.nx.nx.nx.n == 5: symexTarget("hit")
proc h15(h: HF) =
  if h != nil and h.pp != nil and h.pp.n == 4: symexTarget("hit")
proc h2d(h: HF) =
  if h != nil and h.tbl.len == 1 and h.tbl.hasKey("a") and h.tbl["a"] == 4 and
     h.tbl["a"] == 5: symexTarget("hit")
proc h3d(h: HF) =
  if h != nil and h.inner.a == 3 and h.inner.a == 4: symexTarget("hit")
proc h4d(h: HF) =
  if h != nil and h.v.k == kB and h.v.k == kA: symexTarget("hit")
proc h5d(h: HF) =
  if h != nil and h.tup[0] == 6 and h.tup[0] == 7: symexTarget("hit")
proc h6d(h: HF) =
  if h != nil and h.arr[1] == 8 and h.arr[1] == 9: symexTarget("hit")
proc h7d(h: HF) =
  if h != nil and h.rs.len == 1 and h.rs[0] != nil and h.rs[0].val == 9 and
     h.rs.len == 2: symexTarget("hit")
proc h8d(h: HF) =
  if h != nil and h.ss.len == 2 and h.ss[1] == "zz" and h.ss[1] == "y":
    symexTarget("hit")
proc h9d(h: HF) =
  if h != nil and h.si.len == 2 and h.si[1].a == 4 and h.si[1].a == 5:
    symexTarget("hit")
proc h10d(h: HF) =
  if h != nil and h.sp.len == 1 and h.sp[0][0] == "k" and h.sp[0][0] == "j":
    symexTarget("hit")
proc h11d(h: HF) =
  if h != nil and h.sv.len == 2 and h.sv[1].k == kC and h.sv[1].k == kA:
    symexTarget("hit")
proc h13d(h: HF) =
  if h != nil and h.pt[1] != nil and h.pt[1].val == 3 and h.pt[1] == nil:
    symexTarget("hit")

template sat(f: untyped; frag: string = "") =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxSat
    check r.trusted
    if frag.len > 0:
      var seen = false
      for e in r.heapSnapshot:
        if frag in e.pointsTo.get(""): seen = true
      check seen
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat

suite "HRV-11: witness shapes render from the model and replay":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 617
  test "seq[ref T] elements render from their heap cells (was default cells)":
    sat(s1, "{val=3}"); sat(s1, "{val=5}"); unsat(s1d)
  test "seq[ref chain] elements follow their ref fields":
    sat(p2, "n=3")
  test "container heap field: seq[int]":
    sat(h1, "xs=@[7, 7]"); unsat(h1d)
  test "container heap field: Table[string, int]":
    sat(h2, "tbl={\"a\": 4}"); unsat(h2d)
  test "nested by-value object heap field":
    sat(h3, "inner=(a: 3, b: \"xy\")"); unsat(h3d)
  test "variant heap field, int and string arms":
    sat(h4, "y: true"); sat(h4s, "z: \"q\""); unsat(h4d)
  test "tuple heap field":
    sat(h5, "Field0: 6"); unsat(h5d)
  test "array heap field":
    sat(h6, "arr=[0, 8, 9]"); unsat(h6d)
  test "seq[ref T] heap field":
    sat(h7, "rs=@[@h.rs[0]]"); unsat(h7d)
  test "seq[string] heap field":
    sat(h8, "ss=@[\"zz\", \"zz\"]"); unsat(h8d)
  test "seq[object] heap field":
    sat(h9, "(a: 4, b: \"ab\")"); unsat(h9d)
  test "seq[(string, string)] heap field":
    sat(h10, "(Field0: \"k\", Field1: \"v\")"); unsat(h10d)
  test "seq[variant] heap field":
    sat(h11, "(k: 2, z: \"w\")"); unsat(h11d)
  test "ref chain":
    sat(h12, "n=5")
  test "ref inside a tuple heap field":
    sat(h13, "Field1: @h.pt.Field1"); unsat(h13d)
  test "seq[(string, string)] formal":
    check pinFind(p1, tLabel("hit")).status == sxSat
    unsat(p1d)
  test "a chain past the heap-depth budget declines, no witness is rendered":
    let r = pinFind(h14, tLabel("hit"))
    check r.status == sxUnknown
    var named = false
    for e in r.errors:
      if e.kind == heDepthExhausted: named = true
    check named
  test "a ptr field":
    sat(h15, "n=4")
