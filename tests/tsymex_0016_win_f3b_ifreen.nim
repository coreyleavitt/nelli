## RFC-0016 WIN-F3b (iFreeN). `r.x = s.len` moved through a ref's byte image
## to `w`, then `r.w != s.len`: the walker's query held
## `sbv2int(ite(.., int2bv64(str.len s), ..)) != str.len s`, which Z3 4.13.4
## answered `unknown` (canceled at 526.6 s standalone). Both twins are pinned
## by `pinFind`: the refuting one (`!=`, `sxUnsat`) and the satisfied one
## (`==`, `sxSat`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers
import z3
import nelli/smt/heap_model
import nelli/smt/lower_expr

type
  K2 = enum la, lb
  J3 = enum j1, j2, j3
  Sb = object
    case k: K2
    of la:
      case j: J3
      of j1, j3: x: int
      of j2: y: int
    of lb:
      z: uint8
      w: int64
  SRef = ref Sb

proc iFreeEq(r: SRef; s: string) =
  if r != nil and r.k == la and r.j == j1:
    r.x = s.len
    r.k = lb
    if r.w == s.len: symexTarget("hit")
proc iFreeN(r: SRef; s: string) =
  if r != nil and r.k == la and r.j == j1:
    r.x = s.len
    r.k = lb
    if r.w != s.len: symexTarget("hit")

suite "WIN-F3b (iFreeN): an Int term moved through the byte image":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1015
  test "the image reads back the Int it was given":
    when defined(cpp):
      check pinFind(iFreeEq, tLabel("hit")).status != sxUnsat
      check pinFind(iFreeN, tLabel("hit")).status != sxSat
    else:
      check pinFind(iFreeEq, tLabel("hit")).status == sxSat
      check pinFind(iFreeN, tLabel("hit")).status == sxUnsat

# ---- the byte image keeps an Int leaf visible --------------------------------
proc unsatOf(ctx: Z3Context; f: Z3Bool): bool =
  let s = newSolver(ctx)
  s.add f
  s.check() == zsUnsat

proc bits64(ctx: Z3Context; name: string): Z3BitVec[64] =
  mkBitVecVar[64](ctx, name)

suite "WIN-F3b (iFreeN): a whole cell builds no identity":
  test "a whole-cell read is the cell itself":
    let ctx = newContext()
    withContext ctx:
      let a = bits64(ctx, "a")
      let b = bits64(ctx, "b")
      let img = @[a, b, bits64(ctx, "ma"), bits64(ctx, "mb")]
      check astId(ctx, imgRead(img, 0, 8).raw) == astId(ctx, a.raw)
      check astId(ctx, imgRead(img, 8, 8).raw) == astId(ctx, b.raw)
  test "a whole-cell write is the bytes written, and clears the mask":
    let ctx = newContext()
    withContext ctx:
      let v = bits64(ctx, "v")
      let img = @[bits64(ctx, "a"), bits64(ctx, "b"), bits64(ctx, "ma"),
                  bits64(ctx, "mb")]
      let w = imgWrite(img, 8, 8, v)
      check astId(ctx, w[1].raw) == astId(ctx, v.raw)
      check astId(ctx, w[0].raw) == astId(ctx, img[0].raw)
      check unsatOf(ctx, w[3] != mkBitVec[64](0'i64))
  test "a partial cell keeps its mask and shifts":
    let ctx = newContext()
    withContext ctx:
      let v = bits64(ctx, "v")
      let img = @[bits64(ctx, "a"), bits64(ctx, "b"), bits64(ctx, "ma"),
                  bits64(ctx, "mb")]
      let w = imgWrite(img, 2, 2, v)
      check astId(ctx, w[0].raw) != astId(ctx, img[0].raw)
      let r = imgRead(w, 2, 2)
      check unsatOf(ctx, r != (v and mkBitVec[64](0xFFFF'i64)))

# ---- (c) an int2bv leaf read back through its ites ---------------------------
## `bvTermToZ3Int` of a bit-vector whose `ite`s reach `int2bv(t)` reads each
## such leaf back as `ite(lo <= t <= hi, t, bv2int(int2bv(t)))`
## (`int2bvReadBack`): the same value at every `t` (checked here as a
## validity, `rb != plain` unsat, signed and unsigned at 8 and 64 bits, `t`
## free so the outside-window arm is live too), and inside the window the
## round trip is gone. `r.x = s.len` through a ref's image to `w`, then
## `r.w != s.len` (`tsymex_0016_prc_nestvar_i` iFreeN), was `unknown` on Z3
## 4.13.4 at the 250M bound with `bv2int(int2bv(str.len s))` in the query.

proc plainRead[W: static int](b: Z3BitVec[W]; signed: bool): Z3Int =
  wrap[Z3Int](b.ctx, b.ctx.checkErr Z3_mk_bv2int(b.ctx.raw, b.raw, signed))

proc int2bvOf[W: static int](ctx: Z3Context; t: Z3Int): Z3BitVec[W] =
  wrap[Z3BitVec[W]](ctx, ctx.checkErr Z3_mk_int2bv(ctx.raw, cuint(W), t.raw))

proc isInt2bv(ctx: Z3Context; a: RawZ3Ast): bool =
  ## by decl kind, never by name (Z3 5.1 names it `int_to_bv`)
  let probe = mkIntVar(ctx, "__f3b_probe")
  let p = ctx.checkErr Z3_mk_int2bv(ctx.raw, 8, probe.raw)
  Z3_get_ast_kind(ctx.raw, a) == Z3_APP_AST and
    Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, Z3_to_app(ctx.raw, a))) ==
    Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, Z3_to_app(ctx.raw, p)))

proc hasBareInt(ctx: Z3Context; a, t: RawZ3Ast): bool =
  ## `t` occurs in `a` other than under an `int2bv`.
  if a == t: return true
  if Z3_get_ast_kind(ctx.raw, a) != Z3_APP_AST: return false
  let app = Z3_to_app(ctx.raw, a)
  if isInt2bv(ctx, a): return false
  for i in 0 ..< int(Z3_get_app_num_args(ctx.raw, app)):
    if hasBareInt(ctx, Z3_get_app_arg(ctx.raw, app, cuint(i)), t): return true

suite "WIN-F3b (c): an int2bv leaf read back through its ites":
  ## Validity over a free `t` is the `int2bv`/`bv2int` search Z3 does not
  ## finish (the F5 shape), so each value is checked at ground `t`, in and
  ## out of each window.
  let tvals = [-300, -129, -128, -1, 0, 1, 127, 128, 255, 256, 70000,
               high(int), high(int) - 1]
  test "the read back is the plain read, signed and unsigned, 8 and 64 bits":
    let ctx = newContext()
    withContext ctx:
      let c = mkBoolVar(ctx, "c")
      let b8 = mkBitVecVar[8](ctx, "b8")
      let b64 = mkBitVecVar[64](ctx, "b64")
      for tv in tvals:
        for t in [mkInt(ctx, tv), mkInt(ctx, tv) * mkInt(ctx, 4) + mkInt(ctx, 3)]:
          for signed in [true, false]:
            for cv in [c, not c]:
              let x8 = ite(c, int2bvOf[8](ctx, t), b8)
              check unsatOf(ctx, cv and
                (bvTermToZ3Int(x8, signed) != plainRead(x8, signed)))
              let x64 = ite(c, b64, int2bvOf[64](ctx, t))
              check unsatOf(ctx, cv and
                (bvTermToZ3Int(x64, signed) != plainRead(x64, signed)))
  test "inside the window the leaf is its Int term":
    let ctx = newContext()
    withContext ctx:
      let t = mkIntVar(ctx, "t")
      let c = mkBoolVar(ctx, "c")
      let b64 = mkBitVecVar[64](ctx, "b64")
      let x = ite(c, int2bvOf[64](ctx, t), b64)
      let rb = bvTermToZ3Int(x, true)
      # the arm is `t` itself inside the window: `t` appears outside any
      # `int2bv` in the read back, where the plain read holds it only inside
      check hasBareInt(ctx, rb.raw, t.raw)
      check not hasBareInt(ctx, plainRead(x, true).raw, t.raw)
  test "a term with no int2bv leaf is the plain read":
    let ctx = newContext()
    withContext ctx:
      let c = mkBoolVar(ctx, "c")
      let x = ite(c, mkBitVecVar[64](ctx, "p"), mkBitVecVar[64](ctx, "q"))
      check astId(ctx, bvTermToZ3Int(x, true).raw) ==
            astId(ctx, plainRead(x, true).raw)
