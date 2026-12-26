## RFC-0016 WIN-F6 (prc05l_tableview). A callee that returns an `int` read
## from a `Table[string, O]` binds its result symbol, a fresh 64-bit
## bit-vector (`freshCallRet`), to an Int (the Table's value array). The
## binding was `sbv2int(c) == v` (`reconcileInt`): on Z3 4.13.4 the tail
## walk's checks of `loopbefore_x`, `loopsm_x` and `loopinh_w` cost 6M to
## 12.6M units each with the signed bridge, and the run's tail budget
## (`tailWalkCappedChecks`, 100M) ran out (`ubTailUnverified`, the `sxSat`
## untrusted: 100.03M units for two of them, 64M for the third).
##
## The binding is now `lo <= v <= hi and c == int2bv(v)` (`intBridgeEq`), the
## same relation: `sbv2int(c)` lies in the window, and inside it `int2bv` is
## the inverse of the read. Checked here as a validity at 8, 32 and 64 bits,
## signed and unsigned, and as a shape (no `bv2int` node in the binding).
import std/[unittest, strutils, sets, tables]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers
import z3
import nelli/smt/heap_model
import nelli/smt/lower_expr

var natHits: HashSet[string]

template nat(call: untyped) =
  block:
    symexCaptureBegin()
    try:
      call
    except CatchableError:
      discard
    for h in symexCaptureEnd(): natHits.incl h

template pinF(fn: typed; lbl: static string; nativeHit: bool;
              want: SymexStatusKind) =
  block:
    let r = pinFind(fn, tLabel(lbl))
    var parts: seq[string]
    for e in r.errors: parts.add $e.kind & ": " & e.msg
    checkpoint lbl & " " & $r.status & " [" & parts.join(", ") & "]"
    check (lbl in natHits) == nativeHit
    check r.status == want
    check not (nativeHit and r.status == sxUnsat)
    check not (not nativeHit and r.status == sxSat)
    if want != sxUnknown: check r.trusted

type
  VSm = object
    a, b: int
  O4 = object
    a, b, c, d: int
  Inh = object of RootObj
    a: int

template guardT(rd: untyped): untyped {.dirty.} =
  if t0.len != 1 or "a" notin t0: return
  let x = rd
  if x == 5 or x == 0 or x > 100 or x < -100: return
  var t = t0

proc rdSm(v: VSm; t: var Table[string, VSm]; k: string): int =
  t[k] = VSm(a: 5, b: 5)
  v.a
proc rdBefore(v: O4; t: var Table[string, O4]; k: string): int =
  let b = v.a
  t[k] = O4(a: 5, b: 5)
  b
proc rdInh(v: Inh; t: var Table[string, Inh]; k: string): int =
  t[k] = Inh(a: 5)
  v.a

proc pLoopBefore(t0: Table[string, O4]) =
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = rdBefore(v, t, k)
  if r == 5: symexTarget("loopbefore_w")
  if r == x: symexTarget("loopbefore_x")

proc pLoopInh(t0: Table[string, Inh]) =
  guardT(t0["a"].a)
  var r = 0
  for v in t.mvalues: r = rdInh(v, t, "a")
  if r == 5: symexTarget("loopinh_w")
  if r == x: symexTarget("loopinh_x")

proc pLoopSm(t0: Table[string, VSm]) =
  guardT(t0["a"].a)
  var r = 0
  for k, v in t.mpairs: r = rdSm(v, t, k)
  if r == 5: symexTarget("loopsm_w")
  if r == x: symexTarget("loopsm_x")

for a in [-3, 3, 7, 49]:
  nat(pLoopBefore({"a": O4(a: a)}.toTable))
  nat(pLoopInh({"a": Inh(a: a)}.toTable))
  nat(pLoopSm({"a": VSm(a: a, b: 2)}.toTable))

proc declKindOf(ctx: Z3Context; a: RawZ3Ast): int =
  ord(Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw, Z3_to_app(ctx.raw, a))))

proc hasKind(ctx: Z3Context; a: RawZ3Ast; k: int): bool =
  if Z3_get_ast_kind(ctx.raw, a) != Z3_APP_AST: return false
  if declKindOf(ctx, a) == k: return true
  let app = Z3_to_app(ctx.raw, a)
  for i in 0 ..< int(Z3_get_app_num_args(ctx.raw, app)):
    if hasKind(ctx, Z3_get_app_arg(ctx.raw, app, cuint(i)), k): return true

proc unsatOf(ctx: Z3Context; f: Z3Bool): bool =
  let s = newSolver(ctx)
  s.add f
  s.check() == zsUnsat

template bridgeCase(W: static int; signed: bool) =
  let ctx = newContext()
  withContext ctx:
    let c = mkBitVecVar[W](ctx, "c" & $W)
    let v = mkIntVar(ctx, "v" & $W)
    let cs = liftBV(c, signed)
    let vs = SymVal(kind: svInt, zi: v)
    let eq = retBindEq(cs, vs)
    let plain = wrap[Z3Int](ctx, ctx.checkErr Z3_mk_bv2int(ctx.raw, c.raw, signed)) == v
    check unsatOf(ctx, eq != plain)   # the same relation at every c and v
    let b2iKind = declKindOf(ctx, ctx.checkErr Z3_mk_bv2int(ctx.raw, c.raw, false))
    let i2bKind = declKindOf(ctx, ctx.checkErr Z3_mk_int2bv(ctx.raw, cuint(W), v.raw))
    check not hasKind(ctx, eq.raw, b2iKind)
    check hasKind(ctx, eq.raw, i2bKind)

suite "RFC-0016 WIN-F6: a call's int result binds an Int by its inverse":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 1050

  test "the binding is the bridge's relation, with no bv2int":
    bridgeCase(64, true)
    bridgeCase(64, false)
    bridgeCase(32, true)
    bridgeCase(8, false)

  test "an Int that is a bit-vector's own read meets it unconverted":
    let ctx = newContext()
    withContext ctx:
      let c = liftBV(mkBitVecVar[64](ctx, "cc"), true)
      let d = liftBV(mkBitVecVar[64](ctx, "dd"), true)
      let dz = toSvIntPreserving(d)
      let eq = retBindEq(c, dz)
      check unsatOf(ctx, eq != (c.bv64 == d.bv64))

  test "the tail of a Table slot read through a call is verified (Z3 4.13.4)":
    pinF(pLoopBefore, "loopbefore_x", true, sxSat)
    pinF(pLoopBefore, "loopbefore_w", false, sxUnsat)
    pinF(pLoopSm, "loopsm_x", true, sxSat)
    pinF(pLoopSm, "loopsm_w", false, sxUnsat)
    pinF(pLoopInh, "loopinh_w", true, sxSat)
    pinF(pLoopInh, "loopinh_x", false, sxUnsat)
