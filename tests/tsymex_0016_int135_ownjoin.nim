## RFC-0016 INT-135 -- the short-circuit join (`mergeJoinPaths`) of a body
## that makes the FIRST ownership record of a string heap. The record is three
## arrays in the survivor's heaps that the skip path lacks; `heapMetaExtends`
## compared the key sets and declined, leaving two paths where a body that
## wrote an int joined into one (INT-118 introduced it). The skip side now
## holds "nothing known" (the bits and the known flags false everywhere), so
## the join is an `ite` of each array.
##
## What is pinned is the join itself, on paths built by hand (`heapMetaExtends`,
## `mergeJoinPaths`): a survivor holding the first record joins with a skip
## path that holds none, and the joined heaps read the record only where the
## path proves the guard. A read after the join through the walk still
## declines (the path may not have written), and the side that wrote reads
## its record.
import std/[unittest, strutils, tables, options]
import z3
import nelli/symex
import nelli/smt/types
import nelli/smt/symval
import nelli/smt/walk_types
import nelli/smt/walk_expr
import nelli/smt/runtime_heap
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Obj = object
    n: int
    f: string
  RObj = ref Obj

proc touchS(a: RObj): bool =
  a.f = "xy"
  true
proc touchO(a: RObj): bool =
  a.f = "xy"
  a.f[1] = 'z'
  true
proc touchN(a: RObj): bool =
  a.n = 1
  true

proc joinS(a: RObj; x: int) =
  if a.isNil: return
  if x == 5 and touchS(a): discard
  if x == 6: symexTarget("joinS_hit")
proc joinN(a: RObj; x: int) =
  if a.isNil: return
  if x == 5 and touchN(a): discard
  if x == 6: symexTarget("joinN_hit")

# a read after the join: the path may not have written, so it is unknown (a
# literal's string is the real crash on the writing side, so the body here
# writes an owned one: no crash is possible)
proc readAfter(a: RObj; x: int) =
  if a.isNil or a.f.len < 1 or a.f[0] != 'm': return
  if x == 5 and touchO(a): discard
  inc(a.f[0])
  if x == 5: symexTarget("readAfter_hit")
  else: symexTarget("readAfterSkip_hit")
# the writing side of a chain still reads its own record
proc readInside(a: RObj; x: int) =
  if a.isNil: return
  if x == 5 and touchS(a):
    inc(a.f[0])
    symexTarget("readInside_hit")

proc handPaths(ctx: Z3Context): tuple[skip, arm: Path; r: Z3AnyAst] =
  ## A string heap `H` (ref sort Int), and a survivor that stored a literal's
  ## string at `r` with `strOwnWrite`, as the walk does; the skip path never
  ## stored.
  let intSort = ctx.checkErr Z3_mk_int_sort(ctx.raw)
  let strSort = ctx.checkErr Z3_mk_string_sort(ctx.raw)
  let h0 = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_const(ctx.raw,
    ctx.checkErr Z3_mk_string_symbol(ctx.raw, "H"),
    ctx.checkErr Z3_mk_array_sort(ctx.raw, intSort, strSort)))
  result.r = toAnyAst(mkIntVar(ctx, "r"))
  result.skip = Path(heaps: {"H": h0}.toTable)
  result.arm = Path(heaps: result.skip.heaps)
  let h1 = wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_store(ctx.raw, h0.raw,
    result.r.raw, mkString(ctx, "xy").raw))
  result.arm.heaps["H"] = h1
  let lit = SymVal(kind: svString, str: mkString(ctx, "xy"), strBuf: sbLiteral)
  strOwnWrite(ctx, result.arm, "H", h0, intSort, result.r, lit)

suite "INT-135: a join after the first ownership record":
  test "walker 894 or later":
    check parseInt(symexWalkerVersion) >= 894
  test "a survivor's first record extends a skip path that holds none":
    let ctx = newContext()
    setCurrentContext(ctx)
    let (skip, arm, _) = handPaths(ctx)
    check arm.heaps.len == skip.heaps.len + 3
    check heapMetaExtends(arm, skip)
    check not heapMetaExtends(skip, arm)
  test "the join is one path that reads the record only under the guard":
    let ctx = newContext()
    setCurrentContext(ctx)
    let (skip, arm, r) = handPaths(ctx)
    let cond = mkBoolVar(ctx, "cond")
    let base = Path()
    arm.pc = @[cond]
    skip.pc = @[not cond]
    let joined = mergeJoinPaths(base, cond, @[arm], skip)
    check joined.len == 1
    let m = joined[0]
    check m.heaps.len == arm.heaps.len
    # the guard is not a fact of the joined path: nothing is known of the cell
    check strOwnRead(ctx, m, "H", m.heaps["H"], r).isNone
    # under the guard the record reads, a literal's string
    let g = Path(heaps: m.heaps, pc: @[cond])
    let own = strOwnRead(ctx, g, "H", g.heaps["H"], r)
    check own.isSome
    check Z3_get_bool_value(ctx.raw, simplify(own.get).raw) == Z3_L_FALSE
    # and under the opposite fact nothing is known
    let n = Path(heaps: m.heaps, pc: @[not cond])
    check strOwnRead(ctx, n, "H", n.heaps["H"], r).isNone
  test "a read after the join is unknown, not a crash":
    pinDecline(readAfter, cellKey(faGeneric, "int135_ownjoin"), feUnsupportedOp,
               tLabel("readAfterSkip_hit"))
    check pinFind(readAfter, tNilAccess()).status != sxRaised
  test "the side that wrote reads its record":
    check pinFind(readInside, tNilAccess()).status == sxRaised
