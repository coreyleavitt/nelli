## RFC-0016 INT-124b. The per-context term table (`nelli/smt/termtable`) that
## the query preprocessing passes walk, against the walk they had.
##
## `refDivRangeFacts` is the pre-table `divRangeFacts`: a stack of Z3AnyAst,
## a HashSet of ast ids, `unpackApp` at every node. The table's passes must
## return the same facts in the same order, charge the same work, and (the
## point of the table) unpack a node once however many queries read it.

import std/[unittest, sets]
import z3
import nelli/smt/termtable
import nelli/smt/walk_solve
import nelli/smt/lower_expr

proc refDivRangeFacts(ctx: Z3Context; roots: seq[Z3Bool]):
    tuple[ids: seq[string], visited: int] =
  var seen: HashSet[int]
  var stack: seq[Z3AnyAst]
  for r in roots: stack.add toAnyAst(r)
  while stack.len > 0:
    let t = stack.pop()
    let id = astId(ctx, t.raw)
    if id in seen: continue
    seen.incl id
    inc result.visited
    if getAstKind(t) != akApp: continue
    let (decl, args) = unpackApp(t)
    for a in args: stack.add a
    let k = ord(Z3_get_decl_kind(ctx.raw, decl))
    for f in divFactsOfNode(ctx, t, k, args): result.ids.add $f   # text, not ids: a released term's id is recycled

proc tableFacts(ctx: Z3Context; roots: seq[Z3Bool]): seq[string] =
  for f in divRangeFacts(ctx, roots): result.add $f

suite "INT-124b: divRangeFacts over the term table":
  setup:
    resetTermTables()

  test "multi-root queries with shared subterms match the unmemoised walk":
    let ctx = newContext()
    let a = mkIntVar(ctx, "a")
    let b = mkIntVar(ctx, "b")
    let c = mkIntVar(ctx, "c")
    let q = a div b            # shared by three roots
    let r = (a + c) mod (b + mkInt(ctx, 2))
    let v = mkBitVecVar[8](ctx, "v")
    let neg = ctx.checkErr Z3_mk_bv2int(ctx.raw, (-v).raw, false)
    let negI = wrap[Z3Int](ctx, neg)
    let roots = @[q == c, (q + r) > mkInt(ctx, 3), r < q, negI > a,
                  mkBool(ctx, true) and (c div mkInt(ctx, 5) == a)]
    var before = walkerWorkUnits
    for sub in [roots, roots[0 .. 1], @[roots[2]], roots[1 .. 4], @[roots[4], roots[0]]]:
      let want = refDivRangeFacts(ctx, sub)
      before = walkerWorkUnits
      let got = tableFacts(ctx, sub)
      check got == want.ids
      check got.len > 0
      check walkerWorkUnits - before == want.visited * walkerTermUnits

  test "a node is unpacked once however many queries read it":
    let ctx = newContext()
    let a = mkIntVar(ctx, "a")
    let b = mkIntVar(ctx, "b")
    let roots = @[(a div b) == (a mod b), (a div b) > mkInt(ctx, 1)]
    discard tableFacts(ctx, roots)
    let e0 = termTableExpansions
    for i in 0 ..< 10: discard tableFacts(ctx, roots)
    check termTableExpansions == e0
    # a query that adds one root unpacks only that root's new nodes
    discard tableFacts(ctx, roots & @[(a + b) == mkInt(ctx, 7)])
    check termTableExpansions - e0 <= 4

  test "a new context starts a new table (ids restart)":
    let c1 = newContext()
    let c2 = newContext()
    proc build(ctx: Z3Context): seq[Z3Bool] =
      let a = mkIntVar(ctx, "a")
      let b = mkIntVar(ctx, "b")
      @[(a div b) == mkInt(ctx, 1)]
    let r1 = build(c1)
    let r2 = build(c2)
    check tableFacts(c1, r1) == refDivRangeFacts(c1, r1).ids
    check tableFacts(c2, r2) == refDivRangeFacts(c2, r2).ids
    check termTableFor(c1) != termTableFor(c2)
    check termTableFor(c1) == termTableFor(c1)

proc distinctNodes(ctx: Z3Context; roots: seq[Z3Bool]): int =
  ## The unmemoised walk's visit count (a stack and a seen set), no facts.
  var seen: HashSet[int]
  var stack: seq[Z3AnyAst]
  for r in roots: stack.add toAnyAst(r)
  while stack.len > 0:
    let t = stack.pop()
    let id = astId(ctx, t.raw)
    if id in seen: continue
    seen.incl id
    inc result
    if getAstKind(t) != akApp: continue
    for a in unpackApp(t).args: stack.add a

suite "INT-124b: the other passes read the same terms":
  setup:
    resetTermTables()

  test "queryShape counts each distinct term once, as the walk did":
    let ctx = newContext()
    let a = mkIntVar(ctx, "a")
    let b = mkIntVar(ctx, "b")
    let roots = @[(a + b) > mkInt(ctx, 1), (a + b) < mkInt(ctx, 9)]
    check queryShape(ctx, roots).terms == distinctNodes(ctx, roots)
    check queryShape(ctx, roots).terms == distinctNodes(ctx, roots)

  test "bvOffsetLinks charges one visit per term and repeats itself from the table":
    let ctx = newContext()
    let x = mkBitVecVar[8](ctx, "x")
    let v0 = ctx.checkErr Z3_mk_bv2int(ctx.raw, x.raw, false)
    let v1 = ctx.checkErr Z3_mk_bv2int(ctx.raw, (x + mkBitVec[8](ctx, 1'u64)).raw, false)
    let roots = @[wrap[Z3Int](ctx, v0) < mkInt(ctx, 5),
                  wrap[Z3Int](ctx, v1) > mkInt(ctx, 3)]
    var first: seq[string]
    for i in 0 ..< 3:
      let before = walkerWorkUnits
      var facts: seq[string]
      for f in bvOffsetLinks(ctx, roots): facts.add $f
      if i == 0: first = facts
      check facts == first   # its semantics: tsymex_rfc0005_s8bd_remainder
      check walkerWorkUnits - before == distinctNodes(ctx, roots) * walkerTermUnits

  test "passes over a deep shared DAG unpack each node once, however many passes and queries":
    # t_{i+1} = t_i + t_i: 2^n paths, n + 1 distinct terms. The walks before
    # the table unpacked every distinct term once per pass per query: here 5
    # passes x 3 queries = 15 x (n + 4) unpackings; the table does it once.
    let ctx = newContext()
    var t = mkIntVar(ctx, "t")
    for i in 0 ..< 300: t = t + t
    let roots = @[t div mkIntVar(ctx, "b") > mkInt(ctx, 2)]
    let e0 = termTableExpansions
    for q in 0 ..< 3:
      discard divRangeFacts(ctx, roots)
      discard bvOffsetLinks(ctx, roots)
      discard bvIntInverseFacts(ctx, roots)
      discard queryShape(ctx, roots)
      discard seqLenBoundFacts(ctx, roots)
    let nDistinct = distinctNodes(ctx, roots)
    check termTableExpansions - e0 <= nDistinct
    check nDistinct * 15 > 300 * 15   # the figure the pin is traced to

suite "INT-124e: a single root's shape is read once":
  ## `satByModel` and `modelHolds` ask `queryTermCount(ctx, [root])` for each
  ## root of each query against each kept model: 8,456 queries in
  ## `tsymex_0016_prc05nb_undecided_cap`, 449 of 6,968 CPU samples (4.5 s of
  ## 70 s) in the walks that count the same roots again. The count is a
  ## function of the root, so the table keeps it.
  setup:
    resetTermTables()

  test "a cached single-root shape equals the multi-root walk's":
    let ctx = newContext()
    let a = mkIntVar(ctx, "a")
    let b = mkIntVar(ctx, "b")
    let s = mkStringVar(ctx, "s")
    var t = mkIntVar(ctx, "t")
    for i in 0 ..< 40: t = t + t
    let roots = @[(a + b) > mkInt(ctx, 1), (a + b) < mkInt(ctx, 9),
                  t div b > a, len(s) > a, mkBool(ctx, true)]
    for r in roots:
      let one = queryShape(ctx, [r])
      let again = queryShape(ctx, [r])
      let many = queryShape(ctx, [r, r])   # two roots: the walk, never the cache
      check one == many
      check again == many
      check one.terms == distinctNodes(ctx, @[r])
    check queryShape(ctx, [roots[3]]).seqMention
    check not queryShape(ctx, [roots[0]]).seqMention

  test "a root is walked once however often it is counted":
    let ctx = newContext()
    let a = mkIntVar(ctx, "a")
    let b = mkIntVar(ctx, "b")
    let r = (a + b) > mkInt(ctx, 1)
    let w0 = termShapeWalks
    let h0 = termShapeHits
    for i in 0 ..< 25: discard queryTermCount(ctx, [r])
    check termShapeWalks - w0 == 1
    check termShapeHits - h0 == 24
    # multi-root queries are not cached: nothing counted
    discard queryTermCount(ctx, [r, r])
    check termShapeHits - h0 == 24
