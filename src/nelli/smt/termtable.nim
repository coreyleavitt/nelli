## RFC-0016 INT-124b. A per-context table of the terms the query
## preprocessing passes walk.
##
## `loopArmInfeasible` and its kin read each query's roots with about eight
## passes (`divRangeFacts`, `bvOffsetLinks`, ...), each a depth-first walk of
## the whole term DAG that unpacks every node through the Z3 API (a reference
## count taken and released per argument). Successive queries on a path share
## most of their terms, so the same nodes were unpacked again by every pass of
## every query: 220 s of one 290 s walk. The table unpacks a node once, keeps
## its declaration kind and arguments, and lets a pass walk the DAG over
## integer indices. The walk's visiting order is the one the passes had (a
## stack, the roots pushed in order, a node's arguments pushed in order, the
## last popped first, each node once), so each pass sees the same nodes in the
## same order and charges the same.
##
## Scope: AST ids restart in a new Z3 context, so a table belongs to one
## context (`termTableFor`), and its nodes hold that context, which keeps the
## raw pointer from being reused while the table lives. At most
## `maxTermTables` live at once and `resetTermTables` frees them all (a run's
## reset), so none outlives its run by more than the next one.

import std/tables
import z3
import ../thread_state

type
  TermNode* = object
    t*: Z3AnyAst
    expanded*: bool
    id*: int
    isApp*: bool
    kind*: int                ## `Z3_get_decl_kind` of an application, else -1
    nameDone*: bool
    seqSort*: int8            ## 0 unread, 1 not a sequence sort, 2 one
    name*: string             ## `declName`, read on first use (`nodeName`)
    args*: seq[Z3AnyAst]
    argIx*: seq[int32]
    divDone*: bool            ## `divRangeFacts`'s facts of this node are cached
    divFacts*: seq[Z3Bool]
    shapeDone*: bool          ## `rootShape`'s answer for this node is cached
    shapeTerms*: int32        ## distinct terms reachable from this node
    shapeSeq*: bool           ## one of them is of a sequence sort

  ShapeEntry = object
    key: seq[int32]           ## the roots' node indices, in order
    terms: int
    seqMention: bool

  TermTable* = ref object
    ctx*: Z3Context
    shapes: seq[ShapeEntry]   ## the last `maxShapeEntries` multi-root shapes
    nodes*: seq[TermNode]
    byId: Table[int, int32]
    mark: seq[uint32]
    gen: uint32

  TermWalk* = object
    stack: seq[int32]
    gen: uint32

const maxTermTables* = 4
const maxShapeEntries* = 16

var termTables {.threadvar.}: seq[TermTable]

var termTableNodes* {.threadvar.}: int
  ## Nodes interned over the thread's life (a work counter for tests).
var termTableExpansions* {.threadvar.}: int
  ## Nodes unpacked through the Z3 API over the thread's life.

var termShapeWalks* {.threadvar.}: int
  ## Single-root shapes computed by a walk (`rootShape`), over the thread's life.
var termShapeHits* {.threadvar.}: int
  ## Single-root shapes read from the table instead.

proc resetTermTables*() =
  termTables = @[]

proc termTableFor*(ctx: Z3Context): TermTable =
  armThreadStateRelease()  ## RFC-0016 INT-43: the table keeps terms of `ctx`; release it at thread exit, whichever entry ran
  for tt in termTables:
    if tt.ctx.raw == ctx.raw: return tt
  if termTables.len >= maxTermTables:
    termTables.delete(0)
  result = TermTable(ctx: ctx)
  termTables.add result

proc intern*[T: Z3Term](tt: TermTable; t: T): int32 =
  ## The index of `t`'s node, shallow (its arguments are read on first visit).
  ## The node keeps its own reference to the term.
  let id = astId(tt.ctx, t.raw)
  result = tt.byId.getOrDefault(id, -1'i32)
  if result >= 0: return
  result = int32(tt.nodes.len)
  tt.byId[id] = result
  tt.nodes.add TermNode(t: wrap[Z3AnyAst](tt.ctx, t.raw), kind: -1, id: id)
  inc termTableNodes

proc expand*(tt: TermTable; ix: int32) =
  if tt.nodes[ix].expanded: return
  inc termTableExpansions
  let t = tt.nodes[ix].t
  var isApp = false
  var kind = -1
  var args: seq[Z3AnyAst]
  var argIx: seq[int32]
  if getAstKind(t) == akApp:
    isApp = true
    let (d, xs) = unpackApp(t)
    kind = ord(Z3_get_decl_kind(tt.ctx.raw, d))
    args = xs
    argIx = newSeq[int32](xs.len)
    for i, a in xs: argIx[i] = tt.intern(a)
  tt.nodes[ix].isApp = isApp
  tt.nodes[ix].kind = kind
  tt.nodes[ix].args = args
  tt.nodes[ix].argIx = argIx
  tt.nodes[ix].expanded = true

proc nodeName*(tt: TermTable; ix: int32): string =
  ## `declName` of an application node, read once.
  if not tt.nodes[ix].nameDone:
    tt.nodes[ix].name = declName(tt.ctx, unpackApp(tt.nodes[ix].t).decl)
    tt.nodes[ix].nameDone = true
  tt.nodes[ix].name

proc beginWalk*(tt: TermTable; roots: openArray[Z3Bool]): TermWalk =
  ## One walk at a time per table: the visited marks are the table's.
  inc tt.gen
  result.gen = tt.gen
  for r in roots: result.stack.add tt.intern(r)

proc next*(tt: TermTable; w: var TermWalk): int32 =
  ## The next unvisited node (expanded), or -1 when the walk is done.
  while w.stack.len > 0:
    let ix = w.stack.pop()
    if tt.mark.len < tt.nodes.len:
      tt.mark.setLen(max(tt.nodes.len, tt.mark.len * 2))
    if tt.mark[ix] == w.gen: continue
    tt.mark[ix] = w.gen
    tt.expand(ix)
    for a in tt.nodes[ix].argIx: w.stack.add a
    return ix
  -1'i32

proc visited*(tt: TermTable; w: TermWalk; ix: int32): bool =
  ix < int32(tt.mark.len) and tt.mark[ix] == w.gen

proc kindAt*(tt: TermTable; ix: int32): int =
  ## The decl kind of node `ix` (-1 for a non-application).
  tt.expand(ix)
  tt.nodes[ix].kind

proc isSeqSort*(tt: TermTable; ix: int32): bool =
  ## `getSortKind` of node `ix` is a sequence sort, read once.
  if tt.nodes[ix].seqSort == 0:
    tt.nodes[ix].seqSort = if getSortKind(tt.nodes[ix].t) == skSeq: 2'i8 else: 1'i8
  tt.nodes[ix].seqSort == 2

proc rootShape*[T: Z3Term](tt: TermTable; root: T): tuple[terms: int, seqMention: bool] =
  ## RFC-0016 INT-124e. The number of distinct terms reachable from `root`
  ## and whether one is of a sequence sort: what a one-root `queryShape` walk
  ## reports. Both are functions of the term, so the first call walks and
  ## later ones read the node. The walk is `next`'s (the same visit set).
  let ix = tt.intern(root)
  if tt.nodes[ix].shapeDone:
    inc termShapeHits
    return (int(tt.nodes[ix].shapeTerms), tt.nodes[ix].shapeSeq)
  inc termShapeWalks
  inc tt.gen
  var w = TermWalk(gen: tt.gen)
  w.stack.add ix
  var n = 0
  var sq = false
  while true:
    let v = tt.next(w)
    if v < 0: break
    inc n
    if not sq and tt.isSeqSort(v): sq = true
  tt.nodes[ix].shapeTerms = int32(n)
  tt.nodes[ix].shapeSeq = sq
  tt.nodes[ix].shapeDone = true
  (n, sq)

proc rootsShape*(tt: TermTable; roots: openArray[Z3Bool]):
    tuple[terms: int, seqMention: bool] =
  ## RFC-0016 INT-124e. The same for a list of roots: the distinct terms
  ## reachable from any of them. `checkExact` hands one query's roots to each
  ## of its steps' solvers (`ownContextSolver`), and each asked for the
  ## shape again; the last few answers are kept by the roots' node indices
  ## (the same indices, in the same order, are the same set of terms).
  var key = newSeq[int32](roots.len)
  for i, r in roots: key[i] = tt.intern(r)
  for e in tt.shapes:
    if e.key == key:
      inc termShapeHits
      return (e.terms, e.seqMention)
  inc termShapeWalks
  var w = tt.beginWalk(roots)
  while true:
    let v = tt.next(w)
    if v < 0: break
    inc result.terms
    if not result.seqMention and tt.isSeqSort(v): result.seqMention = true
  if tt.shapes.len >= maxShapeEntries: tt.shapes.delete(0)
  tt.shapes.add ShapeEntry(key: key, terms: result.terms,
                           seqMention: result.seqMention)

# RFC-0016 S8ck-r (INF-04): this module's per-thread state goes back to
# default on `releaseSymexThreadState` (src/nelli/thread_state.nim), so
# a thread that exits keeps no term table (and so no Z3 term reference)
# alive. A threadvar added to this module is named here, or
# tsymex_0016_s8ckr_threadstate_audit fails.

proc releaseThreadState() {.nimcall, gcsafe, raises: [].} =
  releaseToDefault(
    termTables, termTableNodes, termTableExpansions,
    termShapeWalks, termShapeHits)

registerThreadStateRelease(releaseThreadState)
