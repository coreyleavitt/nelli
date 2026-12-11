## RFC-0016 K4c (section 8.1): the stdlib-body axis's declined and `never`
## cells, each pinned through `symexFind`, and the declines name their cell.
##
##   * W-47: the four stdlib generic objects are rows (`declined`), and the
##     decline carries the row's cell (the type bridge's catch-all reads the
##     axis; a head with no row is the absent case, the same kind);
##   * STY-02: Table and HashSet iteration order are `never` rows; the
##     walker's declines name them;
##   * STY-06: `algorithm.sort` on a symbolic-length sequence is a `never`
##     row its decline names; concurrency and full Unicode case folding are
##     `never` rows with no declining site yet (allowlisted, see the file);
##   * AUD-11: `rfind` is decided exactly, which is the coverage note's claim.
import std/[unittest, strutils, algorithm, options, tables, sets, deques, times, monotimes]
import nelli/symex
import nelli/smt/errorkind
import nelli/smt/admission
import nelli/smt/stdlib_rows
import ./s8cu_helpers

proc sOpt(o: Option[proc (x: int): int {.closure.}]) =
  if o.isSome: symexTarget("hit")
proc sDq(o: Deque[int]) =
  if o.len == 1: symexTarget("hit")
proc sHS(a: int) =
  var h = initHashSet[int]()
  h.incl a
  h.incl 5
  for x in h:
    if x == 3: symexTarget("hit")
proc sTbl(a: int) =
  var t = initTable[int, int]()
  t[a] = 1
  t[5] = 2
  var first = -1
  for k in t.keys:
    first = k
    break
  if first == 3 and a == 3: symexTarget("hit")
proc sSort(s: seq[int]) =
  # W-36i: a comparator other than `cmp` is walked (it may be no total
  # order); a seq of scalars by `cmp` is modelled at any length (W-36j: a
  # key `cmp(x mod 10, y mod 10)` too); this one is no order at all
  var t = s
  t.sort(proc (x, y: int): int = cmp(x mod 10, y))
  if t.len > 1 and t[0] == 3: symexTarget("hit")
proc sRfind(a: int) =
  let s = if a > 3: "abab" else: "ab"
  if s.rfind('b') == 3 and a == 5: symexTarget("hit")

template declined(sut: untyped; cell: static string; kind: SymexErrorKind) =
  test cell:
    let c = cellKey(axStdlibBody, cell)
    pinDecline(sut, c, kind, needle = render(c))

suite "K4c W-47: stdlib generic objects are rows":
  declined(sOpt, "options.Option/pointerT", feUnsupportedParamType)
  # PRC-42b: `tables.OrderedTable` and `tables.CountTable` are modelled rows
  # (`tests/tsymex_0016_prc42b_ctr.nim`).
  # PRC-42c: `deques.Deque` is a modelled row too (`tests/tsymex_0016_prc42c_deque.nim`);
  # a Deque PARAMETER is decided since PRC-42f (its seq witness).
  test "a Deque parameter is decided (PRC-42f)":
    let f = symexFind(sDq, tLabel("hit"))
    check f.status == sxSat
    check f.trusted

  test "a declined row names a kind and is open work (iModel)":
    for c in stdlibAxis.cells:
      if render(c.cell) in ["stdlib:options.Option/pointerT"]:
        check not c.admitted
        check c.intent == iModel

  test "a head with no row is the absent case with the same kind":
    let a = admitStdlibBody("tables.Table", ssType,
                            absent = some(feUnsupportedParamType))
    check not a.admitted
    check a.decline[0] == some(feUnsupportedParamType)
    check "stdlib:tables.Table" in a.decline[1]

suite "K4c STY-02: iteration order is a never row":
  test "stdlib:sets.HashSet/iterationOrder":
    let c = cellKey(axStdlibBody, "sets.HashSet/iterationOrder")
    pinDecline(sHS, c, feUnsupportedStmtKind, needle = render(c))
  test "stdlib:tables.Table/iterationOrder":
    let c = cellKey(axStdlibBody, "tables.Table/iterationOrder")
    pinDecline(sTbl, c, feTableIterOrder, needle = render(c))
  test "both are never rows":
    var seen = 0
    for c in stdlibAxis.cells:
      if render(c.cell) in ["stdlib:sets.HashSet/iterationOrder",
                            "stdlib:tables.Table/iterationOrder"]:
        inc seen
        check not c.admitted
        check c.intent == iNever
    check seen == 2

suite "K4c STY-06: what the walker cannot model of the stdlib":
  test "stdlib:algorithm.sort/symbolicLength":
    let c = cellKey(axStdlibBody, "algorithm.sort/symbolicLength")
    # PRC-STDROWS: `sort` is walked by body (exact at a concrete length), so
    # a symbolic length declines at the loop unwind. INT-123: the decline is
    # taken at the call, before the walk (`symLenSortArm`): the walk spent
    # the whole work cap (`walkRLimit`, 1e9 units) on the nested unrolls
    # first, 380 s unloaded and past the 900 s bound on a loaded host.
    let t0 = getMonoTime()
    pinDecline(sSort, c, beBudgetExhausted, needle = "maxLoopUnwind")
    let secs = (getMonoTime() - t0).inMilliseconds div 1000
    # The bound is the cost this whole suite once had: 50 s at an older
    # sweep, 153 s at g15base (47538108), before the walk of `sort`'s loops
    # ran to the work cap (650 s at g15, killed at 900 s since). One case of
    # it decided inside that figure again is the pin; over it the decline
    # is being paid for by a walk once more.
    check secs < 153
  test "concurrency and full Unicode case folding are never rows":
    var seen = 0
    for c in stdlibAxis.cells:
      if render(c.cell) in ["stdlib:typedthreads.createThread/concurrency",
                            "stdlib:unicode.toLower/fullCaseFold"]:
        inc seen
        check not c.admitted
        check c.intent == iNever
    check seen == 2

suite "K4c AUD-11: the indexof link covers native terms only":
  test "stdlib:strutils.rfind/indexofLink: rfind is decided exactly":
    let r = pinExact(sRfind, cellKey(axStdlibBody, "strutils.rfind/indexofLink"),
                     domain = sampled([0, 3, 4, 5, 6]))
    check r.status == sxSat
    # The cell is a `never` facet: it stays as it is, and the join accepts
    # only the record that says so (a decided `rfind` is the coverage note).
    pinNever(cellKey(axStdlibBody, "strutils.rfind/indexofLink"),
             r.status == sxSat,
             "rfind is decided exactly; the walker emits neither " &
             "seq.last_indexof nor str.indexof for it")
