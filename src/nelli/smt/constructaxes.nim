## RFC-0016 E2b (section 8.1) -- the construct axis, its pinned subset.
##
## The RFC's section 8.1 census plus the child-shape corpus (section 12, about
## 250 cells) is this axis's long-term content: every syntactic construct the
## walker lowers, and every shape a child of one takes. This table is its
## CURRENT, PINNED subset -- the `construct:*` keys that K8a, K8a-gen, K20, K7a
## and the W1 slices already file their records under -- so the axis has cells
## the universe test derives and the existing records evidence, instead of
## orphan records no table names. It grows toward the census by adding rows;
## a row with no record on a leg fails the universe join there.
##
## * a modelled cell is a construct the walk decides, pinned `pinExact` (or a
##   raise the native run reproduces);
## * a refused cell is a construct the walk declines (`pinDecline`), crashes
##   natively (`pinCrash`) or is cut by a cap (`pinCap`), with the kind its
##   pins record.
##
## Not asked per cell: these constructs have NO single decision point. A slice
## test `x in a..b` is lowered where the parser rewrites `contains` on a range,
## a conversion in `convertFloatWidth`, a handler's `as e` in the try lowering,
## a cap where the runtime counts the budget it halts on -- different parsers,
## walkers and counters. So the table is a ledger (as the readonly axis was
## before E3b), joined to its records by `tsymex_0016_universe`.
##
## Recorded but not cells, because no record can evidence them on a leg: the
## two `=trace`/`=destroy` hook keys are walker faults (`coerceIntLit`, P6) and
## a fault is not a decline, and `quit/afterTarget/assertCoveredBy` is a clean
## `sxSat` whose host ends at the splat (INT-22: a harness hazard, not a
## verdict); each stays a `skipCell` in `tsymex_0016_k20_probes*`.
import std/options
import ./admission
import ./errorkind
import ./axis_key

type
  ConstructSite* = enum
    csLowering      ## the construct as the walk lowers it
  ConstructModel* = enum
    cmDecided       ## the walk's verdict on this construct is what native does
  ConstructKey = AxisRow[ConstructSite, ConstructModel]

func decided(names: openArray[string]; why: string): seq[ConstructKey] =
  modelledEach[ConstructSite, ConstructModel]("", names, cmDecided,
                                              {csLowering}, why)

func declines(kind: Option[SymexErrorKind]; names: openArray[string];
              why: string): seq[ConstructKey] =
  refusedEach[ConstructSite, ConstructModel]("", names, kind, why)

func constructRows(): seq[ConstructKey] =
  result.add decided(
    ["k8a-gen/DivLit", "k8a-gen/Udiv", "k8a-gen/Ovf", "k8a-gen/Neg",
     "k8a-gen/F32", "k8a-gen/Except"],
    "K8a-gen (section 10): a generated program of the shape and its " &
    "metamorphic twins agree with the native run")
  result.add decided(
    ["except-as-label", "except-as-raise", "except-plain-label", "raise-let-value",
     "k8a1-plain", "k8a1-as", "k8a1-nested", "k8a1-module", "k8a1-iter"],
    "an `except T as e` handler, a plain one, a raise of a `let` value, and " &
    "the same handlers through a template, a nested try, a module-level " &
    "try and an iterator")
  result.add decided(
    ["nopanic-catch-defect", "nopanic-defect-not-escaping",
     "nopanic-finally-defect",
     "mitems/int16/assertionsOff"],
    "a build with panics or assertions off: a Defect is catchable, a " &
    "`finally` runs, an unchecked write is the native one")
  result.add decided(
    ["block/break/nested", "block/break/forLoopLabel", "stmtListExpr/ifCase",
     "drain/argOrder", "drain/tryNestedProc"],
    "control flow and evaluation order: a labelled break, a statement-list " &
    "expression, the argument drain order, a nested try in a proc")
  result.add decided(
    ["blockExpr/tail", "blockExpr/scoped", "blockExpr/labelled",
     "blockExpr/afterBreak"],
    "a `block` used as an expression (W3-z P14): lowered as a statement-list " &
    "expression in its own scope, labelled or not, and after a `break` out " &
    "of an earlier block statement")
  result.add declines(some(feUnsupportedExprKind), ["blockExpr/breakOut"],
    "a `break` out of a block expression leaves its value unevaluated, which " &
    "the lowering does not model (W3-z P14)")
  result.add decided(
    ["for/inlineIter/break", "for/inlineIter/continue",
     "for/inlineIter/labelledBreak"],
    "a `break`, `continue` or labelled `break` in the body of a `for` over " &
    "an inline iterator: it leaves the whole expansion, resumes after the " &
    "current `yield`, or leaves the labelled block (W3-z P13)")
  result.add decided(
    ["for/inlineIter/yieldShape", "for/inlineIter/finallyOnJump",
     "for/inlineIter/varTuple"],
    "a `for` over an inline iterator whose `yield` sits under a `case`, a " &
    "nested `for` or a `try`; a `finally` around the `yield` runs when the " &
    "for-body breaks, continues or the loop ends; a tuple yield of a `var` " &
    "element written through (PRC-ITER)")
  result.add decided(
    ["for/closureIter/return"],
    "a `return` in a closure iterator a `for` calls ends the loop, through " &
    "any loop or `finally` of the iterator; one in the for-body is the " &
    "routine's own (PRC-ITER)")
  result.add decided(
    ["for/closureIter/finally"],
    "a closure iterator with a `finally`, called by a `for`: Nim calls it, so " &
    "a for-body that leaves the loop (`break`, a routine `return`, a labelled " &
    "`break`, a raise) abandons it and the `finally` never runs; it runs when " &
    "the iterator ends, by its own end, `return` or raise (PRC-ITER-b)")
  result.add decided(
    ["for/inlineIter/exceptYield", "for/closureIter/exceptYield"],
    "a `try ... except` around a `yield`, under a `for`: an inline iterator's " &
    "`except` receives the for-body's raise; a closure iterator is called, " &
    "not on the stack while the body runs, so the raise leaves the loop and " &
    "its `except` never runs, though its own raise is caught (SND-18)")
  result.add declines(some(feUnsupportedStmtKind), ["for/closureIter/valueCall",
                                                    "for/closureIter/defer"],
    "a closure iterator held in a value and called (`let c = it; c()`, " &
    "`finished(c)`) is a state machine object the walk does not model; a " &
    "closure iterator with a `defer` called by a `for` (PRC-ITER)")
  result.add decided(
    ["for/countup", "for/countdown"],
    "`for i in countup(a, b[, step])` / `countdown` over an `int`-like " &
    "counter, modelled by the `for` arm beside `..`: bounds and step read " &
    "once, a step below 1 raises `RangeDefect` (W3-z P15)")
  result.add decided(
    ["for/dotdot/boundOnce"],
    "a `..` / `..<` (or counting iterator) bound Nim's inliner copies (a " &
    "call, arithmetic, a widening conversion, a variant field) is " &
    "evaluated once, before the loop (W3-z P17, CR3 H4)")
  result.add decided(
    ["for/dotdot/boundReread"],
    "a `..` / `..<` / `countup` / `countdown` bound Nim's inliner " &
    "substitutes (a symbol, a field path, a `var` formal, a same-type " &
    "conversion) or binds through its address (`s[k]`) is read on every " &
    "iteration, so a body that writes it moves it (CR3 H4)")
  result.add declines(some(feUnsupportedOp), ["for/dotdot/boundUnstable"],
    "a `for` bound read through an address the body may move (a seq it may " &
    "resize, an index it writes beside the container) is not modelled " &
    "(CR3 H4)")
  result.add decided(["for/table/lenChangedAssertOff"],
    "a Table iterator whose instance has its length `assert` compiled out, " &
    "over a table whose length changed: Nim walks on over the table's slots, " &
    "whose order is the keys' hashes and the capacity; the slot layout is " &
    "simulated (RFC-0016 W-19i) and the walk is exact where it is, a layout " &
    "it does not simulate declines by name. An OrderedTable's walk ends " &
    "after its last entry, whatever the body did there: exact (W-19g)")
  result.add decided(
    ["for/counter/unsigned", "for/counter/narrowSigned"],
    "a loop counter of `..`, `..<`, `countup` or `countdown` is held in its " &
    "own type: an unsigned one wraps, an `int8`/`int16`/`int32` one " &
    "overflows at its own width (W3-z P17, P18)")
  result.add decided(
    ["case/elif/chain", "case/elif/chainElse", "case/elif/expr",
     "case/elif/exprCond", "case/elif/hoisted", "case/elif/orderExpr", "case/elif/orderStmt",
     "case/elif/stmt"],
    "a `case` with `elif` branches, as a statement and as an expression")
  result.add decided(
    ["conv/float32<-float64", "conv/float64<-float32/arg",
     "conv/float64<-float32/var", "conv/float64<-int", "conv/int<-float64"],
    "a float width or int/float conversion, explicit or inserted by the " &
    "compiler (`convertFloatWidth`)")
  result.add decided(
    ["in/slice/char", "in/slice/enum", "in/slice/empty", "in/slice/enum/out", "in/slice/excl",
     "in/slice/excl/unsat", "in/slice/excl/var", "in/slice/excl/var/lowRaise",
     "in/slice/excl/var/u8", "in/slice/excl/var/u8/raise", "in/slice/int", "in/slice/int/unsat",
     "in/slice/int/upper", "in/slice/uint8", "in/slice/uint8/hi",
     "in/slice/varbounds", "notin/slice/char", "notin/slice/enum",
     "notin/slice/int", "notin/slice/int/unsat"],
    "`x in a..b` and `x notin a..b` over int, uint8, char and enum bounds, " &
    "closed and half-open, literal and variable")
  result.add decided(
    ["regex/skipName/limitMatch", "regex/skipName/limitRecursion"],
    "a `std/re` call on a literal or pinned subject whose pattern has a " &
    "`(*SKIP:NAME)` some path runs without its MARK, under " &
    "`(*LIMIT_MATCH=n)` or `(*LIMIT_RECURSION=n)`: the re-run's calls and " &
    "depths are pcre_exec.c's (SND-16, PRC-33 item 4)")
  result.add declines(some(eeUnknownExnType),
    ["panic-raise-unknown", "raise-ref-exception", "raise-value-subtype"],
    "a raise whose exception type is not statically known (a `ref " &
    "Exception` value, a subtype of the declared type, a raised parameter)")
  result.add declines(some(feOpaqueCallUnmodelled), ["signals/handler"],
    "a signal handler is registered through a foreign call the walk cannot " &
    "model")
  result.add decided(
    ["seq/nested/store", "seq/nested/read", "seq/nested/param"],
    "a seq of seqs (RFC-0016 PRC-23 / PRC-34): held leaf-split, `s[i][j] = " &
    "v` stores through the inner seq with the outer index checked first, a " &
    "symbolic outer index reads an inner seq, and a parameter has a witness " &
    "reader")
  result.add decided(["seq/eq/whole"],
    "system's `==` on two seqs of an atom element (RFC-0016 PRC-34): equal " &
    "lengths and element-wise `==`, quantifier free (an unrolled bound, or " &
    "masked data arrays)")
  # --- cache/ and db/: what the verdict cache serves and what `forAll` does
  # with a failing database (RFC-0016 INT-31, INT-33). Not a verdict the walk
  # gives; each stays as fixed (`pinNever`).
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["cache/key/impl"], none(SymexErrorKind),
    "a claim a replay settled is never served after a body the key cannot " &
    "see changes: a foreign body or a proc variable's target keeps it out of " &
    "the cache, and the walk declines what else it cannot read (INT-31)",
    iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["cache/key/toolchain"], none(SymexErrorKind),
    "a claim made under one toolchain is never served to a build under " &
    "another: the key's `|tc=` segment is a digest of the compiler's `lib/` " &
    "tree and binary, so a republish under the same `NimVersion` moves it " &
    "(INT-31)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["concolic/flip/roots"], none(SymexErrorKind),
    "a concolic flip's solve asserts the run-wide facts every walker query " &
    "does (`globalRoots`) under the walker's caps (`checkCapped`), so a " &
    "closure call's result is not free there (INT-33)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["cache/record/gaps"], none(SymexErrorKind),
    "a cached record whose gaps metadata is present but malformed is a miss " &
    "of the whole record, never served with the gaps up to the break " &
    "(INT-32)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["cache/record/notes"], none(SymexErrorKind),
    "a notes record re-saved over another and broken part-way reads back as " &
    "the old record, the new one or nothing, never a mix (INT-38)",
    iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["cache/key/bodiless"], none(SymexErrorKind),
    "a routine with no body of its own (an `importc` one, a forward " &
    "declaration) is keyed at compile time like any other (INT-37)",
    iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["regex/possessive/size"], none(SymexErrorKind),
    "a possessive repeat of a character, type, class or back-reference adds " &
    "nothing to PCRE 8.45's compiled size, as the reader's bound assumes " &
    "(INT-37)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["walk/stmt/stray-findings"], none(SymexErrorKind),
    "a statement's stray lowering taint reaches the findings it filed, so a " &
    "hit solved before the stray was found is a candidate, never a clean " &
    "winner (INT-36)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["walk/exits/groups"], none(SymexErrorKind),
    "every exit group a walk or frame type holds is visited by the stamp and " &
    "the claim, or the build fails; an entry's handler depth cannot change " &
    "once parked (INT-35)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["walk/exits/frames"], none(SymexErrorKind),
    "every walker frame is made by its constructor, which binds its exit " &
    "group to the walk's clock; none is built field by field (INT-35)",
    iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["walk/stmt/stray-claim"], none(SymexErrorKind),
    "no lowering leaves pending taint for another lowering to claim: a debug " &
    "walk stops on one, a release walk keeps it for the statement (INT-37)",
    iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["report/findings/dropped"], none(SymexErrorKind),
    "a finding recorded outside any engine frame, on any thread, is counted " &
    "on the report of the run it happened during, and every renderer shows " &
    "it (INT-36)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["report/findings/nested-merge"], none(SymexErrorKind),
    "a nested run that re-finds its enclosing run's claim at its own call " &
    "site adds no second entry to the enclosing report; the more severe, " &
    "then the stronger claim, is kept (INT-36)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["report/dberrors/run-scoped"], none(SymexErrorKind),
    "a symex DB error is on the report of the run that made it: one made " &
    "outside any run is never on the next run's, a nested run reports its " &
    "own errors and its enclosing run both, and runs on two threads keep " &
    "theirs apart (INT-34)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["cache/record/codec"], none(SymexErrorKind),
    "every soundness, gap, hint, diagnostic, undefined kind, verdict and " &
    "raised sentinel the verdict cache stores round-trips through " &
    "`symex_codec`'s encoding, and a decode refuses what no encode writes, " &
    "a malformed record being a miss (INT-34)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["db/secondary/guard"], none(SymexErrorKind),
    "a failing secondary-corpus write is reported in `dbErrors` (and ends a " &
    "`strictDb` run with a report), never raised out of `forAll` (INT-33)",
    iNever, nrByDesign)
  # --- replay/: the replay child and its wire (RFC-0016 INT-28..INT-30). Not a
  # verdict the walk gives: how the process that confirms a witness behaves.
  # Each stays as hardened (`pinNever`, the host's native fact).
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["replay/child/lifecycle"], none(SymexErrorKind),
    "a replay child's lifecycle: what the SUT starts dies with the child " &
    "however it ends and with the host, and the replay count is exact under " &
    "threads (INT-28)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["replay/child/limits"], none(SymexErrorKind),
    "a replay child runs under memory, process, CPU and file-size limits, " &
    "and a run a limit stops is undecided, not a crash (INT-28)", iNever,
    nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["replay/child/startup"], none(SymexErrorKind),
    "a replay child's start-up: a child that never took its witness is no " &
    "run, the private directory admits its owner alone, no descriptor leaks " &
    "into the re-executed child (INT-29)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["replay/settle/policy"], none(SymexErrorKind),
    "how a replay's ending settles and stores a claim: a kill at the bound " &
    "is stored, an ending from outside the SUT is not, a lossy winner no " &
    "child ran is `rsRefused` and never run in the host, the strongest raise " &
    "per type is stored (INT-32)", iNever, nrByDesign)
  result.add refusedEach[ConstructSite, ConstructModel]("",
    ["replay/wire/codec"], none(SymexErrorKind),
    "the replay wire codec reads a zero-size element, allocates and nests " &
    "only as its bytes and `wireDepthLimit` allow (INT-30)", iNever,
    nrByDesign)
  result.add decided(["uncheckedAssign/diff"],
    "a discriminator written under an unchecked assignment reinterprets the " &
    "object's bytes: the arm's bytes are the overlay's (PRC-53b to PRC-53f, " &
    "exact and native-confirmed); a write the overlay cannot place still " &
    "declines `feUncheckedDiscBytes`")
  # --- cap/: a run cut by a budget (`pinCap`, K7a): the kind its one producing
  # site reports, which `capExpectation` (s8cu_helpers) states per member.
  result.add declines(some(beBudgetExhausted), ["cap/ckLoopUnwind"],
    "the while-loop k-unroll budget is exhausted")
  result.add declines(some(beBudgetExhaustedUnmodelled), ["cap/ckCallDepth"],
    "the call-inlining depth budget is exhausted")
  result.add declines(some(beBudgetExhaustedPrune),
    ["cap/ckFrontier", "cap/ckWalkWork"],
    "the path frontier or the walk work cap prunes the run")
  result.add declines(some(feUnsupportedOp), ["threads/createThread"],
    "`createThread` declines at the call by its stdlib `never` row")
  result.add declines(some(feUnsupportedOpHavoc), ["cap/ckTermWalkRead"],
    "an array read wider than the term walk's cap")
  result.add declines(some(feUnsupportedStmtKind), ["cap/ckTermWalkWrite"],
    "an array write wider than the term walk's cap")
  result.add declines(none(SymexErrorKind), ["panic-overflow-defect"],
    "an uncaught overflow Defect ends the process natively (`pinCrash`): " &
    "no verdict names it")

func buildTable(): AxisTable[ConstructSite, ConstructModel] =
  axisTable[ConstructSite, ConstructModel](axConstruct, constructRows())

const constructAxis* = buildTable()

func admitConstruct*(key: string): Admit[ConstructModel] =
  ## Whether the construct `key` is decided. An unknown key declines
  ## `feUnadmitted`.
  constructAxis.admit(key, csLowering)
