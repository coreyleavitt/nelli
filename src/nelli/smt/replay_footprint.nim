## nelli/smt/replay_footprint -- what a witness replay may read: the replay
## eligibility rules (`replayEligible`, `replayInScope`, `replayReached`) and
## the compile-time footprint scan of the SUT and every routine it reaches
## (globals, hooks, threadvars, nested routines).
##
## RFC-0016 D6: moved out of `symex.nim` unchanged. The `{.compileTime.}`
## memo table `routineFootprints` and the `CacheTable`s (`fileHookMemo`,
## `typeHookMemo`, and the one for runtime files) live here and nowhere else.

import std/[macros, sets, tables, strutils, macrocache, compilesettings]
from std/os import fileExists
from ./check_scan import libRelPath
import ./dsl
import ./scan_kinds
from ./scoped_names import isModuleGlobal, isRoutineGlobal, globalIRName
import ./replayproc

# ---- Witness replay (RFC-0005 S2, §4.2) --------------------------------------
#
# The execution contract behind RFC-0005's SAT relaxation: a `sxSat`/`sxRaised`
# the engine would newly permit on a `scSpurious`-tainted path must first have
# its witness RUN against the real `fn`. S2 lands the substrate only -- the
# outcome type, the target-shaped `replayWitness` macro, the eligibility gate
# and (in `engine/markers.nim`) the stackable capture context. S10 wires it
# into the verdict of BOTH `runSymex` consumers (`symexFind` and the
# `symexFindAllWitnesses` codegen).
#
# WHY A MACRO. Invoking the SUT means splatting a typed witness tuple into its
# parameter list with `var`-param wrapping -- the same codegen
# `assertCoveredBy` does -- and `runSymex` is runtime code with no `fn`. So
# replay runs in macro-generated code AFTER `runSymex` returns (§4.2
# "Plumbing"). `emitReplayWitness` is the macro-time half S10 splices into
# the entry macros, which already hold the parsed `params`.
#
# CONTRACT (§4.2, for §8.1 / S11's migration note): `symexFind` EXECUTES `fn` on
# solver-chosen inputs, where it never ran `fn` before. A `scSpurious` path is
# tainted precisely because it ran through an unmodelled (often effectful:
# `echo`/`writeFile`, #137) call. Effects outside the process (a file written)
# happen for real. Effects inside it do not reach the host.
#
# RFC-0005 S8ct. No replay runs in the host process. A witness on a path the
# model may have wrong can reach anything the real program can: `quit`, a raw C
# `exit`, `abort`, a nil dereference, unbounded recursion, heap exhaustion, a wild
# write. No in-process interception contains the last few, and a corrupted host
# is what must not happen. So each replay runs in a child (`replayproc.nim`) and
# the host keeps only what the child reported: `fork` on POSIX, a re-execution of
# the program on Windows. A replay that cannot get a child does not run, and the
# verdict stays declined (`roDeclined`).
#
# NON-TERMINATION (§4.2). The eligibility gate declines a `dcFabricated` (k-unroll
# survivor) witness without running it. Any other witness may still drive a routine
# the model never walked into a loop: the child is killed past
# `SymexSettings.replayTimeoutMs` (`roTimedOut`). Nothing is left running, so one
# replay's state cannot meet another's.
#
# Re-execution hands the child what the SUT may reach (`replayFootprint`). A SUT
# that may reach what cannot be handed over does not run.

type ReplayFootprint* = object
  ## RFC-0005 S8cb. The state a replay may reach beyond its arguments: the
  ## module-level variables (and C routines of the stdlib) its code names,
  ## transitively. `open`: some code it may run cannot be read, so it may reach
  ## anything. RFC-0005 S8ct: `globals` holds the variables' symbols, which a
  ## re-executed child is handed.
  open*: bool
  why*: string
  globals*: seq[NimNode]
  routines*: seq[NimNode]
    ## RFC-0016 PRC-02. The program's own top-level routines the scan read: the
    ## table a proc value crosses by (`replaywire.nim`).
  methods*: seq[NimNode]
    ## RFC-0016 PRC-02b. Every method the scan read: the bodies the child may
    ## run, which the toolchain's dispatch table is checked against.
  dispatched*: seq[NimNode]
    ## RFC-0016 PRC-02b. The methods the code calls through a dispatcher: the
    ## dispatchers the table is asked about (`methodDispatchRefusal`).
  userRoutines*: seq[NimNode]
    ## RFC-0016 W3-z R7. Every routine of the program the scan read, nested
    ## and generic ones included: the code a replay may run that can name a
    ## module-level variable (`procValueUses`).
  nested*: seq[NimNode]
    ## RFC-0016 W3-z R10. The program's nested routines the scan read inside
    ## a routine it also read (a closure's code): the table's slots after
    ## `routines`, whose addresses only top-level code can take
    ## (`nestedRoutineAddrs`).

func replayEligible*(pathTaint: Taint): bool =
  ## RFC-0005 §4.2 eligibility gate: replay is attempted only for a candidate
  ## whose path taint derives ENTIRELY from `dcFreshSymbol` sites. Read off
  ## `RawResult.pathTaint` (RFC-0005 S1) via the class algebra rather than a
  ## site list: `pathTaint(dcFreshSymbol) == {scSpurious}` and `dcOmitted`
  ## contributes `{}`, while `dcSubstituted`/`dcFabricated`/`dcNoAnswer` all
  ## put `scIncomplete` on the PATH -- so "entirely fresh-symbol" is exactly
  ## "within `pathTaint(dcFreshSymbol)`". A clean path (`{}`) is trivially
  ## eligible. A `dcFabricated` candidate is thereby `roInconclusive` by
  ## construction, at no cost (§0.3: the k-unroll SAT payoff is empty), and
  ## that is the bound on the non-termination hazard.
  ## RFC-0016 K9d-gN: `scAmbient` is not a degrade's channel but the fact the
  ## path read a global's entry value, which the replay gate does not weigh
  ## (the replay is where that value is the host's: `settleCandidate`).
  pathTaint - {scAmbient} <= pathTaint(dcFreshSymbol)

func replayInScope*(target: SymexTarget): bool =
  ## RFC-0005 §4.2 "Defect-flavoured targets": the target kinds replay may
  ## execute. Outside scope the answer is `roInconclusive`, without running.
  ##   * `stkNilAccess` -- never: a raw-`ptr` nil deref is a SIGSEGV, not a
  ##     catchable Defect, and a `ref` nil deref is catchable only under
  ##     nil-checking builds. Executing could kill the caller's process.
  ##   * RFC-0016 INT-27: `--panics:on` declines nothing more. RFC-0005 S10
  ##     declined every target there, because the replay ran in the host and
  ##     a Defect the model never forked (a `scSpurious` path) would have
  ##     ended it. Since S8ct every replay runs in a child (`replayproc.nim`),
  ##     whose ending is its own: a label is reported as it is hit, and a
  ##     Defect is classified at its raise, where Nim calls the child's
  ##     `unhandledExceptionHook` before it ends the process
  ##     (`armReplayPanic`), or by the report Nim then hands
  ##     `onUnhandledException` when the SUT displaced that hook (INT-27b). A
  ##     child that ends before either is `roCrashed`.
  ##   * `stkRaisedExn` for `NilAccessDefect` -- never, for `stkNilAccess`'s
  ##     reason (RFC-0005 S8k). S10 replays an `sxRaised` candidate against
  ##     `tRaisedExn(<its type>)`, and the walker's only producer of that
  ##     type is its nil-dereference fork, whose real run is a SIGSEGV in
  ##     the default build of the pinned toolchain (probed: a `ref` read or
  ##     write through nil, `--nilchecks:on` or not, never reaches an
  ##     `except NilAccessDefect` arm), not a Defect.
  ##   * otherwise every kind (`stkLabel`, the Defect targets, any other
  ##     `stkRaisedExn`): an escaping exception, Defects included, is caught
  ##     by the replay frame and classified.
  case target.kind
  of stkLabel, stkAssertionViolation, stkIndexError, stkFieldDefect: true
  of stkRaisedExn: target.typeFilter != "NilAccessDefect"
  of stkNilAccess: false
  of stkUndefined: false   ## RFC-0016 K10a-target: a witness that reaches
                           ## undefined behaviour is never run (section 9.1
                           ## item 6); the replay would cross it for real.

func replayReached*(target: SymexTarget; hits: HashSet[string];
                    escaped: ref Exception): bool =
  ## RFC-0005 §4.2: did one real execution reach `target`? `hits` is the
  ## execution's own capture frame; `escaped` is the exception that escaped
  ## `fn` (nil when it returned normally). A label counts if it was hit at
  ## all, even if `fn` raised afterwards. The raise kinds mirror what the
  ## walker reports as the finding: an exception ESCAPING the SUT frame
  ## (`routeRaise`'s step 3 -- a handler-caught raise is never a finding),
  ## matched by exact type name for `stkRaisedExn` (the walker's
  ## `typeFilter == typeId` test) and by subtype for the builtin Defects
  ## (`assertCoveredBy`'s precedent).
  case target.kind
  of stkLabel:              target.label in hits
  of stkAssertionViolation: not escaped.isNil and escaped of AssertionDefect
  of stkIndexError:         not escaped.isNil and escaped of IndexDefect
  of stkFieldDefect:        not escaped.isNil and escaped of FieldDefect
  of stkRaisedExn:
    not escaped.isNil and
      (target.typeFilter.len == 0 or $escaped.name == target.typeFilter)
  of stkNilAccess:          false   ## out of scope; never executed
  of stkUndefined:          false   ## RFC-0016 K10a-target: never executed

func unhandledReportName*(report: string): string =
  ## RFC-0016 INT-27b. The exception's name in the report Nim hands
  ## `onUnhandledException` (`reportUnhandledErrorAux`, excpt.nim 2.2.10),
  ## which ends `" [" & e.name & "]\n"`; "" for one that does not (the
  ## no-stack-trace buffer truncates a long message, dropping the tail). The
  ## name is the last bracket: a type name holds no `" ["`, a message may.
  if not report.endsWith("]\n"): return ""
  let open = report.rfind(" [")
  if open < 0: return ""
  result = report[open + 2 ..< report.len - 2]

func replayReachedByName*(target: SymexTarget; name: string): bool =
  ## RFC-0016 INT-27b. `replayReached` for an escaping exception known only by
  ## its name (`e.name`, the raise's type name). `stkRaisedExn` is matched by
  ## that name already; the builtin Defect kinds, which `replayReached` tests
  ## by subtype, are reached only by the Defect's own name, never a subtype's
  ## (it cannot be told from the name), which leaves those unconfirmed.
  if name.len == 0: return false
  case target.kind
  of stkAssertionViolation: name == "AssertionDefect"
  of stkIndexError:         name == "IndexDefect"
  of stkFieldDefect:        name == "FieldDefect"
  of stkRaisedExn:
    target.typeFilter.len == 0 or name == target.typeFilter
  of stkLabel, stkNilAccess, stkUndefined: false

var panicTarget: SymexTarget
var panicArmed = false
var panicHostHook: proc (e: ref Exception) {.nimcall, tags: [], gcsafe,
                                             raises: [].}
var panicHostReport: proc (errorMsg: string) {.nimcall, gcsafe.}

proc replayPanicHook(e: ref Exception) {.nimcall, tags: [], gcsafe,
                                         raises: [].} =
  ## RFC-0016 INT-27. The child's `unhandledExceptionHook` under
  ## `--panics:on`, where Nim calls it at the raise of every Defect, before it
  ## ends the process (`raiseExceptionAux`): no `except` and no `finally` runs
  ## first, so the Defect escapes `fn` exactly as the walker models it (W1-c2,
  ## the S8cu crash channel). One that reaches the target is reported as
  ## reached (`sendReplayHit`), as a label is when it is hit. A hook the
  ## program installed runs after it, as it would natively. Classifying
  ## disarms, so `replayPanicReport` does not classify the same Defect again.
  {.cast(gcsafe).}:
    if panicArmed:
      panicArmed = false
      var reached = false
      try: reached = replayReached(panicTarget, initHashSet[string](), e)
      except Exception: discard
      if reached: sendReplayHit()
    if panicHostHook != nil: panicHostHook(e)

proc replayPanicReport(errorMsg: string) {.nimcall, gcsafe.} =
  ## RFC-0016 INT-27b. The child's `onUnhandledException`. Nim's panic path
  ## (`reportUnhandledError`) calls `unhandledExceptionHook` and then, whatever
  ## that hook is, `onUnhandledException` with the report, before
  ## `rawQuit(1)`. A SUT that wrote `unhandledExceptionHook` while it ran
  ## displaced `replayPanicHook`, which then never classified the Defect (still
  ## armed): it is classified here, by the name the report ends with. Then the
  ## program's own handler runs, or Nim's default (`showErrorMessage`: the
  ## `errorMessageWriter`, else stderr).
  {.cast(gcsafe).}:
    if panicArmed:
      panicArmed = false
      if replayReachedByName(panicTarget, unhandledReportName(errorMsg)):
        sendReplayHit()
    if panicHostReport != nil:
      panicHostReport(errorMsg)
    elif errorMessageWriter != nil:
      errorMessageWriter(errorMsg)
    else:
      try:
        stderr.write(errorMsg)
        stderr.flushFile()
      except Exception: discard

proc armReplayPanic*(target: SymexTarget) =
  ## RFC-0016 INT-27. Called by the replay body inside the child once `fn`'s
  ## arguments are bound, so a Defect a conversion of the witness raises is
  ## not the SUT's. Under `--panics:on` a Defect cannot reach the replay frame
  ## (the process ends at its raise), so the frame's classification is done
  ## by `replayPanicHook` instead, or by `replayPanicReport` when the SUT
  ## displaced that hook (INT-27b). Elsewhere it does nothing: the frame
  ## catches the Defect.
  when buildSemantics.panics:
    panicTarget = target
    panicArmed = true
    if unhandledExceptionHook != replayPanicHook:
      panicHostHook = unhandledExceptionHook
      unhandledExceptionHook = replayPanicHook
    if onUnhandledException != replayPanicReport:
      panicHostReport = onUnhandledException
      onUnhandledException = replayPanicReport

proc disarmReplayPanic*() =
  ## RFC-0016 INT-27. `fn` has returned or raised into the frame: a Defect
  ## after this point is not the SUT's.
  when buildSemantics.panics:
    panicArmed = false

proc formalParamTypes*(fn: NimNode): seq[NimNode] =
  ## RFC-0005 S10. The declared parameter types of the typed proc `fn`, one
  ## per parameter, `var` stripped -- what replay's splat converts the
  ## rendered witness to. Empty when `fn`'s type is not a plain proc type
  ## (the caller then declines to replay).
  let ty = getTypeImpl(fn)
  if ty.kind != nnkProcTy or ty.len == 0 or ty[0].kind != nnkFormalParams:
    return @[]
  for i in 1 ..< ty[0].len:
    let d = ty[0][i]
    var t = d[^2]
    if t.kind == nnkVarTy: t = t[0]
    # RFC-0016 K2c: `openArray[T]`/`varargs[T]` are not types a local can have
    # (`var p: openArray[int]` stops the compile), and the witness renders them
    # as the `seq[T]` they are modelled as, which converts to either at the call.
    # RFC-0016 HRV-81c: `varargs[T, conv]` too (its formal holds `T`s).
    if t.kind == nnkBracketExpr and t.len in 2 .. 3 and
       t[0].kind in {nnkSym, nnkIdent} and
       (t[0].strVal == "varargs" or t.len == 2 and t[0].strVal == "openArray"):
      t = nnkBracketExpr.newTree(bindSym"seq", t[1])
    for _ in 0 ..< d.len - 2: result.add t

proc varImpl(n: NimNode): NimNode =
  ## RFC-0016 W-15. The definition of the variable `n`, or nil when the
  ## compiler cannot give one. A caller treats nil as unknown, never as "no":
  ## a variable whose pragmas cannot be read may be a thread variable or a C
  ## variable, so the footprint is opened (fail closed). Probing every
  ## `nskVar`/`nskLet` shape the scan reaches (module, tuple-unpacked,
  ## macro- and template-injected, threadvar, compileTime, importc, generic
  ## instance locals and `{.global.}`s) found `getImpl` total on them, so the
  ## nil arm is the fail-closed default, not a path a known program takes.
  try: n.getImpl
  except CatchableError: nil

proc isThreadvarSym(n, impl: NimNode): bool =
  ## RFC-0005 S8bo. `n` is the symbol of a `{.threadvar.}` variable; `impl`
  ## is `varImpl(n)`, not nil.
  if n.kind != nnkSym or symKind(n) != nskVar: return false
  if impl.kind != nnkIdentDefs or impl.len < 1 or
     impl[0].kind != nnkPragmaExpr or impl[0].len < 2:
    return false
  for p in impl[0][1]:
    if p.kind in {nnkIdent, nnkSym} and p.strVal == "threadvar": return true
  false

proc routineKey*(r: NimNode): string =
  ## RFC-0005 S8cb. Tells routines apart, including generic instances:
  ## `signatureHash` alone is the same for every routine of a module with the
  ## same parameter types, so a scan keyed by it read only the first of them.
  ## RFC-0016 W3-z R10: and the declaration's position. `symBodyHash` is the
  ## same for two routines of one name whose bodies read alike (every
  ## anonymous routine is `:anonymous`): `proc (v: int): int = v + n` in two
  ## routines, one under `push overflowChecks: off`, shared one memoised
  ## answer (`routineUndefinedMemoised`), so the unchecked one read as checked.
  ## The position is the definition's (`getImpl`), not the node's: a symbol
  ## node carries the position of its use.
  let at =
    try:
      let impl = r.getImpl
      if impl.kind in RoutineNodes: impl.lineInfo else: ""
    except CatchableError: ""
  r.strVal & "#" & r.symBodyHash & "@" & at

type RoutineFootprint* = object
  ## RFC-0005 S8cb. What one routine's own body names (`scanFootprint`).
  ## RFC-0005 S8ct: `why` names what made it open.
  globals*: seq[NimNode]
  callees*: seq[NimNode]
  ownGlobals*: seq[NimNode]
    ## RFC-0016 PRC-02. A `{.global.}` of another routine, which is the child's
    ## own if that routine is one the child runs (`replayFootprint` decides).
  dispatched*: seq[NimNode]
    ## RFC-0016 PRC-02b. The methods this body calls through their dispatcher
    ## (a `procCall` is a static call, so is not one).
  open*: bool
  why*: string

var routineFootprints {.compileTime.}: Table[string, RoutineFootprint]
  ## RFC-0005 S8cb. Per routine (`routineKey`), so that a program's replays
  ## read each of the stdlib routines they share once.

type FileHooks = object
  ## RFC-0016 WIN-I4. The hooks a module declares, by the type each is for.
  all: bool            ## a declaration the scan could not attribute to a type
  types: seq[string]   ## the named types whose hooks the module declares

const fileHookMemo = CacheTable"nelli.symex.fileHook"
  ## RFC-0016 WIN-C. Per file, its `FileHooks` (`encodeFileHooks`).
const typeHookMemo = CacheTable"nelli.symex.typeHook"
  ## RFC-0016 WIN-C. Per declared type, as 1 or 0. Compiler
  ## tables, not `Table`s: a `Table` lookup hashes its key in the compile-time
  ## VM, a loop over the key (a declaration's path and line, 100 characters and
  ## more) that the scan pays at each of the some 400 000 type visits of one
  ## replay test, and a Windows build is the one that makes them.

proc encodeFileHooks(h: FileHooks): NimNode =
  ## A `FileHooks` as a node a `CacheTable` holds: a bracket of the `all`
  ## flag (1 or 0) then each type's name.
  result = newNimNode(nnkBracket)
  result.add newLit(ord(h.all))
  for t in h.types: result.add newLit(t)

proc decodeFileHooks(n: NimNode): FileHooks =
  result.all = n[0].intVal == 1
  for k in 1 ..< n.len: result.types.add n[k].strVal

proc identChar(c: char): bool =
  c in {'a'..'z', 'A'..'Z', '0'..'9', '_'}

proc skipBlanks(text: string; at: int): int =
  result = at
  while result < text.len and text[result] in {' ', '\t'}: inc result

proc readIdent(text: string; at: int): string =
  var j = at
  while j < text.len and identChar(text[j]): inc j
  text[at ..< j]

proc hookTypeAt(text: string; hookAt: int; hook: string): string =
  ## RFC-0016 WIN-I4. The type the hook declaration whose name `hook` starts at
  ## `hookAt` (after the `=`) is for: the first parameter's type, by name; empty
  ## when the text is not a plain `proc`/`func` declaration of a hook for one
  ## named type (anything else is attributed to every type of the module): a
  ## declaration nested in anything (a `when`, a template, a macro, where the
  ## parameter's type may be the enclosing code's own parameter) is not read, and
  ## nor is one whose type is a generic parameter of its own.
  var pre = text[text.rfind('\n', 0, hookAt) + 1 ..< hookAt - 1]
  if pre.len == 0 or pre[0] in {' ', '\t'}: return ""
  pre = pre.strip()
  if pre.endsWith('`'): pre = pre[0 ..< pre.len - 1].strip()
  if pre != "proc" and pre != "func": return ""
  var j = hookAt + hook.len
  if j < text.len and text[j] == '`': inc j
  if j < text.len and text[j] == '*': inc j
  var generics = ""
  if j < text.len and text[j] == '[':
    let from0 = j
    var depth = 0
    while j < text.len:
      if text[j] == '[': inc depth
      elif text[j] == ']':
        dec depth
        if depth == 0:
          inc j
          break
      inc j
    generics = text[from0 ..< min(j, text.len)]
  if j >= text.len or text[j] != '(': return ""
  j = skipBlanks(text, j + 1)
  let nm = readIdent(text, j)
  if nm.len == 0: return ""
  j = skipBlanks(text, j + nm.len)
  if j >= text.len or text[j] != ':': return ""
  j = skipBlanks(text, j + 1)
  if text.continuesWith("var", j) and j + 3 < text.len and
     text[j + 3] in {' ', '\t'}:
    j = skipBlanks(text, j + 3)
  let ty = readIdent(text, j)
  if ty.len == 0 or ty in ["ref", "ptr", "seq", "array", "set", "tuple", "proc",
                           "typedesc", "range", "sink", "lent", "distinct",
                           "object", "openArray", "varargs", "string", "cstring",
                           "int", "float", "bool", "char", "pointer"]:
    return ""
  if generics.len > 0 and
     ty in generics.split({'[', ']', ':', ',', ' ', '\t'}): return ""
  j = skipBlanks(text, j + ty.len)
  if j >= text.len or text[j] notin {';', ')', ',', '['}: return ""
  ty

proc fileHooksOf(text: string): FileHooks =
  ## RFC-0005 S8ct. The hooks `text` names: `=destroy`, `=sink`, `=copy`, `=dup`
  ## or `=trace`. RFC-0016 W3-z R10 follow-up: in one pass over the text, from
  ## one `=` to the next. Five whole-text searches (one per hook, none
  ## stopping) cost the compile-time VM five iterations a byte, and a replay's
  ## scan reads every module of the program it reaches (`types.nim` alone is
  ## 330 kB): past the VM's default iteration limit
  ## (`tsymex_0016_w3z_r10_nestedreplay`).
  ## RFC-0016 WIN-I4: and for which type each is declared, so a module that
  ## declares a hook for one type does not open the footprint of a routine that
  ## reads another. A full-line comment is not a declaration. An occurrence
  ## that is not a plain declaration for a named type is every type's (as the
  ## whole module was before).
  ## RFC-0016 WIN-C. A replay is re-executed (no fork) only where a build
  ## cannot fork, so this scan runs on a Windows build alone, over every module
  ## of every type the program reaches: some 5.7 MB of text for one test, which
  ## at a loop iteration a byte (`find`) spent more than half of the VM's
  ## budget. The text is read eight bytes to an iteration, the eight tested
  ## in straight-line code: the VM counts loop iterations, not operations, so
  ## the same answer costs an eighth of the budget on every platform. Only an
  ## `=` that starts a hook name pays for WIN-I4's attribution.
  var i = 0
  let n = text.len
  template visit(j: int) =
    if text[j] == '=':
      for h in ["destroy", "sink", "copy", "dup", "trace"]:
        if text.continuesWith(h, j + 1):
          let ls = text.rfind('\n', 0, j) + 1
          let b = skipBlanks(text, ls)
          if not (text[b] == '#' and b < j):
            let ty = hookTypeAt(text, j + 1, h)
            if ty.len == 0: result.all = true
            elif ty notin result.types: result.types.add ty
          break
  while i + 8 <= n:
    if text[i] == '=' or text[i + 1] == '=' or text[i + 2] == '=' or
       text[i + 3] == '=' or text[i + 4] == '=' or text[i + 5] == '=' or
       text[i + 6] == '=' or text[i + 7] == '=':
      for j in i ..< i + 8:
        visit(j)
    i += 8
  while i < n:
    visit(i)
    inc i

proc fileHooks(path: string): FileHooks =
  ## RFC-0005 S8ct. A type's hooks must be declared in its module. The macro API
  ## cannot ask a type for its hooks, so the module's text is what is read; one
  ## it cannot read counts as declaring them.
  ## A path with no file behind it (a type declared by code a macro made with
  ## `parseStmt`, which carries a pseudo path, empty under Windows) is not
  ## read at all: the compile-time VM's `readFile` raises past the VM, so the
  ## `try` below cannot catch it and the compiler stops ("cannot open:").
  if path in fileHookMemo: return decodeFileHooks(fileHookMemo[path])
  result = FileHooks(all: true)
  if path.len > 0 and fileExists(path):
    try:
      result = fileHooksOf(readFile(path))
    except CatchableError:
      discard
  fileHookMemo[path] = encodeFileHooks(result)

proc fileDeclaresHook(path, typeName: string): bool =
  ## RFC-0016 WIN-I4. The module at `path` declares a hook for the type
  ## `typeName` (or one it cannot attribute).
  let h = fileHooks(path)
  h.all or typeName in h.types

proc typeMayHaveHook(t: NimNode; seen: var seq[string]): bool =
  ## RFC-0005 S8ct. A program type in `t` (a type, as `getTypeInst` gives it) may
  ## have a hook the compiler inserts calls to, which code in the routine's body
  ## does not name. The stdlib's hooks hold no state of the program's.
  case t.kind
  of nnkSym:
    if symKind(t) != nskType: return false
    if t.typeKind in {ntyBool, ntyChar, ntyString, ntyCstring, ntyPointer,
                      ntyInt .. ntyInt64, ntyFloat .. ntyFloat128,
                      ntyUInt .. ntyUInt64}:
      return false
    if isStdlibDecl(t): return false
    let impl =
      try: t.getImpl
      except CatchableError: newEmptyNode()
    # A type the program declares has a definition. One with none is a builtin
    # constructor (`array`, `seq`), whose hooks are the runtime's.
    if impl.kind != nnkTypeDef: return false
    # Where the type is declared: the symbol's own position is that of the node
    # `getTypeInst` made, which is in this module.
    let at = impl.lineInfoObj
    let key = t.strVal & "@" & at.filename & ":" & $at.line
    if key in typeHookMemo: return typeHookMemo[key].intVal == 1
    if key in seen: return false
    seen.add key
    result = fileDeclaresHook(at.filename, t.strVal)
    if not result: result = typeMayHaveHook(impl[2], seen)
    typeHookMemo[key] = newLit(ord(result))
  of nnkIdent, nnkEmpty, nnkNilLit, nnkCharLit .. nnkFloat128Lit,
     nnkStrLit .. nnkTripleStrLit, nnkType, nnkCommentStmt:
    discard
  of mayScanNoCodeKinds + mayScanStructuralKinds + RoutineNodes + {nnkRecList,
     nnkRecCase, nnkRecWhen, nnkOfInherit, nnkEnumFieldDef}:
    # RFC-0016 K2F-3: a type's structure, or an expression inside one (a range
    # bound): a hook is a type symbol's, read above.
    for c in t:
      if typeMayHaveHook(c, seen): return true
  else:  # k2: fail-closed: true: the type may have a hook, so the routine's footprint is opened
    # RFC-0016 K2F-3 (RFC section 8.1): a type shape not listed may hold a
    # program type this scan cannot see.
    return true

proc isImportedVar(impl: NimNode): bool =
  ## RFC-0005 S8ct. `impl` (`varImpl` of a symbol, not nil) defines a C
  ## variable, as opposed to storage of this program.
  if impl.kind != nnkIdentDefs or impl.len < 1 or
     impl[0].kind != nnkPragmaExpr or impl[0].len < 2:
    return false
  for p in impl[0][1]:
    let head = if p.kind == nnkExprColonExpr: p[0] else: p
    if head.kind in {nnkIdent, nnkSym} and
       head.strVal in ["importc", "importcpp", "header"]:
      return true
  false

proc markOpen(acc: var RoutineFootprint; why: string) =
  acc.open = true
  if acc.why.len == 0: acc.why = why

proc unlistedOpen(acc: var RoutineFootprint; n: NimNode; owner: string) =
  ## RFC-0016 K2F-3. A node kind `scanFootprint` does not list: what it may
  ## reach is not named, so the replay declines.
  acc.markOpen("a `" & $n.kind & "` in `" & owner & "`, which the footprint " &
               "does not read")

proc scanFootprint(n: NimNode; user: bool; owner: string; selfKey: string;
                   acc: var RoutineFootprint) =
  ## RFC-0005 S8cb. See `replayFootprint`. `user`: `n` is code of the program,
  ## not of the stdlib; `owner`: the routine's name.
  case n.kind
  of nnkSym:
    case symKind(n)
    of nskVar, nskLet, nskParam, nskForVar, nskResult:
      # A stdlib `let` cannot change, and its module has initialised by the time
      # a child reaches the call site. A stdlib thread variable is the child's
      # own, as it would be any new thread's.
      let impl = if symKind(n) in {nskVar, nskLet}: varImpl(n) else: nil
      if symKind(n) in {nskVar, nskLet} and impl.isNil:
        acc.markOpen("`" & n.strVal & "`, whose definition cannot be read")
      elif symKind(n) in {nskVar, nskLet} and isThreadvarSym(n, impl):
        if user: acc.globals.add n
      elif symKind(n) in {nskVar, nskLet} and isModuleGlobal(n):
        if isImportedVar(impl):
          # A C variable holds what no marshalling can see. The stdlib's are the
          # C library's (`stdout`), which the child has its own of.
          if user: acc.markOpen("`" & n.strVal & "`, a C variable")
        elif isRoutineGlobal(n):
          # Naming a routine's `{.global.}` from outside that routine does not
          # link: a C `extern` emitted first takes the place of its definition.
          # RFC-0016 W1-m: from inside it does. The child runs that routine
          # itself, so the variable is the child's own, initialised by its
          # own declaration: a state the program can be in, which the walk
          # models as any value of its type. (Declining here refused every
          # re-executed replay of such a SUT, so on Windows its SAT stayed
          # `sxUnknown` where a fork confirmed it.)
          # RFC-0016 PRC-02: the same of a routine nested in, or called by, the
          # one that declares it, as long as the child runs the declaring
          # routine: `replayFootprint` checks that once it has the whole set.
          let o = owner(n)
          if not user or o.kind != nnkSym:
            acc.markOpen("`" & n.strVal & "`, a routine's `{.global.}`")
          elif routineKey(o) != selfKey:
            acc.ownGlobals.add n
        elif user or symKind(n) == nskVar:
          acc.globals.add n
      # RFC-0016 PRC-02. A proc value the program holds names code this scan
      # reads, or came to it through state the wire carries: a routine named
      # in code the scan reads is itself scanned, and the wire writes a proc
      # value only as a routine of the scan (`replaywire.nim`), declining any
      # other, a closure with an environment included.
      # RFC-0016 INT-47. A template body's `except T as e` binds an `e` the
      # semchecker never typed (see `routeScan`): `getTypeInst` on it is a hard
      # "node has no type" error, reached only where a replay is re-executed
      # (Windows). It names no value of a type this scan misses; the expanded
      # copy of the body carries a typed `e`. Such an `e` reports `ntyNone` or
      # `ntyGenericInvocation` (the `ref`-of-exception it was to be), never a
      # type `getTypeInst` can give.
      if user and n.typeKind notin {ntyNone, ntyGenericInvocation}:
        var seen: seq[string]
        if typeMayHaveHook(n.getTypeInst, seen):
          acc.markOpen("`" & n.strVal & "`, of a type whose module declares a hook")
    of nskMethod:
      # RFC-0016 PRC-02b. With a toolchain that emits a per-binary dispatch
      # table the method is read, with every override visible to the entry, and
      # the replay checks the table at run time: a body it lists that no scan
      # read declines (`methodDispatchRefusal`). Stock Nim declines here.
      when hasMethodTable:
        if user:
          acc.callees.add n
          acc.dispatched.add n
          for o in registeredMethods(n.strVal): acc.callees.add o
        else:
          acc.markOpen("`" & n.strVal & "`, a method of the stdlib")
      else:
        # RFC-0016 PRC-02. Not closable: the override that runs depends on the
        # receiver's dynamic type, and the macro API cannot list a method's
        # overrides (they are collected into the dispatcher after this scan).
        # RFC-0016 PRC-02 / probes 3 and 4. The dispatcher is built after every
        # module is semmed and an override may sit in a module the entry cannot
        # see (or twice, in two modules: Nim accepts both and picks one), so no
        # list of overrides can be closed. A fork copies the process and replays
        # it, so the decline names the run that can. `<entry>` is filled in by
        # `replayFootprint`, which knows the routine it was asked about.
        var base = "its first parameter's type"
        let t = n.getTypeImpl
        if t.kind == nnkProcTy and t.len > 0 and t[0].kind == nnkFormalParams and
           t[0].len > 1 and t[0][1].kind == nnkIdentDefs:
          base = t[0][1][^2].repr
        acc.markOpen("`" & n.strVal & "`, a method on `" & base & "`, whose " &
                     "overrides the scan cannot list (one may be declared in a " &
                     "module `<entry>` cannot see; a Linux or macOS run forks " &
                     "and replays it)")
    of nskType:
      # RFC-0005 batch 11. A value no variable holds still has its hooks run: a
      # constructor's or a conversion's temporary, passed on to a callee that
      # consumes it, is destroyed at a call the compiler inserts.
      if user:
        var seen: seq[string]
        if typeMayHaveHook(n, seen):
          acc.markOpen("`" & n.strVal & "`, a type whose module declares a hook")
    else:
      if symKind(n) in userRoutineSymKinds: acc.callees.add n
  of nnkCall, nnkCommand, nnkInfix, nnkPrefix, nnkPostfix, nnkCallStrLit,
     nnkHiddenCallConv:
    # RFC-0016 K2F-3: every call syntax, an operator's and a converter's too:
    # its result is a temporary just the same.
    if user and n.len > 0 and n[0].kind == nnkSym and
       symKind(n[0]) in userRoutineSymKinds:
      # RFC-0005 batch 11. A call's result is a value no variable need hold.
      # The callee's own type, the instance's for a generic: a node of the
      # body need not carry one.
      #
      # RFC-0016 INT-4a. A callee sym the semchecker never typed (the head of a
      # call inside a template body the scan reaches before its expansion)
      # reports `ntyNone`, and `getTypeImpl` on it is the same hard "node has
      # no type" error as the `getTypeInst` guard below, reached only where a
      # replay is re-executed (Windows). It names no result type this scan
      # misses: the expanded copy of the body carries a typed head.
      let pt =
        if n[0].typeKind == ntyNone: newEmptyNode()
        else: n[0].getTypeImpl
      let t =
        if pt.kind == nnkProcTy and pt.len > 0 and pt[0].kind == nnkFormalParams:
          pt[0][0]
        else: newEmptyNode()
      var seen: seq[string]
      if t.kind != nnkEmpty and typeMayHaveHook(t, seen):
        acc.markOpen("a call in `" & owner & "` whose result is of a type " &
                     "whose module declares a hook")
    # RFC-0016 PRC-02: a call through a proc value is read as a call of the
    # routines the scan reads (see the symbol case above).
    if n.kind in {nnkCall, nnkCommand} and n.len == 2 and
       n[0].kind == nnkSym and
       n[0].strVal == "procCall" and isStdlibDecl(n[0]) and
       n[1].kind in nnkCallKinds and
       n[1].len > 0 and n[1][0].kind == nnkSym and
       symKind(n[1][0]) == nskMethod:
      # `procCall m(args)` is a static call of `m`'s own body: no dispatch, so
      # no override can run. Scan `m` as a plain routine.
      acc.callees.add n[1][0]
      for i in 1 ..< n[1].len: scanFootprint(n[1][i], user, owner, selfKey, acc)
    else:
      for c in n: scanFootprint(c, user, owner, selfKey, acc)
  of nnkAsmStmt:
    if user: acc.markOpen("`asm` in `" & owner & "`")
  of nnkPragma:
    for p in n:
      let emits = p.kind == nnkExprColonExpr and
                  p[0].kind in {nnkIdent, nnkSym} and p[0].strVal == "emit"
      if emits and user: acc.markOpen("`emit` in `" & owner & "`")
  of mayScanLeafKinds:
    discard
  of mayScanNoCodeKinds + mayScanStructuralKinds + RoutineNodes - {nnkCall,
     nnkCommand, nnkInfix, nnkPrefix, nnkPostfix, nnkCallStrLit,
     nnkHiddenCallConv, nnkPragma}:
    for c in n: scanFootprint(c, user, owner, selfKey, acc)
  else:
    # RFC-0016 K2F-3 (RFC section 8.1): a kind not listed may reach state the
    # footprint does not name.
    if user: acc.unlistedOpen(n, owner)
    for c in n: scanFootprint(c, user, owner, selfKey, acc)

const runtimeFileMemo = CacheTable"nelli.symex.runtimeFile"
  ## RFC-0016 W3-z R10 follow-up. `isRuntimeCode`'s answer per file, as 1 or
  ## 0. A compiler table, so a lookup is one VM operation, not a loop.

proc isRuntimeFile(path: string): bool =
  ## `isRuntimeCode`, of the file a routine is declared in.
  if path in runtimeFileMemo: return runtimeFileMemo[path].intVal == 1
  let f = path.replace('\\', '/')
  var inSystem = false
  var i = f.find('/')
  while i >= 0 and not inSystem:
    inSystem = f.continuesWith("/lib/system/", i)
    i = f.find('/', i + 1)
  # RFC-0016 PRC-43: also under the configured lib path, whatever its name.
  let rel = libRelPath(f, querySetting(libPath))
  result = inSystem or f.endsWith("/lib/system.nim") or
    rel == "system.nim" or rel.startsWith("system/") or
    f.endsWith("/sysatomics.nim") or f.endsWith("/nelli/engine/markers.nim") or
    f.endsWith("/nelli/engine/opaque_observe.nim")
  runtimeFileMemo[path] = newLit(ord(result))

proc isRuntimeCode(impl: NimNode): bool =
  ## RFC-0005 S8cb. `impl` is in Nim's runtime (`lib/system*`, its atomics) or
  ## nelli's replay markers, whose state is per-thread, or synchronised, or of
  ## no consequence to what the program computes. A variable of it the program
  ## names is still the program's footprint (`scanFootprint`).
  ## RFC-0016 W3-z R10 follow-up: answered once per file (`runtimeFileMemo`),
  ## and `/lib/system/` is looked for by `continuesWith` at each `/`, not
  ## `in`, whose skip table costs the compile-time VM 256 iterations a call
  ## before it reads the path. A replay's footprint asks it of every routine
  ## it reads (`tsymex_0016_w3z_r10_nestedreplay`).
  isRuntimeFile(impl.lineInfoObj.filename)

proc routineFootprint(r: NimNode): RoutineFootprint =
  ## RFC-0005 S8cb. The routine `r`'s own footprint (`routineFootprints`).
  let key = routineKey(r)
  if key in routineFootprints: return routineFootprints[key]
  let user = not isStdlibDecl(r)
  let impl =
    try: r.getImpl
    except CatchableError: newEmptyNode()
  if impl.kind notin RoutineNodes or impl.len <= 6:
    # No definition this scan can read.
    if user: result.markOpen("`" & r.strVal & "`, with no definition to read")
  elif isRuntimeCode(impl):
    discard
  elif impl[6].kind == nnkEmpty:
    # Foreign code. The program's may do anything; the stdlib's are the C
    # library's, whose state the host and the child each have their own of.
    if user: result.markOpen("`" & r.strVal & "`, a foreign routine")
  else:
    scanFootprint(impl[6], user, r.strVal, key, result)
    # RFC-0005 batch 11. A parameter the body never names, or a result it never
    # spells, is still destroyed at the routine's end.
    if user and impl[3].kind == nnkFormalParams and not result.open:
      var seen: seq[string]
      for i in 0 ..< impl[3].len:
        let d = impl[3][i]
        let t = if i == 0: d elif d.len >= 2: d[^2] else: newEmptyNode()
        if t.kind != nnkEmpty and typeMayHaveHook(t, seen):
          result.markOpen("`" & r.strVal & "`, whose signature holds a type " &
                          "whose module declares a hook")
          break
  routineFootprints[key] = result

proc addressable*(r: NimNode): bool =
  ## RFC-0016 PRC-02. `r` can be a proc value: a routine with a body of its own.
  ## A `{.borrow.}` (whose body is the base type's operation, often a magic), a
  ## `magic`, `importc` or `compilerproc` routine, or a generic one has none the
  ## compiler can take the address of (`cast[pointer](==)` is an internal error
  ## for a borrowed `==`), so it is not in the table and a proc value naming it
  ## declines, as one naming any routine the scan did not read does.
  ## RFC-0016 W3-z R10: an anonymous routine (a closure's code) is read too.
  let impl = resolveRoutineOrLambdaImpl(r)
  if impl.isNil or impl.len <= 6: return false
  if impl[6].kind == nnkEmpty: return false
  if impl[2].kind != nnkEmpty: return false
  if impl[4].kind == nnkPragma:
    for p in impl[4]:
      let id = if p.kind == nnkExprColonExpr: p[0] else: p
      if id.kind in {nnkIdent, nnkSym} and
         id.strVal.normalize in ["magic", "importc", "compilerproc", "borrow",
                                 "importcpp", "importobjc", "dynlib"]:
        return false
  true

const footprintSeen = CacheTable"nelli.symex.footprintSeen"
var footprintCalls {.compileTime.}: int

proc replayFootprint*(fn: NimNode): ReplayFootprint =
  ## RFC-0005 S8cb. The state a replay of `fn` may reach. A replay's parameters
  ## and locals are its own, and it reaches anything else through a module-level
  ## variable (or `{.global.}`, or thread variable) named in code it may run: the
  ## routines `fn` names, transitively, the stdlib's included. Open when some of
  ## that code cannot be read: a method, a proc value, a foreign routine or `emit`
  ## of the program, a routine that captures its caller's variables (a nested
  ## routine whose enclosing one the scan never entered), or a value of a type
  ## whose module declares a hook, which the compiler calls without naming it.
  ##
  ## RFC-0005 S8ct: only a re-executed child reads this: `fork` copies everything.
  if fn.kind != nnkSym or symKind(fn) notin userRoutineSymKinds or
     symKind(fn) == nskMethod:
    return ReplayFootprint(open: true, why: "a routine that is not a plain symbol")
  # RFC-0016 W3-z R10 follow-up: a set, not a list. A replay nested in the
  # routine reaches a thousand routines, and a list's membership test made
  # the scan quadratic in them (`tsymex_0016_w3z_r10_nestedreplay`).
  # RFC-0016 WIN-C. The set is a compiler table (`footprintSeen`), one
  # namespace per call: a `HashSet` hashes a key, a routine's path and line
  # and body hash, in the VM at a loop iteration per 64 bytes, and the scan
  # asks it once per call edge of a program (some 10^5): the VM's whole budget
  # on a build that re-executes replays (Windows).
  inc footprintCalls
  let ns = $footprintCalls & "|"
  template seenHas(k: string): bool = (ns & k) in footprintSeen
  template seenIncl(k: string) = footprintSeen[ns & k] = newLit(1)
  var routines: seq[NimNode]
  var ownerGlobals: seq[(NimNode, string)]
  var nestedSeen: seq[NimNode]
  var globalsByName: Table[string, seq[NimNode]]
  var stack = @[fn]
  while stack.len > 0:
    let r = stack.pop()
    let key = routineKey(r)
    if seenHas(key): continue
    seenIncl(key)
    routines.add r
    if not isStdlibDecl(r): result.userRoutines.add r
    if symKind(r) == nskMethod: result.methods.add r
    let f = routineFootprint(r)
    for d in f.dispatched: result.dispatched.add d
    if f.open and not result.open:
      result.open = true
      result.why = f.why.replace("<entry>", fn.strVal)
    if symKind(r) in procValueSymKinds and not isStdlibDecl(r) and
       addressable(r):
      let ro = owner(r)
      if ro.kind != nnkSym or symKind(ro) notin userRoutineSymKinds:
        result.routines.add r      # top level: its address can be named
      else:
        nestedSeen.add r           # W3-z R10: kept when its owner was read
    for g in f.ownGlobals:
      let o = owner(g)
      if o.kind == nnkSym: ownerGlobals.add (g, routineKey(o))
    for g in f.globals:
      # RFC-0016 WIN-C. Held by name, compared by symbol within a name: a list
      # compared each against all of them, the loop iterations of the scan's
      # largest term on a build that re-executes replays (Windows).
      let nm = g.strVal
      var have = false
      for h in globalsByName.getOrDefault(nm):
        if h == g:
          have = true
          break
      if not have:
        result.globals.add g
        globalsByName.mgetOrPut(nm, @[]).add g
    for c in f.callees: stack.add c
  for (g, ok) in ownerGlobals:
    if not seenHas(ok) and not result.open:
      result.open = true
      result.why = "`" & g.strVal & "`, a routine's `{.global.}`"
  for r in routines:
    let o = owner(r)
    if o.kind == nnkSym and
       symKind(o) in userRoutineSymKinds and
       not seenHas(routineKey(o)):
      result.open = true
      if result.why.len == 0:
        result.why = "`" & r.strVal & "`, nested in a routine it may capture from"
  for r in nestedSeen:
    if seenHas(routineKey(owner(r))): result.nested.add r
