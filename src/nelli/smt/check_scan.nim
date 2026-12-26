## RFC-0005 S8cu -- the pure half of the check-option scan: a module's text in,
## the state of the check pragmas at every position out.
##
## RFC-0016 0.10.0 review D5. Nothing here reaches the compiler or the disk: a
## file the scan has to open (an `include`d one, an importer to look for) is
## found and read through a `SourceEnv` the caller passes, so the scan runs on
## literal inputs. `check_options` is the adapter that supplies the compile-time
## one (the project path, the search paths, the compiler's file reader) and
## adds the routine-level reads that need a typed symbol. The census in
## `tests/tsymex_0016_d5_axisdeps.nim` keeps this module free of those calls.
import std/[macros, strutils, tables]
import ./buildprofile
export buildprofile.CheckOption   ## moved to buildprofile (RFC-0016 W1-c1a)

type
  SourceEnv* = object
    ## What the scan asks of the world, as plain procs (the compile-time VM has
    ## no closures to give). `anchor` places a path as the reader wants it ("" when
    ## it cannot be placed); `searchPaths` are the directories an import is
    ## looked for under after the importer's own.
    exists*: proc (path: string): bool {.nimcall.}
    read*: proc (path: string): string {.nimcall.}
    anchor*: proc (path: string): string {.nimcall.}
    searchPaths*: seq[string]
    libDir*: string
      ## RFC-0016 PRC-43. The compiler's `lib/` (`querySetting(libPath)`),
      ## which a `--lib:` override may put under any name; "" leaves only the
      ## spelled `/lib/...` patterns.
    cacheId*: int
      ## 0 for a literal environment (tests): nothing is memoized. A nonzero id
      ## names an environment whose `exists` answers do not change during one
      ## compile (the compiler's own file system), so `resolveInclude` keeps
      ## its answers per (id, includer, relative path).
    defines*: Table[string, bool]
      ## RFC-0016 int6-a2. `defined(x)` as the compiler evaluated it at an
      ## entry macro's call site (`check_options.symexResolveDefine`), by the
      ## name as written. A name absent is undecided. A conditional symbol is
      ## the same at every site of one compile, so the value read there is
      ## the value the scanned module was compiled with.

# Path text, with no file system behind it. Both separators, as the compiler
# reports either on Windows.
func isSep(c: char): bool = c == '/' or c == '\\'

func parentOf*(p: string): string =
  ## The directory part, as `os.parentDir`: "" for a bare name.
  var e = p.len
  while e > 1 and isSep(p[e - 1]): dec e
  var i = e - 1
  while i >= 0 and not isSep(p[i]): dec i
  if i < 0: return ""
  while i > 0 and isSep(p[i - 1]): dec i
  if i == 0: (if e > 1: p[0 ..< 1] else: "")
  else: p[0 ..< i]

func joined*(dir, name: string): string =
  ## `dir / name`.
  if dir.len == 0: name
  elif isSep(dir[^1]): dir & name
  else: dir & "/" & name

func baseName*(p: string): string =
  var i = p.len - 1
  while i >= 0 and not isSep(p[i]): dec i
  p[i + 1 .. ^1]

func stemOf*(file: string): string =
  ## A file name without its extension.
  let dot = file.rfind('.')
  if dot > 0: file[0 ..< dot] else: file

type
  CheckState* = object
    ## Per option, whether it may be off and whether it may be on at a position.
    ## Both, where the scan cannot tell.
    maybeOff*, maybeOn*: set[CheckOption]

  ScanEvent = object
    line, col: int
    st: CheckState

  RoutineDefs = Table[string, seq[int]]
    ## RFC-0016 int6-w. Per routine name (`defKey`), the lines its definitions
    ## start on in one text, at any depth; `expandedAt` for one a template or
    ## macro body spells.

  ScanVisit = object
    ## One reading of one file. A file included twice has two.
    file: string              ## `normalPath`ed
    events: seq[ScanEvent]
    regions: seq[tuple[first, last: int]]   ## template and macro definitions
    parse: int                ## RFC-0016 int6-w: the text as parsed, an index
                              ## into `parsedAsts` (`scannedAst`) and
                              ## `parsedShapes` (`textDisagrees`); -1 for none

  CompileEvent* = object
    ## RFC-0016 int6-a6. A module-level statement that may compile another
    ## module, in text order: an import, or a call (`call`), which a text
    ## scan cannot tell from a macro or template expanding to an import.
    targets*: seq[string]
      ## per module the import names: a user module's path (as `imports`
      ## holds it), `lib:<path>` for a library module found on disk,
      ## `lib?:<name>` for a `std/`/`system/` one not found, `?<name>` for a
      ## name the scan cannot place
    st*: CheckState           ## the state at the statement
    uncertain*: bool          ## under a `when` the scan did not decide, or in
                              ## a module read in several worlds
    call*: bool
    callee*: string
      ## RFC-0016 int6-m6. A call's callee name as `nimIdentNormalize` spells
      ## it (`calleeName`); "" where the callee is not a name
    file*: string
    line*: int

  ModuleScan* = object
    visits: seq[ScanVisit]
    unknown*: string          ## why a part of the module could not be read
    everything*: CheckState   ## the union over every position
    importLeak*: seq[tuple[name: string, opts: set[CheckOption]]]
      ## what an `import` under a push hands the module it names
    imports*: seq[string]     ## user modules it imports, as found on disk
    hiddenPops: seq[tuple[file: string, line: int]]
      ## a `{.pop.}` with no push the scan read: something unseen pushed
    undecidedDefines*: seq[string]
      ## RFC-0016 int6-a2. The names `x` of the `defined(x)` the scan could not
      ## decide (absent from `SourceEnv.defines`) in a `when` that moves the
      ## check state: deciding them may make a position exact.
    events*: seq[CompileEvent]
      ## RFC-0016 int6-a6. What the module may compile, in order: the import
      ## graph's edges as Nim walks them (`check_options` replays them).

  Scanner = object
    res: ModuleScan
    cur, hidden: CheckState
    stack: seq[CheckState]
    ambiguous: int            ## stack entries up to here may not have been pushed
    pending: bool             ## `cur` moved without an event yet
    assume: Table[string, bool]   ## one world's undecided conditions
    forkConds: seq[string]    ## undecided conditions a stack or check pragma is under
    users: Table[string, seq[NimNode]]
    visit: int
    including: seq[string]
    knownPops: seq[tuple[file: string, line: int]]
      ## the first reading's `hiddenPops`, read again with them in view
    candOpen: bool            ## a call before a hidden pop may have pushed
    candSaved: CheckState
    env: SourceEnv            ## where an included or imported file is found and read
    undecided: int            ## RFC-0016 int6-a6: depth under undecided `when`s
    nested: int               ## RFC-0016 int6-a6: depth under a block, loop or
                              ## branch, where no import can stand
    defEpoch: int             ## `scanFile` memo: which `env.defines` this reads
    reads: Table[string, int]
      ## `scanFile` memo: per fork-condition text this scan queried in `assume`,
      ## 0 absent, 1 true, 2 false

const
  defaultOn* = {coField, coOverflow, coRange, coBound, coObj}
  defaultOff* = {coNan, coInf}
  allChecks* = defaultOn + defaultOff
  everyOption* = allChecks + {coAssert}

const commandLineChecks*: CheckState = block:
  ## Read at this module's compilation, when no user `push` is open unless the
  ## user imported nelli under one (then every routine reads as that push).
  let on = buildSemantics.checks
  CheckState(maybeOn: on, maybeOff: everyOption - on)

proc deviation*(st: CheckState): set[CheckOption] =
  ## The options on which the code differs from what the walker models.
  (st.maybeOff * defaultOn) + (st.maybeOn * defaultOff)

var pathIds {.compileTime.}: Table[string, int]
var pathStrs {.compileTime.}: seq[string]
var pathNorms {.compileTime.}: seq[string]
var pathRecent {.compileTime.}: array[8, int]
var pathRecentAt {.compileTime.}: int
  ## The path intern table of the compile-time VM. Every distinct path string
  ## gets one int id (`pathIds` string -> id, `pathStrs` id -> string), and
  ## the path memos are keyed by that id. The map is a bijection on the exact
  ## strings given: an id answers for one string and a string has one id, so
  ## a memo read through an id returns what the same memo keyed by the string
  ## returned. The VM budget counts one iteration per BYTE of a string hash,
  ## and a routine asks about the same few ~100 character paths dozens of
  ## times, so `pathId` first compares the few recent ids' strings (a string
  ## `==` is one VM op, no byte loop) and hashes only on a miss.

proc pathId*(p: string): int =
  for k in 0 ..< pathRecent.len:
    let i = pathRecent[k]
    if i < pathStrs.len and pathStrs[i] == p: return i
  result = pathIds.getOrDefault(p, -1)
  if result < 0:
    result = pathStrs.len
    pathIds[p] = result
    pathStrs.add p
    pathNorms.add ""
  pathRecent[pathRecentAt] = result
  pathRecentAt = (pathRecentAt + 1) mod pathRecent.len

proc memoGet*(memo: var seq[int8]; id: int): int8 =
  ## 0 = absent, 1 = false, 2 = true.
  if id < memo.len: memo[id] else: 0'i8

proc memoSet*(memo: var seq[int8]; id: int; v: bool) =
  while memo.len <= id: memo.add 0'i8
  memo[id] = if v: 2'i8 else: 1'i8

proc normalPath*(p: string): string =
  ## For comparing: Windows reports `\\`. A file is READ by the path as the
  ## compiler reported it, never one rebuilt from this.
  when nimvm:
    let id = pathId(p)
    if pathNorms[id].len > 0: return pathNorms[id]
    result = p.replace('\\', '/')
    pathNorms[id] = result   # "" stays "" and is recomputed: free
  else:
    result = p.replace('\\', '/')

proc libRelPath*(path, libDir: string): string =
  ## RFC-0016 PRC-43. `path` relative to the stdlib directory `libDir`, with
  ## `/` separators, or "" when it is not under it. Compared without case and
  ## across both separators, as `dsl_typebridge.isStdlibDecl` compares: a
  ## `--lib:` override names the directory anything, so stdlib identity is
  ## the configured path and not the spelling `/lib/`.
  if libDir.len == 0: return ""
  var d = normalPath(libDir)
  if not d.endsWith("/"): d.add '/'
  if path.len <= d.len: return ""
  for i in 0 ..< d.len:
    let c = if path[i] == '\\': '/' else: path[i]
    if c.toLowerAscii != d[i].toLowerAscii: return ""
  normalPath(path[d.len .. ^1])

proc merge(a, b: CheckState): CheckState =
  CheckState(maybeOff: a.maybeOff + b.maybeOff, maybeOn: a.maybeOn + b.maybeOn)

proc checksNamed*(name: string): set[CheckOption] =
  case name.toLowerAscii.replace("_", "")
  of "checks": everyOption   # natively, `{.push checks: off.}` drops `assert` too
  of "assertions": {coAssert}
  of "floatchecks": {coNan, coInf}
  of "nanchecks": {coNan}
  of "infchecks": {coInf}
  of "fieldchecks": {coField}
  of "overflowchecks": {coOverflow}
  of "rangechecks": {coRange}
  of "boundchecks": {coBound}
  of "objchecks": {coObj}
  else: {}

proc nameOf*(n: NimNode): string =
  if n.kind in {nnkIdent, nnkSym}: n.strVal
  elif n.kind == nnkAccQuoted and n.len == 1: nameOf(n[0])
  else: ""

proc turnsOn*(v: NimNode): int =
  ## 1 on, 0 off, -1 for a value that is no literal (a `const` is legal).
  case nameOf(v).toLowerAscii
  of "on", "true": 1
  of "off", "false": 0
  else: -1

proc applyTo(st: var CheckState; opts: set[CheckOption]; v: NimNode) =
  let t = turnsOn(v)
  if t != 1: st.maybeOff = st.maybeOff + opts
  if t != 0: st.maybeOn = st.maybeOn + opts
  if t == 1: st.maybeOff = st.maybeOff - opts
  if t == 0: st.maybeOn = st.maybeOn - opts

proc addEvent(sc: var Scanner; n: NimNode) =
  let st = merge(sc.cur, sc.hidden)
  sc.res.everything = merge(sc.res.everything, st)
  let li = n.lineInfoObj
  sc.res.visits[sc.visit].events.add ScanEvent(line: li.line, col: li.column, st: st)
  sc.pending = false

proc applyPragma(sc: var Scanner; n: NimNode; depth = 0) =
  ## In order, as `{.push a, b.}` and an expanded `{.x.}` are read.
  for i in 0 ..< n.len:
    let it = n[i]
    if it.kind == nnkExprColonExpr and nameOf(it[0]).toLowerAscii == "pragma":
      var items: seq[NimNode]
      for j in i + 1 ..< n.len: items.add n[j]
      sc.users[nameOf(it[1])] = items
      return
    if it.kind == nnkExprColonExpr:
      let opts = checksNamed(nameOf(it[0]))
      if opts != {}: applyTo(sc.cur, opts, it[1])
    else:
      let name = nameOf(it)
      if name.toLowerAscii == "push":
        sc.stack.add sc.cur
      elif name.toLowerAscii == "pop":
        if sc.stack.len == 0:
          let here = (file: sc.res.visits[sc.visit].file, line: it.lineInfoObj.line)
          sc.res.hiddenPops.add here
          if sc.candOpen:
            sc.cur = sc.candSaved
            sc.candOpen = false
          elif here in sc.knownPops and sc.res.unknown.len == 0:
            sc.res.unknown = "a `{.pop.}` at " & here.file.baseName & ":" &
              $here.line & " pops a push the scan cannot see"
        elif sc.stack.len > 0:
          let wasAmbiguous = sc.stack.len <= sc.ambiguous
          let top = sc.stack.pop()
          sc.cur = if wasAmbiguous: merge(sc.cur, top) else: top
          sc.ambiguous = min(sc.ambiguous, sc.stack.len)
      elif name in sc.users and depth < 16:
        applyPragma(sc, newTree(nnkPragma, sc.users[name]), depth + 1)

proc decide(c: NimNode; defines: Table[string, bool];
            atoms: var seq[string]): int =
  ## 1 true, 0 false, -1 undecided. A macro cannot evaluate `defined(x)` for a
  ## name it only holds as text: it is decided where the call site evaluated
  ## it (`defines`, RFC-0016 int6-a2), and otherwise undecided, its name added
  ## to `atoms`. Only `defined` of a bare name, `not`, `and`, `or`, `true`,
  ## `false` and the host comparisons below are decided: any other name (a
  ## `const`, `declared(...)`) may resolve differently at another site.
  case c.kind
  of nnkCall, nnkCommand:
    if c.len == 2 and nameOf(c[0]) == "defined" and c[1].kind == nnkIdent:
      let name = c[1].strVal
      if name in defines: return (if defines[name]: 1 else: 0)
      if name notin atoms: atoms.add name
    -1
  of nnkIdent, nnkSym:
    case nameOf(c).toLowerAscii
    of "true": 1
    of "false": 0
    else: -1
  of nnkPar:
    if c.len == 1: decide(c[0], defines, atoms) else: -1
  of nnkPrefix:
    if c.len == 2 and nameOf(c[0]) == "not":
      let d = decide(c[1], defines, atoms)
      if d < 0: -1 else: 1 - d
    else: -1
  of nnkInfix:
    if c.len != 3: return -1
    let a = decide(c[1], defines, atoms)
    let b = decide(c[2], defines, atoms)
    case nameOf(c[0])
    of "and":
      if a == 0 or b == 0: 0 elif a == 1 and b == 1: 1 else: -1
    of "or":
      if a == 1 or b == 1: 1 elif a == 0 and b == 0: 0 else: -1
    of "==", "!=":
      # `hostOS` and `hostCPU` are the target's at macro time too (the one
      # `include "$projectpath/..."` in `system.nim` is under `hostOS`).
      if c[2].kind != nnkStrLit: return -1
      let here =
        case nameOf(c[1])
        of "hostOS": hostOS
        of "hostCPU": hostCPU
        else: return -1
      if (here == c[2].strVal) == (nameOf(c[0]) == "=="): 1 else: 0
    else: -1
  else: -1  # k2: fail-closed: -1 is undecided; walkWhen walks every branch and joins

proc lastLine(n: NimNode): int =
  result = n.lineInfoObj.line
  for c in n: result = max(result, lastLine(c))

proc collectHidden(sc: var Scanner; n: NimNode) =
  ## A check pragma in a template's or a macro's body applies wherever it is
  ## expanded, which the text does not say: from here on, it may apply.
  if n.kind == nnkPragma:
    var probe = Scanner(users: sc.users)
    probe.res.visits.add ScanVisit()
    applyPragma(probe, n)
    let changed = CheckState(
      maybeOff: probe.cur.maybeOff, maybeOn: probe.cur.maybeOn)
    sc.hidden = merge(sc.hidden, changed)
  else:
    for c in n: collectHidden(sc, c)

proc walk(sc: var Scanner; n: NimNode)

var parsedFiles {.compileTime.}:
  Table[string, tuple[text: string, ast: NimNode, parse: int]]
var parsedAsts {.compileTime.}: seq[NimNode]
  ## RFC-0016 int6-w. Every text a scan parsed, in parse order: a `ScanVisit`
  ## names its own by index, so a later read of the same file under another
  ## text does not replace the one it was scanned from. An index and not the
  ## node, so a `ModuleScan` stays a value a `const` can hold.
var parsedShapes {.compileTime.}:
  seq[tuple[text: string, done: bool, lines: int, defs: RoutineDefs]]
  ## RFC-0016 int6-s. Per entry of `parsedAsts`, its text, and once
  ## `textDisagrees` first asks of it, the text's line count and the routines
  ## it defines. Read lazily: only a user module a routine is placed in is
  ## asked, and a count over every visit of every included stdlib file, in
  ## every world `scanModuleText` reads, spent the VM's iteration budget on
  ## the `system.nim` scan alone (`tests/tsymex_0016_int6s_scancost.nim`).

func defKey*(name: string): string =
  ## RFC-0016 int6-w. A routine name as Nim compares identifiers: the first
  ## character as written, the rest without case or underscores.
  nimIdentNormalize(name)

proc defName(n: NimNode): string =
  ## The name a routine definition's first child spells: `p`, `p*`, `` `+` ``.
  case n.kind
  of nnkIdent, nnkSym: n.strVal
  of nnkPostfix: (if n.len == 2: defName(n[1]) else: "")
  of nnkAccQuoted:
    var s = ""
    for c in n: s.add defName(c)
    s
  of nnkPragmaExpr: (if n.len > 0: defName(n[0]) else: "")
  else: ""  # k2: n/a: a name this cannot spell records no definition; textDisagrees says nothing of it and the position is read as before

const expandedAt = 0
  ## RFC-0016 int6 l1. The line `collectDefs` records for a routine a template
  ## or macro body spells: the compiler places such a routine where the body
  ## is expanded (its call site, `{.dirty.}` or not: a template's routines are
  ## injected), not on the line its name is written, so no line of the text
  ## tells it apart. Not a line any routine starts on (lines count from 1).

proc collectDefs(n: NimNode; acc: var RoutineDefs; inBody = false) =
  ## RFC-0016 int6-w. Every routine definition in a parsed text, nested ones
  ## and those inside templates included, by name and starting line; one
  ## inside a template or macro body (`inBody`) at `expandedAt`.
  if n.kind in RoutineNodes and n.kind != nnkLambda and n.len > 0:
    let nm = defName(n[0])
    if nm.len > 0:
      # The definition's line and its name's: a position is either.
      let k = defKey(nm)
      var lines = acc.getOrDefault(k)
      if inBody:
        if expandedAt notin lines: lines.add expandedAt
      else:
        lines.add n.lineInfoObj.line
        if n[0].lineInfoObj.line != n.lineInfoObj.line:
          lines.add n[0].lineInfoObj.line
      acc[k] = lines
  let body = inBody or n.kind in {nnkTemplateDef, nnkMacroDef}
  for c in n: collectDefs(c, acc, body)

proc movesState(n: NimNode): bool =
  ## Does this `when` branch hold a pragma that moves the stack or a check?
  case n.kind
  of nnkPragma:
    for it in n:
      let name = (if it.kind == nnkExprColonExpr: nameOf(it[0]) else: nameOf(it)).toLowerAscii
      if name in ["push", "pop", "pragma"] or checksNamed(name) != {}: return true
    # A user pragma's name: not known here without the scanner, and not worth one.
    n.len == 1 and n[0].kind == nnkIdent
  of nnkStmtList, nnkWhenStmt, nnkElifBranch, nnkElifExpr, nnkElse, nnkElseExpr,
     nnkBlockStmt, nnkIfStmt:
    for c in n:
      if movesState(c): return true
    false
  else: false  # k2: fail-closed: false only skips forkConds; walkWhen still joins the branch

proc readSource*(env: SourceEnv; path: string; text: var string): string =
  ## "" and `text`, or why not. A missing file is reported, not read, and a
  ## file with a source filter is not the text the compiler parsed.
  let at = env.anchor(path)
  if at.len == 0 or not env.exists(at): return "cannot read `" & path & "`"
  text = env.read(at)
  if text.startsWith("#?"): return "`" & path & "` has a source filter"
  ""

proc scanFileRun(sc: var Scanner; path, text: string) =
  sc.res.visits.add ScanVisit(file: normalPath(path), parse: -1)
  let saved = sc.visit
  sc.visit = sc.res.visits.high
  sc.including.add path
  let st = merge(sc.cur, sc.hidden)
  sc.res.everything = merge(sc.res.everything, st)
  sc.res.visits[sc.visit].events.add ScanEvent(line: 0, col: 0, st: st)
  try:
    # Keyed by path, checked by text: hashing a `system.nim`-sized key on every
    # lookup spends the VM's iteration budget.
    if path notin parsedFiles or parsedFiles[path].text != text:
      let ast = parseStmt(text, path)
      parsedAsts.add ast
      parsedShapes.add (text: text, done: false, lines: 0,
                        defs: initTable[string, seq[int]]())
      parsedFiles[path] = (text: text, ast: ast, parse: parsedAsts.high)
    sc.res.visits[sc.visit].parse = parsedFiles[path].parse
    walk(sc, parsedFiles[path].ast)
  except ValueError as e:
    if sc.res.unknown.len == 0:
      sc.res.unknown = "cannot parse `" & path & "`: " & e.msg
  discard sc.including.pop()
  sc.visit = saved
  sc.pending = true

var forkTexts {.compileTime.}: Table[string, bool]
  ## Every condition text any scan added to its `forkConds`: the only texts a
  ## later scan's `assume` can name (`scanModuleText` builds it from them).
var forkGen {.compileTime.}: int
  ## `forkTexts.len`, kept as a count.

type ScanMemo = object
  ## One recorded reading of one file (`scanFile`): what it was entered with,
  ## which fork conditions it queried, and what it did.
  cur, hidden, candSaved: CheckState
  stack: seq[CheckState]
  ambiguous: int
  pending, candOpen, unknownEmpty, undecidedPos, nestedZero: bool
  forkConds: seq[string]
  forkGen: int
  reads: Table[string, int]
  # the delta, and the state the reading left
  visits: seq[ScanVisit]
  everything: CheckState
  importLeak: seq[tuple[name: string, opts: set[CheckOption]]]
  events: seq[CompileEvent]
  hiddenPops: seq[tuple[file: string, line: int]]
  imports, undecidedDefines: seq[string]
  unknown: string
  xcur, xhidden, xcandSaved: CheckState
  xstack: seq[CheckState]
  xambiguous: int
  xpending, xcandOpen: bool
  xforkConds: seq[string]
  xusers: Table[string, seq[NimNode]]

var scanMemos {.compileTime.}: Table[string, seq[ScanMemo]]
var memoDefines {.compileTime.}: Table[string, bool]
var memoDefEpoch {.compileTime.}: int

proc memoFits(m: ScanMemo; sc: Scanner): bool =
  if m.forkGen != forkGen or m.cur != sc.cur or m.hidden != sc.hidden or
     m.ambiguous != sc.ambiguous or m.pending != sc.pending or
     m.candOpen != sc.candOpen or m.stack != sc.stack or
     m.forkConds != sc.forkConds or
     m.unknownEmpty != (sc.res.unknown.len == 0) or
     m.undecidedPos != (sc.undecided > 0) or m.nestedZero != (sc.nested == 0):
    return false
  if m.candOpen and m.candSaved != sc.candSaved: return false
  for t, v in m.reads:
    let got = if t notin sc.assume: 0 elif sc.assume[t]: 1 else: 2
    if got != v: return false
  true

proc scanFileMemo(sc: var Scanner; path, text, key: string) =
  ## `scanFileRun`, remembered. EXACTNESS. The reading is a function of: the
  ## file's parsed text (`key` names its parse index and path), the includer
  ## chain (`key`: cycle checks and relative includes read it), `env` (fixed
  ## for a nonzero `cacheId`; its `defines` by `key`'s epoch), and the scanner
  ## fields it reads on entry, each compared in `memoFits`: cur, hidden, stack,
  ## ambiguous, pending, forkConds, candOpen (and candSaved when open), whether
  ## `unknown` is empty (it only guards first-wins writes), whether `undecided`
  ## and `nested` are nonzero (they only reach `uncertain` and the import-level
  ## test), `users` (empty, or the memo is skipped), `knownPops` (empty, or
  ## skipped), and `assume` as projected on the fork conditions the reading
  ## queried (`reads`: an absent read is tracked for any text in `forkTexts`,
  ## the only texts an `assume` can name; `forkGen` pins that set). Its
  ## effects are appends (visits, importLeak, events, hiddenPops), first-wins
  ## `unknown`, deduplicating appends (imports, undecidedDefines: recorded
  ## against an empty list and deduplicated on replay), a union (`everything`:
  ## recorded from empty), and the scanner state it leaves; replay applies the
  ## same effects in the same order. A frame that grew `forkTexts` is not kept.
  var m = ScanMemo(cur: sc.cur, hidden: sc.hidden, candSaved: sc.candSaved,
    stack: sc.stack, ambiguous: sc.ambiguous, pending: sc.pending,
    candOpen: sc.candOpen, unknownEmpty: sc.res.unknown.len == 0,
    undecidedPos: sc.undecided > 0, nestedZero: sc.nested == 0,
    forkConds: sc.forkConds, forkGen: forkGen)
  if key in scanMemos:
    for i in 0 ..< scanMemos[key].len:
      if memoFits(scanMemos[key][i], sc):
        let r = scanMemos[key][i]
        sc.res.visits.add r.visits
        sc.res.everything = merge(sc.res.everything, r.everything)
        sc.res.importLeak.add r.importLeak
        sc.res.events.add r.events
        sc.res.hiddenPops.add r.hiddenPops
        for x in r.imports:
          if x notin sc.res.imports: sc.res.imports.add x
        for x in r.undecidedDefines:
          if x notin sc.res.undecidedDefines: sc.res.undecidedDefines.add x
        if m.unknownEmpty: sc.res.unknown = r.unknown
        sc.cur = r.xcur
        sc.hidden = r.xhidden
        sc.stack = r.xstack
        sc.ambiguous = r.xambiguous
        sc.pending = r.xpending
        sc.forkConds = r.xforkConds
        sc.users = r.xusers
        sc.candOpen = r.xcandOpen
        sc.candSaved = r.xcandSaved
        for t, v in r.reads: sc.reads[t] = v
        return
  let outerReads = sc.reads
  let ev0 = sc.res.everything
  let imp0 = sc.res.imports
  let und0 = sc.res.undecidedDefines
  let v0 = sc.res.visits.len
  let l0 = sc.res.importLeak.len
  let e0 = sc.res.events.len
  let h0 = sc.res.hiddenPops.len
  let unk0 = sc.res.unknown
  sc.res.everything = CheckState()
  sc.res.imports = @[]
  sc.res.undecidedDefines = @[]
  sc.reads = initTable[string, int]()
  scanFileRun(sc, path, text)
  m.reads = sc.reads
  m.visits = sc.res.visits[v0 .. ^1]
  m.everything = sc.res.everything
  m.importLeak = sc.res.importLeak[l0 .. ^1]
  m.events = sc.res.events[e0 .. ^1]
  m.hiddenPops = sc.res.hiddenPops[h0 .. ^1]
  m.imports = sc.res.imports
  m.undecidedDefines = sc.res.undecidedDefines
  m.unknown = if m.unknownEmpty: sc.res.unknown else: ""
  m.xcur = sc.cur
  m.xhidden = sc.hidden
  m.xstack = sc.stack
  m.xambiguous = sc.ambiguous
  m.xpending = sc.pending
  m.xforkConds = sc.forkConds
  m.xusers = sc.users
  m.xcandOpen = sc.candOpen
  m.xcandSaved = sc.candSaved
  # restore the outer lists, then fold the frame in
  sc.res.everything = merge(ev0, m.everything)
  sc.res.imports = imp0
  for x in m.imports:
    if x notin sc.res.imports: sc.res.imports.add x
  sc.res.undecidedDefines = und0
  for x in m.undecidedDefines:
    if x notin sc.res.undecidedDefines: sc.res.undecidedDefines.add x
  sc.reads = outerReads
  for t, v in m.reads: sc.reads[t] = v
  discard unk0
  if m.forkGen == forkGen:
    scanMemos.mgetOrPut(key, @[]).add m

proc scanFile(sc: var Scanner; path, text: string) =
  when nimvm:
    if sc.env.cacheId != 0 and sc.knownPops.len == 0 and sc.users.len == 0:
      if sc.including.len == 0:
        if sc.env.defines != memoDefines:
          memoDefines = sc.env.defines
          inc memoDefEpoch
        sc.defEpoch = memoDefEpoch
      var parse = -1
      try:
        if path notin parsedFiles or parsedFiles[path].text != text:
          let ast = parseStmt(text, path)
          parsedAsts.add ast
          parsedShapes.add (text: text, done: false, lines: 0,
                            defs: initTable[string, seq[int]]())
          parsedFiles[path] = (text: text, ast: ast, parse: parsedAsts.high)
        parse = parsedFiles[path].parse
      except ValueError:
        discard
      if parse >= 0:
        var key = path & "\0" & $parse & "\0" & $sc.defEpoch
        for f in sc.including: key.add "\0" & f
        scanFileMemo(sc, path, text, key)
        return
  scanFileRun(sc, path, text)

proc includePathOf*(n: NimNode): string =
  case n.kind
  of nnkStrLit, nnkRStrLit, nnkTripleStrLit: n.strVal
  of nnkIdent, nnkSym: n.strVal
  of nnkInfix:
    if n.len == 3 and nameOf(n[0]) == "/":
      let a = includePathOf(n[1])
      let b = includePathOf(n[2])
      if a.len > 0 and b.len > 0: a & "/" & b else: ""
    else: ""
  of nnkPrefix:
    if n.len == 2 and nameOf(n[0]) == "./": includePathOf(n[1]) else: ""
  else: ""  # k2: fail-closed: "": scanInclude sets res.unknown

var resolvedIncludes {.compileTime.}: Table[string, string]
  ## `resolveInclude` per (env id, includer, relative path). The walk of
  ## directories above the includer costs a path split and a file probe per
  ## level, and every world re-reads every include. Exact: the answer is a
  ## function of those three alone for an environment with a nonzero `cacheId`.

proc resolveIncludeUncached(env: SourceEnv; fromFile, rel: string): string =
  let name = if rel.endsWith(".nim"): rel else: rel & ".nim"
  var dir = fromFile.parentOf
  while dir.len > 0:
    let cand = dir.joined(name)
    if env.exists(cand): return cand
    let up = dir.parentOf
    if up == dir: break
    dir = up
  ""

proc resolveInclude*(env: SourceEnv; fromFile, rel: string): string =
  ## Beside the including file, then under each directory above it (`include
  ## system/x` from `lib/system.nim`, `std/private/x` from anywhere under `lib`).
  when nimvm:
    if env.cacheId != 0:
      let key = $env.cacheId & "\0" & fromFile & "\0" & rel
      if key in resolvedIncludes: return resolvedIncludes[key]
      result = resolveIncludeUncached(env, fromFile, rel)
      resolvedIncludes[key] = result
      return
  resolveIncludeUncached(env, fromFile, rel)

proc scanInclude(sc: var Scanner; n: NimNode) =
  var fromFile = sc.including[^1]
  let rel = includePathOf(n)
  let path = if rel.len > 0: resolveInclude(sc.env, fromFile, rel) else: ""
  if path.len == 0:
    if sc.res.unknown.len == 0:
      sc.res.unknown = "cannot place `include " & n.repr & "` from `" & fromFile & "`"
    return
  for f in sc.including:
    if normalPath(f) == normalPath(path):
      if sc.res.unknown.len == 0:
        sc.res.unknown = "`" & path & "` includes itself"
      return
  var text: string
  let why = readSource(sc.env, path, text)
  if why.len > 0:
    if sc.res.unknown.len == 0: sc.res.unknown = why
    return
  scanFile(sc, path, text)

const unlistedImport = "\0unknown-import"
  ## RFC-0016 K2F-3. An import whose path the scan cannot read: the module's
  ## options are unknown (`noteImport`, `recordImports`).

proc unpragma(n: NimNode): NimNode =
  ## RFC-0016 K2F-3, W4 round 11: `x {.all.}` is `x`. The parser binds an
  ## import's pragma to the last path component (`import std/sequtils {.all.}`
  ## is `std/(sequtils {.all.})`, not a pragma around the path) or to the
  ## alias (`as sq {.all.}`): the pragma widens what is imported, never which
  ## module or name. Every reader of an import path goes through
  ## `importPathOf`, which unwraps it at each component.
  if n.kind == nnkPragmaExpr and n.len > 0: n[0] else: n

proc importPathOf(n: NimNode): string =
  ## The module an import item names: `a`, `./a`, `../a`, `a/b`, `"a.nim"`,
  ## the module of `a as b`. "" for a bracket (`recordImports` reads
  ## `a/[b, c]` itself) or a path whose part is not placed; `unlistedImport`
  ## for a shape not listed (RFC-0016 K2F-3), at any component. `x {.all.}`
  ## at any component is `x` (`unpragma`).
  let n = unpragma(n)
  case n.kind
  of nnkInfix:
    if n.len != 3: return unlistedImport
    case nameOf(n[0])
    of "as": importPathOf(n[1])
    of "/":
      let a = importPathOf(n[1])
      let b = importPathOf(n[2])
      if a == unlistedImport or b == unlistedImport: unlistedImport
      elif a.len > 0 and b.len > 0: a & "/" & b
      else: ""
    else: ""
  of nnkPrefix:
    if n.len != 2: return unlistedImport
    let b = importPathOf(n[1])
    if b == unlistedImport: unlistedImport
    elif b.len == 0: ""
    else:
      case nameOf(n[0])
      of "./": b
      of "../": "../" & b
      else: ""
  of nnkIdent, nnkSym, nnkStrLit, nnkRStrLit, nnkTripleStrLit: n.strVal
  of nnkBracket: ""
  else: unlistedImport

proc importedNames(n: NimNode; into: var seq[string]) =
  ## The stem of each module an import item names (`importPathOf`), for the
  ## leak of a push the import is under. RFC-0016 K2F-3 (RFC section 8.1): a
  ## shape not listed has no name the leak could land on; `unlistedImport`
  ## makes the module's options unknown instead.
  if n.kind == nnkInfix and n.len == 3 and n[2].kind == nnkBracket:
    for c in n[2]: importedNames(c, into)
    return
  let p = importPathOf(n)
  if p == unlistedImport or p.len == 0: into.add unlistedImport
  else: into.add p.baseName.stemOf

proc noteImport(sc: var Scanner; n: NimNode) =
  ## What is pushed here reaches a module first compiled by this import, and what
  ## that module imports in turn.
  let opts = deviation(merge(sc.cur, sc.hidden)) - deviation(commandLineChecks)
  if opts == {}: return
  var names: seq[string]
  if n.kind == nnkImportStmt:
    for c in n: importedNames(c, names)
  elif n.len > 0:
    importedNames(n[0], names)
  for nm in names:
    if nm == unlistedImport:
      if sc.res.unknown.len == 0:
        sc.res.unknown = "an import under a push whose module cannot be named: `" &
                         n.repr & "`"
      continue
    sc.res.importLeak.add (name: nm, opts: opts)

proc isOwnSource*(path: string): bool =
  ## Nelli itself: `src/nelli.nim` and everything under `src/nelli/`.
  const src = normalPath(currentSourcePath().parentOf.parentOf.parentOf)
  let p = normalPath(path)
  p == src & "/nelli.nim" or p.startsWith(src & "/nelli/")

var libraryFileMemo {.compileTime.}: seq[int8]
var libraryFileMemoDir {.compileTime.}: string
  ## `libraryFileMemo` holds the answers for this `libDir` alone (0 = absent,
  ## 1 = false, 2 = true): a new `libDir` empties it. One hash per ask.
  ## `isLibraryFile` per (path, libDir). Each `in` below is a substring search
  ## whose skip table costs hundreds of VM loop iterations, and the question is
  ## asked for the same few paths by every routine the compile walk registers
  ## (the compile-time VM's iteration limit, on the replay suites).

proc isLibraryFileRaw(path: string; libDir: string): bool =
  if libRelPath(path, libDir).len > 0: return true
  let p = "/" & normalPath(path)     # a relative `_deps/...` as well
  "/lib/pure/" in p or "/lib/std/" in p or "/lib/core/" in p or
    "/lib/impure/" in p or "/lib/system" in p or "/lib/packages/" in p or
    "/lib/deprecated/" in p or "/lib/posix/" in p or "/lib/windows/" in p or
    "/lib/js/" in p or "/lib/wrappers/" in p or "/.nimble/" in p or
    "/_deps/" in p or "/pkgs2/" in p or "/pkgs/" in p or isOwnSource(p)

proc isLibraryFile*(path: string; libDir = ""): bool =
  ## The stdlib and installed packages: not the program's own modules.
  ## RFC-0016 PRC-43: the stdlib is also whatever is under `libDir`.
  if libDir != libraryFileMemoDir:
    libraryFileMemo.setLen(0)
    libraryFileMemoDir = libDir
  let m = libraryFileMemo.memoGet(pathId(path))
  if m != 0: return m == 2
  result = isLibraryFileRaw(path, libDir)
  libraryFileMemo.memoSet(pathId(path), result)

const stdlibDirs = ["pure", "core", "arch", "pure/collections",
                    "pure/concurrency", "pure/unidecode", "impure", "wrappers",
                    "wrappers/linenoise", "windows", "posix", "js",
                    "deprecated/pure", "std"]
  ## RFC-0016 int6-a6. Where the compiler looks for `std/x` under `lib/`
  ## (its `stdlibDirs`, then `lib/std` by the search paths).

proc libTarget(env: SourceEnv; rel: string): string =
  ## RFC-0016 int6-a6. A `std/x` or `system/x` import as a compile-event
  ## target: `lib:<path>` where it is found under `libDir`, else `lib?:rel`.
  let name = if rel.endsWith(".nim"): rel else: rel & ".nim"
  if env.libDir.len > 0:
    if rel.startsWith("system/"):
      let cand = env.libDir.joined(name)
      if env.exists(cand): return "lib:" & normalPath(cand)
    else:
      let tail = name[4 .. ^1]
      for d in stdlibDirs:
        let cand = env.libDir.joined(d).joined(tail)
        if env.exists(cand): return "lib:" & normalPath(cand)
  "lib?:" & rel

proc importTarget*(env: SourceEnv; dir, rel: string): string =
  ## The compile-event target of the module `rel` an import in a file of the
  ## directory `dir` names: `lib:<path>` (the stdlib or an installed
  ## package, `lib?:rel` where a `std/` one is not found), the user module's
  ## path, or `?rel` where none is found. Beside the importing file first,
  ## then under each search path, as the compiler's `findModule` looks.
  if rel.startsWith("std/") or rel.startsWith("system/"):
    return libTarget(env, rel)
  let name = if rel.endsWith(".nim"): rel else: rel & ".nim"
  var found = ""
  if env.exists(dir.joined(name)): found = dir.joined(name)
  else:
    for sp in env.searchPaths:
      if env.exists(sp.joined(name)):
        found = sp.joined(name)
        break
  # Kept as found if it cannot be anchored: reading it then fails closed.
  if found.len > 0 and env.anchor(found).len > 0:
    found = env.anchor(found)
  if found.len == 0: "?" & rel
  elif isLibraryFile(found, env.libDir): "lib:" & normalPath(found)
  else: found

proc recordImports(sc: var Scanner; n: NimNode): seq[string] =
  ## The user modules this file imports, for the import graph. Returns each
  ## module the statement names as a compile-event target (`CompileEvent`).
  var rels: seq[string]
  if n.kind == nnkImportStmt:
    for c in n:
      if c.kind == nnkInfix and c.len == 3 and c[2].kind == nnkBracket:
        let head = importPathOf(c[1])
        if head == unlistedImport:
          rels.add unlistedImport
          continue
        for b in c[2]:
          # Each item read as a path of its own (`importPathOf`): `a {.all.}`
          # is `a` inside a bracket as outside it. An unplaced name was a `?`
          # target that opened the whole scope (W4 review, round 10:
          # `import std/[sequtils {.all.}]`; round 11: the unbracketed form).
          let tail = importPathOf(b)
          if tail == unlistedImport: rels.add unlistedImport
          elif head.len > 0 and tail.len > 0: rels.add head & "/" & tail
          else: rels.add ""   # int6-a6: a name not placed is a `?` target
      else:
        rels.add importPathOf(c)
  elif n.len > 0:
    rels.add importPathOf(n[0])
  let dir = sc.including[^1].parentOf
  for rel in rels:
    if rel == unlistedImport:
      # RFC-0016 K2F-3: an import edge the graph cannot draw; an importer it
      # would reach is not read, so the module's options are unknown.
      if sc.res.unknown.len == 0:
        sc.res.unknown = "an import whose module cannot be named: `" & n.repr & "`"
      result.add "?"
      continue
    if rel.len == 0:
      result.add "?"
      continue
    let t = importTarget(sc.env, dir, rel)
    result.add t
    if not t.startsWith("?") and not t.startsWith("lib:") and
       not t.startsWith("lib?:") and t notin sc.res.imports:
      sc.res.imports.add t

proc spelledName*(n: NimNode): string =
  ## A name as written: an identifier, or a quoted one's parts joined
  ## (`=destroy`, `[]=`). "" for anything else.
  result = nameOf(n)
  if result.len == 0 and n.kind == nnkAccQuoted:
    for p in n:
      if p.kind in {nnkIdent, nnkSym}: result.add p.strVal
      else: return ""

proc calleeName*(n: NimNode): string =
  ## RFC-0016 int6-m6. The routine a module-level call statement names, as
  ## `nimIdentNormalize` spells it: `f(x)`, `f x`, `f"x"`, `f`, `f[T](x)`,
  ## and `a.f(x)` / `a.f`, qualified or a method call, are `f`. "" for any
  ## other callee (an operator statement, a call of a call's result).
  var h = n
  if n.kind in {nnkCall, nnkCommand, nnkCallStrLit}:
    if n.len == 0: return ""
    h = n[0]
  elif n.kind notin {nnkIdent, nnkSym, nnkAccQuoted, nnkDotExpr}:
    return ""
  if h.kind == nnkBracketExpr and h.len > 0: h = h[0]
  if h.kind == nnkDotExpr and h.len == 2: h = h[1]
  let s = spelledName(h)
  if s.len == 0: "" else: nimIdentNormalize(s)

proc addCompileEvent(sc: var Scanner; n: NimNode; targets: seq[string];
                     call: bool) =
  ## RFC-0016 int6-a6. A statement that may compile a module, in text order.
  sc.res.events.add CompileEvent(targets: targets,
    st: merge(sc.cur, sc.hidden), uncertain: sc.undecided > 0, call: call,
    callee: (if call: calleeName(n) else: ""),
    file: sc.res.visits[sc.visit].file, line: n.lineInfoObj.line)

proc walkWhen(sc: var Scanner; n: NimNode) =
  var alts: seq[NimNode]
  var exhaustive = false
  var atoms: seq[string]
  for br in n:
    if br.kind in {nnkElifBranch, nnkElifExpr}:
      let text = br[0].repr
      var d = decide(br[0], sc.env.defines, atoms)
      if d < 0 and text in sc.assume:
        d = if sc.assume[text]: 1 else: 0
        sc.reads[text] = if d == 1: 1 else: 2
      elif d < 0:
        if text in forkTexts: sc.reads[text] = 0
        if movesState(br[1]) and text notin sc.forkConds:
          sc.forkConds.add text
          if text notin forkTexts:
            forkTexts[text] = true
            inc forkGen
      if d == 0: continue
      alts.add br[1]
      if d == 1:
        exhaustive = true
        break
    elif br.kind in {nnkElse, nnkElseExpr}:
      alts.add br[0]
      exhaustive = true
  # RFC-0016 int6-a2: a name undecided where the `when` moves the check
  # state, for the call site to decide (`undecidedDefines`).
  if atoms.len > 0 and movesState(n):
    for a in atoms:
      if a notin sc.res.undecidedDefines: sc.res.undecidedDefines.add a
  if exhaustive and alts.len == 1:
    walk(sc, alts[0])
    return
  # An undecided condition: every branch from the same state, then their union.
  # Branches that leave different stacks make the pops below them ambiguous.
  var (savedCur, savedStack) = (sc.cur, sc.stack)
  var joined = if exhaustive: CheckState() else: savedCur
  var stackJoin = savedStack
  var ambiguous = sc.ambiguous
  inc sc.undecided   # int6-a6: an import here may not be compiled
  for alt in alts:
    sc.cur = savedCur
    sc.stack = savedStack
    addEvent(sc, if alt.len > 0: alt[0] else: alt)
    walk(sc, alt)
    joined = merge(joined, sc.cur)
    if sc.stack.len != savedStack.len:
      ambiguous = max(ambiguous, max(sc.stack.len, savedStack.len))
    if sc.stack.len > stackJoin.len:
      var grown = sc.stack
      for i in 0 ..< stackJoin.len: stackJoin[i] = merge(stackJoin[i], grown[i])
      for i in stackJoin.len ..< grown.len: stackJoin.add grown[i]
    else:
      for i in 0 ..< sc.stack.len: stackJoin[i] = merge(stackJoin[i], sc.stack[i])
  dec sc.undecided
  sc.cur = joined
  sc.stack = stackJoin
  sc.ambiguous = ambiguous
  sc.pending = true

proc unlistedStatement(sc: var Scanner; n: NimNode) =
  ## RFC-0016 K2F-3. A module-level statement `walk` does not list: the
  ## module's options are unknown (each check reads as possibly off).
  if sc.res.unknown.len == 0:
    sc.res.unknown = "a module-level `" & $n.kind & "` the check scan does " &
                     "not read at line " & $n.lineInfoObj.line

var templateLast {.compileTime.}: Table[string, int]
  ## `lastLine` per template or macro definition (parse index, line, column).

proc walk(sc: var Scanner; n: NimNode) =
  case n.kind
  of nnkStmtList, nnkStmtListExpr:
    for c in n:
      if sc.pending: addEvent(sc, c)
      walk(sc, c)
  of nnkWhenStmt:
    walkWhen(sc, n)
  of nnkPragma:
    applyPragma(sc, n)
    addEvent(sc, n)
  of nnkIncludeStmt:
    for c in n: scanInclude(sc, c)
  of nnkImportStmt, nnkImportExceptStmt, nnkFromStmt:
    noteImport(sc, n)
    let targets = recordImports(sc, n)
    addCompileEvent(sc, n, targets, call = false)
  of nnkCall, nnkCommand, nnkCallStrLit, nnkIdent, nnkSym, nnkAccQuoted,
     nnkDotExpr, nnkInfix, nnkPrefix, nnkPostfix, nnkBracketExpr:
    # A call statement before a pop the scan cannot match may be what pushed.
    # RFC-0016 K2F-3: so may a call spelled without parentheses (`pushOff`,
    # `x.pushOff`, an operator), which the scan skipped.
    # RFC-0016 int6-a6: at the module's level, the call may also import.
    if sc.nested == 0: addCompileEvent(sc, n, @[], call = true)
    if not sc.candOpen:
      let li = n.lineInfoObj
      var file = sc.res.visits[sc.visit].file
      for p in sc.knownPops:
        if p.file == file and p.line > li.line:
          sc.candSaved = sc.cur
          sc.candOpen = true
          sc.cur = merge(sc.cur, CheckState(maybeOff: everyOption))
          sc.pending = true
          break
  of nnkTemplateDef, nnkMacroDef:
    let tkey = $sc.res.visits[sc.visit].parse & ":" & $n.lineInfoObj.line &
               ":" & $n.lineInfoObj.column
    if tkey notin templateLast:
      templateLast[tkey] = lastLine(n)
    sc.res.visits[sc.visit].regions.add (first: n.lineInfoObj.line,
                                         last: templateLast[tkey])
    var before = sc.hidden
    collectHidden(sc, n)
    if sc.hidden != before: sc.pending = true
  of nnkBlockStmt, nnkIfStmt, nnkElifBranch, nnkElse, nnkTryStmt, nnkExceptBranch,
     nnkFinally, nnkForStmt, nnkWhileStmt, nnkCaseStmt, nnkOfBranch, nnkStaticStmt:
    # int6-a6: an import stands at a module's level only; a call in here
    # (a condition included) imports nothing.
    inc sc.nested
    for c in n: walk(sc, c)
    dec sc.nested
  of nnkProcDef, nnkFuncDef, nnkIteratorDef, nnkConverterDef, nnkMethodDef,
     nnkTypeSection, nnkVarSection, nnkLetSection, nnkConstSection,
     nnkCommentStmt, nnkEmpty, nnkDiscardStmt, nnkAsgn, nnkExportStmt,
     nnkMixinStmt, nnkBindStmt, nnkUsingStmt, nnkReturnStmt, nnkBreakStmt,
     nnkContinueStmt, nnkRaiseStmt, nnkDefer, nnkAsmStmt, nnkYieldStmt,
     nnkStrLit .. nnkTripleStrLit, nnkCharLit .. nnkFloat128Lit, nnkNilLit,
     nnkPar, nnkTupleConstr, nnkBracket, nnkCurly, nnkTableConstr, nnkObjConstr,
     nnkExprColonExpr, nnkExprEqExpr, nnkCast, nnkLambda, nnkDo, nnkVarTuple,
     nnkRange, nnkIfExpr, nnkElifExpr, nnkElseExpr, nnkTypeOfExpr,
     nnkPragmaExpr:
    # RFC-0016 K2F-3: no check pragma at this module's level. A routine's
    # body is its own: a push in it declines by its statement (the parser).
    # An expression (a condition, a loop's range, a pattern) pushes nothing.
    discard
  of nnkBlockExpr:
    inc sc.nested
    for c in n: walk(sc, c)
    dec sc.nested
  of nnkPragmaBlock:
    # RFC-0016 K2F-3: `{.cast(gcsafe).}: ...` runs its body here; a check
    # option on the block itself holds for the block only, which this scan
    # does not model.
    var checks = false
    if n.len > 0 and n[0].kind == nnkPragma:
      for it in n[0]:
        let nm = if it.kind == nnkExprColonExpr: nameOf(it[0]) else: nameOf(it)
        if checksNamed(nm) != {}: checks = true
    if checks:
      if sc.res.unknown.len == 0:
        sc.res.unknown = "a check option on a pragma block at " &
                         $n.lineInfoObj.line
    elif n.len > 1:
      walk(sc, n[1])
  else:
    # RFC-0016 K2F-3 (RFC section 8.1): a module-level statement this scan
    # does not list may hold a check pragma it does not see.
    unlistedStatement(sc, n)

const maxForkConds = 4
  ## `when c: {.push ....}` then `when c: {.pop.}` balance in each world, not in
  ## their union. Up to this many distinct condition texts, each combination is
  ## read on its own and a position gets the union over them; past it, the rest
  ## join in one reading, where a pop below them leaves both states.

proc scanWorld(env: SourceEnv; path, text: string;
               assume: Table[string, bool]; start: CheckState): Scanner =
  ## Read twice where a pop matched no push: the second reading knows where.
  result = Scanner(cur: start, assume: assume, env: env)
  result.res.everything = start
  scanFile(result, path, text)
  if result.res.hiddenPops.len > 0:
    var pops = result.res.hiddenPops
    result = Scanner(cur: start, assume: assume, knownPops: pops, env: env)
    result.res.everything = start
    scanFile(result, path, text)

proc scanModuleText*(path, text: string; env: SourceEnv;
                     start = commandLineChecks): ModuleScan =
  ## The scan of a module whose text is at hand. An `include` is read through
  ## `env`. RFC-0016 int6-a6: `start` is the state the module is compiled
  ## from: the command line's, or the state at the import that first
  ## compiles it (a push open there reaches it).
  let first = scanWorld(env, path, text, initTable[string, bool](), start)
  if first.forkConds.len == 0: return first.res
  let k = min(first.forkConds.len, maxForkConds)
  result.everything = start
  for mask in 0 ..< (1 shl k):
    var assume = initTable[string, bool]()
    for i in 0 ..< k: assume[first.forkConds[i]] = (mask and (1 shl i)) != 0
    let w = scanWorld(env, path, text, assume, start)
    result.visits.add w.res.visits
    result.everything = merge(result.everything, w.res.everything)
    result.importLeak.add w.res.importLeak
    # int6-a6: which world was compiled is not known, so neither is what
    # each world's statements compile.
    for e in w.res.events:
      var u = e
      u.uncertain = true
      result.events.add u
    for a in w.res.undecidedDefines:
      if a notin result.undecidedDefines: result.undecidedDefines.add a
    for i in w.res.imports:
      if i notin result.imports: result.imports.add i
    if result.unknown.len == 0: result.unknown = w.res.unknown

proc scanModule*(path: string; env: SourceEnv;
                 start = commandLineChecks): ModuleScan =
  var text: string
  let why = readSource(env, path, text)
  if why.len > 0:
    result.unknown = why
    return
  scanModuleText(path, text, env, start)

type
  DefKind* = enum
    ## RFC-0016 int6-m6. What a definition of a name is: a routine the
    ## compiler calls (`proc`, `func`, `method`, `converter`, `iterator`), or
    ## a template or macro, which expands to statements (an `import` among
    ## them).
    dkRoutine, dkExpands

  ModuleDefs* = object
    ## RFC-0016 int6-m6. A module's definition text read for names alone: its
    ## module-level definitions (its includes' too, every `when` branch), what
    ## it imports and what it re-exports. No check state is scanned.
    defs*: Table[string, set[DefKind]]   ## per `nimIdentNormalize`d name
    reexports*: seq[string]
      ## the targets an `export` re-exports (as `CompileEvent.targets`)
    exportedNames*: seq[string]
      ## names an `export` hands on that are no module it imports: a symbol
      ## of some import, which this reading does not place
    unknown*: string          ## why the reading may miss a definition

proc toSeqOf(n: NimNode): seq[NimNode] =
  for c in n: result.add c

proc targetStem(t: string): string =
  var p = t
  if p.startsWith("lib?:"): p = p[5 .. ^1]
  elif p.startsWith("lib:"): p = p[4 .. ^1]
  elif p.startsWith("?"): p = p[1 .. ^1]
  p.baseName.stemOf

const defsUnreadKinds* = {
    nnkNone, nnkEmpty, nnkIdent, nnkSym, nnkType, nnkCharLit, nnkIntLit,
    nnkInt8Lit, nnkInt16Lit, nnkInt32Lit, nnkInt64Lit, nnkUIntLit, nnkUInt8Lit,
    nnkUInt16Lit, nnkUInt32Lit, nnkUInt64Lit, nnkFloatLit, nnkFloat32Lit,
    nnkFloat64Lit, nnkFloat128Lit, nnkStrLit, nnkRStrLit, nnkTripleStrLit,
    nnkNilLit, nnkComesFrom, nnkDotCall, nnkCommand, nnkCall, nnkCallStrLit,
    nnkInfix, nnkPrefix, nnkPostfix, nnkHiddenCallConv, nnkExprEqExpr,
    nnkExprColonExpr, nnkIdentDefs, nnkVarTuple, nnkPar, nnkObjConstr,
    nnkCurly, nnkCurlyExpr, nnkBracket, nnkBracketExpr, nnkPragmaExpr,
    nnkRange, nnkDotExpr, nnkCheckedFieldExpr, nnkDerefExpr, nnkIfExpr,
    nnkElifExpr, nnkElseExpr, nnkLambda, nnkDo, nnkAccQuoted, nnkTableConstr,
    nnkBind, nnkClosedSymChoice, nnkOpenSymChoice, nnkHiddenStdConv,
    nnkHiddenSubConv, nnkConv, nnkCast, nnkStaticExpr, nnkAddr, nnkHiddenAddr,
    nnkHiddenDeref, nnkObjDownConv, nnkObjUpConv, nnkChckRangeF,
    nnkChckRange64, nnkChckRange, nnkStringToCString, nnkCStringToString,
    nnkAsgn, nnkFastAsgn, nnkGenericParams, nnkFormalParams, nnkOfInherit,
    nnkImportAs, nnkOfBranch, nnkElifBranch, nnkExceptBranch, nnkElse,
    nnkAsmStmt, nnkPragma, nnkIfStmt, nnkForStmt,
    nnkParForStmt, nnkWhileStmt, nnkCaseStmt, nnkTypeSection, nnkVarSection,
    nnkLetSection, nnkConstSection, nnkConstDef, nnkTypeDef, nnkYieldStmt,
    nnkDefer, nnkTryStmt, nnkFinally, nnkRaiseStmt, nnkReturnStmt,
    nnkBreakStmt, nnkContinueStmt, nnkBlockStmt, nnkStaticStmt, nnkDiscardStmt,
    nnkBindStmt, nnkMixinStmt, nnkUsingStmt, nnkCommentStmt, nnkBlockExpr,
    nnkStmtListType, nnkBlockType, nnkWith, nnkWithout, nnkTypeOfExpr,
    nnkObjectTy, nnkTupleTy, nnkTupleClassTy, nnkTypeClassTy, nnkStaticTy,
    nnkRecList, nnkRecCase, nnkRecWhen, nnkRefTy, nnkPtrTy, nnkVarTy,
    nnkConstTy, nnkOutTy, nnkDistinctTy, nnkProcTy, nnkIteratorTy, nnkSinkAsgn,
    nnkEnumTy, nnkEnumFieldDef, nnkArgList, nnkPattern, nnkHiddenTryStmt,
    nnkClosure, nnkGotoState, nnkState, nnkBreakState, nnkTupleConstr,
    nnkError, nnkModuleRef, nnkReplayAction, nnkNilRodNode, nnkOpenSym}
  ## RFC-0016 int6-u. Every node kind `defsWalk` does not follow, listed by
  ## name: what a module-level statement of one of them defines is not read.
  ## They are the statements that define nothing by name (sections, pragmas,
  ## comments, assignments, `discard`), the ones whose body opens its own
  ## scope (`block`, `if`, `case`, the loops, `try`, `static`; a pragma block
  ## opens none and is followed, RFC-0016 int6-w2), the kinds the
  ## parser never puts at a module's level, and the calls: a definition a
  ## macro or template call expands to is not read, as `moduleDefs`
  ## documents, and declining every module-level call would leave every
  ## callee unplaced. The set together with `defsWalk`'s other branches is
  ## the whole of `NimNodeKind` (its `case` has no `else`), so a kind a
  ## toolchain adds fails the build until it is classified here or followed.

proc defsWalk(sc: var Scanner; md: var ModuleDefs; n: NimNode;
              imports: var seq[tuple[name, target: string]];
              exports: var seq[NimNode]) =
  case n.kind
  of nnkStmtList, nnkStmtListExpr:
    for c in n: defsWalk(sc, md, c, imports, exports)
  of nnkWhenStmt:
    # A branch the scan decides false is not compiled; every other branch,
    # up to one it decides true, may be.
    var atoms: seq[string]
    for br in n:
      if br.kind in {nnkElifBranch, nnkElifExpr}:
        let d = decide(br[0], sc.env.defines, atoms)
        if d == 0: continue
        defsWalk(sc, md, br[1], imports, exports)
        if d == 1: break
      elif br.kind in {nnkElse, nnkElseExpr} and br.len > 0:
        defsWalk(sc, md, br[0], imports, exports)
  of nnkProcDef, nnkFuncDef, nnkMethodDef, nnkConverterDef, nnkIteratorDef,
     nnkTemplateDef, nnkMacroDef:
    var nm = n[0]
    if nm.kind == nnkPostfix and nm.len == 2: nm = nm[1]
    let s = spelledName(nm)
    if s.len == 0:
      if md.unknown.len == 0:
        md.unknown = "a definition whose name the scan cannot read: `" &
                     nm.repr & "`"
      return
    let k = if n.kind in {nnkTemplateDef, nnkMacroDef}: dkExpands else: dkRoutine
    let key = nimIdentNormalize(s)
    md.defs[key] = md.defs.getOrDefault(key) + {k}
  of nnkImportStmt, nnkImportExceptStmt, nnkFromStmt:
    # Each module by the name the text refers to it by: its file's stem, or
    # the alias of `import x as y`.
    let parts = if n.kind == nnkImportStmt: toSeqOf(n) else: @[n]
    for c in parts:
      let one = if n.kind == nnkImportStmt: newTree(nnkImportStmt, c) else: c
      let targets = recordImports(sc, one)
      # W4 round 11: `as sq {.all.}` puts the pragma on the alias.
      let alias = if c.kind == nnkInfix and c.len == 3 and
                     nameOf(c[0]) == "as": nameOf(unpragma(c[2]))
                  else: ""
      for t in targets:
        imports.add (name: (if alias.len > 0: alias else: targetStem(t)),
                     target: t)
    if sc.res.unknown.len > 0 and md.unknown.len == 0:
      md.unknown = sc.res.unknown
  of nnkPragmaBlock:
    # RFC-0016 int6-w2: `{.cast(gcsafe).}: body` opens no scope: what its body
    # defines is visible at the module's level after it, natively. Not read,
    # a template there named by a proc's name too was taken for the proc
    # alone, and a call that expands it to an import was replayed past.
    if n.len > 1: defsWalk(sc, md, n[1], imports, exports)
  of nnkExportStmt, nnkExportExceptStmt:
    exports.add n
  of nnkIncludeStmt:
    for c in n:
      var fromFile = sc.including[^1]
      let rel = includePathOf(c)
      let path = if rel.len > 0: resolveInclude(sc.env, fromFile, rel) else: ""
      if path.len == 0:
        if md.unknown.len == 0:
          md.unknown = "cannot place `include " & c.repr & "` from `" &
                       fromFile & "`"
        continue
      var seen = false
      for f in sc.including:
        if normalPath(f) == normalPath(path): seen = true
      if seen: continue
      var text: string
      let why = readSource(sc.env, path, text)
      if why.len > 0:
        if md.unknown.len == 0: md.unknown = why
        continue
      var ast: NimNode
      try:
        ast = if path in parsedFiles and parsedFiles[path].text == text:
                parsedFiles[path].ast
              else: parseStmt(text, path)
      except ValueError as e:
        if md.unknown.len == 0:
          md.unknown = "cannot parse `" & path & "`: " & e.msg
        continue
      sc.including.add path
      defsWalk(sc, md, ast, imports, exports)
      discard sc.including.pop()
  of defsUnreadKinds:
    # Names no module-level routine the reading takes (`defsUnreadKinds`).
    discard

proc moduleDefs*(env: SourceEnv; path: string): ModuleDefs =
  ## RFC-0016 int6-m6. The names `path`'s text defines, imports and
  ## re-exports (`ModuleDefs`). A definition a macro or a template makes at
  ## the module's level is not read: no name is, there.
  var text: string
  let why = readSource(env, path, text)
  if why.len > 0:
    result.unknown = why
    return
  var ast: NimNode
  try:
    ast = if path in parsedFiles and parsedFiles[path].text == text:
            parsedFiles[path].ast
          else: parseStmt(text, path)
  except ValueError as e:
    result.unknown = "cannot parse `" & path & "`: " & e.msg
    return
  var sc = Scanner(env: env)
  sc.including.add path
  var imports: seq[tuple[name, target: string]]
  var exports: seq[NimNode]
  defsWalk(sc, result, ast, imports, exports)
  for ex in exports:
    var items: seq[NimNode]
    if ex.kind == nnkExportExceptStmt:
      if ex.len > 0: items.add ex[0]
    else:
      for c in ex: items.add c
    for it in items:
      let isQualified = it.kind == nnkDotExpr and it.len == 2
      let name = nameOf(if isQualified: it[0] else: it)
      var found = false
      for t in imports:
        if name.len > 0 and t.name == name:
          if t.target notin result.reexports: result.reexports.add t.target
          found = true
      if found: continue
      # A symbol: `m.sym` of a module not placed, or a bare `sym` of some
      # import. It is not placed, so the name is.
      let sym = spelledName(if isQualified: it[1] else: it)
      if sym.len == 0:
        if result.unknown.len == 0:
          result.unknown = "an `export " & it.repr & "` the scan cannot place"
      else:
        result.exportedNames.add nimIdentNormalize(sym)

proc stateAt*(m: ModuleScan; file: string; line, col: int): CheckState =
  ## The options at a position. A position inside a template or a macro is where
  ## the routine was written, not where it was expanded (the module's union); so
  ## is a file the module's text never reaches.
  let file = normalPath(file)
  var found = false
  for v in m.visits:
    if v.file != file: continue
    for r in v.regions:
      if line >= r.first and line <= r.last: return m.everything
    var here = commandLineChecks
    for e in v.events:
      if e.line < line or (e.line == line and e.col <= col): here = e.st
      else: break
    if found: result = merge(result, here)
    else: result = here
    found = true
  if not found: result = m.everything

proc scannedAst*(m: ModuleScan; file: string): NimNode =
  ## RFC-0016 int6-w. The text of `file` the scan read, parsed; nil where the
  ## scan did not read it. A second read of the file from disk is another
  ## snapshot, which an edit during the compile can make disagree with this.
  let file = normalPath(file)
  for v in m.visits:
    if v.file == file and v.parse in 0 .. parsedAsts.high:
      return parsedAsts[v.parse]
  nil

proc scannedParse*(m: ModuleScan; file: string): int =
  ## The index of the parse `scannedAst` returns for `file`, -1 where the scan
  ## read none: a name for that tree, so a lookup over it can be kept per tree.
  let file = normalPath(file)
  for v in m.visits:
    if v.file == file and v.parse in 0 .. parsedAsts.high:
      return v.parse
  -1

proc shapeOf(i: int) =
  ## RFC-0016 int6-s. Fills `parsedShapes[i]`, once per parsed text: linear in
  ## the text and its tree.
  if parsedShapes[i].done: return
  var text = parsedShapes[i].text
  var defs: RoutineDefs
  collectDefs(parsedAsts[i], defs)
  parsedShapes[i].lines = text.count('\n') +
    (if text.len > 0 and text[^1] != '\n': 1 else: 0)
  parsedShapes[i].defs = defs
  parsedShapes[i].done = true

proc textDisagrees*(m: ModuleScan; file, name: string; line: int): string =
  ## RFC-0016 int6-w. "" when the text the scan read can be the text the
  ## compiler parsed at a routine `name` it places at `line` of `file`, else
  ## why not. The scan reads the module from disk when a macro first asks,
  ## which may be after the compiler parsed it: a file edited during the
  ## compile is read as the new text and its positions as the old, so a push
  ## two lines above a routine read two lines late is not over it (a pushed-
  ## off routine read checked, a trusted `OverflowDefect` its binary never
  ## raises). The text disagrees when it ends before `line`, or defines a
  ## routine `name` but not starting there. A routine a macro made, with a
  ## position its name is not written at, defines no `name` and is not told
  ## apart; nor is one a template or macro body spells (`expandedAt`), placed
  ## where the body is expanded. A file the scan did not read says nothing.
  let file = normalPath(file)
  let key = defKey(name)
  for v in m.visits:
    if v.file != file: continue
    if v.parse notin 0 .. parsedAsts.high:
      # Not parsed: a text of no lines and no routines.
      if line > 0:
        return "`" & baseName(file) & "` on disk has 0 lines, and the " &
          "compiler placed `" & name & "` at line " & $line
      continue
    shapeOf(v.parse)
    let lines = parsedShapes[v.parse].lines
    if line > lines:
      return "`" & baseName(file) & "` on disk has " & $lines &
        " lines, and the compiler placed `" & name & "` at line " & $line
    if key in parsedShapes[v.parse].defs and
       expandedAt notin parsedShapes[v.parse].defs[key] and
       line notin parsedShapes[v.parse].defs[key]:
      return "`" & baseName(file) & "` on disk defines `" & name &
        "` at line " & parsedShapes[v.parse].defs[key].join(", ") &
        ", not at line " & $line & ", where the compiler placed it"
  ""

proc unknownReason*(m: ModuleScan): string = m.unknown
proc importLeak*(m: ModuleScan): set[CheckOption] =
  for l in m.importLeak: result = result + l.opts
