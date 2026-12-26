## RFC-0005 S8cu. Which runtime checks a walked routine was compiled with.
##
## The walker models Nim's default checks, and a routine compiled without one
## of them runs without it: reporting its raise is a false verdict. A routine's
## check options live on its compiler symbol (`PSym.options`), which no macro
## API of the stock toolchain reads. RFC-0016 W4: the patched toolchain's
## `macros.getCheckOptions` (patch 0010, `defined(nimHasGetCheckOptions)`)
## does, and where it is there `routineChecks` takes the compiler's answer
## (`compilerPosition`); everything below is the text scan, the fallback
## without it. Probed on the pinned toolchain: the typed AST of a routine is the
## same under `{.push checks: off.}` (a `nnkCheckedFieldExpr` and all, equal
## `symBodyHash`, an empty pragma slot), and `compileOption` reports the options
## where it is expanded, which is usually after the `{.pop.}`. So this reads the
## routine's source: the state of the check pragmas at its position, in the
## module it belongs to, on top of the command line's options.
##
## What the native runs settled (`tests/tsymex_rfc0005_s8cu_*.nim` pins each):
##
## - A routine and a generic take the options at their DEFINITION. A generic
##   defined under a push and instantiated elsewhere runs unchecked; one defined
##   clean and instantiated under a push runs checked.
## - A template's body and an inline iterator's take them from the routine they
##   expand into, so neither is a routine here: the routine they land in answers.
##   A closure iterator is a routine.
## - A pragma cannot sit on a routine. `proc f() {.checks: off.}` and
##   `{.pragma: x, checks: off.}` with `proc f() {.x.}` or `{.push x.}` do not
##   compile. `{.x.}` as a statement does, and `{.pragma: x, push, checks: off.}`
##   with `{.x.}` pushes.
## - `{.checks: off.}` as a statement holds until a `{.pop.}` restores what was
##   pushed, or the module ends. `{.push checks: off.}` before an `import` reaches
##   a module first compiled there, and what that module imports.
## - RFC-0016 int6-a6. Nim compiles `system` first, then the import graph
##   depth first: each module at the first import that reaches it, under the
##   options open at that import, and the importer's options come back after
##   it. A later import of a compiled module changes nothing; a module's own
##   trailing `{.rangeChecks: off.}` does not reach its importer
##   (`tests/tsymex_0016_int6a_leak.nim`). `replayCompileOrder` replays that
##   order over the user modules, so a leak is a position state.
## - `checks: on` and `floatChecks: on` turn the float checks ON, which are off by
##   default. Where they are on at every reading the walker models them
##   (`RoutineChecks.nanOn`/`infOn`, RFC-0016 PRC-07); where a reading leaves
##   them either way the routine declines.
## - `nilChecks` is no option: `{.nilChecks: off.}` does not compile and
##   `{.push nilChecks: off.}` changes nothing. It is not read.
##
## Fails closed: an unread file, an undecided `when`, a value that is not a
## literal, and a position that cannot be placed all read as the check being off.
##
## A push the text does not show (a macro building the pragma, a pushing template
## or macro from another module) is caught by its `{.pop.}`: a pop with no push
## the scan read. Every call statement before it then reads as possibly pushing
## every check off, up to that pop; such a pop with no call before it makes the
## module unknown. An importer is read wherever the import graph from the
## routine's module or the project file reaches it.
##
## Not visible to any of this (`docs/migration/0.9.0.md`): a hidden push whose pop
## is hidden too (or that never pops), and an importer outside that graph.
import std/[macros, os, strutils, tables, compilesettings]
import ./buildprofile
import ./errorkind
import ./admission     ## RFC-0016 ADM-IR: `Admit`
import ./stdlib_rows   ## RFC-0016 ADM-IR: `StdlibBody`
import ./scan_kinds    ## RFC-0016 K2F-3: the shared scan kind lists
import ./check_scan    ## RFC-0016 D5: the pure scan; this module is its adapter
import ./magic_rows    ## RFC-0016 int6-u: `magicIs`, for `loopIncRegion`
export check_scan, buildprofile.CheckOption

const compilerCheckOptions* = defined(nimHasGetCheckOptions) and
                              not defined(nelliScanCheckOptions)
  ## RFC-0016 W4 (`getCheckOptions`). The toolchain's `macros.getCheckOptions`
  ## (patch 0010) reads a routine's check options off its compiler symbol
  ## (`PSym.options`): what `semProcAux` recorded at the declaration and what
  ## the code generator compiles the body under. Exact for a routine a macro or
  ## a template produced, and for one under a push the text does not show.
  ## Where the toolchain has it, `routineChecks` asks it and the text scan is
  ## not the routine's position; without it the scan stays, fail-closed.
  ## `-d:nelliScanCheckOptions` forces the scan on a toolchain that has the
  ## API: the `tests/*_scan.nim` twins (each with a `.nim.cfg`) keep the
  ## fallback's branches covered where CI's toolchain ships the API.

when compilerCheckOptions:
  proc compilerChecks*(impl: NimNode): set[CheckOption] =
    ## RFC-0016 W4. The check options the compiler recorded on the routine
    ## symbol of `impl` (a typed routine definition, or the symbol itself),
    ## as the walker's `CheckOption`s: the toolchain's `RoutineCheck` members
    ## the walker does not model (style, static bounds) are left out.
    const map = [(rcObjCheck, coObj), (rcFieldCheck, coField),
                 (rcRangeCheck, coRange), (rcBoundsCheck, coBound),
                 (rcOverflowCheck, coOverflow), (rcNaNCheck, coNan),
                 (rcInfCheck, coInf), (rcAssert, coAssert)]
    let on = getCheckOptions(impl)
    for (rc, co) in map:
      if rc in on: result.incl co

  proc compilerStateOf(impl: NimNode): CheckState =
    ## The routine's position as the compiler compiled it: one reading, no
    ## option both ways.
    let on = compilerChecks(impl)
    CheckState(maybeOn: on, maybeOff: everyOption - on)

{.warning[Deprecated]: off.}   # `NimNode.owner`: no replacement in 2.2.10

# ---- the compile-time I/O the pure scan is given -----------------------------

proc anchored(p: string): string =
  ## `p`, absolute. A search path given on the command line (`--path:src`, as
  ## the Windows legs pass it) stays relative to the compiler's working
  ## directory, which `fileExists` resolves against but `staticRead` does not
  ## (it reads beside this file), and which the VM cannot query. A relative
  ## path is taken under the nearest directory at or above the project that
  ## holds it; "" when none does.
  if p.len == 0 or p.isAbsolute: return p
  var dir = querySetting(projectPath)
  while dir.len > 0:
    if fileExists(dir / p): return dir / p
    let up = dir.parentDir
    if up == dir: break
    dir = up
  ""

proc diskExists(p: string): bool = fileExists(p)

proc diskRead(p: string): string = staticRead(p)

const configuredLibDir* = querySetting(libPath)
  ## RFC-0016 PRC-43. The compiler's `lib/`, under whatever name `--lib:` gave it.

var resolvedDefines {.compileTime.}: Table[string, bool]
  ## RFC-0016 int6-a2. `defined(x)` by name, as an entry macro's call site
  ## evaluated it (`symexResolveDefine`): the scan's `SourceEnv.defines`.
var askedDefines {.compileTime.}: seq[string]
  ## Names a position the walk read was undecided on (`noteUndecided`), for
  ## the entry macro to have its call site decide (`undecidedDefines`).
var emittedDefines {.compileTime.}: seq[string]
  ## Names an entry macro has already asked its call site for: never twice, so
  ## a name the re-expansion did not resolve cannot re-enter forever.

proc compileTimeEnv(): SourceEnv =
  ## The compiler's own view: the project's directories and search paths, and
  ## the compiler's file reader.
  SourceEnv(cacheId: 1, exists: diskExists, read: diskRead, anchor: anchored,
            searchPaths: querySettingSeq(searchPaths),
            libDir: configuredLibDir, defines: resolvedDefines)

macro symexResolveDefine*(name: static string; value: static bool): untyped =
  ## RFC-0016 int6-a2. Records `defined(name)` as the call site evaluated it
  ## (`value`), before an entry macro expands again (`entry_parse`). The
  ## scan reads a `when defined(name)` around a check pragma by it.
  resolvedDefines[name] = value
  newEmptyNode()

proc undecidedDefines*(): seq[string] =
  ## RFC-0016 int6-a2. The names an entry macro asks its call site to decide
  ## before it expands again: undecided at a position the walk read, and not
  ## asked before. Each is marked asked.
  for a in askedDefines:
    if a notin resolvedDefines and a notin emittedDefines:
      result.add a
      emittedDefines.add a

proc noteUndecided(m: ModuleScan) =
  for a in m.undecidedDefines:
    if a notin resolvedDefines and a notin askedDefines: askedDefines.add a

proc stale(m: ModuleScan): bool =
  ## A scan read before a name it was undecided on was resolved.
  for a in m.undecidedDefines:
    if a in resolvedDefines: return true

proc scanModuleText*(path, text: string): ModuleScan =
  ## The scan of a module whose text is at hand; an `include` is read from disk.
  scanModuleText(path, text, compileTimeEnv())

proc scanModule*(path: string; start = commandLineChecks): ModuleScan =
  ## The scan of a module on disk, compiled from `start` (RFC-0016 int6-a6).
  scanModule(path, compileTimeEnv(), start)

# ---- a routine ---------------------------------------------------------------

proc moduleFileOf(routine: NimNode; fallback: string): string =
  ## The file of the module `routine` belongs to, which an `include`d routine's
  ## own line info does not name. As the compiler reports it.
  if routine.kind != nnkSym: return fallback
  var o = routine
  for _ in 0 .. 64:
    if o.kind != nnkSym: return fallback
    if o.symKind == nskModule: return o.lineInfoObj.filename
    o = o.owner
  fallback

proc moduleStemOf*(sym: NimNode): string =
  ## RFC-0016 K4c. The name of the module a symbol belongs to (`tables` for
  ## `OrderedTable`): the `<module>` of a `stdlibAxis` key.
  normalPath(moduleFileOf(sym, sym.lineInfoObj.filename))
    .extractFilename.changeFileExt("")

var ownMemo {.compileTime.}: seq[int8]
var sysMemo {.compileTime.}: seq[int8]
var stdMemo {.compileTime.}: seq[int8]
  ## Keyed by `pathId` (check_scan.nim): 0 = absent, 1 = false, 2 = true.
  ## The path predicates below, per (predicate, path): each `in` is a substring
  ## search costing hundreds of VM loop iterations, asked of the same few paths
  ## by every routine the compile walk registers.

proc isOwnRuntime(path: string): bool =
  ## Nelli's own engine, which pushes for its own reasons and is not the program.
  let m = ownMemo.memoGet(pathId(path))
  if m != 0: return m == 2
  result = "/nelli/smt/" in path or path.endsWith("/nelli/engine/markers.nim")
  ownMemo.memoSet(pathId(path), result)

proc isSystemFile(path: string): bool =
  ## Compiled before any user code, so no user's import reaches it.
  let m = sysMemo.memoGet(pathId(path))
  if m != 0: return m == 2
  let rel = libRelPath(path, configuredLibDir)
  result = rel == "system.nim" or rel.startsWith("system/") or
    path.endsWith("/lib/system.nim") or "/lib/system/" in path
  sysMemo.memoSet(pathId(path), result)

proc isStdlibFile(path: string): bool =
  let m = stdMemo.memoGet(pathId(path))
  if m != 0: return m == 2
  let rel = libRelPath(path, configuredLibDir)
  result = isSystemFile(path) or "/lib/pure/" in path or "/lib/std/" in path or
    "/lib/core/" in path or "/lib/impure/" in path or
    rel.startsWith("pure/") or rel.startsWith("std/") or
    rel.startsWith("core/") or rel.startsWith("impure/")
  stdMemo.memoSet(pathId(path), result)

proc isStdlibNode*(n: NimNode): bool =
  ## RFC-0016 PRC-STDROWS. `n` is a node of a file of the toolchain's `lib/`.
  var f = n.lineInfoObj.filename
  let a = anchored(f)
  isStdlibFile(normalPath(if a.len > 0: a else: f))

proc typeHasFloat(t: NimNode; generic: bool; depth = 0): bool =
  ## `generic`: an uninstantiated `T` may be a float. A callee's own `T` says nothing
  ## of this routine's arithmetic.
  if t.typeKind in {ntyFloat, ntyFloat32, ntyFloat64, ntyFloat128}: return true
  if generic and t.typeKind == ntyGenericParam: return true
  if depth < 4 and t.kind == nnkBracketExpr:
    for c in t:
      if typeHasFloat(c, generic, depth + 1): return true

proc touchesFloat(n: NimNode; seen: var seq[string]): bool =
  ## The float checks guard float arithmetic alone. An inline iterator a loop
  ## runs is compiled into the loop with the options of the routine holding it
  ## (read from the generated C: an iterator defined outside a `push nanChecks`
  ## still raises under one), so its body counts as the routine's own,
  ## transitively. Typed bodies already carry expanded templates.
  case n.kind
  of nnkFloatLit .. nnkFloat64Lit: true
  of nnkSym:
    case n.symKind
    of nskVar, nskLet, nskParam, nskConst, nskResult, nskForVar, nskField:
      typeHasFloat(n.getType, true)
    of nskProc, nskFunc, nskConverter, nskMethod:
      typeHasFloat(n.getType, false)
    of nskIterator:
      # Inline and closure alike: a closure iterator's body is a separate
      # routine, but a body that cannot be told apart is read as touching.
      # RFC-0016 W3-z P11: the key is the iterator's own, not its signature's:
      # two iterators of one signature (`fouter` over `fdiv`, both
      # `(int): bool`) were one, and the inner one's body was never read.
      let body = n.getImpl
      let key = n.signatureHash & "@" & n.strVal &
                (if body.kind != nnkEmpty: body.lineInfo else: "")
      if key in seen: false
      else:
        seen.add key
        if typeHasFloat(n.getType, false): true
        else:
          body.kind != nnkEmpty and body.len > 6 and touchesFloat(body[6], seen)
    else: false
  of mayScanLeafKinds - {nnkFloatLit .. nnkFloat64Lit}:
    false
  of mayScanNoCodeKinds + mayScanStructuralKinds + RoutineNodes:
    for c in n:
      if touchesFloat(c, seen): return true
    false
  else:  # k2: fail-closed: true: read as touching floats, so the routine keeps its float checks
    # RFC-0016 K2F-3 (RFC section 8.1): a kind not listed may compute with
    # floats (`asm` included), so the float checks may matter to it.
    true

proc touchesFloat(n: NimNode): bool =
  var seen: seq[string]
  touchesFloat(n, seen)

var moduleScans {.compileTime.}: Table[string, ModuleScan]
var runLeakFolded {.compileTime.}: Table[string, bool]
  ## The modules whose current `moduleScans` entry has every `importLeak` in
  ## `runLeaks` already (`scanSide`): asked per routine, folded once per scan.
  ## Cleared with `runLeaks`, and for a module whose scan `scanOf` replaces.

proc scanOf(key, raw: string; start = commandLineChecks): ModuleScan =
  ## The scan of the module at `key`, read once, and again once a `defined`
  ## it was undecided on is resolved (RFC-0016 int6-a2). RFC-0016 int6-a6:
  ## per state it is compiled from; the command line's is keyed by the path
  ## alone.
  let k = if start == commandLineChecks: key
          else: key & "|" & $start.maybeOff & "|" & $start.maybeOn
  if k notin moduleScans or stale(moduleScans[k]):
    moduleScans[k] = scanModule(raw, start)
    runLeakFolded.del k
  moduleScans[k]
var runLeaks {.compileTime.}: seq[tuple[root, name: string; opts: set[CheckOption]]]
var runLeakKeys {.compileTime.}: Table[string, bool]
  ## The members of `runLeaks`, by `root\0name\0opts`: `scanSide` asks per
  ## routine whether each leak of the module is in, and a linear `notin` over
  ## the list was its largest own cost on the replay suites (`--profileVM`).

proc runLeakKey(e: tuple[root, name: string; opts: set[CheckOption]]): string =
  e.root & "\0" & e.name & "\0" & $e.opts
var runReach {.compileTime.}: Table[string, seq[string]]
  ## Per user importer and name: the modules the named one reaches by import,
  ## itself included. Absent where it was not found on disk.
var runSeen {.compileTime.}: seq[string]
var runEntered {.compileTime.}: Table[string, bool]
  ## The `startRaw` `enterGraph` has run for this program: a second ask is a
  ## no-op (its start is in `runSeen`), and `scanSide` asks per routine.
var runUnknown {.compileTime.}: string

type CompileReplay = object
  ## RFC-0016 int6-a6. Nim's compile order replayed over the user modules
  ## (`replayCompileOrder`).
  done, exact: bool
  why: string                       ## why not `exact`: the coarse reading stands
  entry: Table[string, CheckState]  ## per user module, the state it is first compiled from
  compiled: seq[string]             ## user keys and `lib:` targets, in compile order
  libTaint: set[CheckOption]
    ## what an import under a push may hand a library module it first
    ## compiles: every library routine but `system`'s reads as under it
  callAt: string                    ## the first module-level call, in compile order

var runReplay {.compileTime.}: CompileReplay

proc beginCheckOptionRun*() =
  ## Each entry macro's parse: what one program's importers leak is its own.
  runLeaks.setLen 0
  runLeakKeys.clear()
  runLeakFolded.clear()
  runSeen.setLen 0
  runEntered.clear()
  runUnknown = ""
  runReach.clear()
  runReplay = CompileReplay()

proc reachOf(start: string): seq[string] =
  ## `start` and the user modules its imports reach.
  var queue = @[start]
  while queue.len > 0:
    let raw = anchored(queue.pop())
    let key = normalPath(raw)
    if key in result: continue
    result.add key
    for i in scanOf(key, raw).imports: queue.add i

proc enterGraph(startRaw: string) =
  ## Every user module the import graph from `startRaw` reaches hands on what it
  ## imports under a push, whether or not the walk enters it. One that cannot be
  ## read may import under one: every routine then declines (`runUnknown`).
  if startRaw in runEntered: return
  runEntered[startRaw] = true
  var queue = @[startRaw]
  while queue.len > 0:
    let raw = anchored(queue.pop())
    let key = normalPath(raw)
    if key in runSeen or isOwnRuntime(key) or isOwnSource(key): continue
    runSeen.add key
    let m = scanOf(key, raw)
    if m.unknown.len > 0:
      if runUnknown.len == 0:
        runUnknown = "`" & raw.extractFilename & "`, which the program imports: " & m.unknown
      continue
    for l in m.importLeak:
      runLeaks.add (root: key, name: l.name, opts: l.opts)
      runLeakKeys[runLeakKey(runLeaks[^1])] = true
      for i in m.imports:
        if i.extractFilename.changeFileExt("") == l.name:
          runReach[key & "|" & l.name] = reachOf(i)
          break
    for i in m.imports: queue.add i

proc namesImportSwitch*(text: string): bool =
  ## RFC-0016 int6-a6. Does a configuration text (a `nim.cfg`, a `.nims`, the
  ## command line) set `import` or `include`: `--import:x`, `import = x`,
  ## `switch("import", x)`? Comments after `#` are skipped; `cincludes:`,
  ## `importc:` and a NimScript `import`/`include` statement are not it.
  for raw in text.splitLines:
    var line = raw
    let h = line.find('#')
    if h >= 0: line = line[0 ..< h]
    let l = line.toLowerAscii
    for word in ["import", "include"]:
      var i = l.find(word)
      while i >= 0:
        let before = if i == 0: ' ' else: l[i - 1]
        var j = i + word.len
        while j < l.len and l[j] in {' ', '\t'}: inc j
        let after = if j < l.len: l[j] else: ' '
        if before notin {'a' .. 'z', '0' .. '9', '_'} and
           (after in {':', '='} or (before == '"' and after == '"')):
          return true
        i = l.find(word, i + 1)

var configImportRead {.compileTime.}: bool
var configImportWhy {.compileTime.}: string
var configImportMods {.compileTime.}: seq[string]
  ## RFC-0016 W-19f. The modules a configuration forces in with `--import:`,
  ## in its order, where `configImportExact`.
var configImportExact {.compileTime.}: bool
  ## RFC-0016 W-19f. The one source that sets `--import:` (a `nim.cfg` or the
  ## command line) was read whole (`importSwitchMods`): every forced module
  ## is named, none conditionally, no `--include:`.

proc importSwitchMods*(text: string; cmdLine = false): tuple[mods: seq[string], ok: bool] =
  ## RFC-0016 W-19f. The modules a configuration text forces in with
  ## `--import:x`, `import:"x"` or `import = x`, in order; `ok` false where
  ## any switch `namesImportSwitch` sees is not one of these read whole: an
  ## `--include:`, a value that is not a plain name or a quoted one without
  ## `$` or `\`, a switch on a line holding anything else, or a file with a
  ## `@if` (a conditional section). `cmdLine`: `text` is the command line,
  ## its arguments split at spaces.
  result.ok = true
  var items: seq[string]
  for raw in text.splitLines:
    var line = raw
    let h = line.find('#')
    if h >= 0 and not cmdLine: line = line[0 ..< h]
    if not cmdLine and line.strip.startsWith("@"):
      result.ok = false
      return
    if cmdLine:
      for w in line.splitWhitespace: items.add w
    else: items.add line.strip
  for it in items:
    if not namesImportSwitch(it): continue
    var l = it
    while l.startsWith("-"): l = l[1 .. ^1]
    if not l.toLowerAscii.startsWith("import"):
      result.ok = false
      return
    l = l[6 .. ^1].strip
    if l.len == 0 or l[0] notin {':', '='}:
      result.ok = false
      return
    l = l[1 .. ^1].strip
    if l.len >= 2 and l[0] == '"' and l[^1] == '"': l = l[1 .. ^2]
    if l.len == 0:
      result.ok = false
      return
    for ch in l:
      if ch notin {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_', '.', '/', '-'}:
        result.ok = false
        return
    result.mods.add l

proc configuredImport(): string =
  ## RFC-0016 int6-a6. "" or where `--import:`/`--include:` is set: the command
  ## line, or a configuration file the compiler reads (its own `config/`, the
  ## user's, every directory from the project's up, `<project>.nim.cfg` and
  ## `<project>.nims`). A module so imported is compiled ahead of the
  ## program's own imports, and the scan does not read it. Read once.
  ## RFC-0016 W-19f: exact (`configImportExact`, `configImportMods`) where
  ## one source sets it and is read whole (`importSwitchMods`).
  if configImportRead: return configImportWhy
  configImportRead = true
  var sources = 0
  if namesImportSwitch(querySetting(commandLine)):
    configImportWhy = "the command line sets `--import` or `--include`"
    let r = importSwitchMods(querySetting(commandLine), cmdLine = true)
    configImportExact = r.ok
    configImportMods = r.mods
    inc sources
  var files: seq[string]
  let globalDir = configuredLibDir.parentDir / "config"
  files.add globalDir / "nim.cfg"
  files.add globalDir / "config.nims"
  for v in ["XDG_CONFIG_HOME", "APPDATA"]:
    if getEnv(v).len > 0: files.add getEnv(v) / "nim" / "nim.cfg"
  if getEnv("HOME").len > 0:
    files.add getEnv("HOME") / ".config" / "nim" / "nim.cfg"
    files.add getEnv("HOME") / ".config" / "nim" / "config.nims"
  let proj = querySetting(projectPath)
  let name = querySetting(projectName)
  files.add proj / name & ".nim.cfg"
  files.add proj / name & ".nims"
  var dir = proj
  while dir.len > 0:
    files.add dir / "nim.cfg"
    files.add dir / "config.nims"
    let up = dir.parentDir
    if up == dir: break
    dir = up
  for f in files:
    if fileExists(f) and namesImportSwitch(staticRead(f)):
      if sources == 0:
        configImportWhy = "`" & f & "` sets `--import` or `--include`"
        let r = if f.endsWith(".nims"): (mods: newSeq[string](), ok: false)
                else: importSwitchMods(staticRead(f))
        configImportExact = r.ok
        configImportMods = r.mods
      else:
        # more than one source: the order they are applied in is not read
        configImportExact = false
      inc sources
  configImportWhy

proc replayFail(why: string) =
  if runReplay.exact:
    runReplay.exact = false
    runReplay.why = why

proc isUserTarget(t: string): bool =
  not t.startsWith("lib:") and not t.startsWith("lib?:") and
    not t.startsWith("?")

var moduleDefsCache {.compileTime.}: Table[string, ModuleDefs]

proc defsOf(path: string): ModuleDefs =
  ## RFC-0016 int6-m6. `moduleDefs` of `path`, read once per compile.
  let k = normalPath(path)
  if k notin moduleDefsCache:
    moduleDefsCache[k] = moduleDefs(compileTimeEnv(), path)
  moduleDefsCache[k]

proc callImportsNothing(m: ModuleScan; at: int; raw: string): string =
  ## RFC-0016 int6-m6. "" where the module-level call `m.events[at]` imports
  ## nothing: its callee name is defined, in every module visible at the
  ## call, only by `proc`/`func`/`method`/`converter`/`iterator`
  ## definitions, which compile no module. Visible: the calling module's own
  ## text, `system`, every module its imports before the call name (under an
  ## undecided `when` too), and what each of those re-exports, read as
  ## definition text alone (`moduleDefs`). Otherwise why not: a callee that
  ## is no name, is a template or macro anywhere so visible (an overload set
  ## mixing the two), is defined nowhere so read, or may come from a module
  ## the scan cannot place or read.
  var ev = m.events[at]
  if ev.callee.len == 0: return "its callee is not a name the scan reads"
  var queue = @[raw, configuredLibDir / "system.nim"]
  for j in 0 ..< at:
    if not m.events[j].call: queue.add m.events[j].targets
  var seen: seq[string]
  var kinds: set[DefKind]
  while queue.len > 0:
    let t = queue.pop()
    if t.startsWith("?") or t.startsWith("lib?:"):
      return "an import before it names a module the scan cannot place (`" &
             t & "`)"
    let path = if t.startsWith("lib:"): t[4 .. ^1] else: t
    let key = normalPath(path)
    if key in seen: continue
    seen.add key
    let d = defsOf(path)
    if d.unknown.len > 0:
      return "`" & path.extractFilename & "` is not read whole: " & d.unknown
    if ev.callee in d.exportedNames:
      return "`" & path.extractFilename & "` re-exports `" & ev.callee &
             "` from a module the scan does not place"
    kinds = kinds + d.defs.getOrDefault(ev.callee)
    queue.add d.reexports
  if dkExpands in kinds:
    return "`" & ev.callee & "` names a template or macro"
  if kinds == {}:
    return "`" & ev.callee & "` is defined in no module the scan reads"
  ""

proc replayModule(raw: string; start: CheckState) =
  ## Compiles the user module `raw` from `start`, as the first import that
  ## reaches it does, and in turn each module its statements first compile.
  let key = normalPath(raw)
  runReplay.compiled.add key
  runReplay.entry[key] = start
  let m = scanOf(key, raw, start)
  if m.unknown.len > 0:
    replayFail("`" & raw.extractFilename & "`: " & m.unknown)
    return
  # RFC-0016 W-19f: Nim imports each `--import:` module at the start of every
  # user module (`processImplicitImports`; not into the module itself, and
  # not into a stdlib one), found beside it first, from its start state.
  let dev0 = deviation(start) - deviation(commandLineChecks)
  for name in configImportMods:
    if not runReplay.exact: return
    var t = importTarget(compileTimeEnv(), raw.parentDir, name)
    if t.startsWith("?") or t.startsWith("lib?:"):
      replayFail("the configured `--import:" & name & "` names a module " &
                 "the scan cannot find")
      return
    if isUserTarget(t):
      let r = anchored(t)
      let k = normalPath(if r.len > 0: r else: t)
      if isOwnRuntime(k) or isOwnSource(k): t = "lib:" & k
    if not isUserTarget(t):
      if t in runReplay.compiled or isSystemFile(t[4 .. ^1]): continue
      if dev0 != {}: runReplay.libTaint = runReplay.libTaint + dev0
      runReplay.compiled.add t
    else:
      let raw2 = anchored(t)
      let k2 = normalPath(if raw2.len > 0: raw2 else: t)
      if k2 != key and k2 notin runReplay.compiled:
        replayModule(if raw2.len > 0: raw2 else: t, start)
  for ei, ev0 in m.events:
    if not runReplay.exact: return
    # Nelli's own modules are library ones, as `enterGraph` reads them,
    # however the search path spelled them.
    var ev = ev0
    for t in ev.targets.mitems:
      if isUserTarget(t):
        let r = anchored(t)
        let k = normalPath(if r.len > 0: r else: t)
        if isOwnRuntime(k) or isOwnSource(k): t = "lib:" & k
    let dev = deviation(ev.st) - deviation(commandLineChecks)
    let at = "`" & ev.file.extractFilename & ":" & $ev.line & "`"
    if ev.call:
      # RFC-0016 int6-m6: a call of routines alone imports nothing.
      let why = callImportsNothing(m, ei, raw)
      if why.len == 0: continue
      if dev != {}:
        replayFail("a module-level call at " & at & " runs with " & $dev &
                   " pushed and may be a macro or template that imports (" &
                   why & ")")
        return
      if runReplay.callAt.len == 0:
        runReplay.callAt = at & " (" & why & ")"
      continue
    if ev.uncertain:
      if dev != {}:
        replayFail("the import at " & at & " under a push is under a `when` " &
                   "the scan does not decide")
        return
      for t in ev.targets:
        if isUserTarget(t):
          replayFail("the import at " & at & " of a user module is under a " &
                     "`when` the scan does not decide")
          return
      continue      # a library module so imported is not proven compiled
    if dev != {} and runReplay.callAt.len > 0:
      replayFail("the module-level call at " & runReplay.callAt & " comes " &
                 "before the import at " & at & " under a push, and may be a " &
                 "macro or template that imports")
      return
    for t in ev.targets:
      if t.startsWith("?"):
        if dev != {}:
          replayFail("the import at " & at & " under a push names a module " &
                     "the scan cannot find")
          return
      elif not isUserTarget(t):
        if t in runReplay.compiled or
           (t.startsWith("lib:") and isSystemFile(t[4 .. ^1])):
          continue
        # A library module's own imports are not read: under a push, any
        # library module may be first compiled here.
        if dev != {}: runReplay.libTaint = runReplay.libTaint + dev
        if t.startsWith("lib:"): runReplay.compiled.add t
      else:
        let raw2 = anchored(t)
        let k2 = normalPath(if raw2.len > 0: raw2 else: t)
        if k2 notin runReplay.compiled:
          replayModule(if raw2.len > 0: raw2 else: t, ev.st)

proc replayCompileOrder() =
  ## RFC-0016 int6-a6. Nim's compile order over the program, once per run:
  ## `system` first, then from the project file depth first, each user module
  ## scanned from the state at the import that first compiles it, which a
  ## push open there reaches. Not exact (`why`), and the coarse reading
  ## stands, where an import under a push is under an undecided `when`, a
  ## module-level call (a possible importing macro) comes before an import
  ## under a push or runs under one, or `--import:` is configured. A library
  ## module is never scanned: one an import under a push names, and no
  ## earlier import compiled, taints every library routine (`libTaint`).
  ## Cost: each user module is scanned once from the state it is first
  ## compiled from, beside its command-line scan (`scanOf` keys by state).
  if runReplay.done: return
  runReplay = CompileReplay(done: true, exact: true)
  let cfg = configuredImport()
  if cfg.len > 0 and not configImportExact:
    replayFail(cfg & ", not read whole (an `--include:`, a conditional " &
               "section, a NimScript file, a value not a plain name, or " &
               "more than one source)")
    return
  let proj = querySetting(projectFull)
  let raw = anchored(proj)
  replayModule(if raw.len > 0: raw else: proj, commandLineChecks)

type RoutineChecks* = object
  checks*: set[CheckOption]
  assertsMaybeOff*: bool
    ## The routine's module may compile an `assert` out: at the routine's
    ## position, or anywhere else in it, where an iterator's instance it shares
    ## may have been compiled first (`mitems[T]` takes the options of its first
    ## instantiation). Read where the walker models a stdlib iterator's assert.
  why*: string                ## set where the position could not be read at all
  overflowModelled*: bool
    ## RFC-0016 K4c. A `stdlibAxis` row covers the routine's overflow delta:
    ## its body exercises `overflowChecks` and the push turns them off, and
    ## the walker models that (`asUnchecked`). Set by the parser, never here.
  overflowRow*: Admit[StdlibBody]
    ## RFC-0016 ADM-IR. The admitted row behind `overflowModelled`: the proof
    ## `mkArithBlock` takes for the `asUnchecked` stamp. Set with it.
  unadmitted*: string
    ## RFC-0016 K4c. The stdlib-body axis does not admit this routine's body
    ## (`admitStdlibBody`: no row, or a declined one), and the reason names the
    ## cell. Set by the parser, never here; the routine is walked behind a
    ## `unadmittedKind` marker.
  unadmittedKind*: SymexErrorKind
    ## The kind of that decline (`feUnadmitted` for an absent row).
  rangeOn*: bool
    ## RFC-0016 PRC-07. The routine's position was read and `rangeChecks` is
    ## on there on every reading: in a build whose own range checks are off, a
    ## `push rangeChecks: on`. RFC-0016 int6: modelled, the routine's body is
    ## scoped checked (`checkedIn` in the parser), so its conversions raise
    ## `RangeDefect`. `checks` never carries `coRange` in such a build: the
    ## option being off is the build, not a deviation.
  boundOn*: bool
    ## RFC-0016 PRC-07. `rangeOn`'s twin for `boundChecks`: in a build whose
    ## own bound checks are off, the routine pushed them back on, and its
    ## `s[i]` raises `IndexDefect` (modelled, int6). `checks` never carries
    ## `coBound` in such a build.
  objOn*: bool
    ## RFC-0016 PRC-07. `boundOn`'s twin for `objChecks`: the routine pushed
    ## them back on in a build whose own object checks are off, and its
    ## down-conversion raises `ObjectConversionDefect` (modelled, int6).
    ## `checks` never carries `coObj` in such a build.
  fieldOn*: bool
    ## RFC-0016 PRC-07. `boundOn`'s twin for `fieldChecks`: the routine pushed
    ## them back on in a build whose own field checks are off, and its variant
    ## access raises `FieldDefect` (modelled, int6). `checks` never carries
    ## `coField` in such a build.
  offModelled*: set[CheckOption]
    ## RFC-0016 int6. Of the four checks (range, bound, field, object) and,
    ## int6-o, `overflowChecks`, those
    ## on in the build and off at the routine's position on every reading, in
    ## a user module, with no importer's push reaching it (RFC-0016 int6-a6:
    ## where the compile order is replayed, a push the import that first
    ## compiled the module was under is its position's state): the routine is
    ## walked with them off (its body's check scope leaves them out; for
    ## `coOverflow` its body is stamped `asPushedOff`), as the
    ## build route walks a build that has them off. They are not in `checks`.
    ## A position that may be either way keeps the option in `checks` and
    ## declines. RFC-0016 int6-a: a stdlib module's push of the four checks
    ## is modelled the same way (its body is walked under its own scope, as a
    ## user routine's is), where its definition holds no check pragma of its
    ## own; its `overflowChecks` stay the K4c delta's until
    ## `applyStdlibDelta` finds no row models them (`overflowOffExact`).
  overflowOffExact*: bool
    ## RFC-0016 int6-a. A stdlib routine whose position turns the build's
    ## `overflowChecks` off on every reading, with no importer's push reaching
    ## it and no check pragma inside its definition. `coOverflow` stays in
    ## `checks` here: the parser moves it to `offModelled` (`asPushedOff`)
    ## only where no stdlib row models it (`overflowModelled`, `asUnchecked`).
  nanOn*, infOn*: bool
    ## RFC-0016 PRC-07 (float half). The routine's position was read and
    ## `nanChecks` (`infChecks`) is on there on every reading, from the build
    ## or a push, with no importer's push reaching it: the walker models the
    ## check (a `FloatInvalidOpDefect` / `FloatOverflowDefect` fork after a
    ## float `+ - * /`), so `checks` no longer carries it. Where it may be on
    ## and may be off, `checks` keeps it and the routine declines.
  overflowOn*: bool
    ## RFC-0016 W1-d2c. The routine's position was read and `overflowChecks`
    ## is on there on every reading (no `coOverflow` deviation): in a build
    ## whose own checks are off, a `push overflowChecks: on`. False wherever
    ## the position was not read (own runtime, `why`) or may be off.
  bodyRegions*: bool
    ## RFC-0016 int6-a5. The routine is a user module's: a `{.push ...}` /
    ## `{.pop.}` pair of check options among its body's statements is walked
    ## as a region of its own (the parser's `nnkPragma` arm, grouped by
    ## `withCheckDeclines`). A stdlib or own-runtime routine's in-body push
    ## stays the unsupported statement it was.

const fourChecks = {coRange, coBound, coField, coObj}
const scopedChecks = fourChecks + {coOverflow}
  ## RFC-0016 int6-o. The checks a routine's position is read for as one
  ## setting (`positionUnreadable`) and modelled off at (`offModelled`).

var bodyAsts {.compileTime.}: Table[string, NimNode]

proc routineNameOf(n: NimNode): string =
  var h = n
  while h.kind in {nnkPostfix, nnkPragmaExpr} and h.len > 0:
    h = h[if h.kind == nnkPostfix: 1 else: 0]
  spelledName(h)

proc findRoutineDef(n: NimNode; name: string; line: int): NimNode =
  ## The parsed definition of the routine `name` written at `line`, or nil.
  if n.kind in {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkIteratorDef,
                nnkConverterDef} and n.len > 0 and
     (n.lineInfoObj.line == line or n[0].lineInfoObj.line == line):
    if routineNameOf(n[0]) == name: return n
  for c in n:
    let r = findRoutineDef(c, name, line)
    if r != nil: return r

var routineDefMemo {.compileTime.}: Table[string, Table[string, NimNode]]
var stdlibCleanMemo {.compileTime.}: Table[string, bool]

proc indexRoutineDefs(n: NimNode; idx: var Table[string, NimNode]) =
  ## Every routine definition under `n`, by `name:line`, the first in
  ## preorder where two share a key: the answer `findRoutineDef` gives, for
  ## every (name, line), from one walk.
  if n.kind in {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkIteratorDef,
                nnkConverterDef} and n.len > 0:
    let name = routineNameOf(n[0])
    let l1 = n.lineInfoObj.line
    let l2 = n[0].lineInfoObj.line
    let k1 = name & ":" & $l1
    if k1 notin idx: idx[k1] = n
    if l2 != l1:
      let k2 = name & ":" & $l2
      if k2 notin idx: idx[k2] = n
  for c in n:
    indexRoutineDefs(c, idx)

proc findRoutineDefOf(n: NimNode; tree, name: string; line: int): NimNode =
  ## `findRoutineDef`, answered from an index of `tree` built by one walk: the
  ## lookup runs once per routine the compile walk registers, all in one
  ## compile-time VM run sharing a single loop budget (`maxLoopIterationsVM`,
  ## on the replay suites), and a walk of the whole tree, a stdlib module's
  ## text among them, per routine made that cost grow with the routine count
  ## times the module's size. `tree` names `n`: the scan's parse index, or
  ## the file's text.
  if tree notin routineDefMemo:
    var idx = initTable[string, NimNode]()
    indexRoutineDefs(n, idx)
    routineDefMemo[tree] = idx
  let key = name & ":" & $line
  if key in routineDefMemo[tree]: return routineDefMemo[tree][key]

proc inRoutineChecks(n: NimNode; off, on: set[CheckOption]): string =
  ## "" or the first check pragma under `n` that names a check of `off` with a
  ## value other than a literal `off`, or a check of `on` with a value other
  ## than a literal `on`: `{.push rangeChecks: on.}` in a body, or the
  ## routine's own `{.rangeChecks: off.}`. Neither is seen by the scan of the
  ## module's statements, which does not enter a routine.
  if n.kind == nnkExprColonExpr and n.len == 2:
    let named = checksNamed(nameOf(n[0]))
    let t = turnsOn(n[1])
    if (named * off != {} and t != 0) or (named * on != {} and t != 1):
      return "`" & nameOf(n[0]) & ": " & n[1].repr & "` at line " &
             $n.lineInfoObj.line
  for c in n:
    let r = inRoutineChecks(c, off, on)
    if r.len > 0: return r

proc lastLine(n: NimNode): int =
  result = n.lineInfoObj.line
  for c in n: result = max(result, lastLine(c))

const hostKinds = {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkIteratorDef,
                   nnkConverterDef, nnkLambda, nnkDo}
  ## RFC-0016 int6-a5. What a routine can be declared inside.

proc pushesInBody(n: NimNode; root = true): bool =
  ## A check pragma among `n`'s statements, a routine declared in it aside
  ## (its pushes are its own).
  if not root and n.kind in hostKinds: return false
  if n.kind == nnkPragma and inRoutineChecks(n, allChecks, allChecks).len > 0:
    return true
  for c in n:
    if pushesInBody(c, false): return true

type PushHost = tuple[first, last: int; node: NimNode; name: string]

var pushHosts {.compileTime.}: Table[string, seq[PushHost]]
  ## RFC-0016 int6-a5. Per file read, the routines whose body pushes a check
  ## option, with their line spans: computed once per file.

proc collectHosts(n: NimNode; acc: var seq[PushHost]) =
  if n.kind in hostKinds and n.len > 6 and pushesInBody(n[6]):
    let name = if n.kind in {nnkLambda, nnkDo}: "an anonymous routine"
               else: "`" & routineNameOf(n[0]) & "`"
    acc.add (first: n.lineInfoObj.line, last: lastLine(n), node: n, name: name)
  for c in n: collectHosts(c, acc)

proc pushingHost(file: string; ast, def: NimNode; line: int): string =
  ## RFC-0016 int6-a5. "" or the routine whose body pushes a check option and
  ## holds the routine written at `line` (`def`, nil for a lambda). A routine
  ## declared inside such a body takes the push's options where it stands,
  ## which the scan of the module's statements never sees.
  if file notin pushHosts:
    var acc: seq[PushHost]
    collectHosts(ast, acc)
    pushHosts[file] = acc
  for h in pushHosts[file]:
    if h.node == def: continue
    if h.node.kind in {nnkLambda, nnkDo} and h.first == line: continue
    if h.first <= line and line <= h.last:
      return h.name & " (line " & $h.first & ")"

proc bodyAstOf(file: string): NimNode =
  ## `file` parsed from disk, once; nil where it cannot be read or parsed.
  if file notin bodyAsts:
    var ast: NimNode
    var text: string
    if readSource(compileTimeEnv(), file, text).len == 0:
      try: ast = parseStmt(text, file)
      except ValueError: discard
    bodyAsts[file] = ast
  bodyAsts[file]

const loopIncExemptions* = [
  (file: "system/iterators.nim", name: "unCheckedInc"),
  (file: "pure/collections/sequtils.nim", name: "unCheckedInc")]
  ## RFC-0016 int6-t. The push regions the opaque defect scan reads through
  ## (`bodyCheckPragma`): a template of the toolchain's `lib/` file,
  ## whose body is exactly `{.push overflowChecks: off.}` `inc(x)` `{.pop.}`,
  ## as expanded inside a routine of that same file. Each entry is audited, use
  ## site by use site, in `tests/0016-allowlist/pushexempt.txt`, which must
  ## list exactly these (`tsymex_0016_int6t_typedpush`). RFC-0016 int6-u:
  ## `sequtils`' own copy, inside that module's routines. RFC-0016 int6-x2:
  ## and where one of its exported templates expands it into a caller's
  ## routine, stepping that template's own counter (`loopIncCounters`).

const loopIncCounters* = [
  (file: "pure/collections/sequtils.nim", tpl: "findIt", counter: "i",
   byItems: true),
  (file: "pure/collections/sequtils.nim", tpl: "keepItIf", counter: "pos",
   byItems: false),
  (file: "pure/collections/sequtils.nim", tpl: "toSeq2", counter: "i",
   byItems: false),
  (file: "pure/collections/sequtils.nim", tpl: "toSeq", counter: "i",
   byItems: false)]
  ## RFC-0016 int6-x2. The audited use sites of a `loopIncExemptions`
  ## template inside a template of the same file, which expands the step into
  ## its caller's routine: the template `tpl` declares the stepped `counter`
  ## in its own text, a local the template generates (gensym), so no code
  ## outside it can name the variable. A step is one of these when its
  ## counter's symbol is declared at that declaration's position in the
  ## toolchain's file (`loopIncCounterSites`), never by the counter's name. The
  ## positions and each counter's bound are listed in
  ## `tests/0016-allowlist/pushexempt.txt` under the template's entry.
  ## RFC-0016 int6-f2: `byItems`, the counter is stepped once per item the
  ## caller's `items(s)` yields and nothing else bounds it, so the step is
  ## admitted only where the typed loop around it calls a stdlib `items`
  ## whose yields are bounded below `high(int)` (`boundedItemsLoop`).

proc isLoopIncTemplate(t: NimNode; name: string): bool =
  ## The parsed `template <name>(x) = {.push overflowChecks: off.}; inc(x);
  ## {.pop.}`, and nothing else.
  if t.kind != nnkTemplateDef or t.len < 7 or routineNameOf(t[0]) != name:
    return false
  let ps = t[3]
  if ps.kind != nnkFormalParams or ps.len != 2 or ps[1].kind != nnkIdentDefs or
     ps[1].len != 3: return false
  let x = nameOf(ps[1][0])
  let b = t[6]
  if b.kind != nnkStmtList or b.len != 3: return false
  let push = b[0]
  if push.kind != nnkPragma or push.len != 2 or nameOf(push[0]) != "push" or
     push[1].kind != nnkExprColonExpr or push[1].len != 2 or
     checksNamed(nameOf(push[1][0])) != {coOverflow} or
     turnsOn(push[1][1]) != 0: return false
  let step = b[1]
  if step.kind notin {nnkCall, nnkCommand} or step.len != 2 or
     nameOf(step[0]) != "inc" or nameOf(step[1]) != x or x.len == 0:
    return false
  b[2].kind == nnkPragma and b[2].len == 1 and nameOf(b[2][0]) == "pop"

proc findTemplateDefs(n: NimNode; name: string; acc: var seq[NimNode]) =
  ## Every parsed `template <name>` in `n`, at any depth (`since (1, 1):`
  ## wraps some of `sequtils`' templates).
  if n.kind == nnkTemplateDef and n.len >= 7 and routineNameOf(n[0]) == name:
    acc.add n
  for c in n: findTemplateDefs(c, name, acc)

proc counterDecls(n: NimNode; counter: string; acc: var seq[NimNode]) =
  ## The `IdentDefs` declaring the plain name `counter` (no pragma, so no
  ## `{.inject.}`) in a `var` section of the parsed template body `n`.
  if n.kind == nnkVarSection:
    for d in n:
      if d.kind == nnkIdentDefs:
        for i in 0 ..< d.len - 2:
          if d[i].kind == nnkIdent and d[i].strVal == counter: acc.add d
  for c in n: counterDecls(c, counter, acc)

proc loopIncCounterSites*(file: string; path = ""):
    seq[tuple[tpl: string; line, col: int]] =
  ## RFC-0016 int6-x2. The positions, in the toolchain file `file` (its path
  ## under `lib/`; read from `path`, the compiler's own spelling of it, when
  ## given), of the `loopIncCounters` declarations: each template is
  ## defined once there, without pragmas (no `{.dirty.}`, which would inject
  ## its locals), and declares its counter exactly once. A template that does
  ## not has no site (the toolchain no longer has the audited shape).
  let ast = bodyAstOf(if path.len > 0: path else: configuredLibDir / file)
  if ast == nil: return
  for e in loopIncCounters:
    if e.file != file: continue
    var defs: seq[NimNode]
    findTemplateDefs(ast, e.tpl, defs)
    if defs.len != 1 or defs[0][4].kind != nnkEmpty: continue
    var decls: seq[NimNode]
    counterDecls(defs[0][6], e.counter, decls)
    if decls.len != 1: continue
    let li = decls[0].lineInfoObj
    result.add (e.tpl, li.line, li.column)

proc auditedCounter(counter: NimNode; rel: string): string =
  ## RFC-0016 int6-x2. The template of `rel`'s `loopIncCounterSites` at whose
  ## counter declaration the variable `counter` (a symbol of a typed body) is
  ## declared, or "". Read from the symbol's own declaration (`getImpl`, its
  ## `IdentDefs`), whose position is the template text's when a template
  ## generated it: user code declares its variables in its own file.
  if counter == nil or counter.kind != nnkSym or counter.symKind != nskVar:
    return ""
  let decl =
    try: counter.getImpl
    except CatchableError: return ""
  if decl == nil or decl.kind != nnkIdentDefs: return ""
  let li = decl.lineInfoObj
  if libRelPath(li.filename, configuredLibDir) != rel: return ""
  for s in loopIncCounterSites(rel, li.filename):
    if s.line == li.line and s.col == li.column: return s.tpl

const boundedItemsFile* = "system/iterators.nim"
  ## RFC-0016 int6-f2. The toolchain file whose `items` iterators a
  ## `byItems` counter's loop may call (`boundedItemsLoop`). `system`
  ## includes it; its iterators' owner is the module symbol `iterators`.

type ItemsBound* = enum
  ibNone     ## not one of the audited families: unbounded for the scan
  ibLength   ## openArray, array, seq, string, set, cstring
  ibOrdinal  ## an ordinal `Slice[T]` or an enum `typedesc[T]`

proc itemsBoundAt*(path: string; line: int): ItemsBound =
  ## RFC-0016 int6-f2. The family of the `items` iterator defined at `line`
  ## of the toolchain file `path` (`boundedItemsFile`), by its first
  ## parameter's type in the parsed text: a length (or a set's element range,
  ## or one object's bytes) bounds the yields of an openArray, array, seq,
  ## string, set or cstring; a `Slice` or a `typedesc` yields every value of
  ## its ordinal range, which only the element's width bounds. Anything else
  ## (the toolchain changed) is `ibNone`.
  let ast = bodyAstOf(path)
  if ast == nil: return ibNone
  let def = findRoutineDef(ast, "items", line)
  if def == nil or def.kind != nnkIteratorDef or def.len < 7: return ibNone
  let ps = def[3]
  if ps.kind != nnkFormalParams or ps.len != 2 or
     ps[1].kind != nnkIdentDefs or ps[1].len != 3: return ibNone
  let t = ps[1][1]
  if t.kind == nnkIdent and t.strVal in ["string", "cstring"]: return ibLength
  if t.kind != nnkBracketExpr or t.len < 2: return ibNone
  let head = nameOf(t[0])
  if head in ["openArray", "array", "seq", "set"]: ibLength
  elif head in ["Slice", "typedesc"]: ibOrdinal
  else: ibNone

proc boundedItemsLoop*(loop: NimNode): bool =
  ## RFC-0016 int6-f2. Is the typed `for` statement `loop` a call of a
  ## `boundedItemsFile` `items` iterator whose yields stay below `high(int)`?
  ## Read from the resolved iterator symbol: its name, its owner module
  ## (`iterators`), and its declaration's position in the toolchain's file,
  ## classified by `itemsBoundAt`. A length family is bounded by a length
  ## (at most `high(int)`); an ordinal family only when its element is at
  ## most 4 bytes (at most 2^32 values: an `int` slice yields up to 2^64).
  ## A user's `items`, a `{.closure.}` one, or `sequtils`' over a closure
  ## iterator is not: nothing bounds how often it yields.
  if loop == nil or loop.kind != nnkForStmt or loop.len < 3: return false
  let call = loop[^2]
  if call.kind notin {nnkCall, nnkCommand} or call.len != 2 or
     call[0].kind != nnkSym: return false
  let it = call[0]
  if it.symKind != nskIterator or it.strVal != "items": return false
  let o = it.owner
  if o == nil or o.kind != nnkSym or o.symKind != nskModule or
     o.strVal != boundedItemsFile.splitFile.name: return false
  let decl =
    try: it.getImpl
    except CatchableError: return false
  if decl == nil or decl.kind != nnkIteratorDef: return false
  let li = decl.lineInfoObj
  if libRelPath(li.filename, configuredLibDir) != boundedItemsFile:
    return false
  case itemsBoundAt(li.filename, li.line)
  of ibLength: true
  of ibOrdinal:
    let v = loop[0]
    if v.kind != nnkSym: return false
    let size =
      try: getSize(v)
      except CatchableError: -1
    size in 1 .. 4
  of ibNone: false

proc loopIncExempt*(owner, push: NimNode; counter: NimNode = nil;
                    loop: NimNode = nil): bool =
  ## RFC-0016 int6-t. Is the pragma statement `push`, in the typed body of the
  ## routine definition `owner`, the push of a `loopIncExemptions` template as
  ## that template's own module expands it? Identified by position, never by a
  ## name alone: `push` stands at the push of the template's body in the
  ## toolchain's own file (a template expansion carries its definition's
  ## positions), that file's text there is the template's exact shape
  ## (`isLoopIncTemplate`), and `owner` is a routine of the same file. The
  ## caller checks the expanded region's own shape. RFC-0016 int6-x2: or
  ## `owner` is any routine and the stepped `counter` is declared at an
  ## audited counter site of that file (`auditedCounter`): the template is
  ## unexported, but `import std/sequtils {.all.}` reaches it, so a routine
  ## outside the file is admitted only by the counter, never by the push.
  ## RFC-0016 int6-f2: a `byItems` counter only inside `loop`, the innermost
  ## typed `for` around the step, when that loop is one of the template's
  ## own (in `rel`) calling a bounded stdlib `items` (`boundedItemsLoop`).
  if owner == nil or owner.kind notin RoutineNodes or push == nil: return false
  let pli = push.lineInfoObj
  let rel = libRelPath(pli.filename, configuredLibDir)
  if rel.len == 0: return false
  if libRelPath(owner.lineInfoObj.filename, configuredLibDir) != rel:
    let tpl = auditedCounter(counter, rel)
    if tpl.len == 0: return false
    for e in loopIncCounters:
      if e.file == rel and e.tpl == tpl and e.byItems:
        if loop == nil or
           libRelPath(loop.lineInfoObj.filename, configuredLibDir) != rel or
           not boundedItemsLoop(loop):
          return false
  for e in loopIncExemptions:
    if e.file != rel: continue
    let ast = bodyAstOf(pli.filename)
    if ast == nil: return false
    for t in ast:
      if isLoopIncTemplate(t, e.name) and t[6][0].lineInfoObj.line == pli.line:
        return true

# ---- RFC-0016 int6-u: the typed body's check pragmas (moved from dsl_parser,
# so the placement of a routine reads them too) ---------------------------

proc pragmaWord*(n: NimNode): string =
  if n.kind in {nnkIdent, nnkSym}: n.strVal.toLowerAscii else: ""

proc isPushPragma*(n: NimNode): bool =
  n.kind == nnkPragma and n.len >= 1 and pragmaWord(n[0]) == "push"

proc isPopPragma*(n: NimNode): bool =
  n.kind == nnkPragma and n.len == 1 and pragmaWord(n[0]) == "pop"

proc namesCheck*(n: NimNode): bool =
  ## A push item naming a check option (`rangeChecks: off`, `checks: on`).
  let h = if n.kind == nnkExprColonExpr and n.len == 2: n[0] else: n
  checksNamed(nameOf(h)) != {}

proc literalOn*(v: NimNode): int =
  ## 1 on, 0 off, -1 otherwise. The typed body folds `off` and a `const` to
  ## an integer literal.
  case v.kind
  of nnkIntLit .. nnkUInt64Lit: (if v.intVal == 0: 0 elif v.intVal == 1: 1
                                 else: -1)
  of nnkIdent, nnkSym: turnsOn(v)
  else: -1  # k2: fail-closed: -1: parseCheckPragma declines feCheckOption on a value it cannot read

proc implMagic*(impl: NimNode): string =
  ## RFC-0005 S8be / S8bl. The `{.magic: "X".}` name of the routine
  ## declaration `impl`, or "". A magic's semantics are the compiler's: its
  ## body, when it has one, is documentation or a VM fallback, never what
  ## the call does. (Batch 6: S8be's `routineMagic` and S8bl's, which took
  ## the declaration, are this one reader.)
  if impl == nil or impl.kind notin RoutineNodes or impl.len < 5: return ""
  let prag = impl[4]
  if prag.kind != nnkPragma: return ""
  for p in prag:
    if p.kind == nnkExprColonExpr and p.len == 2 and
       p[0].kind in {nnkIdent, nnkSym} and macros.strVal(p[0]) == "magic" and
       p[1].kind in {nnkStrLit .. nnkTripleStrLit, nnkIdent, nnkSym}:
      return macros.strVal(p[1])
  ""

proc routineMagic*(sym: NimNode): string =
  ## RFC-0005 S8be. The `{.magic.}` name of the routine `sym` (`"AddI"` for
  ## `system.+` on `int`), or "" when it has none.
  if sym.kind != nnkSym: return ""
  let impl =
    try: sym.getImpl
    except CatchableError: return ""
  implMagic(impl)

proc loopIncRegion(s, owner: NimNode; loop: NimNode = nil): bool =
  ## RFC-0016 int6-t. Is the statement list `s`, in the typed body of the
  ## routine definition `owner`, exactly an audited loop-counter step: `{.push
  ## overflowChecks: off.}` (no other option), `inc` (`system.inc`, by its
  ## magic) of a local variable or the routine's `result` by one, `{.pop.}`,
  ## whose push is a
  ## `check_options.loopIncExemptions` template's as its own module expands it
  ## (`loopIncExempt`)? Its counter's loop bounds it (the allowlist's audit),
  ## so it neither overflows nor leaves its range: reading the routine as one
  ## scope loses nothing there. `loop`: the innermost typed `for` around `s`
  ## (RFC-0016 int6-f2).
  if s.kind != nnkStmtList or s.len != 3: return false
  let push = s[0]
  if not isPushPragma(push) or push.len != 2: return false
  let it = push[1]
  if it.kind != nnkExprColonExpr or it.len != 2 or
     checksNamed(nameOf(it[0])) != {coOverflow} or literalOn(it[1]) != 0:
    return false
  let step = s[1]
  if step.kind notin {nnkCall, nnkCommand} or step.len notin 2 .. 3 or
     not magicIs(routineMagic(step[0]), "Inc"): return false
  # RFC-0016 int6-w2: `result` is a local slot of the routine as a `var` is
  # (`sequtils.count` steps it); a parameter, a global or a path is not.
  if step[1].kind != nnkSym or step[1].symKind notin {nskVar, nskResult}:
    return false
  if step.len == 3 and
     (step[2].kind notin {nnkIntLit .. nnkInt64Lit} or step[2].intVal != 1):
    return false
  isPopPragma(s[2]) and loopIncExempt(owner, push, step[1], loop)

proc bodyCheckPragma*(n, owner: NimNode; loop: NimNode = nil): NimNode =
  ## RFC-0016 int6-t. The first pragma statement naming a check option in the
  ## typed body `n` of the routine definition `owner` (a routine declared in
  ## it aside: it is not run here), or nil. The typed body keeps every push
  ## and pop as a pragma statement, whether the definition's text wrote it, a
  ## template expanded it or a macro emitted it; int6-a5 and int6-m6 read the
  ## text, which holds the first only. An audited loop-counter step
  ## (`loopIncRegion`) is not one. `loop`: the innermost `for` statement
  ## whose body `n` is in (RFC-0016 int6-f2), passed down into a body only.
  if n == nil or n.kind in RoutineNodes: return nil
  if loopIncRegion(n, owner, loop): return nil
  if n.kind == nnkPragma:
    for it in n:
      if namesCheck(it): return n
  for i in 0 ..< n.len:
    let inner = if n.kind == nnkForStmt and i == n.len - 1: n else: loop
    result = bodyCheckPragma(n[i], owner, inner)
    if result != nil: return

const typedHostKinds = {nskProc, nskFunc, nskMethod, nskIterator, nskConverter}
  ## RFC-0016 int6-u. The owners a routine can be declared inside.

proc typedPushingHost(impl: NimNode): string =
  ## RFC-0016 int6-u. "" or why the typed routine definition `impl` is
  ## declared inside a routine, at any depth, whose typed body holds a check
  ## pragma (`bodyCheckPragma`): a routine declared there compiles under that
  ## push where it stands. `pushingHost` reads the definitions' text, which a push
  ## a template expands or a macro emits is not in; the typed body keeps every
  ## push as a pragma statement. Fail closed: a host whose typed body cannot
  ## be read, or a definition whose owner cannot be found, is named too.
  if impl.len == 0 or impl[0].kind != nnkSym:
    return "its definition's name is no symbol (`" &
           (if impl.len > 0: impl[0].repr else: "") & "`), so the routine " &
           "it is declared inside, if any, is not found"
  var o = impl[0].owner
  while o != nil and o.kind == nnkSym and o.symKind in typedHostKinds:
    let h =
      try: o.getImpl
      except CatchableError: nil
    let at = "it is declared inside `" & o.strVal & "` (line " &
             $o.lineInfoObj.line & "), whose typed body "
    if h == nil or h.kind notin RoutineNodes or h.len <= 6:
      return at & "the scan cannot read: a push there would place it"
    if bodyCheckPragma(h[6], h) != nil:
      return at & "pushes check options (a template's or a macro's push " &
             "among them): it takes that push's where it stands, which the " &
             "scan of the module's statements does not read"
    o = o.owner

# ---------------------------------------------------------------------------
# RFC-0016 CR4-H1 (round 5). The module-level expansion rule, structural.
#
# A routine at its module's level compiles under the check options in force
# where it stands. The scan of the module's statements reads the written
# pushes; a push a template expands or a macro emits is nowhere in the text.
# Four review rounds each modelled one more expansion form and each found the
# next, so the rule is now fail-closed by construction, not by a list of
# forms: a routine is read only where every statement spanning its line has
# an expansion closure the scan reads COMPLETELY and finds pushing nothing.
#
# One model, a resolver over module scopes:
#
# * A module's SCOPE (`expScopeOf`) is its text classified by `defsWalk`'s
#   partition: every template and macro definition its text holds ANYWHERE
#   (an include's, one nested in a definition's body, one inside a `suite`
#   block, a `block:`, a routine's body: its visibility is over-approximated
#   to the whole module, which can only add pushers and opacity; one nested
#   in a body is exported, whether `*` is written is not told at the
#   instantiation), and every other statement with its line span, an ENTRY
#   (a pragma block's pragma slot is one, spanning the block). A statement's
#   identifiers (a definition's pragma slot alone: a macro pragma on a
#   module-level routine may define anything beside it, where its statements
#   are its own position's; a call's own statement blocks left out, entries
#   of their own, every block nested deeper kept, save a trusted toolchain
#   block nested there, peeled into entries of its own) are judged by their
#   closures: every template reached injects the definitions its body holds
#   into this scope (`viaTwo()` -> `defPush()` -> `template pushyR4`), so the
#   scope is a fixpoint, rebuilt until no definition is added (a statement
#   not read whole by construction opens it once it settles: a callee an
#   early round has not yet found is no verdict). The block of
#   a call whose callee the scope finds is placed at the module's level and
#   joins it (`wrapBlk: template pushyB* = ...`); the block of a toolchain
#   block template trusted BY NAME (`expTrustedBlockCallees`: unittest's
#   `suite` and `test`, which open a plain block) is its own, unread; the
#   block of any other call no text in scope defines (a callee the scan
#   cannot spell, a name not on the list) is not read: the call is
#   incomplete.
#
# * A scope is OPEN when any of its statements expands a macro (its output is
#   not read, so it may define anything), or a template whose closure is not
#   read whole: a name in an open scope that no text defines may be the
#   module's. A name looked up THROUGH an open module (an import of it, or a
#   re-export) is incomplete unless its text defines it. A scope that
#   cannot be read whole (its text, an include, an import the scan cannot
#   place) is open with that reason; an import cycle is open on the module
#   that meets it second.
#
# * A name's CLOSURE (`expClosure`) is judged in the scope of the module that
#   writes it and, undeclared there, in the instantiation root's (a template's
#   undeclared names bind at the instantiation): found, its definitions are
#   trusted and read (a macro is incomplete; a template's text pushing is a
#   push; every identifier of its body, its formal parameters aside, is
#   judged in turn, the depth capped and a cycle judged by its other members;
#   incomplete dominates pushing). Not found in a closed scope, the name is
#   the toolchain's (none pushes, int6-w2); not found in an open scope, it is
#   incomplete.
#
# A verdict is cached per (module, root, name) once complete or declining; one
# the depth cap decided is cached for that depth alone; one a cycle or a scope
# under construction truncated is never cached as complete.
#
# PLACEMENT (`moduleLevelExpansionHost`): every entry spanning the routine's
# line is judged. One that is another routine's definition: the routine is
# lexically inside it and takes its placement (the entries spanning the host
# span it too); the host's own pushes are `pushingHost`'s and the typed
# read's, and the statements of its body spanning the routine are judged as
# the module's level is (`expWithin`: a macro call wrapping a lambda
# declines). A macro's definition spanning it: declined (the routine is the
# macro's product). A template's definition spanning it: the routine is that
# template's product (`expPlaceProduct`), placed by its NAME symbol's
# position where the name is a template parameter (the argument is written
# at the instantiation: the statements spanning it are the instantiation
# chain's outermost, judged, and one must reach the template), and otherwise
# (a name in the template's own text) by every statement of the root whose
# closure reaches the template, each judged, with the entries spanning it;
# none found, declined. A routine whose definition the text does not hold at
# its line, with no statement spanning it, is declined: it is the product of
# an expansion the scan cannot place. The routine's own pragmas are judged
# too (a macro pragma rewrites the definition where it stands).
#
# ORDER (`expHiddenPushBefore`, RFC-0016 W4, SND-13): a routine that FOLLOWS a
# statement at the module's scope which is an ORDER OPENER (`expOrderOpener`)
# is declined: a statement in statement position (a call, a bare name, a
# pragma statement, a definition's macro pragma, a compound statement holding
# any of these; `expOrderKinds`) whose expansion the scan does not read, or
# which expands a template whose closure, expanded in source order, leaves the
# option stack changed (a push no pop takes back, a pop of the caller's frame,
# a check set at its outer level; `expFold`, composed across the helpers it
# calls: a push in one helper's text and the pop in another's is balanced, a
# net-zero pop-then-push is not). The expansion may build a push whose
# pop is another expansion's, or nowhere, and the text bounds it in neither
# direction; no written `{.pop.}` clears it, since a pop takes one frame of a
# number the text does not tell. A plain routine written before the module's
# first such statement is read; a balanced template (`{.push X.}; body;
# {.pop.}`) opens nothing. A template's product is placed in the order by its
# name's position, where that lies outside every definition's text; a routine
# the order does not hold is declined where the module has any opener. Where
# the toolchain has `macros.getCheckOptions` the compiler's reading replaces
# the scan's (`compilerPosition`), and such a routine walks.
#
# Toolchain and stdlib templates and macros keep their treatment: a module the
# toolchain's (`lib:`), nelli's own, is not read, and a name it alone could
# define is clean in a closed scope. A routine whose file the scan has no
# text for (a routine `parseStmt` builds has none) is read as before.

type ExpDef = tuple[node: NimNode, exported: bool, module: string]
  ## A template or macro definition a module's text holds (its includes',
  ## and the ones a complete expansion injects, as exported), and the module
  ## it is defined in (the root, for an include).

type ExpEntry = object
  ## A statement of a module's text, at the module's level or in a call's
  ## block, by its file and line span.
  file: string
  module: string ## the module whose scope the entry is (the root, for an include)
  ord: int       ## its ordinal for rule B: that of its OUTERMOST module-level
                 ## statement (an include's statements are module-level
                 ## statements of their own, in order, at the include's
                 ## place; a nested entry shares its holder's, as Nim sems a
                 ## call's block inside the holder's own expansion)
  first, last: int
  node: NimNode
  spine: bool    ## placed at the module's scope (its level, or the block of
                 ## a call the scope resolves to a user template or macro)
  why: string    ## "" or why the statement is not read whole by construction
                 ## (a call block whose placement the scan does not read)

type ExpScope = object
  open: string                       ## "" or why names no text defines may be the module's
  openOrd: int                       ## the ordinal of the first opening entry (`ExpEntry.ord`):
                                     ## a lookup from a module-level statement before it is
                                     ## closed (round 9); 0 where the whole module is open
  defs: Table[string, seq[ExpDef]]   ## per `nimIdentNormalize`d name
  imports: seq[string]               ## as `CompileEvent.targets`
  entries: seq[ExpEntry]
  topOrd: int                        ## classification state: the ordinal of the module-level
  depth: int                         ## statement being classified; nesting below one

type StackEff = object
  ## A composed effect on the option stack (`expFold`): the depth relative to
  ## where the walk began, the lowest it reached, and the lowest at which a
  ## check was set in statement form.
  cur, low, setLow: int
  hasSet, mixed: bool

type ExpVerdict = object
  why: string            ## "" where the closure is read whole; else why not
  pushes: bool           ## a template of the closure pushes check options
  unbalanced: bool       ## the closure, expanded in source order, leaves the
                         ## option stack other than it found it (`expFold`:
                         ## a frame left pushed, a frame of the caller's
                         ## taken, a check set in the caller's frame, or
                         ## overloads whose effects differ): the order rule's
                         ## opener, where `pushes` is the spanning rule's
  eff: StackEff          ## the composed effect (`expFold`): `cur` the frames
                         ## it leaves pushed (negative: frames of the
                         ## caller's it takes), `low` the lowest depth it
                         ## reaches, `setLow` the lowest at which a check
                         ## pragma in statement form stands, `mixed` where
                         ## the name's definitions (overloads) differ or no
                         ## one count holds: no one number is the closure's
  injects: seq[ExpDef]   ## the definitions the reached templates' bodies hold
  reached: seq[string]   ## the names of the templates the closure reached

var expScopes {.compileTime.}: Table[int, ExpScope]
  ## Keyed by `pathId(normalPath(raw))`.
var expScopeWork {.compileTime.}: Table[int, ExpScope]
var expScopeActive {.compileTime.}: seq[string]
var expScopeTaint {.compileTime.}: int
  ## A lookup into a scope under construction (its own fixpoint, or an import
  ## cycle): the verdict that made it is not the final scope's.
type ExpVKey = (int, int, int, int)
  ## (module id, root id, name id, closed flag), ids from `pathId`.
var expVerdicts {.compileTime.}: Table[ExpVKey, ExpVerdict]
var expActive {.compileTime.}: seq[ExpVKey]
var expCycleTaint {.compileTime.}: int
  ## A closure met on its own cycle is judged by the cycle's other members:
  ## the truncated verdict is never cached as complete.

const expansionDepthCap = 16

var expCapHits {.compileTime.}: int
var expCapVerdicts {.compileTime.}: Table[(ExpVKey, int), ExpVerdict]
  ## A verdict that rests on the read depth holds for the depth it was reached
  ## at only: keyed by it, never taken for the callee's own.

const expOwnKinds = {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkIteratorDef,
                     nnkConverterDef, nnkLambda, nnkTemplateDef, nnkMacroDef}
  ## What a template's body or a statement may hold whose body is its own
  ## position's: a routine's body compiles under its own pushes
  ## (`pushingHost`, the typed read); a nested template's or macro's body
  ## expands where it is called, judged there. Their pragmas are taken (a
  ## macro pragma rewrites the definition where it stands).

const expPlainKinds = defsUnreadKinds - {nnkCall, nnkCommand, nnkCallStrLit}
  ## `defsWalk`'s unread kinds, the calls apart (`expClassify` opens their
  ## blocks): together with its other branches, the whole of `NimNodeKind`.

proc expParamNames(def: NimNode; acc: var seq[string]) =
  ## The formal and generic parameter names of a template or macro
  ## definition: bound to the arguments, they name no template of the scope.
  for slot in [2, 3]:
    if def.len <= slot: continue
    for id in def[slot]:
      if id.kind != nnkIdentDefs or id.len < 3: continue
      for i in 0 ..< id.len - 2:
        var h = id[i]
        while h.kind in {nnkPostfix, nnkPragmaExpr} and h.len > 0:
          h = h[if h.kind == nnkPostfix: 1 else: 0]
        let s = spelledName(h)
        if s.len > 0: acc.add nimIdentNormalize(s)

proc expNestedDefs(n: NimNode; module: string; acc: var seq[ExpDef];
                   why: var string) =
  ## The templates and macros defined under `n`, at any depth: defined where
  ## the holding body is instantiated, as exported (the over-approximation).
  if n.kind in {nnkTemplateDef, nnkMacroDef} and n.len >= 7:
    let nm = nimIdentNormalize(routineNameOf(n[0]))
    if nm.len == 0:
      if why.len == 0:
        why = "a definition whose name the scan cannot read: `" & n[0].repr & "`"
    else:
      acc.add (node: n, exported: true, module: module)
  for c in n: expNestedDefs(c, module, acc, why)

proc expAddDef(sc: var ExpScope; d: ExpDef) =
  ## `d` into the scope's definitions, once per node.
  let nm = nimIdentNormalize(routineNameOf(d.node[0]))
  for have in sc.defs.getOrDefault(nm):
    if have.node == d.node: return
  sc.defs.mgetOrPut(nm, @[]).add d

const expTrustedBlockCallees = ["suite", "test"]
  ## The toolchain's block templates whose block the scan leaves unplaced, by
  ## name: unittest's `suite` and `test` open a plain block (which pushes
  ## nothing, int6-w2), and a test file's routines stand in them. A
  ## module-level call block of any other callee no text in scope defines is
  ## incomplete (R5-3): the trust is no wider than this list, and a name on
  ## it that some text in scope defines is that definition's.

var expTargets {.compileTime.}: Table[string, tuple[path, why: string]]

proc expTargetPath(t: string; why: var string): string =
  ## The user module an import target names; "" for a library one (the
  ## toolchain's, nelli's own) and where it cannot be placed (`why` is set).
  ## Placed once per target: `anchored` asks the disk.
  if t notin expTargets:
    var r: tuple[path, why: string]
    if t.startsWith("lib:") or t.startsWith("lib?:"): discard
    elif t.startsWith("?"):
      r.why = "an import names a module the scan cannot place (`" & t & "`)"
    else:
      let raw = anchored(t)
      let path = if raw.len > 0: raw else: t
      if not (isOwnRuntime(normalPath(path)) or isOwnSource(path)): r.path = path
    expTargets[t] = r
  var r = expTargets[t]
  if r.why.len > 0: why = r.why
  r.path

proc expScopeOf(raw: string): ExpScope

proc expExported(target, name: string; cands: var seq[ExpDef];
                 open: var string; seen: var seq[string]) =
  ## What the module `target` hands an importer under `name`: its exported
  ## definitions (the injected ones among them), and what it re-exports. An
  ## open module, or one not read whole, is noted in `open`.
  var why = ""
  let path = expTargetPath(target, why)
  if path.len == 0:
    if why.len > 0 and open.len == 0: open = why
    return
  let key = normalPath(path)
  if key in seen: return
  seen.add key
  let sc = expScopeOf(path)
  if sc.open.len > 0 and open.len == 0:
    open = "`" & path.extractFilename & "` is an open scope: " & sc.open
  for e in sc.defs.getOrDefault(name):
    if e.exported: cands.add e
  let d = defsOf(path)
  if d.unknown.len > 0 and open.len == 0:
    open = "`" & path.extractFilename & "` is not read whole: " & d.unknown
  if name in d.exportedNames and open.len == 0:
    open = "`" & path.extractFilename & "` re-exports `" & name &
           "` from a module the scan does not place"
  for rt in d.reexports:
    expExported(rt, name, cands, open, seen)

proc expLookup(modRaw, name: string; cands: var seq[ExpDef];
               open: var string; at = -1) =
  ## The definitions `name` resolves to in the scope of the module `modRaw`:
  ## its own and injected, then its imports' exports. `open` is why a
  ## definition may be missed: the module's scope or one looked through is
  ## open, or not read whole. `at` is the ordinal of the module-level entry
  ## of `modRaw` the lookup is made from, -1 for any position (a routine's
  ## body, another module): the module's own openness is positional (round
  ## 9), a lookup before its first opening entry is closed; an import's
  ## openness is whole.
  let sc = expScopeOf(modRaw)
  if sc.open.len > 0 and open.len == 0 and (at < 0 or sc.openOrd <= at):
    open = sc.open
  cands.add sc.defs.getOrDefault(name)
  var seen = @[normalPath(modRaw)]
  for t in sc.imports:
    expExported(t, name, cands, open, seen)

proc expCallBlocks(n: NimNode): seq[NimNode] =
  ## The statement blocks a call carries (a `do` block's body among them).
  if n.kind in {nnkCall, nnkCommand, nnkCallStrLit}:
    for c in n:
      if c.kind == nnkStmtList: result.add c
      elif c.kind == nnkDo and c.len > 6: result.add c[6]

proc expTrustedBlock(module: string; n: NimNode; root = ""): bool =
  ## `n` is a call with a statement block of a toolchain block template
  ## trusted by name (`expTrustedBlockCallees`) that no text in the scope of
  ## `module` defines, nor in the scope of `root` where one is given (a
  ## template's body, whose undeclared names bind where it is instantiated:
  ## `expClosure`): its block is its own position, unread, an entry of its
  ## own (`expClassify`) or left out of the closure (`expIdents`), wherever
  ## the call stands. A name on the list that some text defines is that
  ## definition's (found wins over trust).
  if expCallBlocks(n).len == 0: return false
  let callee = calleeName(n)
  if callee notin expTrustedBlockCallees: return false
  var cands: seq[ExpDef]
  var open = ""
  expLookup(module, callee, cands, open)
  if cands.len == 0 and root.len > 0 and normalPath(root) != normalPath(module):
    expLookup(root, callee, cands, open)
  cands.len == 0

const nimSpecialWords* = [
    "addr", "and", "as", "asm", "bind", "block", "break", "case", "cast",
    "concept", "const", "continue", "converter", "defer", "discard",
    "distinct", "div", "do", "elif", "else", "end", "enum", "except",
    "export", "finally", "for", "from", "func", "if", "import", "in",
    "include", "interface", "is", "isnot", "iterator", "let", "macro",
    "method", "mixin", "mod", "nil", "not", "notin", "object", "of", "or",
    "out", "proc", "ptr", "raise", "ref", "return", "shl", "shr", "static",
    "template", "try", "tuple", "type", "using", "var", "when", "while",
    "xor", "yield", ":", "::", "=", ".", "..", "*", "-", "_", "magic",
    "thread", "final", "profiler", "memtracker", "objchecks", "intdefine",
    "strdefine", "booldefine", "cursor", "noalias", "effectsOf",
    "uncheckedAssign", "runnableExamples", "immediate", "constructor",
    "destructor", "delegator", "override", "importcpp", "cppNonPod",
    "importobjc", "importCompilerProc", "importc", "importjs", "exportc",
    "exportcpp", "exportnims", "incompleteStruct", "completeStruct",
    "requiresInit", "align", "nodecl", "pure", "sideEffect", "header",
    "noSideEffect", "gcsafe", "noreturn", "nosinks", "lib", "dynlib",
    "compilerproc", "core", "procvar", "base", "used", "fatal", "error",
    "warning", "hint", "warningAsError", "hintAsError", "line", "push",
    "pop", "define", "undef", "lineDir", "stackTrace", "lineTrace", "link",
    "compile", "linksys", "deprecated", "varargs", "callconv", "debugger",
    "nimcall", "stdcall", "cdecl", "safecall", "syscall", "inline",
    "noinline", "fastcall", "thiscall", "closure", "noconv", "on", "off",
    "checks", "rangeChecks", "boundChecks", "overflowChecks", "nilChecks",
    "floatChecks", "nanChecks", "infChecks", "styleChecks",
    "staticBoundChecks", "nonReloadable", "executeOnReload", "assertions",
    "patterns", "trmacros", "sinkInference", "warnings", "hints",
    "optimization", "raises", "writes", "reads", "size", "effects", "tags",
    "forbids", "requires", "ensures", "invariant", "assume", "assert",
    "deadCodeElim", "safecode", "package", "noforward", "reorder",
    "norewrite", "nodestroy", "pragma", "compileTime", "noinit", "passc",
    "passl", "localPassC", "borrow", "discardable", "fieldChecks",
    "subschar", "acyclic", "shallow", "unroll", "linearScanEnd",
    "computedGoto", "experimental", "doctype", "write", "gensym", "inject",
    "dirty", "inheritable", "threadvar", "emit", "asmNoStackFrame",
    "asmSyntax", "implicitStatic", "global", "codegenDecl", "unchecked",
    "guard", "locks", "partial", "explain", "liftlocals", "enforceNoRaises",
    "systemRaisesDefect", "redefine", "callsite", "quirky", "extern", "goto",
    "register", "union", "packed", "virtual", "volatile", "member", "bycopy",
    "byref", "bitsize", "all", "sendable"]
  ## RFC-0016 W4 review (rounds 10, 11). The words the compiler decides a
  ## pragma key by before any lookup: `compiler/wordrecg.nim`'s
  ## `TSpecialWord` on Nim 2.2.10 (the toolchain the scan is pinned to), less
  ## `wInvalid` and less `nonPragmaWordsLow .. nonPragmaWordsHigh` (`wAuto ..
  ## wOneWay`, the C/C++ codegen keywords: `new`, `default`, `int`, ...).
  ## `trees.whichPragma` maps that range to `wInvalid`, and
  ## `semstmts.isPossibleMacroPragma` takes any `wInvalid` key that is no
  ## user pragma and no custom pragma for a macro or template pragma: a user
  ## `template new(prc: untyped)` written `proc g() {.new.}` expands (round 11,
  ## F3). Every word kept here is one `whichPragma` returns as itself, so the
  ## compiler never expands it as a user pragma (it is a built-in pragma, an
  ## invalid one for the position, or a keyword the lexer never makes an
  ## identifier). Derived by listing the enum's string values in order and
  ## dropping that range; `tests/tsymex_0016_w4_order_h.nim` re-derives it from
  ## the compiler's source where that is at hand, and pins `NimVersion` to
  ## 2.2.10 where it is not. `scripts/gen-nim-special-words.py` emits and
  ## checks it against a `wordrecg.nim`; CI runs the check against the
  ## digest-pinned upstream file (rfc0016-ledger.yaml, `special-words`).
  ## Regenerate with `emit` on a toolchain move.

const nimSpecialWordKeys = block:
  ## `nimSpecialWords` as `nimIdentNormalize` spells an identifier: the
  ## compiler's identifier table is style-insensitive past the first
  ## character, so `overflow_checks` is `wOverflowChecks` (round 11, F2: the
  ## camelCase entries were compared unnormalised and never matched).
  var r: seq[string]
  for w in nimSpecialWords: r.add nimIdentNormalize(w)
  r

proc isNimSpecialWord(n: NimNode): bool =
  ## `n` is a plain identifier the compiler reads as one of its pragma words
  ## (`nimSpecialWords`): `whichPragma` answers before any lookup, so the
  ## word names no user template or macro wherever the compiler reads a
  ## pragma key (`isPossibleMacroPragma` requires `whichPragma == wInvalid`).
  ## Identifier equality is Nim's (`nimIdentNormalize`: the first character's
  ## case is kept, so `NoInline` is not `noinline`); a quoted name
  ## (`nnkAccQuoted`) is `wInvalid` to `whichPragma`, and is not one.
  n.kind in {nnkIdent, nnkSym} and nimIdentNormalize(n.strVal) in nimSpecialWordKeys

proc expPragmaKey(it: NimNode): NimNode =
  ## The key of the pragma item `it`: its head where it is a call shape
  ## (`rangeChecks: off`, `raises: []`, `deprecated("x")`, `deprecated"x"`),
  ## else itself. Round 12: only the compiler's `nkPragmaCallKinds`
  ## (`nnkExprColonExpr`, `nnkCall`, `nnkCallStrLit`) are call-shaped keys;
  ## an `nnkCommand` item is none, so its head is not read as a key (the item
  ## stands whole, fail-closed: its name is judged as any other).
  if it.kind in {nnkExprColonExpr, nnkCall, nnkCallStrLit} and it.len > 0: it[0]
  else: it

type
  ExpEventKind = enum
    evName   ## a name, which may expand a template or a macro
    evPush   ## a written `{.push.}` statement
    evPop    ## a written `{.pop.}` statement
    evSet    ## a written check pragma in statement form (`{.rangeChecks: off.}`)
    evWhen   ## a `when`: one branch of it is compiled
  ExpEvent = object
    ## RFC-0016 W4 round 11 (R11-D2). One step of a text's expansion, in
    ## source order: what the closure's names (`expIdents`) and its composed
    ## stack effect (`expFold`) are both read from (`expEvents`), so the two
    ## readings cannot disagree on what the text holds.
    exact: bool  ## expanded once, where it stands: false in a call's
                 ## argument or a parameter's default (round 11, F1)
    case kind: ExpEventKind
    of evName: name: string   ## `nimIdentNormalize`d; "" where unspellable
    of evWhen:
      branches: seq[seq[ExpEvent]]
      hasElse: bool
    of evPush, evPop, evSet: discard

const expHeadCallKinds = {nnkCall, nnkCommand, nnkCallStrLit, nnkInfix,
                          nnkPrefix, nnkPostfix, nnkExprColonExpr,
                          nnkHiddenCallConv}
  ## Call shapes whose first child is the callee (a pragma item `k: v` is
  ## `k` called on `v`): a plain name there is expanded once, where the call
  ## stands; every other child is an argument.
const expArgKinds = {nnkDotExpr, nnkBracketExpr, nnkCurlyExpr, nnkObjConstr}
  ## Call shapes whose callee is no plain first child (`a.b`, `a[i]`, `a{i}`,
  ## `T(f: v)`): every child is read as an argument.

proc expEvents(n: NimNode; acc: var seq[ExpEvent]; blocks: bool;
               entryOf = ""; rootOf = ""; stmts = true; idents = true;
               exact = true) =
  ## RFC-0016 W4 (rounds 4 to 11). The expansion steps of `n`, in source
  ## order. Every identifier is a name (`evName`): any one may name a
  ## template or a macro (a callee, a value, an argument, a pragma). With
  ## `stmts`, a pragma statement is a push, a pop or a check set; a
  ## definition's pragma slot is the definition's (`stmts` false there), as a
  ## `do` block's body is a routine's.
  ##
  ## What the text holds that expands nothing, in this one place:
  ## - a definition (`expOwnKinds`) is its pragma slot alone: its body is its
  ##   own position's (a routine's pushes are its own; a nested template's or
  ##   macro's body expands where it is called);
  ## - a pragma key that is one of the compiler's pragma words
  ##   (`isNimSpecialWord`): `whichPragma` decides it before any lookup, a
  ##   macro or template pragma is tried only for a key that is none
  ##   (`isPossibleMacroPragma`), and a user pragma (`{.pragma: w.}`),
  ##   module-local by Nim's rule, expands to a pragma list applied under the
  ##   same valid set, where a non-keyword item must be a `{.pragma.}`
  ##   annotation (`semCustomPragma`). Its arguments stay (a value is an
  ##   expression, which may expand);
  ## - with `blocks` false, `n` is an entry (`expClassify`) and, where it is a
  ##   call, its OWN statement blocks are left out: they are entries of their
  ##   own. A call nested below keeps its blocks (`expClassify` reaches none
  ##   of them), save a trusted toolchain block (`expTrustedBlock`, in the
  ##   scope of the module `entryOf`, a template's body instantiated in
  ##   `rootOf`): its block is its own position, unread (round 9), its names
  ##   left out (`idents` false) and its written pragmas kept, as a plain
  ##   block's.
  ##
  ## Round 11 (F1): a template may expand an argument twice, or never, and a
  ## parameter's default once per use. A step in a call's argument (every
  ## child of a call shape but a plain-name callee, `expHeadCallKinds`,
  ## `expArgKinds`) or in a default is not `exact`: its count is not the
  ## text's, and `expFold` reads no effect from it but the identity.
  case n.kind
  of nnkIdent, nnkSym, nnkAccQuoted:
    if not idents: return
    let s = if n.kind == nnkAccQuoted: spelledName(n) else: n.strVal
    acc.add ExpEvent(kind: evName, exact: exact,
                     name: if s.len == 0: "" else: nimIdentNormalize(s))
  of expOwnKinds:
    if n.len > 4:
      expEvents(n[4], acc, true, entryOf, rootOf, stmts = false, idents, exact)
  of nnkPragma:
    if stmts:
      if isPushPragma(n): acc.add ExpEvent(kind: evPush, exact: exact)
      elif isPopPragma(n): acc.add ExpEvent(kind: evPop, exact: exact)
      elif inRoutineChecks(n, allChecks, allChecks).len > 0:
        acc.add ExpEvent(kind: evSet, exact: exact)
    for it in n:
      let key = expPragmaKey(it)
      if isNimSpecialWord(key):
        if key != it:
          for i in 1 ..< it.len:
            expEvents(it[i], acc, true, entryOf, rootOf, stmts = false,
                      idents, exact = false)
      else:
        expEvents(it, acc, true, entryOf, rootOf, stmts = false, idents, exact)
  of nnkDo:
    for c in n:
      expEvents(c, acc, true, entryOf, rootOf, stmts = false, idents, exact)
  of nnkWhenStmt:
    # RFC-0016 W4 review (round 10). Nim compiles exactly one branch of a
    # `when` (the first whose condition holds, else the `else`, else none),
    # which the scan does not decide: each branch's steps are kept apart
    # (`expFold` composes each on its own).
    var ev = ExpEvent(kind: evWhen, exact: exact)
    for br in n:
      if br.kind == nnkElse: ev.hasElse = true
      var b: seq[ExpEvent]
      for c in br:
        expEvents(c, b, true, entryOf, rootOf, stmts, idents, exact)
      ev.branches.add b
    acc.add ev
  else:
    let own = not blocks and n.kind in {nnkCall, nnkCommand, nnkCallStrLit}
    let trusted = idents and blocks and entryOf.len > 0 and
                  expTrustedBlock(entryOf, n, rootOf)
    let head = n.kind in expHeadCallKinds
    let args = n.kind in expArgKinds
    for i in 0 ..< n.len:
      let c = n[i]
      if (own or trusted) and c.kind == nnkDo: continue
      if own and c.kind == nnkStmtList: continue
      if trusted and c.kind == nnkStmtList:
        expEvents(c, acc, true, entryOf, rootOf, stmts, idents = false, exact)
        continue
      let callee = head and i == 0 and
                   c.kind in {nnkIdent, nnkSym, nnkAccQuoted}
      expEvents(c, acc, true, entryOf, rootOf, stmts, idents,
                exact and not args and (callee or not head))

proc expNamesOf(evs: seq[ExpEvent]; acc: var seq[string]) =
  ## The names of `evs`, every `when` branch's among them, in order of first
  ## sight.
  for e in evs:
    case e.kind
    of evName:
      if e.name notin acc: acc.add e.name
    of evWhen:
      for b in e.branches: expNamesOf(b, acc)
    of evPush, evPop, evSet: discard

proc expIdents(n: NimNode; acc: var seq[string]; blocks: bool;
               entryOf = ""; rootOf = "") =
  ## Every identifier `n` spells, `nimIdentNormalize`d, in order of first
  ## sight (`expEvents`' names: what the text holds that expands nothing is
  ## left out there). A quoted name the scan cannot spell is "" (judged
  ## incomplete). `blocks`, `entryOf` and `rootOf` as `expEvents` reads them:
  ## a product declared inside a trusted block declines (`expPlaceProduct`).
  var evs: seq[ExpEvent]
  expEvents(n, evs, blocks, entryOf, rootOf)
  expNamesOf(evs, acc)

proc expStmtNames(n: NimNode; root: string): seq[string] =
  ## The identifiers of the module-level statement `n` of the module `root`
  ## whose closures the order and spanning rules judge (`expIdents`, the
  ## statement's own blocks left out: entries of their own). RFC-0016 W4
  ## review (round 10): the callee of a toolchain block template trusted by
  ## name (`expTrustedBlock`: `suite`, `test`, where no text in scope defines
  ## the name) is left out as well. R5-3 and round 9 already read such a
  ## call by that trust wherever it stands (its block its own position, its
  ## statements confined to it, a plain block that pushes nothing); judging
  ## the same call's callee as a name an unread expansion may have defined
  ## read every `suite` after a module's first macro statement as an opener,
  ## which no premise of the trust supports. Found wins over trust as before:
  ## a `suite` some text defines is that definition's, and is looked up.
  ## Round 11: the callee POSITION is left out, not the name: the same name
  ## written elsewhere in the statement is judged.
  if expTrustedBlock(root, n):
    ## Round 12: the callee is the one `expTrustedBlock` trusted
    ## (`calleeName`), so `a.suite` and `suite[T]` are left out as `suite` is.
    ## What stands around the callee name is still judged: a receiver
    ## (`a` of `a.suite`) and a generic argument (`T`) are names.
    var evs: seq[ExpEvent]
    var h = n[0]
    if h.kind == nnkBracketExpr and h.len > 0:
      for i in 1 ..< h.len: expEvents(h[i], evs, true, root, exact = false)
      h = h[0]
    if h.kind == nnkDotExpr and h.len == 2:
      expEvents(h[0], evs, true, root, exact = false)
    for i in 1 ..< n.len:
      if n[i].kind notin {nnkStmtList, nnkDo}:
        expEvents(n[i], evs, true, root, exact = false)
    expNamesOf(evs, result)
  else:
    expIdents(n, result, blocks = false, entryOf = root)

proc expScopeNow(raw: string): ExpScope =
  ## The scope of the module at `raw` as the lookups see it now: settled, or
  ## the working one under construction (the round before), or none. No
  ## taint: the lookups of the same closure take it.
  let kid = pathId(normalPath(raw))
  if kid in expScopes: expScopes[kid] else: expScopeWork.getOrDefault(kid)

proc identity(eff: StackEff): bool =
  ## The effect leaves the option stack as it found it at every point: no
  ## frame pushed or taken, no check set, one effect.
  not eff.mixed and eff.cur == 0 and eff.low == 0 and not eff.hasSet

proc effApply(eff: var StackEff; v: StackEff) =
  ## The effect of expanding a closure of effect `v` at the current depth.
  if v.mixed: eff.mixed = true
  if v.hasSet:
    let at = eff.cur + v.setLow
    eff.setLow = if eff.hasSet: min(eff.setLow, at) else: at
    eff.hasSet = true
  eff.low = min(eff.low, eff.cur + v.low)
  eff.cur += v.cur

proc expFold(evs: seq[ExpEvent]; eff: var StackEff; params: seq[string];
             inner: Table[string, ExpVerdict]) =
  ## RFC-0016 W4 review (the order rule), composed. The effect on the option
  ## stack of the steps `evs` of a template's text (`expEvents`), in SOURCE
  ## ORDER: a written `{.push.}` is a frame, a written `{.pop.}` takes one
  ## (below the start it is the caller's), a check pragma in statement form
  ## sets the frame in force; a name that expands a template of the closure
  ## (`inner`, the verdicts `expClosure` reached, a parameter aside) applies
  ## that closure's own composed effect where it stands, so `hookOn(); body;
  ## hookOff()` (a push in one helper's text, the pop in another's) is read
  ## balanced, as `{.push X.}; body; {.pop.}` is, and `hookOn()` alone, or
  ## `hookOff(); hookOn()` (net zero, the caller's frame taken), is not.
  ##
  ## Round 11 (F1): a step that is not `exact` (in a call's argument, or a
  ## default) is expanded as many times as the callee's text says, which may
  ## be none or several: only an identity effect is the same at every count
  ## and every place, so any other makes the composition no one effect
  ## (`mixed`, an opener). `twice(pushOffP()); popP()` is not balanced.
  ##
  ## A `when` (round 10): each branch is composed on its own; branches whose
  ## effects differ leave no one effect, a `when` without an `else` has an
  ## empty branch. An `if` or a `case` is not this: Nim sems every branch of
  ## those, in order, and a pragma statement takes effect at sem time, so
  ## the sequential walk is exact for them.
  for e in evs:
    if eff.mixed: return
    var step: StackEff
    case e.kind
    of evName:
      if e.name.len == 0 or e.name in params or e.name notin inner: continue
      step = inner[e.name].eff
    of evPush:
      step.cur = 1
    of evPop:
      step.cur = -1
      step.low = -1
    of evSet:
      step.hasSet = true
    of evWhen:
      var first = true
      for b in e.branches:
        var be: StackEff
        expFold(b, be, params, inner)
        if first:
          step = be
          first = false
        elif be != step:
          step.mixed = true
      if not e.hasElse and not first and not step.identity: step.mixed = true
    if e.exact: effApply(eff, step)
    elif not step.identity: eff.mixed = true

proc expClosure(name, modRaw, root: string; depth: int; at = -1): ExpVerdict =
  ## The expansion closure of `name` as the module `modRaw` writes it, the
  ## outermost template instantiated in `root` by the statement at the root
  ## ordinal `at` (-1: any position, a routine's body): read whole and
  ## pushing or not, or why it is not read whole (a macro, a name no text in
  ## scope defines where the scope is open at `at`, a chain past the read
  ## depth, a module not read whole).
  if name.len == 0:
    return ExpVerdict(why: "a name the scan cannot read")
  # Two position classes (round 9): before the root's first opening entry,
  # where the root's own undeclared names are closed, and at or after it or
  # anywhere, where they are open. A closed root has one class.
  let rsc = expScopeNow(root)
  let pos = if at >= 0 and rsc.open.len > 0 and at < rsc.openOrd: "|closed"
            else: ""
  let vkey: ExpVKey = (pathId(normalPath(modRaw)), pathId(normalPath(root)),
                       pathId(name), if pos.len > 0: 1 else: 0)
  if vkey in expVerdicts: return expVerdicts[vkey]
  let ckey = (vkey, depth)
  if ckey in expCapVerdicts: return expCapVerdicts[ckey]
  if vkey in expActive:
    inc expCycleTaint          # a cycle: the others on it judge it
    return
  if depth > expansionDepthCap:
    inc expCycleTaint
    inc expCapHits
    return ExpVerdict(why: "a template whose expansion nests deeper than the scan reads")
  # Taken before the lookups: one into a scope under construction (the
  # fixpoint's early rounds hand out a scope its text has not yet filled) is
  # the taint this verdict must not be cached past.
  let s0 = expScopeTaint
  var cands: seq[ExpDef]
  var open = ""
  let own = normalPath(root) == normalPath(modRaw)
  expLookup(modRaw, name, cands, open, if own: at else: -1)
  if cands.len == 0 and not own:
    # Undeclared where written: bound at the instantiation.
    expLookup(root, name, cands, open, at)
  if cands.len == 0:
    if open.len > 0:
      result.why = "a name the scan cannot resolve (" & open & ")"
      if expScopeTaint == s0: expVerdicts[vkey] = result
    elif expScopeTaint == s0:
      expVerdicts[vkey] = result
    return
  expActive.add vkey
  let t0 = expCycleTaint
  let c0 = expCapHits
  var judged = 0
  block judge:
    for d in cands:
      if d.node.kind == nnkMacroDef:
        result.why = "a macro, whose expansion the scan does not read"
        break judge
      let dn = nimIdentNormalize(routineNameOf(d.node[0]))
      if dn.len > 0 and dn notin result.reached: result.reached.add dn
      if pushesInBody(d.node[6]): result.pushes = true
      var why = ""
      expNestedDefs(d.node[6], d.module, result.injects, why)
      if why.len > 0:
        result.why = why
        break judge
      var params: seq[string]
      expParamNames(d.node, params)
      # The definition's steps (`expEvents`): its text, and its parameters'
      # default values, which expand at the call, before the body, once per
      # use of the parameter (not `exact`, round 11).
      var defaults, body: seq[ExpEvent]
      if d.node.len > 3:
        for id in d.node[3]:
          if id.kind == nnkIdentDefs and id.len >= 3:
            expEvents(id[id.len - 1], defaults, true, d.module, root,
                      stmts = false, exact = false)
      expEvents(d.node[6], body, true, d.module, root)
      var names: seq[string]
      expNamesOf(body, names)
      expNamesOf(defaults, names)
      var inner: Table[string, ExpVerdict]
      for nm in names:
        if nm in params: continue
        let v = expClosure(nm, d.module, root, depth + 1, at)
        if v.why.len > 0:
          result.why = "a template that expands `" & nm & "`, " & v.why
          break judge
        inner[nm] = v
        if v.pushes: result.pushes = true
        for e in v.injects: result.injects.add e
        for r in v.reached:
          if r notin result.reached: result.reached.add r
      # The composed stack effect of this definition's text, in source order
      # (`expFold`).
      var eff: StackEff
      expFold(defaults, eff, params, inner)
      expFold(body, eff, params, inner)
      if judged == 0: result.eff = eff
      elif eff != result.eff: result.eff.mixed = true
      inc judged
    # Judged as the module-level statement that expands it: a frame left
    # pushed, a frame of the caller's taken, a check set in the caller's
    # frame, or no one effect.
    result.unbalanced = result.eff.mixed or result.eff.cur != 0 or
                        result.eff.low < 0 or
                        (result.eff.hasSet and result.eff.setLow == 0)
  discard expActive.pop()
  if expScopeTaint != s0:
    # Judged against a scope under construction: the final scope's verdict is
    # computed when it is placed.
    discard
  elif expCapHits != c0:
    # The depth cap decided some part of it: not the callee's verdict at
    # another depth. Kept for this depth, so a fan-out is judged once.
    if result.why.len > 0: expCapVerdicts[ckey] = result
  elif result.why.len > 0 or expCycleTaint == t0:
    expVerdicts[vkey] = result

proc expCallBlockWhy(n: NimNode; module: string; found: var bool): string =
  ## RFC-0016 R5-3. The placement of the statement blocks the call `n`
  ## carries: `found` where the callee is a template or macro the scope of
  ## `module` finds (the blocks are the module's scope's, their statements
  ## judged there); "" too where it is a toolchain block template trusted by
  ## name (`expTrustedBlockCallees`: the blocks are their own, unread); else
  ## why the blocks' placement is not read (a callee the scan cannot spell,
  ## or a name no text defines that is not on the list, may be anything).
  ## "" for a statement that carries no block.
  found = false
  if expCallBlocks(n).len == 0: return
  let callee = calleeName(n)
  var cands: seq[ExpDef]
  var open = ""
  if callee.len > 0: expLookup(module, callee, cands, open)
  if cands.len > 0:
    found = true
    return
  if callee in expTrustedBlockCallees: return
  "a call" & (if callee.len > 0: " of `" & callee & "`"
              else: " whose callee the scan cannot spell") &
    " with a statement block: no text in scope defines the callee, and it " &
    "is no toolchain block template the scan trusts (`suite`, `test`), so " &
    "the block's placement is not read"

proc expPeel(n: NimNode; module, fromFile: string;
             including: var seq[string]; sc: var ExpScope; blocks = false)

proc expClassify(n: NimNode; module, fromFile: string;
                 including: var seq[string]; sc: var ExpScope; spine: bool) =
  ## The statements of a module's text, by `defsWalk`'s partition of the node
  ## kinds: every definition the text holds indexed (at the module's scope,
  ## wherever it stands: R5-1), every statement an entry, a call's blocks
  ## placed at the module's scope where the callee is found there, in their
  ## own, unread, where it is a toolchain block template trusted by name, and
  ## not read otherwise. A trusted block nested below a statement (a `suite`
  ## in a `block:`) is peeled into entries of its own too (`expPeel`), as
  ## `expIdents` leaves it out of the statement's. Exhaustive over
  ## `NimNodeKind`: a kind a toolchain adds fails the build until classified.
  template entry(w: string = "") =
    sc.entries.add ExpEntry(file: normalPath(fromFile), module: module,
      ord: sc.topOrd, first: n.lineInfoObj.line, last: lastLine(n),
      node: n, spine: spine, why: w)
  template defsIn(c: NimNode) =
    # Every template or macro defined under `c`, at any depth, is the
    # scope's (as exported: the over-approximation).
    var why = ""
    var nested: seq[ExpDef]
    expNestedDefs(c, module, nested, why)
    for e in nested: sc.expAddDef e
    if why.len > 0 and sc.open.len == 0: sc.open = why
  case n.kind
  of nnkStmtList, nnkStmtListExpr:
    for c in n:
      if sc.depth == 0: inc sc.topOrd
      expClassify(c, module, fromFile, including, sc, spine)
  of nnkWhenStmt:
    # Every branch may be compiled: fail closed.
    for br in n:
      if br.len > 1: defsIn(br[0])
      if br.len > 0:
        expClassify(br[br.len - 1], module, fromFile, including, sc, spine)
  of nnkPragmaBlock:
    # The pragma slot is an entry spanning the block (R5-6); the block's
    # statements are their own.
    if n.len > 0:
      sc.entries.add ExpEntry(file: normalPath(fromFile), module: module,
        ord: sc.topOrd, first: n.lineInfoObj.line, last: lastLine(n),
        node: n[0], spine: spine)
      defsIn(n[0])
      inc sc.depth
      expPeel(n[0], module, fromFile, including, sc)
      dec sc.depth
    if n.len > 1: expClassify(n[1], module, fromFile, including, sc, spine)
  of nnkTemplateDef, nnkMacroDef:
    entry()
    if n.len >= 7:
      let nm = nimIdentNormalize(routineNameOf(n[0]))
      if nm.len == 0:
        if sc.open.len == 0:
          sc.open = "a definition whose name the scan cannot read: `" &
                    n[0].repr & "`"
      else:
        sc.expAddDef (node: n, exported: n[0].kind == nnkPostfix,
                      module: module)
      defsIn(n[6])
  of nnkProcDef, nnkFuncDef, nnkMethodDef, nnkConverterDef, nnkIteratorDef:
    entry()
    defsIn(n)
  of nnkImportStmt, nnkImportExceptStmt, nnkFromStmt, nnkExportStmt,
     nnkExportExceptStmt:
    # Names alone; the scan's events hold the imports (`expScopeOf`), the
    # definition reading the re-exports (`defsOf`).
    discard
  of nnkIncludeStmt:
    let env = compileTimeEnv()
    for c in n:
      let rel = includePathOf(c)
      let path = if rel.len > 0: resolveInclude(env, fromFile, rel) else: ""
      if path.len == 0:
        if sc.open.len == 0:
          sc.open = "cannot place `include " & c.repr & "` from `" &
                    fromFile & "`"
        continue
      if normalPath(path) in including: continue
      let ast = bodyAstOf(path)
      if ast == nil:
        if sc.open.len == 0:
          sc.open = "`" & path.extractFilename & "` cannot be read"
        continue
      including.add normalPath(path)
      # An include's statements are the module's own, sem'd inline and in
      # order: each takes an ordinal of its own (`ExpEntry.ord`), not the
      # include statement's, so a lookup from one before the module's first
      # opening entry is closed (round 9) whether the text is the includer's
      # or the include's. At depth below the module's level they share
      # their holder's, as any nested entry does.
      expClassify(ast, module, path, including, sc, spine)
      discard including.pop()
  of nnkCall, nnkCommand, nnkCallStrLit:
    let blocks = expCallBlocks(n)
    for c in n:
      if c.kind == nnkStmtList or (c.kind == nnkDo and c.len > 6): continue
      defsIn(c)
    # The blocks' placement (`expCallBlockWhy`, R5-3): the module's scope
    # where the callee is a template or macro the scope finds (its body is
    # read); their own, unread, where it is a toolchain block template
    # trusted by name; not read otherwise. The entry before what it holds
    # (`expPeel`, the blocks): a nested entry takes its top-level
    # holder's ordinal (R8-1: Nim sems a call's block inside the holder's
    # own expansion, so an opener there opens the holder's closure too).
    var found = false
    let why = expCallBlockWhy(n, module, found)
    entry(why)
    inc sc.depth
    expPeel(n, module, fromFile, including, sc)
    for b in blocks:
      expClassify(b, module, fromFile, including, sc, spine and found)
    dec sc.depth
  of expPlainKinds:
    # A statement that defines nothing by name, whose identifiers may expand.
    entry()
    defsIn(n)
    inc sc.depth
    expPeel(n, module, fromFile, including, sc)
    dec sc.depth

proc expPeel(n: NimNode; module, fromFile: string;
             including: var seq[string]; sc: var ExpScope; blocks = false) =
  ## The trusted toolchain blocks (`expTrustedBlock`) nested under the entry
  ## `n` (a `suite` inside a `block:`, a `test` inside a call block inside
  ## that, one in a definition's pragma slot), at any depth: each is
  ## classified in its own, unread placement, exactly as at the module's
  ## level, so its statements span the routines in it and nothing it holds
  ## is the enclosing statement's. The traversal is `expIdents`'s, node for
  ## node (`blocks` as there): every block `expIdents` leaves out of an
  ## entry's identifiers is classified here, so none is judged by nobody
  ## (R6-1). Of a definition (`expOwnKinds`) both read the pragma slot alone,
  ## never the body: a block in a routine's body is the body's, which the
  ## routine declared in it is placed against by `expWithin` (R7-1). `n`'s
  ## own blocks, at the entry itself, are the caller's.
  if n.kind in {nnkIdent, nnkSym, nnkAccQuoted}: return
  if n.kind in expOwnKinds:
    if n.len > 4:
      expPeel(n[4], module, fromFile, including, sc, blocks = true)
    return
  let trusted = blocks and expTrustedBlock(module, n)
  if trusted:
    for b in expCallBlocks(n):
      expClassify(b, module, fromFile, including, sc, spine = false)
  let own = (not blocks and n.kind in {nnkCall, nnkCommand, nnkCallStrLit}) or
            trusted
  for c in n:
    if own and c.kind in {nnkStmtList, nnkDo}: continue
    expPeel(c, module, fromFile, including, sc, blocks = true)

proc expScopeOf(raw: string): ExpScope =
  ## The scope of the module at `raw`, built once per compile: a fixpoint
  ## over its statements' closures (each template reached injects the
  ## definitions its body holds), open where any statement's closure is not
  ## read whole. Under construction, the working scope answers its own
  ## lookups, and a module that imports it in a cycle meets it open.
  let key = normalPath(raw)
  let kid = pathId(key)
  if kid in expScopes: return expScopes[kid]
  if key in expScopeActive:
    inc expScopeTaint
    result = expScopeWork.getOrDefault(kid)
    if expScopeActive[^1] != key and result.open.len == 0:
      result.open = "an import cycle through `" & raw.extractFilename & "`"
    return
  var sc: ExpScope
  let m = scanOf(key, raw)
  var ast = scannedAst(m, raw)
  if ast == nil: ast = bodyAstOf(raw)
  if ast == nil:
    sc.open = "`" & raw.extractFilename & "` cannot be read"
    expScopes[kid] = sc
    return sc
  if m.unknown.len > 0: sc.open = m.unknown
  for ev in m.events:
    if not ev.call:
      for t in ev.targets: sc.imports.add t
  expScopeActive.add key
  var rounds = 0
  while true:
    expScopeWork[kid] = sc
    var next = sc
    next.defs = initTable[string, seq[ExpDef]]()
    next.entries = @[]
    next.topOrd = -1
    next.depth = 0
    var including = @[key]
    expClassify(ast, raw, raw, including, next, spine = true)
    for e in next.entries:
      # A definition's statements are its own position's; its pragma slot is
      # the module's (`expIdents` takes that alone for `expOwnKinds`): a
      # macro pragma on a module-level routine may define anything beside it.
      if not e.spine: continue
      var names: seq[string]
      expIdents(e.node, names, blocks = false, entryOf = raw)
      for nm in names:
        let v = expClosure(nm, raw, raw, 0, e.ord)
        if v.why.len > 0:
          # The FIRST opening entry (round 9): the minimum across rounds, an
          # earlier entry may fail in a later round (an injected definition
          # turns a name into a macro) after a later one opened the scope.
          if next.open.len == 0 or e.ord < next.openOrd:
            next.open = "its statement at line " & $e.first & " expands `" &
                        nm & "`, " & v.why
            next.openOrd = e.ord
        else:
          for d in v.injects: next.expAddDef d
    var same = next.open == sc.open and next.openOrd == sc.openOrd and
               next.entries.len == sc.entries.len and
               next.defs.len == sc.defs.len
    if same:
      for k, v in next.defs:
        if sc.defs.getOrDefault(k).len != v.len: same = false
    sc = next
    inc rounds
    if same: break
    if rounds > 32:
      sc.open = "its scope does not settle in the rounds the scan reads"
      sc.openOrd = 0
      break
  # A statement not read whole by construction (a call block whose placement
  # the scan does not read, R5-3) opens the scope: judged on the settled
  # definitions alone. An early round reads the text against the round
  # before, where a callee the text defines later, or a template injects,
  # is not yet found; that `why` is no verdict, and `open` is kept, never
  # reset (a lookup hands it back inside every later verdict), so it is
  # promoted here. A `why` adds no definition: the fixpoint is the same.
  for e in sc.entries:
    if e.spine and e.why.len > 0 and (sc.open.len == 0 or e.ord < sc.openOrd):
      sc.open = "its statement at line " & $e.first & " is " & e.why
      sc.openOrd = e.ord
  discard expScopeActive.pop()
  expScopeWork.del kid
  expScopes[kid] = sc
  sc

proc expJudgeStmt(n: NimNode; root: string; reached: var seq[string];
                  at = -1): string =
  ## "" or why the statement `n` of the module `root`, judged as a
  ## module-level statement is, may push a check option around what it
  ## spans: its blocks' placement is not read (R5-3), or some identifier's
  ## closure pushes, or is not read whole. The templates the closures reach
  ## are added to `reached`. `at` is the statement's ordinal among the root's
  ## entries where it is one of them (`expJudge`), -1 for a statement of a
  ## routine's body (`expWithin`: the body's lookups keep the whole module's
  ## openness, a generic body is re-sem'd at each instantiation).
  var found = false
  let w = expCallBlockWhy(n, root, found)
  if w.len > 0: return "is " & w
  for nm in expStmtNames(n, root):
    let v = expClosure(nm, root, root, 0, at)
    if v.why.len > 0:
      return "expands `" & nm & "`, " & v.why
    if v.pushes:
      return "expands `" & nm & "`, a template whose text pushes check options"
    for r in v.reached:
      if r notin reached: reached.add r

proc expJudge(e: ExpEntry; root: string; reached: var seq[string]): string =
  ## `expJudgeStmt` for the entry `e` (its blocks' placement was read when it
  ## was classified, `ExpEntry.why`).
  if e.why.len > 0: return "is " & e.why
  # An entry of the root's own scope is placed by its ordinal; one of another
  # module's scope (`expEntriesAt`) at any position.
  let at = if normalPath(e.module) == normalPath(root): e.ord else: -1
  expJudgeStmt(e.node, root, reached, at)

proc expStatementAt(n: NimNode): string =
  ## A statement's head, for a message.
  var h = n
  if n.kind in {nnkCall, nnkCommand, nnkCallStrLit} and n.len > 0: h = n[0]
  elif n.kind in RoutineNodes and n.len > 0:
    let nm = routineNameOf(n[0])
    if nm.len > 0:
      return (if n.kind == nnkLambda: "proc " else: ($n.kind)[3 .. ^4].toLowerAscii & " ") & nm
  let s = h.repr
  if s.len > 40: s[0 .. 36] & "..." else: s

const expTail = ": it takes that push's where it stands, which the scan of " &
                "the module's statements does not read"

const expRoutineKinds = {nnkProcDef, nnkFuncDef, nnkMethodDef, nnkIteratorDef,
                         nnkConverterDef}
  ## The definitions of the text a routine can be lexically inside, named.

proc expSpans(n: NimNode; line: int): bool =
  n.lineInfoObj.line <= line and line <= lastLine(n)

proc expWithin(n: NimNode; line: int; root: string; reached: var seq[string];
               stmt: bool): string =
  ## RFC-0016 CR4-H1 round 8. "" or why the routine written at `line`,
  ## lexically inside the node `n` of the text (a routine definition spanning
  ## `line`, or a part of its body), may lie where an expansion pushes a
  ## check option around it. A routine inside a routine of the text takes
  ## the host's placement: the module-level statements spanning the host span
  ## it too, and the caller judges them; the host's own pushes are
  ## `pushingHost`'s and the typed read's (`typedPushingHost`, which holds a
  ## template's or a macro's push in the body as well). What the host's text
  ## EXPANDS around it is judged here, as the module's level is: every
  ## statement of the body spanning `line` (`stmt`: `n` is one) by
  ## `expJudgeStmt` (a macro call wrapping the routine declines: its output
  ## may lift the routine anywhere; a pushing template's push is in the typed
  ## body, and declines there), the blocks of a call among them statement by
  ## statement, and a nested routine's pragma slot and body in turn. A
  ## statement's identifiers hold every call block nested below the
  ## statement's own (`expIdents`), so a statement in a nested block is
  ## judged twice; the verdicts are cached.
  if n.kind in expOwnKinds:
    if n.len > 4:
      var names: seq[string]
      expIdents(n[4], names, blocks = false)
      for nm in names:
        let v = expClosure(nm, root, root, 0)
        if v.why.len > 0:
          return "the pragma `" & nm & "` of `" & expStatementAt(n) &
                 "` (line " & $n.lineInfoObj.line & "), which is " & v.why
        if v.pushes:
          return "the pragma `" & nm & "` of `" & expStatementAt(n) &
                 "` (line " & $n.lineInfoObj.line & "), a template whose " &
                 "text pushes check options"
    if n.len > 6 and expSpans(n[6], line):
      return expWithin(n[6], line, root, reached, stmt = true)
    return
  if n.kind in {nnkStmtList, nnkStmtListExpr}:
    for c in n:
      if not expSpans(c, line): continue
      let w = expWithin(c, line, root, reached, stmt = true)
      if w.len > 0: return w
    return
  var own = false
  if stmt:
    let w = expJudgeStmt(n, root, reached)
    if w.len > 0:
      return "`" & expStatementAt(n) & "` (line " & $n.lineInfoObj.line &
             "), which " & w
    own = n.kind in {nnkCall, nnkCommand, nnkCallStrLit}
  for c in n:
    if not expSpans(c, line): continue
    var w = ""
    if own and c.kind == nnkStmtList:
      w = expWithin(c, line, root, reached, stmt = true)
    elif own and c.kind == nnkDo:
      if c.len > 6 and expSpans(c[6], line):
        w = expWithin(c[6], line, root, reached, stmt = true)
    else:
      w = expWithin(c, line, root, reached, stmt = false)
    if w.len > 0: return w

proc expInnermostDef(n: NimNode; line: int): NimNode =
  ## The innermost template or macro definition under `n` whose text spans
  ## `line` (`n` itself where none nests deeper).
  result = n
  for c in n:
    if c.kind in {nnkTemplateDef, nnkMacroDef} and expSpans(c, line):
      return expInnermostDef(c, line)
    if c.kind notin {nnkIdent, nnkSym} and expSpans(c, line):
      let d = expInnermostDef(c, line)
      if d != c: return d

proc expEntriesAt(root, file: string; rootScope: ExpScope): seq[ExpEntry] =
  ## The entries of the scope of the module `root` in `file` (its own text,
  ## an include's); another module's own where the root has none there (a
  ## template's product keeps its body's line, in the template's module).
  let fileKey = normalPath(file)
  for e in rootScope.entries:
    if e.file == fileKey: result.add e
  if result.len == 0 and fileKey != normalPath(root):
    for e in expScopeOf(file).entries:
      if e.file == fileKey: result.add e

type ExpSite = tuple[file: string; line: int]
  ## A position of the text; `line` 0 for none.

proc expPlaceProduct(at, tn: string; tdef: ExpEntry; root: string;
                     rootScope: ExpScope; site: ExpSite; depth, line: int): string

proc expTrustedSpan(n: NimNode; line: int; module, root: string): bool =
  ## Some toolchain block trusted by name under `n`, at any depth
  ## (`expTrustedBlock`, in the scopes of `module` and `root`), has a
  ## statement block spanning `line`.
  if n.kind in {nnkIdent, nnkSym, nnkAccQuoted}: return false
  if expTrustedBlock(module, n, root):
    for b in expCallBlocks(n):
      if expSpans(b, line): return true
  for c in n:
    if expTrustedSpan(c, line, module, root): return true

const expNoEntryKinds = {nnkStmtList, nnkStmtListExpr, nnkWhenStmt,
                         nnkPragmaBlock, nnkImportStmt, nnkImportExceptStmt,
                         nnkFromStmt, nnkExportStmt, nnkExportExceptStmt,
                         nnkIncludeStmt}
  ## The kinds `expClassify` makes no entry of (it descends into them, or
  ## they name imports alone): with the entry kinds below, the whole of
  ## `NimNodeKind`.

proc expJudgeEntryAt(at: string; h: ExpEntry; line: int; root: string;
                     rootScope: ExpScope; site: ExpSite; depth: int;
                     reached: var seq[string]): string =
  ## "" or why the entry `h` of the module `root`, whose text spans `line`
  ## of its file, may lie where an expansion pushes a check option around
  ## that line, by the entry's kind: a routine of the text by its body
  ## statements spanning the line (`expWithin`); a template's text by placing
  ## its product (`expPlaceProduct`, `site` the product's name's position and
  ## `depth` the placement's, of the innermost template whose text holds the
  ## line); a macro's text declines; any other statement by its closure
  ## (`expJudge`). `at` opens the message. Exhaustive over `NimNodeKind`: an
  ## entry of a kind `expClassify` builds none of declines.
  case h.node.kind
  of expNoEntryKinds:
    at & "a statement of a kind that is no entry (" & $h.node.kind & ")" &
      expTail
  of nnkMacroDef:
    at & "a macro's text, whose expansion the scan does not read" & expTail
  of nnkTemplateDef:
    let inner = expInnermostDef(h.node, line)
    if inner.kind == nnkMacroDef:
      return at & "in `" & expStatementAt(inner) & "` (line " &
             $inner.lineInfoObj.line & "), a macro's text, whose " &
             "expansion the scan does not read" & expTail
    let tn = nimIdentNormalize(routineNameOf(inner[0]))
    expPlaceProduct(at, tn, h, root, rootScope, site, depth, line)
  of expRoutineKinds:
    let w = expWithin(h.node, line, root, reached, stmt = false)
    if w.len > 0: at & "in " & w & expTail else: ""
  of expPlainKinds, nnkCall, nnkCommand, nnkCallStrLit:
    let w = expJudge(h, root, reached)
    if w.len > 0: at & "which " & w & expTail else: ""

proc expPlaceProduct(at, tn: string; tdef: ExpEntry; root: string;
                     rootScope: ExpScope; site: ExpSite; depth, line: int): string =
  ## RFC-0016 CR4-H1 round 8. "" or why the routine that is the product of
  ## the template `tn`, whose definition is the entry `tdef` (its text spans
  ## the routine's line, `line`), lies where an expansion may push a check
  ## option around it. `site` is the position of the routine's NAME symbol: a name
  ## that is a template parameter is bound to an argument written in the
  ## instantiating text (the call's arguments, in the root or in another
  ## template's body), and keeps that position; a name written in the
  ## template's own text (a literal, a gensym) has a position inside `tdef`,
  ## which tells nothing of the instantiation.
  ##
  ## Placed EXACTLY where the site lies outside `tdef`: the statements
  ## spanning the site are the instantiation chain's outermost, so each is
  ## judged (`expJudge`), one that is a routine of the text by `expWithin`,
  ## and some closure among them must reach `tn` (a site no judged statement
  ## expands through is no instantiation the scan reads: declined). A site
  ## inside another template's text (`template outer = pair(eX, ...)`) makes
  ## the routine that template's product too, placed as its own; inside a
  ## macro's text, declined. The positions are the compiler's: a macro
  ## emitting the call hands the name whatever position its output says,
  ## which lies inside some statement of the text (judged; one whose closure
  ## is not read declines) or in none (declined below).
  ##
  ## Placed COARSELY otherwise, as rounds 5 to 7 placed every product: by
  ## every statement of the root whose closure reaches the template, each
  ## with the entries spanning it; a statement whose closure is not read
  ## whole declines (a macro's output may instantiate `tn`, and its product's
  ## name has this same position); none found, declined.
  if depth > 8:
    return at & "a template whose instantiation the scan places through " &
           "more templates than it reads" & expTail
  # Round 9: a trusted toolchain block in the template's text is its own
  # position, its statements left out of the closure (`expIdents`) and not
  # placed; a routine declared inside one is spanned by statements nobody
  # reads. Fail closed.
  if line > 0 and expTrustedSpan(tdef.node, line, tdef.module, root):
    return at & "in a trusted toolchain block of the template's text, whose " &
           "statements the scan does not place" & expTail
  let inDef = site.file == tdef.file and tdef.first <= site.line and
              site.line <= tdef.last
  if site.line > 0 and site.file.len > 0 and not inDef:
    var reached: seq[string]
    var judged = 0
    for h in expEntriesAt(root, site.file, rootScope):
      if h.first > site.line or site.line > h.last: continue
      let hat = at & "a template instantiated inside `" &
                expStatementAt(h.node) & "` (line " & $h.first & "), "
      # A site inside another template's text makes the routine that
      # template's product too, placed as its own (coarsely: the name's
      # position tells nothing there).
      let w = expJudgeEntryAt(hat, h, site.line, root, rootScope,
                              (file: "", line: 0), depth + 1, reached)
      if w.len > 0: return w
      inc judged
    if tn notin reached:
      return at & "a template its name's position (line " & $site.line &
             " of `" & site.file.extractFilename & "`) places in no " &
             "statement the scan reads to instantiate it (" & $judged &
             " spanning it, none expanding `" & tn & "`): the instantiation " &
             "is not in the text"
    return ""
  var sites = 0
  for s in rootScope.entries:
    # A definition instantiates by its pragma slot alone (`expIdents`).
    var names: seq[string]
    expIdents(s.node, names, blocks = false, entryOf = root)
    var reaches = false
    for nm in names:
      let v = expClosure(nm, root, root, 0, s.ord)
      if v.why.len > 0:
        return at & "a template instantiated by the statement at line " &
               $s.first & " of `" & s.file.extractFilename & "`, which " &
               "expands `" & nm & "`, " & v.why & expTail
      if tn in v.reached:
        reaches = true
        if v.pushes:
          return at & "a template instantiated by the statement at " &
                 "line " & $s.first & " of `" & s.file.extractFilename &
                 "`, which expands `" & nm & "`, a template whose text " &
                 "pushes check options" & expTail
    if not reaches: continue
    inc sites
    for h in rootScope.entries:
      if h.file != s.file or h.first > s.first or s.first > h.last or
         h.node == s.node:
        continue
      var reached: seq[string]
      let hat = at & "a template instantiated inside `" &
                expStatementAt(h.node) & "` (line " & $h.first & "), "
      let why = expJudgeEntryAt(hat, h, s.first, root, rootScope,
                                (file: "", line: 0), depth + 1, reached)
      if why.len > 0: return why
  if sites == 0:
    return at & "a template no statement of `" & root.extractFilename &
           "` is read to instantiate: its position is not in the text"

proc expOrderOpener(e: ExpEntry; root: string): string =
  ## "" or why the module-level statement `e` of the module `root` may leave
  ## the option stack other than it found it, where no text shows: its
  ## blocks' placement is not read (R5-3), or a name of it expands a macro, a
  ## name no text in an open scope defines, a chain past the read depth, a
  ## module not read whole (the closure is not read), or a template whose
  ## closure is read whole and, composed in source order, leaves a frame
  ## pushed, takes the caller's, or sets the caller's
  ## (`ExpVerdict.unbalanced`, `expFold`). A balanced template (`{.push
  ## X.}; body; {.pop.}`, or the push and the pop in two helpers' texts) is
  ## none of these: its pushes are text the scan holds and nothing of them
  ## outlives the call.
  if e.why.len > 0: return "is " & e.why
  let at = if normalPath(e.module) == normalPath(root): e.ord else: -1
  for nm in expStmtNames(e.node, root):
    let v = expClosure(nm, root, root, 0, at)
    if v.why.len > 0: return "expands `" & nm & "`, " & v.why
    if v.unbalanced:
      return "expands `" & nm & "`, a template whose expansion leaves the " &
             "option stack changed (a push no pop takes back, a pop of the " &
             "caller's frame, or a check set at its outer level)"

const expCompoundKinds = {nnkBlockStmt, nnkBlockExpr, nnkIfStmt, nnkTryStmt,
                          nnkForStmt, nnkWhileStmt, nnkCaseStmt, nnkStaticStmt}
  ## A statement whose body is statements of the module's level: Nim's check
  ## options are not block-scoped, so `block: pushOffS()` leaves its push in
  ## force after the block (probed on 2.2.10: the options stay, the frame is
  ## dropped at the block's end, and a `{.pop.}` written after it is an
  ## error; `tests/tsymex_0016_w4_order_c.nim`). A `when` is no entry
  ## (`expClassify` makes its branches' statements entries).

const expOrderKinds = {nnkCall, nnkCommand, nnkCallStrLit, nnkIdent, nnkSym,
                       nnkAccQuoted, nnkPragma} + expOwnKinds + expCompoundKinds
  ## The entry kinds `expHiddenPushBefore` judges: the statements whose
  ## expansion can stand a `{.push.}` statement at the module's level: a call
  ## statement, a bare name, a pragma statement, a macro pragma on a
  ## definition (its pragma slot, `expIdents`), a compound statement holding
  ## any of these. A type, const, var or let section's names are expression
  ## positions, and are not order openers: a push there, written or expanded,
  ## is outside what the check scan reads at all (K2F-3's `walk` reads no
  ## pragma in a section), and in a module open from its first statement (an
  ## open import, an import cycle) their names are unresolvable too.

const expSpanBucket = 64
  ## Lines per bucket of the span index below.

var expSpanBuilt {.compileTime.}: Table[int, int]
  ## Per settled scope (by its module's key), the entry count its index was
  ## built from.
var expSpanBuckets {.compileTime.}: Table[(int, int, int), seq[int]]
  ## `(key id, file id, bucket)`: the positions in the scope's `entries`, in order, of
  ## the entries of `file` whose span touches the bucket.
var expSpanFiles {.compileTime.}: Table[(int, int), bool]
  ## `(key id, file id)`: the scope holds an entry of `file`.
var expOpenerList {.compileTime.}: Table[int, seq[int]]
  ## Per settled scope, the positions of its entries that are order openers
  ## (`expOrderOpener` names a reason), in order.

proc expSpanIndex(key: int; sc: ExpScope) =
  ## Index the entries of a SETTLED scope by file and line bucket, once: the
  ## per-routine questions below ask for the entries spanning one line, and
  ## each used to walk every entry of the module, all in one compile-time VM
  ## run sharing a single loop budget (`maxLoopIterationsVM`).
  if expSpanBuilt.getOrDefault(key, -1) == sc.entries.len: return
  for i in 0 ..< sc.entries.len:
    var e = sc.entries[i]
    expSpanFiles[(key, pathId(e.file))] = true
    var b = e.first div expSpanBucket
    let bl = e.last div expSpanBucket
    while b <= bl:
      expSpanBuckets.mgetOrPut((key, pathId(e.file), b), @[]).add i
      inc b
  expSpanBuilt[key] = sc.entries.len

proc expSpanning(root: string; sc: ExpScope; file: string;
                 line: int): seq[int] =
  ## The positions in `sc.entries`, in order, of the entries of `file` with
  ## `first <= line <= last`: what a walk of every entry answers.
  let key = pathId(normalPath(root))
  if key notin expScopes:
    for i in 0 ..< sc.entries.len:
      var e = sc.entries[i]
      if e.file == file and e.first <= line and line <= e.last: result.add i
    return
  expSpanIndex(key, sc)
  for i in expSpanBuckets.getOrDefault((key, pathId(file),
                                        line div expSpanBucket)):
    var e = sc.entries[i]
    if e.first <= line and line <= e.last: result.add i

proc expHasFile(root: string; sc: ExpScope; file: string): bool =
  ## The scope holds an entry of `file`.
  let key = pathId(normalPath(root))
  if key notin expScopes:
    for e in sc.entries:
      if e.file == file: return true
    return false
  expSpanIndex(key, sc)
  (key, pathId(file)) in expSpanFiles

proc expEntriesSpanning(root, file: string; rootScope: ExpScope;
                        line: int): seq[ExpEntry] =
  ## `expEntriesAt(root, file, rootScope)` narrowed to the entries spanning
  ## `line`, in the same order.
  let fileKey = normalPath(file)
  if expHasFile(root, rootScope, fileKey) or fileKey == normalPath(root):
    for i in expSpanning(root, rootScope, fileKey, line):
      result.add rootScope.entries[i]
    return
  let other = expScopeOf(file)
  for i in expSpanning(file, other, fileKey, line):
    result.add other.entries[i]

proc expOpeners(root: string; sc: ExpScope): seq[int] =
  ## The positions of `sc`'s order openers, in order: a spine entry that is no
  ## push or pop pragma, of an order kind, for which `expOrderOpener` gives a
  ## reason. Settled scopes only are kept.
  let key = pathId(normalPath(root))
  if key in expOpenerList and expSpanBuilt.getOrDefault(key, -1) == sc.entries.len:
    return expOpenerList[key]
  # As `expClosure`: a lookup into a scope under construction is the taint
  # this list must not be kept past.
  let s0 = expScopeTaint
  for i in 0 ..< sc.entries.len:
    var e = sc.entries[i]
    if not e.spine: continue
    if isPushPragma(e.node) or isPopPragma(e.node): continue
    if e.node.kind notin expOrderKinds: continue
    if expOrderOpener(e, root).len > 0: result.add i
  if key in expScopes and expScopeTaint == s0:
    expSpanIndex(key, sc)
    expOpenerList[key] = result

proc expHiddenPushBefore(root: string; rootScope: ExpScope;
                         pos: ExpSite): string =
  ## RFC-0016 W4 (SND-13). "" or why the routine whose position in the
  ## module's order is `pos` (a file of the module and a line, or `line` 0
  ## where the order does not hold it) may lie under a push an EARLIER
  ## statement's expansion built: it follows, in the module's statement
  ## order, a statement at the module's scope (`ExpEntry.spine`) that is an
  ## order opener (`expOrderOpener`): one whose expansion the scan does not
  ## read, or a template whose text leaves the stack changed. The product of
  ## such a statement may be a `{.push.}` whose `{.pop.}` is another
  ## expansion's, or nowhere, so the routine declines. The statements
  ## spanning the routine are the caller's (CR4-H1); this is the order rule,
  ## for the ones before it.
  ##
  ## No written `{.pop.}` clears an opener (W4 review, finding 5). A written
  ## pop takes ONE frame, and the text does not tell how many an unread
  ## expansion pushed: `pushTwiceS()` then `{.pop.}` leaves one in force
  ## (`tests/tsymex_0016_w4_order_b.nim`). Nim compiles a pop with no frame
  ## as an error, so a pop that compiles proves a frame was open, never that
  ## the last one closed; an unbalanced template read whole tells its own
  ## pushes but may take the caller's frames, so its net effect is not the
  ## text's either. The first opener therefore stands for the rest of the
  ## module, and names the decline. That is the precise rule that is sound:
  ## any rule crediting a written pop is wrong for some count.
  ##
  ## The position (W4 review, finding 4): a routine the text holds is placed
  ## at its own line (its file's entries precede it by line, another file's
  ## of the module, an include's, by ordinal); a template's product, whose
  ## definition's text is the template's file, is placed by its NAME's
  ## position where that lies outside every template's and macro's text
  ## (the instantiating statement's, `expPlaceProduct`'s exact case). A
  ## routine placed nowhere (`line` 0: a product named in the template's own
  ## text, one whose site no entry of the module spans) is ordered against
  ## nothing, so every statement of the module may precede it: fail closed.
  var posOrd = -1
  if pos.line > 0:
    for i in expSpanning(root, rootScope, pos.file, pos.line):
      var e = rootScope.entries[i]
      if posOrd < 0 or e.ord < posOrd:
        posOrd = e.ord
  let placed = posOrd >= 0
  for i in expOpeners(root, rootScope):
    var e = rootScope.entries[i]
    let before = if not placed: true
                 elif e.file == pos.file: e.last < pos.line
                 else: e.ord < posOrd
    if not before: continue
    let why = expOrderOpener(e, root)
    let stmt = "`" & expStatementAt(e.node) & "` (line " & $e.first & " of `" &
               e.file.extractFilename & "`), a statement at the module's " &
               "scope which " & why
    if placed:
      return "it follows " & stmt & ": a push its expansion builds there " &
             "stands open where the routine is written, and no written " &
             "`{.pop.}` bounds it (a pop takes one frame of a number the " &
             "text does not tell), which the scan of the module's " &
             "statements does not read"
    return "its position in the module's order is not in the text (the " &
           "product of an expansion), and it may follow " & stmt &
           ": a push its expansion builds there stands open where the " &
           "routine is written, which the scan of the module's statements " &
           "does not read"

proc expInDefText(rootScope: ExpScope; site: ExpSite): bool =
  ## The site lies in the text of a template's or a macro's definition the
  ## module holds: a product named there is placed by no instantiation.
  for e in rootScope.entries:
    if e.file == site.file and e.first <= site.line and site.line <= e.last and
       e.node.kind in {nnkTemplateDef, nnkMacroDef}:
      return true

proc moduleLevelExpansionHost(file, root: string; def: NimNode;
                              line: int; site: ExpSite): string =
  ## RFC-0016 CR4-H1. "" or why the routine `def` (nil where the text holds
  ## no definition by its name at `line`), written at `line` of `file`, owned
  ## by the module `root`, its name symbol positioned at `site`, lies where a
  ## template's or a macro's expansion may push a check option around it.
  ## The header of this section states the rule.
  let rootScope = expScopeOf(root)
  var spanned = 0
  for e in expEntriesSpanning(root, file, rootScope, line):
    if e.node == def: continue
    inc spanned
    let at = "it is declared inside `" & expStatementAt(e.node) & "` (line " &
             $e.first & "), "
    var reached: seq[string]
    # By the entry's kind (`expJudgeEntryAt`): a routine of the text hosts
    # the one written at `line`, which takes its placement (every other entry
    # spanning it spans the host, and is judged here too), its text around
    # the line judged statement by statement; a template's text makes it the
    # template's product, placed by `site`; a macro's text declines; any
    # other statement is judged by its closure.
    let why = expJudgeEntryAt(at, e, line, root, rootScope, site, 0, reached)
    if why.len > 0: return why
  if def == nil and spanned == 0:
    return "its definition is not in the text of `" & file.extractFilename &
           "` at line " & $line & ", and no statement there spans it: it is " &
           "the product of an expansion the scan cannot place"
  # RFC-0016 W4 (SND-13): the statements BEFORE the routine, in order. Its
  # position is its own text where the text holds it (a named definition, or
  # a lambda: an entry of no template's or macro's text spans the line in
  # the root's own scope), else its name's position outside every
  # definition's text (a template's product, placed exactly), else none.
  let fileKey = normalPath(file)
  var pos: ExpSite = (file: fileKey, line: line)
  var inText = def != nil
  if not inText:
    for i in expSpanning(root, rootScope, fileKey, line):
      if rootScope.entries[i].node.kind notin {nnkTemplateDef, nnkMacroDef}:
        inText = true
        break
  if not inText:
    pos = if site.line > 0 and site.file.len > 0 and
             not expInDefText(rootScope, site): site
          else: (file: "", line: 0)
  let earlier = expHiddenPushBefore(root, rootScope, pos)
  if earlier.len > 0: return earlier
  if def != nil and def.len > 4:
    var names: seq[string]
    expIdents(def[4], names, blocks = false)
    for nm in names:
      let v = expClosure(nm, root, root, 0)
      if v.why.len > 0:
        return "its pragma `" & nm & "` is " & v.why & expTail
      if v.pushes:
        return "its pragma `" & nm & "` is a template whose text pushes " &
               "check options" & expTail

proc positionUnreadable(impl: NimNode; file: string; line: int;
                        st: CheckState; m: ModuleScan): string =
  ## RFC-0016 PRC-07. Why the routine's check state at the four checks cannot be
  ## taken as one answer: "" when it can. The walker models a routine compiled
  ## with such an option off as unchecked and one compiled with it on as
  ## checked, at its position (RFC-0016 int6, in both build directions); a
  ## routine that is checked at some positions only, or whose position is
  ## ambiguous, is neither, and is never assumed to be the build's setting.
  ## In a build with the option on, an ambiguous position is a deviation
  ## already (`checks` keeps it, and the routine declines).
  ##
  ## RFC-0016 int6-a5: a routine declared inside a body that pushes is
  ## unreadable here: its position is that push's; RFC-0016 int6-u: that body
  ## is read typed as well as by text (`typedPushingHost`); RFC-0016 int6-w2:
  ## the typed read holds for a stdlib routine too. (A push among the
  ## routine's own statements is the parser's: it walks each pair as a
  ## region, and the opaque defect scan finds it in the typed body, int6-t.)
  let off = scopedChecks - buildSemantics.checks
  let both = off * st.maybeOn * st.maybeOff
  if both != {}:
    return "its position is both pushed on and off for " & $both
  if not isStdlibFile(file):
    # RFC-0016 int6-w: the text the scan read (`m`), where it read this file:
    # a second read from disk is another snapshot of a file that may be
    # edited during the compile.
    var ast = scannedAst(m, file)
    var tree = "s" & $scannedParse(m, file)
    if ast == nil:
      ast = bodyAstOf(file)
      tree = "b" & normalPath(file)
    if ast != nil:
      let def = findRoutineDefOf(ast, tree, routineNameOf(impl[0]), line)
      let host = pushingHost(file, ast, def, line)
      if host.len > 0:
        return "it is declared inside " & host & ", whose body pushes " &
               "check options: it takes that push's where it stands, which " &
               "the scan of the module's statements does not read"
  # RFC-0016 int6-u: the host found in the typed body, where a template's or a
  # macro's push is (the text above holds the written ones alone). RFC-0016
  # int6-w2: for a stdlib routine too. The typed body keeps every push as a
  # pragma statement, the written ones included, so this alone places a stdlib
  # routine declared inside a pushing stdlib body, sound by construction and
  # not by a census of the toolchain (none on 2.2.10, by its text). A routine
  # declared at its module's level, every stdlib one on 2.2.10, has a module
  # owner and costs one step.
  let typed = typedPushingHost(impl)
  if typed.len > 0: return typed
  # RFC-0016 CR4-H1: a routine at its module's level inside a template's or
  # macro's call: the expansion's push is nowhere in this module's text.
  if not isStdlibFile(file):
    var ast = scannedAst(m, file)
    var tree = "s" & $scannedParse(m, file)
    if ast == nil:
      ast = bodyAstOf(file)
      tree = "b" & normalPath(file)
    if ast != nil:
      let def = findRoutineDefOf(ast, tree, routineNameOf(impl[0]), line)
      let rootAt = anchored(moduleFileOf(impl[0], file))
      let root = if rootAt.len > 0: rootAt else: moduleFileOf(impl[0], file)
      # RFC-0016 CR4-H1 round 8: the name symbol's position. A template's
      # product keeps its body's line, but a name bound to a template
      # parameter is written at the instantiation (`expPlaceProduct`).
      var nameNode = impl[0]
      while nameNode.kind in {nnkPostfix, nnkPragmaExpr} and nameNode.len > 0:
        nameNode = nameNode[if nameNode.kind == nnkPostfix: 1 else: 0]
      let nli = nameNode.lineInfoObj
      var site: ExpSite
      if nli.filename.len > 0 and nli.line > 0:
        let siteRaw = anchored(nli.filename)
        site = (file: normalPath(if siteRaw.len > 0: siteRaw else: nli.filename),
                line: nli.line)
      let top = moduleLevelExpansionHost(file, root, def, line, site)
      if top.len > 0: return top

proc stdlibDefClean(impl: NimNode; file: string; line: int;
                    m: ModuleScan): bool =
  ## RFC-0016 int6-a. A stdlib routine's definition, in the text the scan read,
  ## holds no pragma naming any of the scoped checks, whatever its value: its
  ## position's state then holds for its whole body. False where the text or
  ## the definition cannot be found (fail closed: the push stays a deviation).
  let ast = scannedAst(m, file)
  if ast == nil: return false
  let name = routineNameOf(impl[0])
  let tree = "s" & $scannedParse(m, file)
  let key = tree & "|" & name & ":" & $line
  if key in stdlibCleanMemo: return stdlibCleanMemo[key]
  let def = findRoutineDefOf(ast, tree, name, line)
  # Every value of a named check is a hit with `off` and `on` both the set.
  result = def != nil and
           inRoutineChecks(def, scopedChecks, scopedChecks).len == 0
  stdlibCleanMemo[key] = result

proc routinePlace*(impl: NimNode): string =
  ## For a message: the routine, its file and line.
  let li = impl.lineInfoObj
  "`" & impl[0].repr & "` (" & li.filename.extractFilename & ":" & $li.line & ")"

proc stdlibRoutineKey*(impl: NimNode): string =
  ## RFC-0016 K4c. The `stdlibAxis` key of a typed routine definition,
  ## `<module>.<name>`, or "" for a routine outside the toolchain's `lib/`.
  ## The module is the one the routine belongs to (`system` for a routine of
  ## `system/arithmetics.nim`, which `system.nim` includes).
  ## RFC-0016 W3-z P3: an iterator is `<module>.<name>/iterator`, a key of its
  ## own, so a proc row never admits an iterator of the same name.
  if impl.kind notin {nnkProcDef, nnkFuncDef, nnkIteratorDef} or
     impl.len == 0: return
  let li = impl.lineInfoObj
  let rootAt = anchored(moduleFileOf(impl[0], li.filename))
  let root = normalPath(if rootAt.len > 0: rootAt
                        else: moduleFileOf(impl[0], li.filename))
  if not isStdlibFile(root): return
  result = root.extractFilename.changeFileExt("") & "." & impl[0].strVal
  if impl.kind == nnkIteratorDef: result.add "/iterator"
  # RFC-0016 PRC-STDROWS (W-36b). `system.cmp(x, y: string)` is its own
  # routine (a `memcmp` whose result magnitude is the C library's), where
  # `cmp[T]` is `==` and `<`: a key of its own.
  # RFC-0016 PRC-STRLIB-c (W-41c): the generic `cmp[T]` instantiated at
  # `string` (what `binarySearch(a, key)` hands its comparator, `cmp[T]`) has
  # the same first formal but is `==` then `<` (exactly -1, 0 or 1): it is
  # `system.cmp`, not the `memcmp` overload. The overload is the one whose
  # body is the C library's `nimCmpMem` (or none: the forward declaration).
  if result == "system.cmp" and impl.len > 6 and
     impl[3].kind == nnkFormalParams and impl[3].len > 1 and
     impl[3][1].kind == nnkIdentDefs and impl[3][1].len >= 3 and
     impl[3][1][impl[3][1].len - 2].typeKind == ntyString and
     (impl[6].kind == nnkEmpty or "nimCmpMem" in impl[6].repr):
    result.add "/string"

type ScanPosition* = object
  ## RFC-0016 W4. A routine's position, read: what `routineChecks` settles
  ## into a `RoutineChecks`. The text scan's reading (`scannedPosition`), or
  ## the compiler's (`compilerPosition`, where the toolchain has
  ## `getCheckOptions`).
  st*: CheckState           ## the check state at the position
  leaked*: set[CheckOption] ## what an importer's push may hand the module
  why*: string              ## set where the position could not be read at all
  unreadable*: string       ## set where the state is not one setting
                            ## (`positionUnreadable`)
  assertsMaybeOff*: bool    ## `RoutineChecks.assertsMaybeOff`
  scan*: ModuleScan         ## the module's scan, for the text reads that remain

proc graphAssertsMaybeOff(): bool =
  ## RFC-0016 W-19d. Whether any user module of the program (`enterGraph`'s
  ## `runSeen`: the project file's import graph and the routine's module's)
  ## may compile an `assert` out anywhere in its text, as read from the
  ## command line's state (`scan.everything`, which holds the state a pushing
  ## importer hands on).
  for key in runSeen:
    let m = scanOf(key, key)
    if m.unknown.len > 0 or coAssert in m.everything.maybeOff: return true

proc scanSide(impl: NimNode; file, root, rootRaw: string): ScanPosition =
  ## What the text scan holds of the module of `impl` (file `file`, module
  ## `root`, `rootRaw` as the compiler spelt it), after `scanOf(root,
  ## rootRaw)`, before any position is read against it: the scan to read
  ## (RFC-0016 int6-a6: the compile order replayed, a user module read from
  ## the state it was first compiled from), or `why` the module cannot be
  ## read whole at all (an unknown module, text on disk the compiler did not
  ## parse, an importer the graph cannot read), with `assertsMaybeOff` true
  ## then. Read whole, `assertsMaybeOff` is whether an `assert` may compile
  ## out ANYWHERE in the module (`everything.maybeOff`): a stdlib iterator
  ## instance the module shares takes the options of its first
  ## instantiation, wherever it stands, so the routine's own position does
  ## not settle it. Both readings of a position rest on this
  ## (`scannedPosition`, `compilerPosition`).
  let li = impl.lineInfoObj
  if moduleScans[root].unknown.len > 0:
    return ScanPosition(why: moduleScans[root].unknown, assertsMaybeOff: true,
                        scan: moduleScans[root])
  # RFC-0016 int6-a6: the compile order replayed. A user module it reaches is
  # read from the state it was first compiled from; a library one takes what
  # an import under a push may hand it (`libTaint`).
  replayCompileOrder()
  let rootLib = isLibraryFile(root, configuredLibDir)
  let replayed = runReplay.exact and (rootLib or root in runReplay.entry)
  let scan =
    if replayed and not rootLib: scanOf(root, rootRaw, runReplay.entry[root])
    else: moduleScans[root]
  result.scan = scan
  if scan.unknown.len > 0:
    return ScanPosition(why: scan.unknown, assertsMaybeOff: true, scan: scan)
  # RFC-0016 int6-w: the scan's text is read from disk when a macro first asks,
  # not when the compiler parsed the module; a file edited in between places
  # the routine against pushes it was not compiled under. Not read, then.
  if not isStdlibFile(file):
    let stale = textDisagrees(scan, file,
                              nameOf(if impl[0].kind == nnkPostfix: impl[0][1]
                                     else: impl[0]), li.line)
    if stale.len > 0:
      return ScanPosition(assertsMaybeOff: true, scan: scan,
        why: "the module's text on disk is not the text the compiler parsed: " &
             stale)
  # The coarse reading, where the compile order is not replayed (`runReplay.why`):
  # a user's importer hands on what it pushed to any module this walk reaches: the
  # chain from what it names is not read. `system.nim` and `math.nim` import under
  # their own pushes, so a stdlib importer hands it on to what it names alone.
  # Importers are found by the import graph from this module and the project file.
  # Each once: this runs for every routine the walk registers, and a list
  # re-appended per routine made the loop below quadratic in the program's
  # callees (the compile-time VM's iteration limit, on the replay suites).
  if root notin runLeakFolded:
    for l in moduleScans[root].importLeak:
      let e = (root: root, name: l.name, opts: l.opts)
      let ek = runLeakKey(e)
      if ek notin runLeakKeys:
        runLeaks.add e
        runLeakKeys[ek] = true
    runLeakFolded[root] = true
  if not isStdlibFile(root):
    enterGraph(rootRaw)
    enterGraph(querySetting(projectFull))
    # RFC-0016 W-19f: a configured `--import:` module is in the graph too.
    for name in configImportMods:
      let t = importTarget(compileTimeEnv(), querySetting(projectFull).parentDir,
                           name)
      if isUserTarget(t): enterGraph(t)
    if runUnknown.len > 0:
      return ScanPosition(why: runUnknown, assertsMaybeOff: true, scan: scan)
  result.assertsMaybeOff = coAssert in scan.everything.maybeOff
  # RFC-0016 W-19d: the instance is first compiled by whichever module of the
  # program reaches it first, not necessarily this one. A helper this module
  # imports (or the project imports before it) may instantiate `mitems[T]`
  # under `assertions: off`; the module's own text does not show that.
  if not result.assertsMaybeOff and not isStdlibFile(root):
    result.assertsMaybeOff = graphAssertsMaybeOff()

proc scannedPosition*(impl: NimNode; file, root, rootRaw: string): ScanPosition =
  ## The text scan's reading of the position of `impl`, whose file is `file`
  ## and whose module is `root` (`rootRaw` as the compiler spelt it), after
  ## `scanOf(root, rootRaw)`. The pre-W4 reading, kept whole: the fallback
  ## where the toolchain cannot answer, and what the compiler's answer is
  ## checked against (`tests/tsymex_0016_w4_getcheckopts.nim`,
  ## `tests/tsymex_0016_w4_agreement.nim`).
  let li = impl.lineInfoObj
  result = scanSide(impl, file, root, rootRaw)
  if result.why.len > 0: return
  var scan = result.scan
  let st = stateAt(scan, file, li.line, li.column)
  # RFC-0016 int6-a2: a position read both ways may be decided by a
  # `defined(x)` the scan could not evaluate; the entry macro asks its call
  # site (`undecidedDefines`) and expands again.
  if st.maybeOn * st.maybeOff != {}: noteUndecided(scan)
  result.st = st
  result.assertsMaybeOff = result.assertsMaybeOff or coAssert in st.maybeOff
  let rootLib = isLibraryFile(root, configuredLibDir)
  let replayed = runReplay.exact and (rootLib or root in runReplay.entry)
  let rootStdlib = isStdlibFile(root)
  let rootSystem = isSystemFile(root)
  let moduleName = root.extractFilename.changeFileExt("")
  if replayed:
    # RFC-0016 int6-a6: a user module's leak is in its scan's start state,
    # a plain position state; `system` is compiled before any user code.
    if rootLib and not rootSystem:
      result.leaked = runReplay.libTaint
  else:
    # The coarse reading (`runReplay.why`): an importer's push reaches every
    # module the named one may reach.
    for l in runLeaks:
      if l.root == root: continue
      let rk = l.root & "|" & l.name
      let reaches =
        if l.name == moduleName: true
        elif rootSystem or isStdlibFile(l.root): false
        elif rk in runReach: root in runReach[rk] or rootStdlib
        else: true          # the named module was not found: any may be under it
      if reaches:
        result.leaked = result.leaked + l.opts
  result.unreadable = positionUnreadable(impl, file, li.line, st, scan)

proc scannedPosition*(impl: NimNode): ScanPosition =
  ## The text scan's reading of the position of `impl` alone, its file and
  ## module found as `routineChecks` finds them: the scan's side of the
  ## agreement check on a toolchain whose `routineChecks` asks the compiler.
  let li = impl.lineInfoObj
  let fileRaw = anchored(li.filename)
  let file = normalPath(if fileRaw.len > 0: fileRaw else: li.filename)
  let rootAt = anchored(moduleFileOf(impl[0], li.filename))
  let rootRaw = if rootAt.len > 0: rootAt else: moduleFileOf(impl[0], li.filename)
  let root = normalPath(rootRaw)
  discard scanOf(root, rootRaw)
  scannedPosition(impl, file, root, rootRaw)

proc scanOrderVerdict*(impl: NimNode; name: string): string =
  ## The order rule's reading of the name `name` written as a module-level
  ## statement of the module of the routine `impl` (`expOrderOpener`, one
  ## name): "" where its closure is read whole and leaves the option stack as
  ## it found it, else why not. The test seam for a closure's composed stack
  ## effect (`tests/tsymex_0016_w4_order_g.nim`): a module's FIRST opener
  ## hides every later one from `scannedPosition`.
  let li = impl.lineInfoObj
  let rootAt = anchored(moduleFileOf(impl[0], li.filename))
  let rootRaw = if rootAt.len > 0: rootAt else: moduleFileOf(impl[0], li.filename)
  discard scanOf(normalPath(rootRaw), rootRaw)
  let v = expClosure(nimIdentNormalize(name), rootRaw, rootRaw, 0)
  if v.why.len > 0: v.why
  elif v.unbalanced: "a template whose expansion leaves the option stack changed"
  else: ""

# ---------------------------------------------------------------------------
# RFC-0016 HRV-07h. A routine's frame key: whether its machine code names it.
#
# `==` of two proc values compares code addresses. Two different routines are
# two addresses on gcc, but MSVC's `/O2` implies `/Gy`, Nim's vcc config
# passes no `/DEBUG`, and link.exe's `/OPT:ICF` then folds routines whose
# machine code is identical; differently written bodies can compile alike
# (`x * 2` and `x + x` under `-d:danger` are one `lea`), and two one-line
# lambdas of one body are byte for byte one function even with stack traces
# on (both prologues read `nimfr_(":anonymous", "<file>")`, no `nimln_`).
# With stack traces on, a routine's prologue calls `nimfr_("<name>",
# "<file>")`, so two routines that differ in name or file differ in code and
# cannot fold. The key is that name and file, or "" where the prologue may be
# missing: the build's stack traces off (`buildSemantics`, which the cache key
# carries), the routine's own `stackTrace` pragma, a push region naming it,
# or a position the scan cannot read whole (fail closed).
# `definedness.routineIdentityExact` decides from two keys.

const stForeignPragmas = ["importc", "importcpp", "importobjc", "importjs",
                          "dynlib", "header", "nodecl", "asmnostackframe",
                          "codegendecl"]
  ## A routine whose code is not Nim's prologue and body as written.

proc stWord(n: NimNode): string =
  nameOf(n).toLowerAscii.replace("_", "")

proc mentionsStackTrace(n: NimNode): bool =
  ## An identifier under `n` reads `stackTrace` (any spelling).
  if n.kind in {nnkIdent, nnkSym}: return stWord(n) == "stacktrace"
  if n.kind == nnkAccQuoted:
    return spelledName(n).toLowerAscii.replace("_", "") == "stacktrace"
  for c in n:
    if mentionsStackTrace(c): return true

proc pragmaStackTrace(n: NimNode): bool =
  ## A pragma statement under `n` (a typed body: a template's or a macro's
  ## push is a pragma statement there) names `stackTrace`.
  if n.kind == nnkPragma and mentionsStackTrace(n): return true
  for c in n:
    if pragmaStackTrace(c): return true

proc foreignPragma(n: NimNode): bool =
  for it in n:
    let k = if it.kind in {nnkExprColonExpr, nnkCall} and it.len > 0: it[0]
            else: it
    if stWord(k) in stForeignPragmas: return true

type StRegion = enum
  srMissing  ## the definition is not in this part of the text
  srOn       ## found, under no frame naming `stackTrace`
  srOff      ## found where stack traces may be off, or where it cannot tell

const stPlainKinds = {nnkStmtList, nnkStmtListExpr, nnkLetSection,
                      nnkVarSection, nnkIdentDefs, nnkBlockStmt, nnkIfStmt,
                      nnkElifBranch, nnkElse, nnkWhileStmt, nnkCaseStmt,
                      nnkOfBranch, nnkTryStmt, nnkExceptBranch, nnkFinally,
                      nnkAsgn}
  ## What a routine may be written inside and still be placed by the text: no
  ## call (a template's argument is expanded where the template puts it, a
  ## push of its own around it possibly), no `for` (an iterator's body).

proc stRegionAt(n: NimNode; line: int; lambda: bool; name: string;
                frames: var seq[bool]; taint: var bool; plain: bool): StRegion =
  ## The text `n`, in source order, up to the definition written at `line`
  ## (`name`, or a lambda): `frames` the pushes open, each whether it names
  ## `stackTrace`; `taint` set once the text loses count (a pop of a frame not
  ## its own, a `stackTrace` set in statement form, a `when` whose branches
  ## leave different frames).
  if n.kind in hostKinds:
    let here = n.lineInfoObj.line == line or
               (n.len > 0 and n[0].lineInfoObj.line == line)
    let isLam = n.kind in {nnkLambda, nnkDo}
    if here and isLam == lambda and
       (lambda or nimIdentNormalize(routineNameOf(n[0])) ==
                  nimIdentNormalize(name)):
      if n.len > 4 and mentionsStackTrace(n[4]): return srOff
      if not plain or taint: return srOff
      for f in frames:
        if f: return srOff
      return srOn
    if n.len > 6:
      return stRegionAt(n[6], line, lambda, name, frames, taint, plain)
    return srMissing
  if n.kind in {nnkTemplateDef, nnkMacroDef}: return srMissing
  if n.kind == nnkPragma:
    if isPushPragma(n): frames.add mentionsStackTrace(n)
    elif isPopPragma(n):
      if frames.len > 0: frames.setLen(frames.len - 1)
      else: taint = true
    elif mentionsStackTrace(n): taint = true
    return srMissing
  if n.kind == nnkWhenStmt:
    var f0 = frames
    for br in n:
      var fb = f0
      for c in br:
        let r = stRegionAt(c, line, lambda, name, fb, taint, plain)
        if r != srMissing: return r
      if fb != f0: taint = true
    frames = f0
    return srMissing
  let inner = plain and n.kind in stPlainKinds
  for c in n:
    let r = stRegionAt(c, line, lambda, name, frames, taint, inner)
    if r != srMissing: return r
  srMissing

var frameKeyMemo {.compileTime.}: Table[string, string]

proc routineFrameKey*(impl: NimNode): string =
  ## RFC-0016 HRV-07h. The routine `impl` (a typed definition, a lambda's
  ## among them) as its stack trace prologue names it, `<name>@<file>`, or ""
  ## where its code may not carry that prologue (see above). A routine of
  ## another module than the program's main one is "": a push open at its
  ## import reaches it, which this reads nowhere.
  when not buildSemantics.stackTrace:
    return ""
  else:
    if impl == nil or impl.kind notin RoutineNodes or impl.len < 7 or
       impl[0].kind != nnkSym:
      return ""
    let li = impl.lineInfoObj
    let memo = li.filename & ":" & $li.line & ":" & $li.column & "|" &
               impl[0].strVal
    if memo in frameKeyMemo: return frameKeyMemo[memo]
    frameKeyMemo[memo] = ""
    if impl[6].kind == nnkEmpty or mentionsStackTrace(impl[4]) or
       foreignPragma(impl[4]):
      return ""
    let fileRaw = anchored(li.filename)
    let file = normalPath(if fileRaw.len > 0: fileRaw else: li.filename)
    if file.len == 0 or isOwnRuntime(file) or isStdlibFile(file): return ""
    let rootAt = anchored(moduleFileOf(impl[0], li.filename))
    let root = normalPath(if rootAt.len > 0: rootAt
                          else: moduleFileOf(impl[0], li.filename))
    let mainAt = anchored(querySetting(projectFull))
    let main = normalPath(if mainAt.len > 0: mainAt
                          else: querySetting(projectFull))
    if root != main: return ""
    let sp = scannedPosition(impl)
    if sp.why.len > 0 or sp.unreadable.len > 0: return ""
    # The routines it is declared inside, typed: a template's or a macro's
    # push is a pragma statement in their bodies.
    var o = impl[0].owner
    while o != nil and o.kind == nnkSym and o.symKind in typedHostKinds:
      let h =
        try: o.getImpl
        except CatchableError: nil
      if h == nil or h.kind notin RoutineNodes or h.len <= 6 or
         mentionsStackTrace(h[4]) or pragmaStackTrace(h[6]):
        return ""
      o = o.owner
    let ast = bodyAstOf(file)
    if ast == nil: return ""
    var frames: seq[bool]
    var taint = false
    let lambda = impl.kind in {nnkLambda, nnkDo}
    let nm = impl[0].strVal
    if stRegionAt(ast, li.line, lambda, nm, frames, taint, true) != srOn:
      return ""
    result = nm & "@" & file.extractFilename
    frameKeyMemo[memo] = result

const nkUnaddressable = ["inline", "closure", "compiletime", "borrow"]
  ## RFC-0016 HRV-07i (5): a routine whose address the emitted code cannot
  ## take as the program's (`inline`: a copy per C file), or that has none.

proc nativeKeyEligible*(impl: NimNode): bool =
  ## RFC-0016 HRV-07i (5). Whether the routine `impl` (a typed definition)
  ## is one whose address the code the entry macro emits can take as the
  ## program does (`types.nativeRoutineKey`): a module-level, non-generic
  ## routine of the program's main module with a Nim body, no foreign
  ## pragma (its code is not the body as written) and no pragma that leaves
  ## it without one address. Not the stack trace setting: the address is the
  ## build's own, whatever its prologue. The caller has ruled out a nested
  ## routine (`isNestedRoutine`), which has no name at the emit's site.
  if impl == nil or impl.kind notin {nnkProcDef, nnkFuncDef} or
     impl.len < 7 or impl[0].kind != nnkSym or impl[2].kind != nnkEmpty or
     impl[6].kind == nnkEmpty or foreignPragma(impl[4]):
    return false
  for it in impl[4]:
    let k = if it.kind in {nnkExprColonExpr, nnkCall} and it.len > 0: it[0]
            else: it
    if stWord(k) in nkUnaddressable: return false
  let li = impl.lineInfoObj
  let fileRaw = anchored(li.filename)
  let file = normalPath(if fileRaw.len > 0: fileRaw else: li.filename)
  if file.len == 0 or isOwnRuntime(file) or isStdlibFile(file): return false
  let rootAt = anchored(moduleFileOf(impl[0], li.filename))
  let root = normalPath(if rootAt.len > 0: rootAt
                        else: moduleFileOf(impl[0], li.filename))
  let mainAt = anchored(querySetting(projectFull))
  let main = normalPath(if mainAt.len > 0: mainAt
                        else: querySetting(projectFull))
  root == main

when compilerCheckOptions:
  proc compilerPosition(impl: NimNode; file, root, rootRaw: string): ScanPosition =
    ## RFC-0016 W4: the compiler recorded the routine's options on its symbol,
    ## wherever the pragma that set them stands (a macro's or a template's
    ## output, an importer's push, a `{.pop.}` a macro built): that is the
    ## position, read whole. The module's text need not agree with the
    ## compiler's or be replayed in compile order for it; no importer leaks
    ## into it; no host or expansion has to be placed (`positionUnreadable`).
    ## The scan still answers what the symbol does not (`scanSide`): whether
    ## an `assert` an iterator instance the module shares may have compiled
    ## out, anywhere in the module, which is unknown where the scan has not
    ## read the module whole (W4 review, finding 1: `assertsMaybeOff` is then
    ## true, as the fallback has it; `tests/tsymex_0016_w4_scanincomplete.nim`),
    ## and whether a stdlib definition's text names a check (`stdlibDefClean`).
    let side = scanSide(impl, file, root, rootRaw)
    let st = compilerStateOf(impl)
    ScanPosition(st: st, scan: side.scan,
                 assertsMaybeOff: side.why.len > 0 or side.assertsMaybeOff or
                                  coAssert in st.maybeOff)

proc routineChecks*(impl: NimNode): RoutineChecks =
  ## How `impl` (a typed routine definition) differs from the model.
  let li = impl.lineInfoObj
  let fileRaw = anchored(li.filename)
  let file = normalPath(if fileRaw.len > 0: fileRaw else: li.filename)
  if isOwnRuntime(file): return
  let rootAt = anchored(moduleFileOf(impl[0], li.filename))
  let rootRaw = if rootAt.len > 0: rootAt else: moduleFileOf(impl[0], li.filename)
  let root = normalPath(rootRaw)
  if isOwnRuntime(root): return
  discard scanOf(root, rootRaw)
  let pos =
    when compilerCheckOptions: compilerPosition(impl, file, root, rootRaw)
    else: scannedPosition(impl, file, root, rootRaw)
  # RFC-0016 W-19d: a module `--import:`/`--include:` forces into the compile
  # is read by neither the text scan nor the compiler's per-symbol answer in
  # a way that shows what it pushes before the imports it makes
  # (`tests/tsymex_0016_w19d_cfgimport.nim`: `compileOption` says off in the
  # imported module, `getCheckOptions` says on, native wraps). The program's
  # user routines decline.
  # RFC-0016 W-19f: on the scan, the replay reads the configured modules
  # first, as Nim compiles them (`replayModule`); where it is exact the
  # routine's position is read from that. The compiler's per-symbol answer
  # is not checked against it (no patch-0010 toolchain to probe).
  if pos.why.len == 0 and not isStdlibFile(root):
    let cfgImport = configuredImport()
    let cfgReplayed = when compilerCheckOptions: false
                      else: configImportExact and runReplay.exact
    if cfgImport.len > 0 and not cfgReplayed:
      return RoutineChecks(checks: allChecks, assertsMaybeOff: true,
        why: cfgImport & ": a module so imported is compiled ahead of the " &
             "program's own imports, and what it pushes around the imports " &
             "it makes is not read")
  if pos.why.len > 0:
    return RoutineChecks(checks: allChecks, assertsMaybeOff: true, why: pos.why)
  var st = pos.st
  var leaked = pos.leaked
  var scan = pos.scan
  let rootStdlib = isStdlibFile(root)
  result.checks = deviation(st) + leaked
  result.assertsMaybeOff = pos.assertsMaybeOff
  if result.checks * defaultOff != {} and not touchesFloat(impl[6]):
    result.checks = result.checks - defaultOff
  # RFC-0016 PRC-07 (float half): a float check on at every reading is walked.
  if coNan in result.checks and coNan notin st.maybeOff and coNan notin leaked:
    result.nanOn = true
    result.checks.excl coNan
  if coInf in result.checks and coInf notin st.maybeOff and coInf notin leaked:
    result.infOn = true
    result.checks.excl coInf
  result.overflowOn = coOverflow notin result.checks
  result.bodyRegions = not isStdlibFile(file)
  if pos.unreadable.len > 0:
    result.why = "the routine's range, bound, field, object or overflow checks differ " &
      "within it, not modelled as one setting: " & pos.unreadable
  # RFC-0016 int6: a check the build has on and the routine's position has off
  # on every reading is modelled (`offModelled`): the walker scopes the body
  # without it. Ambiguous, leaked and stdlib positions stay deviations.
  # RFC-0016 int6-o: `overflowChecks` likewise; its body is walked unchecked
  # (`asPushedOff`), as the build route walks a `--overflowChecks:off` build.
  # `overflowOn` above was read before the move, so it stays false for it.
  # RFC-0016 int6-a: a stdlib routine likewise, now that a body is walked
  # under its own scope: the K4c delta was the only model of a stdlib push
  # when a routine could only be walked under the build's checks. Its file's
  # text is the scan's (`stdlibDefClean`), so a pragma inside its definition
  # is seen; one that names any of the checks leaves them deviations.
  let stdlibClean = rootStdlib and result.why.len == 0 and
                    stdlibDefClean(impl, file, li.line, scan)
  if result.why.len == 0 and (not rootStdlib or stdlibClean):
    for co in scopedChecks * buildSemantics.checks:
      if co in result.checks and co in st.maybeOff and co notin st.maybeOn and
         co notin leaked:
        if rootStdlib and co == coOverflow:
          result.overflowOffExact = true
        else:
          result.checks.excl co
          result.offModelled.incl co
  if coRange notin buildSemantics.checks:
    result.rangeOn = coRange notin result.checks
    result.checks = result.checks - {coRange}
  if coBound notin buildSemantics.checks:
    result.boundOn = coBound notin result.checks
    result.checks = result.checks - {coBound}
  if coField notin buildSemantics.checks:
    result.fieldOn = coField notin result.checks
    result.checks = result.checks - {coField}
  if coObj notin buildSemantics.checks:
    result.objOn = coObj notin result.checks
    result.checks = result.checks - {coObj}
