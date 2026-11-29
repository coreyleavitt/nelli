## RFC-0005 S8e -- scope-keyed names for the DSL parser.
##
## The IR names every variable by a STRING, and the walker's env, the
## closure capture lists, the `var`-param write-back map and every
## name-keyed pre-pass collector key on that string. The parser used to take
## the string straight from the symbol's printed name (`strVal`). Two
## distinct Nim symbols with one spelling -- an inner `var k` that shadows an
## outer `k` in a nested block, a loop body, an `if` arm, a for-variable, a
## closure body, an inlined iterator body -- therefore got ONE env slot, and
## a write through either name was seen through both. That is a silent
## substitution (§2.2's class): a false `sxSat` or `sxUnsat` with an empty
## `errors`.
##
## The fix keys a name by its SYMBOL. Before a routine is parsed, its
## declarations are CLAIMED in source order within one naming scope (the env
## the walker gives that routine: the entry proc or a callee, with its
## lambdas and inlined iterator bodies, which share or copy from that env).
## The first symbol to claim a spelling keeps it -- so an entry proc's
## params, which claim first, keep their names in the witness -- and every
## later, DIFFERENT symbol with the same spelling is given a fresh name
## (`k__scN`; Nim identifiers cannot contain `__`, so it can collide with no
## user name, and `__sym_`-style parser temporaries do not use the suffix).
##
## Every conversion from a symbol to an IR name goes through `strVal`
## below, which this module exports in place of `std/macros.strVal`
## (`dsl_parser` imports `std/macros except strVal`). So the rename holds at
## every site by construction, with no per-site audit to go stale: the
## declaration, every read and write, the closure capture scan, the
## pre-pass collectors and the iterator param substitution all see one
## name per symbol. A symbol that is not renamed (every non-local symbol,
## and every local whose spelling is unique in its scope) reads exactly as
## before.
##
## State is compile-time and scoped like `ProcScopedCollectors`: a callee's
## parse runs in its own naming scope (`enterNameScope`/`leaveNameScope`),
## which inherits the caller's renames (a nested proc may name a caller
## local) and discards its own on exit.

import std/macros
import std/tables
import std/sets
import ./scan_kinds   ## RFC-0016 K2F-3
from ./types import globalEnvPrefix

type
  NameScope* = object
    ## One naming scope's state, saved and restored around a nested scope.
    renames: Table[string, seq[tuple[sym: NimNode, name: string]]]
      ## spelling -> the symbols of that spelling that were renamed, with
      ## their scoped names. Consulted by `strVal`; empty for any routine
      ## with no shadowing, so the lookup costs one `len` check.
    claimed: Table[string, seq[NimNode]]
      ## spelling -> symbols already claimed in this scope (makes a claim
      ## idempotent: a lambda claimed with its enclosing routine, then again
      ## when `parseRoutineToLambda` reaches it, keeps its first name).
    taken: HashSet[string]
      ## every IR name in use in this scope

var nameScope {.compileTime.}: NameScope
var nameCounter {.compileTime.}: int
var seenGlobals {.compileTime.}: seq[NimNode]
  ## RFC-0005 S8as. The module-level variable symbols the parse has named
  ## (through `strVal`), in first-seen order: the globals the walked code
  ## reaches, whose entry value the walk models (`SymexProgram.globals`).
var byRefCounter {.compileTime.}: int
var moduleGlobalSyms {.compileTime.}: Table[string, NimNode]
  ## RFC-0005 S8bw. The symbol of every module-level global `strVal` named,
  ## by its `__gl:` name, so the emitter can give a read its declared type
  ## (`globalSymOf`).

const byRefMarkColumn = -32123
  ## RFC-0005 S8ba. The column a by-reference base carries (`markByRef`):
  ## no source position has a negative column.

const byRefMarkFile = currentSourcePath()
  ## RFC-0016 INT-55. The file a by-reference mark carries: one that exists
  ## whenever the walker compiles (`markByRef`).

const claimableSymKinds = {nskVar, nskLet, nskForVar, nskParam, nskTemp}
  ## The runtime value bindings an env slot holds. A local `const` is folded
  ## by the compiler at every use, and `result` is never declared by an
  ## `IdentDefs` (each routine's `result` is its own frame's slot).

proc isRoutineGlobal*(n: NimNode): bool =
  ## RFC-0005 S8be. True when `n` is a routine's `{.global.}` variable
  ## (`proc f() = var c {.global.} = 0`). Nim gives it static storage and
  ## runs its initialiser once, at program start, so it is a module-level
  ## variable under a name its routine scopes. Its declaration keeps the
  ## pragma (`getImpl` is the `IdentDefs`, the name a `PragmaExpr`).
  if n.kind != nnkSym or symKind(n) notin {nskVar, nskLet}: return false
  let o = owner(n)
  if o.kind != nnkSym or symKind(o) == nskModule: return false
  let impl = n.getImpl
  if impl.kind != nnkIdentDefs or impl.len < 3 or
     impl[0].kind != nnkPragmaExpr or impl[0].len < 2:
    return false
  for p in impl[0][1]:
    let nm =
      case p.kind
      of nnkIdent, nnkSym: macros.strVal(p)
      of nnkExprColonExpr:
        if p[0].kind in {nnkIdent, nnkSym}: macros.strVal(p[0]) else: ""
      else: ""  # k2: n/a: an entry with no name is not `global`
    if nm == "global": return true
  false

proc isModuleGlobal*(n: NimNode): bool =
  ## RFC-0005 S8an. True when `n` is the symbol of a module-level `var` or
  ## `let` (its owner is the module itself). RFC-0005 S8be: or a routine's
  ## `{.global.}` variable (`isRoutineGlobal`), which is one in all but
  ## scope.
  if n.kind != nnkSym or symKind(n) notin {nskVar, nskLet}: return false
  let o = owner(n)
  (o.kind == nnkSym and symKind(o) == nskModule) or isRoutineGlobal(n)

proc globalIRName*(n: NimNode): string =
  ## RFC-0005 S8an/S8as. The IR name of the module-level variable `n`
  ## (`isModuleGlobal`): `__gl:<module>.<name>`. Does not record `n` as
  ## reached (`strVal` does). RFC-0005 S8be: a routine's `{.global.}`
  ## variable is `__gl:<module>@<routine>@<signature hash>.<name>`: one per
  ## routine (and per generic instance, as Nim keeps one per instance), and
  ## never a module-level name (`@` is in no Nim identifier).
  let o = owner(n)
  if symKind(o) != nskModule:
    var m = o
    while m.kind == nnkSym and symKind(m) != nskModule: m = owner(m)
    return globalEnvPrefix & macros.strVal(m) & "@" & macros.strVal(o) &
           "@" & signatureHash(o) & "." & macros.strVal(n)
  globalEnvPrefix & macros.strVal(o) & "." & macros.strVal(n)

proc byRefName*(n: NimNode): string =
  ## RFC-0005 S8ba. The IR name of a by-reference base (`markByRef`), or ""
  ## when `n` is not one. RFC-0005 S8bd: a mark is a symbol, or a node with
  ## no children (`markByRef` of an element or a call result).
  if n.kind != nnkSym and n.len != 0: return ""
  let li = n.lineInfoObj
  if li.column != byRefMarkColumn or li.line <= 0: return ""
  "__byref_" & $li.line

proc markByRef*(base: NimNode): NimNode =
  ## RFC-0005 S8ba. A copy of the symbol `base` (it keeps its symbol and
  ## type) that names a fresh by-reference parameter: `strVal` reads it as
  ## `__byref_<N>`, so a callee specialised to a heap lvalue (`p.x` for its
  ## `var` formal) reads and writes that cell through the ref the caller
  ## evaluated at the call. nil when the counter is spent (the line field
  ## holds the number).
  ## RFC-0005 S8bd: a base that is not a symbol (`a[i]`, `getBox()`) is
  ## marked as a copy of its own node without its children: it keeps the
  ## node's type, and names nothing of the caller's.
  if byRefCounter >= 65000: return nil
  inc byRefCounter
  ## RFC-0016 INT-55: the mark's file is this module, not the base's. Only the
  ## line and column are read (`byRefName`), and the compile-time VM expands
  ## the file it is given with `expandFilename`, whose OSError escapes the VM
  ## and stops the compiler when the name is no file on disk: a node built by
  ## `parseStmt` (a macro-emitted routine) carries such a pseudo path.
  result = copyNimNode(base)
  result.setLineInfo(byRefMarkFile, byRefCounter, byRefMarkColumn)

proc strVal*(n: NimNode): string =
  ## `std/macros.strVal`, except that a symbol renamed by a claim reads as
  ## its scoped name (RFC-0005 S8e), and a module-level variable reads as
  ## `__gl:<module>.<name>` (RFC-0005 S8an) and is recorded as reached
  ## (`seenModuleGlobals`, RFC-0005 S8as). A by-reference base reads as its
  ## parameter's name (RFC-0005 S8ba, `markByRef`).
  # RFC-0005 S8cq: a formal with a pragma (`a {.byref.}: int`) reads as its name.
  if n.kind == nnkPragmaExpr: return strVal(n[0])
  let br = byRefName(n)
  if br.len > 0: return br
  result = macros.strVal(n)
  if isModuleGlobal(n):
    var seen = false
    for g in seenGlobals:
      if g == n:
        seen = true
        break
    if not seen: seenGlobals.add n
    result = globalIRName(n)
    moduleGlobalSyms[result] = n   ## RFC-0005 S8bw
    return
  if n.kind == nnkSym and nameScope.renames.len > 0:
    let cands = nameScope.renames.getOrDefault(result)
    for c in cands:
      if c.sym == n:
        return c.name

proc globalSymOf*(name: string): NimNode =
  ## RFC-0005 S8bw. The symbol of the module-level global `name` (an
  ## `__gl:` name `strVal` produced), or nil.
  moduleGlobalSyms.getOrDefault(name, nil)

proc resetNameScopes*() =
  ## Start a top-level parse: no renames, no claims, counter at zero (so a
  ## re-parse of the same proc yields the same names, and the same cache
  ## key).
  nameScope = NameScope()
  nameCounter = 0
  seenGlobals = @[]   ## RFC-0005 S8as
  byRefCounter = 0    ## RFC-0005 S8ba

proc seenModuleGlobals*(): seq[NimNode] =
  ## RFC-0005 S8as. The module-level variables named since the last
  ## `resetNameScopes`.
  seenGlobals

proc enterNameScope*(): NameScope =
  ## Open a nested naming scope (a callee's own env). Keeps the enclosing
  ## renames visible; clears claims and taken names. Returns the state to
  ## hand back to `leaveNameScope`.
  result = nameScope
  nameScope.claimed = initTable[string, seq[NimNode]]()
  nameScope.taken = initHashSet[string]()

proc leaveNameScope*(saved: NameScope) =
  nameScope = saved

proc reserveScopedNames*(names: seq[string]) =
  ## RFC-0005 S8an. Mark `names` as in use in the current scope before its
  ## routine is claimed: a routine declared inside another shares its env
  ## with the enclosing variables it captures (`ProcSig.captures`), so a
  ## local or parameter of its own with the same spelling must get a fresh
  ## name.
  for nm in names: nameScope.taken.incl nm

proc claimDecl(n: NimNode) =
  var s = n
  if s.kind == nnkPragmaExpr and s.len > 0: s = s[0]
  if s.kind == nnkPostfix and s.len > 1: s = s[1]
  if s.kind == nnkVarTuple:
    for i in 0 ..< s.len - 2: claimDecl(s[i])
    return
  if s.kind != nnkSym or symKind(s) notin claimableSymKinds: return
  let raw = macros.strVal(s)
  for c in nameScope.claimed.getOrDefault(raw):
    if c == s: return
  nameScope.claimed.mgetOrPut(raw, @[]).add s
  if raw notin nameScope.taken:
    nameScope.taken.incl raw
    return
  inc nameCounter
  let fresh = raw & "__sc" & $nameCounter
  nameScope.renames.mgetOrPut(raw, @[]).add (sym: s, name: fresh)
  nameScope.taken.incl fresh

proc claimRoutine*(routine: NimNode)

proc claimScopedNames*(n: NimNode)

proc unlistedClaim(n: NimNode) =
  ## RFC-0016 K2F-3. A node kind `claimScopedNames` does not list: its
  ## children are claimed as a structural kind's, and a symbol it holds
  ## directly is claimed as a declaration, which can only rename it (a fresh
  ## name is never wrong; a shared one is).
  for c in n:
    if c.kind == nnkSym: claimDecl(c)
    else: claimScopedNames(c)

proc claimScopedNames*(n: NimNode) =
  ## Claim, in source (pre-)order, every declaration in `n` that shares the
  ## current scope's env: `let`/`var` names (incl. tuple unpacking),
  ## for-variables, and the params and bodies of nested lambdas. A nested
  ## NAMED routine is its own scope (claimed when it is parsed), and a type
  ## section declares no env slot.
  if n == nil: return
  case n.kind
  of nnkTypeSection, nnkTemplateDef, nnkMacroDef, nnkProcDef, nnkFuncDef,
     nnkIteratorDef, nnkConverterDef, nnkMethodDef:
    discard
  of nnkIdentDefs, nnkVarTuple, nnkConstDef:
    for i in 0 ..< n.len - 2: claimDecl(n[i])
    claimScopedNames(n[n.len - 1])
  of nnkForStmt:
    # RFC-0016 K2F-3: a `for (k, v) in` tuple holds only names (no type or
    # value slot, as a `let` tuple's), so each is claimed. `claimDecl` read
    # it as a `let` tuple and left its last two names unclaimed: the loop's
    # `v` shared an outer `v`'s slot and overwrote it.
    for i in 0 ..< n.len - 2:
      if n[i].kind == nnkVarTuple:
        for c in n[i]: claimDecl(c)
      else:
        claimDecl(n[i])
    claimScopedNames(n[n.len - 2])
    claimScopedNames(n[n.len - 1])
  of nnkLambda, nnkDo:
    claimRoutine(n)
  of nnkSym, mayScanLeafKinds, mayScanNoCodeKinds - {nnkTypeSection}:
    # RFC-0016 K2F-3: no declaration of an env slot. (`nnkTypeSection` is
    # listed above.)
    discard
  of mayScanStructuralKinds - {nnkIdentDefs, nnkVarTuple, nnkConstDef,
                               nnkForStmt} - RoutineNodes:
    for c in n: claimScopedNames(c)
  else:
    # RFC-0016 K2F-3 (RFC section 8.1): a kind not listed may declare a name
    # this scope shares.
    unlistedClaim(n)

proc claimRoutine*(routine: NimNode) =
  ## Claim a routine's formal params (first, so they keep their spelling)
  ## and then its body, into the CURRENT naming scope.
  if routine == nil or routine.len < 7: return
  let formal = routine[3]
  if formal.kind == nnkFormalParams:
    for i in 1 ..< formal.len:
      let id = formal[i]
      if id.kind == nnkIdentDefs:
        for j in 0 ..< id.len - 2: claimDecl(id[j])
  claimScopedNames(body(routine))

proc scopedRepr*(n: NimNode): string =
  ## A structural key for an expression that spells each symbol by its
  ## scoped name: `n.repr` would print an inner shadowing `k` and the outer
  ## `k` alike, so a key built on it conflates them (RFC-0005 S8e -- the
  ## `caseNarrow` scrutinee key).
  if n == nil: return "nil"
  if n.kind == nnkSym: return "sym:" & strVal(n)
  # Compiler-inserted wrappers `repr` prints through: keep the key's
  # equality where the old `repr` key had it.
  if n.kind in {nnkHiddenDeref, nnkHiddenAddr, nnkHiddenStdConv,
                nnkHiddenSubConv, nnkHiddenCallConv} and n.len > 0:
    return scopedRepr(n[n.len - 1])
  if n.kind == nnkCheckedFieldExpr and n.len > 0:
    return scopedRepr(n[0])
  if n.len == 0: return $n.kind & ":" & n.repr
  result = $n.kind & "("
  for i, c in n:
    if i > 0: result.add ","
    result.add scopedRepr(c)
  result.add ")"

proc isAllocInit*(v: NimNode): bool =
  ## RFC-0016 PRC-15e. `v`, the initialiser of a `let` `ref`/`ptr`, always
  ## yields a live cell: system's `new(T)` / `new T` / `create(T)`, or an
  ## object constructor of the ref type. Anything else (a call the walker
  ## cannot see into) may return nil.
  var v = v
  while v.kind in {nnkHiddenStdConv, nnkConv} and v.len == 2: v = v[1]
  case v.kind
  of nnkObjConstr: true
  of nnkCall, nnkCommand:
    # The symbol's own node carries the use site's position, so the callee
    # is identified by its owner module: system's `new`, memalloc's `create`.
    v.len >= 2 and v[0].kind == nnkSym and
      macros.strVal(v[0]) in ["new", "create"] and
      (let o = owner(v[0]);
       o.kind == nnkSym and symKind(o) == nskModule and
         macros.strVal(o) in ["system", "memalloc"])
  else: false  # k2: fail-closed: false: the global's entry value stays free (it may be nil), as before PRC-15e

proc letAllocGlobal*(g: NimNode): bool =
  ## RFC-0016 PRC-15e. `g` is a module-level `let` whose initialiser
  ## allocates (`isAllocInit`): one cell, made by module init, that the
  ## binding never leaves.
  if g.kind != nnkSym or symKind(g) != nskLet: return false
  let impl = g.getImpl
  impl.kind == nnkIdentDefs and impl.len >= 3 and isAllocInit(impl[^1])
