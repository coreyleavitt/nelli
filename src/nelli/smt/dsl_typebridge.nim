## Layer 2 of the predicate DSL (ADR-0002): typedesc → `IRType`.
##
## Phase 2 recognises the fixed-width Nim integer family plus the
## type-derived range subtypes:
##
##   * `bool`                         → `tBool()`
##   * `int`/`uint`                   → `tInt(64, signed=…)`
##   * `int{8,16,32,64}`              → `tInt(W, signed=true)`
##   * `uint{8,16,32,64}`             → `tInt(W, signed=false)`
##   * `range[lo..hi]`                → `tInt(W, signed=…)` + range, where
##                                      `W`/signedness come from the BASE
##                                      type the bounds are written in
##                                      (issue #162; plain `int` bounds give
##                                      the historical `tInt(64, true)`)
##   * `Natural`                      → `tInt(64, signed=true)` + range
##   * `Positive`                     → `tInt(64, signed=true)` + range
##
## `classifyType` returns a `ClassifiedType` carrying the `IRType`
## and an optional type-derived range. The parser plumbs the range
## into the `IRParam`/`IRStmt(isLet)` for downstream consumption by
## the runtime (path-condition tightening) and by the abstraction
## layer (promotion proof obligations).

import std/macros
import std/strutils
import std/strformat
import std/options   ## RFC-0005 S8bv: `classifyEnumSubrange`
import std/sequtils
import std/tables   ## RFC-0016 INT-90: `classifyObjectRecordFields` offsets
import std/algorithm   ## RFC-0016 INT-84: `sort` of a holey enum's ordinals
import std/tables     ## RFC-0005 S8e: the witness type-symbol registry
import std/compilesettings   ## RFC-0005 S8c: `libPath` for `isStdlibDecl`
import std/macrocache   ## RFC-0016 W3-z R10 follow-up: `stdlibFileMemo`
import std/hashes   ## RFC-0016 HRV-81e: `hash`, bound open in `setEqProbes`
import ./types
import ./check_options   ## RFC-0016 K4c: `moduleStemOf`
import ./stdlib_rows     ## RFC-0016 K4c: the stdlib-body axis
import ./admission
import ./errorkind
import ./pragmaaxes   ## RFC-0016 K2F-2: `pragmaName`, `unnamedPragma`
import ./admission   ## RFC-0016 K2c: `Admit` verbs (`admitted`, `decline`)
import ./typeaxes   ## RFC-0016 K2c: the type-class axis `classifyType` reads
import ./variant_layout   ## RFC-0016 0.10.0 review H6: `scalarSize`

# ---- RFC-0005 S8c: callee resolution by SYMBOL, not by name ------------------
#
# The parser recognises its builtin vocabulary (`+ < == ... contains len inc
# items ...`) by the callee's NAME. A user overload of one of those names -- a
# `+` on a `distinct int`, a `==` on an object, a non-generic `contains`/`len`
# that beats the stdlib generic, a `converter` -- was modelled as the builtin:
# a silent substitution (§2.2's class) with nothing recorded. The typed AST the
# parser receives carries the RESOLVED symbol at every call head (`nnkSym`,
# probe-confirmed for `nnkCall`/`nnkInfix`/`nnkPrefix`/`nnkHiddenCallConv`,
# including `>`/`!=`/`notin`, which the compiler rewrites through the user's
# `<`/`==`/`contains`), so the question "is this the builtin?" is answerable
# exactly: where was the resolved routine DECLARED?

const nimLibDirForCmp = block:
  ## The compiler's own `lib/` tree, normalised for a prefix compare (both
  ## separators, and case, which a Windows toolchain path may vary in).
  var d = querySetting(libPath).replace('\\', '/').toLowerAscii
  if not d.endsWith("/"): d.add '/'
  d

const stdlibFileMemo = CacheTable"nelli.dsl_typebridge.stdlibFile"
  ## RFC-0016 W3-z R10 follow-up. `underNimLib`'s answer per file, as 1 or 0.
  ## A compiler table, so a lookup is one VM operation, not a loop.

proc underNimLib(path: string): bool =
  ## `path`, normalised as `nimLibDirForCmp` is, starts with it. RFC-0016 W3-z
  ## R10 follow-up: answered once per file (`stdlibFileMemo`) and compared a
  ## character at a time, where normalising the whole path on every call
  ## (`replace`, `toLowerAscii`, three passes and two copies) cost the
  ## compile-time VM a loop iteration a character, the stdlib's path is ~50
  ## characters on a Windows runner, and the parse and a replay's footprint
  ## ask `isStdlibDecl` of some 20 000 symbols in a SUT holding a replay
  ## (`tsymex_0016_w3z_r10_nestedreplay`).
  if path in stdlibFileMemo: return stdlibFileMemo[path].intVal == 1
  result = path.len >= nimLibDirForCmp.len
  if result:
    for i in 0 ..< nimLibDirForCmp.len:
      let c = if path[i] == '\\': '/' else: path[i].toLowerAscii
      if c != nimLibDirForCmp[i]:
        result = false
        break
  stdlibFileMemo[path] = newLit(ord(result))

proc isStdlibDecl*(sym: NimNode): bool =
  ## RFC-0005 S8c. True iff `sym` is a symbol whose declaration lives in the
  ## compiler's own `lib/` tree (`system` and its includes, `std/*`,
  ## `pure/*`, ...). Decided from the declaration's file, not its module
  ## NAME: a user module may be called `sequtils` or `tables`, and a nimble
  ## package is user code, not stdlib.
  if sym.kind != nnkSym: return false
  let impl = sym.getImpl
  if impl.kind == nnkNilLit: return false
  underNimLib(impl.lineInfoObj.filename)

# ---------------------------------------------------------------------------
# RFC-0016 HRV-81e. A record `HashSet` element's `==` and `hash`.
#
# `HashSet[T]` compares members with the `==` and `hash` that `T` resolves
# to where the set's routines are instantiated (`rawGet`'s `mixin`): for a
# tuple or object, system's generic `==` over its fields' own `==`, and
# hashes.nim's generic `hash` over its fields' -- unless a `==` or `hash`
# for `T` (or a field's type) is declared, which the set then uses. The
# model holds a member as its leaves (structural equality), so it is exact
# only for the stdlib's. A macro sees no overloads; a probe, semchecked in
# the caller's scope, does: `v == v` and `hash(v)` for a `var v: T`, as
# open symbols, resolve to the routines the set's
# instantiation reaches, and `symexSetEqProbe` reads what they resolved to,
# and every `==` and `hash` they call in turn (a tuple's `==` unrolls to its
# fields'). The entry macro probes each record element type its parse met
# and parses again (`entry_parse`), as it does for a type's hooks (PRC-44).
# ---------------------------------------------------------------------------

var setEqVerdicts* {.compileTime.}: Table[string, bool]
  ## Per record element type (`setEqKey`): the probe found its `==` and
  ## `hash` to be the stdlib's (true), or not (false).
var setEqUnprobed* {.compileTime.}: seq[NimNode]
  ## The record element types this parse met with no verdict yet.
var setEqRefKeys* {.compileTime.}: seq[string]
  ## RFC-0016 HRV-81i. The keys of `setEqUnprobed` that are ref element
  ## types: their probe asks for an identity `==` and an address-only
  ## `hash` (`refAddrHashOk`), not the structural pair.
var setEqScope* {.compileTime.}: string
  ## The entry call whose parse is running (`entryParse`): a verdict is
  ## that caller scope's, since which `==`/`hash` a type resolves to depends
  ## on the overloads visible there (an anonymous tuple has no declaration
  ## to tell two scopes apart).

proc setEqKey*(t: NimNode): string =
  ## A record element type's key: its spelling and its declaration.
  let head = if t.kind == nnkBracketExpr and t.len > 0: t[0] else: t
  let decl =
    if head.kind == nnkSym and symKind(head) == nskType: head.getImpl.lineInfo
    else: ""
  setEqScope & "|" & t.repr & "@" & decl

var setEqBorrowBases {.compileTime.}: seq[NimNode]
  ## RFC-0016 HRV-81g. The base types of the `{.borrow.}` routines the
  ## closure in progress accepted: each is probed in turn (`baseProbeCalls`).

proc borrowedDistinctBase(h: NimNode): NimNode =
  ## RFC-0016 HRV-81f/81g. `h` is a `{.borrow.}` routine whose first
  ## parameter is a `distinct` type: that type's base, else nil. The borrowed
  ## `==`/`hash` is the base's own, and which one that is (the stdlib's, or
  ## a user's overload for the base) is not visible from the borrow, so the
  ## caller probes the base as well (`symexSetEqProbe`, `base`): an element is
  ## backed only when the base's `==` and `hash`, resolved in the call
  ## site's scope, are the stdlib's too. A user overload visible at the
  ## borrow is visible at the call site, so it is found there; one visible
  ## only at the call site is found too, and declines (conservative).
  let impl = h.getImpl
  if impl.kind notin RoutineNodes or impl.len < 5: return nil
  var borrowed = false
  if impl[4].kind == nnkPragma:
    for p in impl[4]:
      let nm = if p.kind == nnkExprColonExpr and p.len > 0: p[0] else: p
      if nm.kind in {nnkIdent, nnkSym} and nm.strVal == "borrow":
        borrowed = true
  if not borrowed: return nil
  let fp = impl[3]
  if fp.kind != nnkFormalParams or fp.len < 2 or fp[1].kind != nnkIdentDefs:
    return nil
  let ti = fp[1][1].getTypeImpl
  if ti.kind != nnkDistinctTy or ti.len < 1: return nil
  ti[0]

proc stdEqClosure(n: NimNode; depth: int; seen: var seq[NimNode];
                  found: var tuple[eq, hash: bool]; top: bool): bool =
  ## Every `==` and `hash` call in `n`, and in the bodies of the routines
  ## they resolve to, names a stdlib routine (`isStdlibDecl`). `found`
  ## records a top-level `==` and `hash` (the probe's own two calls).
  if n.kind in CallNodes and n.len > 0:
    let h = n[0]
    let name = if h.kind in {nnkSym, nnkIdent, nnkOpenSymChoice,
                             nnkClosedSymChoice}:
                 (if h.kind in {nnkSym, nnkIdent}: h.strVal
                  elif h.len > 0: h[0].strVal else: "")
               else: ""
    if name in ["==", "hash"]:
      if h.kind != nnkSym: return false
      if not isStdlibDecl(h):
        # RFC-0016 HRV-81f/81g: a `distinct`'s borrowed `==`/`hash` is its
        # base's (no body to walk); the base is probed in its own right
        let base = borrowedDistinctBase(h)
        if base == nil: return false
        setEqBorrowBases.add base
        if top:
          if name == "==": found.eq = true else: found.hash = true
        for c in n:
          if not stdEqClosure(c, depth, seen, found, top): return false
        return true
      if top:
        if name == "==": found.eq = true else: found.hash = true
      if depth > 8: return false
      if h notin seen:
        seen.add h
        let impl = h.getImpl
        if impl.kind in RoutineNodes and impl.len > 6:
          var sub: tuple[eq, hash: bool]
          if not stdEqClosure(impl[6], depth + 1, seen, sub, false):
            return false
  for c in n:
    if not stdEqClosure(c, depth, seen, found, top): return false
  true

proc borrowedRoutine(h: NimNode): NimNode =
  ## RFC-0016 PRC-05n step 4f. `h` is a `{.borrow.}` routine whose body
  ## names the routine it borrows (Nim stores the alias there): that
  ## routine, else nil.
  let impl = h.getImpl
  if impl.kind notin RoutineNodes or impl.len < 7 or
     impl[4].kind != nnkPragma:
    return nil
  var borrowed = false
  for p in impl[4]:
    let nm = if p.kind == nnkExprColonExpr and p.len > 0: p[0] else: p
    if nm.kind in {nnkIdent, nnkSym} and nm.strVal == "borrow":
      borrowed = true
  if borrowed and impl[6].kind == nnkSym and
     impl[6].symKind in {nskProc, nskFunc}:
    impl[6]
  else: nil

const stdWalkRoutineSymKinds* = {nskProc, nskFunc, nskTemplate, nskMethod,
                                 nskIterator, nskConverter}
  ## RFC-0016 PRC-05n. The symbol kinds a Table-routine body walk
  ## (`simStdKeyRoutines`, `tabEqReachesStd`) treats as a routine to follow;
  ## any other symbol (a variable, a field, a type) ends the walk as clean.

proc tabEqReachesStd(n: NimNode; depth: int; seen: var seq[NimNode]): bool =
  ## RFC-0016 PRC-05n step 4e. Every `==` `n` (an instantiated stdlib Table
  ## routine's body) reaches, through the stdlib routines it calls, is the
  ## library's: a stdlib `==` is walked into (system's tuple and object `==`
  ## call their fields' own), one the program declares fails. A `hash` is
  ## not read: any `hash` that is a function of the key is consistent with
  ## the library's `==`, and only the layout depends on it (step 4b).
  if n.kind == nnkSym:
    if n.symKind notin stdWalkRoutineSymKinds:
      return true
    let name = n.strVal
    if name == "hash": return true
    let isEq = name == "=="
    if not isStdlibDecl(n):
      if not isEq: return true
      # PRC-05n step 4f: a `{.borrow.}` `==` of a `distinct` is the routine
      # it borrows (its body is that routine's symbol): the base's own.
      let b = borrowedRoutine(n)
      if b == nil or b in seen: return b != nil
      seen.add b
      return tabEqReachesStd(b, depth + 1, seen)
    if n in seen: return true
    if not isEq and depth >= 8: return true
    seen.add n
    let impl = n.getImpl
    if impl.kind in RoutineNodes and impl.len > 6:
      return tabEqReachesStd(impl[6], depth + 1, seen)
    return true
  for c in n:
    if not tabEqReachesStd(c, depth, seen): return false
  true

var tabEqMemo {.compileTime.}: Table[string, seq[(NimNode, bool)]]
  ## Per routine name: each symbol met and its verdict (step 4f: bucketed by
  ## name, as every call node of a parse asks).

proc tabKeyEqForeign*(op: NimNode): bool =
  ## RFC-0016 PRC-05n step 4e. `op` is a routine of `tables.nim` (or a
  ## template's private helper there) whose instance reaches a key `==` the
  ## program declares. Nim's Table finds a key by its hash code and that
  ## `==` (`rawGetKnownHC`); the walk's Table holds its keys by value, which
  ## is that lookup only under the library's `==`. A `==` that is not an
  ## equivalence, holds across hash codes, or is coarser than the value,
  ## makes the Table keep duplicates, miss a key it holds, or merge two.
  if op.kind != nnkSym or op.symKind notin {nskProc, nskFunc, nskIterator}:
    return false
  let nm = op.strVal
  if nm in tabEqMemo:
    for (s, v) in tabEqMemo[nm]:
      if s == op: return v
  let impl = op.getImpl
  result = false
  let file = impl.lineInfoObj.filename.replace('\\', '/')
  if impl.kind != nnkNilLit and
     (file.endsWith("/collections/tables.nim") or
      file.endsWith("/collections/sets.nim")) and
     underNimLib(impl.lineInfoObj.filename):
    var seen: seq[NimNode]
    seen.add op
    result = impl.kind in RoutineNodes and impl.len > 6 and
             not tabEqReachesStd(impl[6], 0, seen)
  tabEqMemo.mgetOrPut(nm, @[]).add (op, result)

const addrHashCalls = ["hash", "!&", "!$", "xor", "and", "or", "not", "shr",
                       "shl", "+", "-", "*", "div", "mod"]
  ## RFC-0016 HRV-81i. The stdlib routines an address-only `hash` may call:
  ## hashes.nim's mixers and the integer operators, each a pure function of
  ## its arguments.

proc addrOnly(n, x: NimNode): bool =
  ## RFC-0016 HRV-81i. `n` (a `hash` body) reads its parameter `x` only as
  ## its address: `cast[<int or pointer>](x)` or `addr x[]`, and calls only
  ## the pure stdlib routines `addrHashCalls`. Any other symbol but
  ## `result`, a type, a constant or a routine name fails (a global, a
  ## field read, a user helper): the value is then a function of the
  ## address alone, so it is equal for one object, which is what system's
  ## identity `==` on a ref asks.
  proc isX(m: NimNode): bool =
    m.kind == nnkSym and (m == x or (symKind(m) == nskParam and
                                     m.strVal == x.strVal))
  case n.kind
  of nnkSym:
    if isX(n): return false
    symKind(n) in {nskResult, nskType, nskConst, nskProc, nskFunc,
                   nskTemplate, nskMacro, nskEnumField}
  of nnkCast:
    if n.len == 2 and isX(n[1]):
      return n[0].getType.typeKind in {ntyInt, ntyInt64, ntyUInt, ntyUInt64,
                                       ntyPointer}
    false
  of nnkAddr, nnkHiddenAddr:
    n.len == 1 and n[0].kind in {nnkDerefExpr, nnkHiddenDeref} and
      n[0].len == 1 and isX(n[0][0])
  of CallNodes:
    let h = n[0]
    if h.kind != nnkSym or not isStdlibDecl(h) or
       h.strVal notin addrHashCalls:
      return false
    for i in 1 ..< n.len:
      if not addrOnly(n[i], x): return false
    true
  of nnkCharLit .. nnkNilLit, nnkEmpty, nnkCommentStmt: true
  of nnkStmtList, nnkStmtListExpr, nnkAsgn, nnkFastAsgn, nnkReturnStmt,
     nnkConv, nnkHiddenStdConv, nnkHiddenSubConv, nnkPar, nnkTypeOfExpr:
    for c in n:
      if not addrOnly(c, x): return false
    true
  else: false  # k2: fail-closed: any other node makes the hash not address-only, so the set keeps its decline

proc refAddrHashOk(probes: NimNode): bool =
  ## RFC-0016 HRV-81i. The probe of a ref element type (`eqProbeBody`): its
  ## `==` resolved to a stdlib routine (system's identity on a ref; a user
  ## `==` fails) and its `hash` to a routine, stdlib or user, whose body
  ## reads the parameter as its address alone (`addrOnly`). Both must have
  ## compiled.
  var eqOk, hashOk = false
  proc walk(n: NimNode) =
    if n.kind in CallNodes and n.len > 0 and n[0].kind == nnkSym:
      let h = n[0]
      if h.strVal == "==":
        eqOk = isStdlibDecl(h)
        return
      if h.strVal == "hash":
        let impl = h.getImpl
        if impl.kind in RoutineNodes and impl.len > 6 and
           impl[3].kind == nnkFormalParams and impl[3].len == 2 and
           impl[3][1].kind == nnkIdentDefs and impl[3][1].len == 3:
          hashOk = addrOnly(impl[6], impl[3][1][0])
        return
    for c in n: walk(c)
  walk(probes)
  eqOk and hashOk

proc eqProbeBody(t: NimNode): NimNode =
  ## RFC-0016 HRV-81e. The probe of type `t`: a variable of it (a type node
  ## in a type position, `default`'s argument, an expression position, reads
  ## `(int, int)` as a tuple of types and the probe never compiles) and its
  ## `==` and `hash`, each guarded so that a missing one finds nothing.
  let v = genSym(nskVar, "setEqProbe")
  let eqCall = newCall(bindSym("==", brOpen), v, v)
  let hashCall = newCall(bindSym("hash", brOpen), v)
  result = newStmtList(nnkVarSection.newTree(
    newIdentDefs(v, copyNimTree(t), newEmptyNode())))
  for c in [eqCall, hashCall]:
    result.add nnkWhenStmt.newTree(nnkElifBranch.newTree(
      newCall(bindSym"compiles", copyNimTree(c)),
      nnkDiscardStmt.newTree(c)))

proc baseProbeCalls(callee: NimNode; key: string): NimNode =
  ## RFC-0016 HRV-81g. One `symexSetEqProbe` (its `base` form) per base the
  ## closure just accepted a borrow from: each decides alone, so a base whose
  ## `==` or `hash` is a user's cannot be hidden by a sibling's; nil for none.
  var seen: seq[string]
  var calls = newStmtList()
  for b in setEqBorrowBases:
    let r = b.repr
    if r in seen: continue
    seen.add r
    calls.add newCall(callee, newLit(key), eqProbeBody(b), newLit(true))
  setEqBorrowBases.setLen(0)
  if calls.len == 0: newEmptyNode() else: calls

macro symexSetEqProbe*(key: static string; probes: typed;
                       base: static bool = false;
                       refAddr: static bool = false): untyped =
  ## RFC-0016 HRV-81e. Records `setEqVerdicts[key]`: the probe's `==` and
  ## `hash` (`setEqProbes`) both compiled and every routine they reach for
  ## equality and hashing is the stdlib's. HRV-81g: a `distinct`'s borrowed
  ## routine is the base's own, so each borrow's base is probed in turn (the
  ## same macro, `base` true: its verdict is ANDed into the key's, down a
  ## `distinct` chain), which can only lower the verdict.
  if refAddr:   # RFC-0016 HRV-81i
    setEqBorrowBases.setLen(0)
    setEqVerdicts[key] = refAddrHashOk(probes)
    return newEmptyNode()
  var seen: seq[NimNode]
  var found: tuple[eq, hash: bool]
  setEqBorrowBases.setLen(0)
  let ok = stdEqClosure(probes, 0, seen, found, true)
  let verdict = ok and found.eq and found.hash
  setEqVerdicts[key] =
    if base: setEqVerdicts.getOrDefault(key, false) and verdict else: verdict
  if verdict: baseProbeCalls(bindSym"symexSetEqProbe", key)
  else:
    setEqBorrowBases.setLen(0)
    newEmptyNode()

var tabEqVerdicts* {.compileTime.}: Table[string, bool]
  ## RFC-0016 PRC-05n step 4e. Per Table key type (`tabEqKey`): its `==`,
  ## resolved in the caller's scope, reaches only the library's (true).
var tabEqUnprobed* {.compileTime.}: seq[NimNode]
  ## The key types of this parse's Table parameters with no verdict yet.

proc tabEqKey(t: NimNode): string = "tabeq|" & setEqKey(t)

macro symexTabEqProbe*(key: static string; probes: typed): untyped =
  ## RFC-0016 PRC-05n step 4e. Records `tabEqVerdicts[key]`: the probe's
  ## `v == v` compiled and every `==` it reaches is the library's
  ## (`tabEqReachesStd`; a borrowed or declared `==` fails). Its `hash` is
  ## not read.
  var found = false
  proc anyEq(n: NimNode) =
    if n.kind in CallNodes and n.len > 0 and n[0].kind == nnkSym and
       n[0].strVal == "==":
      found = true
    for c in n: anyEq(c)
  anyEq(probes)
  var seen: seq[NimNode]
  tabEqVerdicts[key] = found and tabEqReachesStd(probes, 0, seen)
  newEmptyNode()

var syntheticTypes {.compileTime.}: seq[NimNode]
  ## RFC-0016 INT-106. The type nodes `instantiateGenericAlias` built: an
  ## instance with its arguments substituted carries no type of its own, so
  ## `getTypeInst` of one raises; a reader asks `isSyntheticType` first.

proc isSyntheticType*(n: NimNode): bool =
  for x in syntheticTypes:
    if x == n: return true

proc genericAliasDecl(inst: NimNode): NimNode =
  ## RFC-0016 INT-106. The declaration of the generic alias `inst`, an
  ## instance `G[A1, ..]` of `type G[P1, ..] = <type>`, or nil. A generic
  ## object is the caller's (`userGenericObjectImpl`), not an alias.
  if inst.kind != nnkBracketExpr or inst.len < 2 or inst[0].kind != nnkSym:
    return nil
  let d =
    try: inst[0].getImpl
    except CatchableError: return nil
  if d.kind == nnkTypeDef and d.len > 2 and d[1].kind == nnkGenericParams and
     d[2].kind in {nnkBracketExpr, nnkSym}:
    var n = 0
    for g in d[1]:
      if g.kind == nnkSym: n += 1
      elif g.kind == nnkIdentDefs: n += g.len - 2
    if n == inst.len - 1: return d
  nil

proc instantiateGenericAlias*(inst: NimNode): NimNode =
  ## RFC-0016 INT-106. The type a generic alias instance names (`GTab[H]`
  ## of `type GTab[T] = Table[T, int]` is `Table[H, int]`): the alias's
  ## target with each type parameter replaced by the instance's argument,
  ## nil when `inst` is not one. Native Nim gives the two one identity.
  let d = genericAliasDecl(inst)
  if d == nil: return nil
  var names: seq[string]
  var args: seq[NimNode]
  var k = 1
  for g in d[1]:
    # A bare parameter is a `Sym`; one with a constraint or several sharing
    # one (`[K, V: Hash]`) an `IdentDefs`.
    if g.kind == nnkSym:
      names.add g.strVal
      args.add inst[k]
      inc k
    elif g.kind == nnkIdentDefs:
      for j in 0 ..< g.len - 2:
        names.add g[j].strVal
        args.add inst[k]
        inc k
  var unresolved = false
  proc substAliasArgs(n: NimNode): NimNode =
    # An alias body names a parameter as a `Sym` or, for a bare `seq[T]`, as
    # an `Ident` (the body is not resolved until an instance is): either is
    # replaced by the instance's argument. Left as `T`, the element read as
    # an unsupported type and the parameter declined at the witness.
    if n.kind == nnkIdent:
      let i = names.find(n.strVal)
      if i >= 0: return args[i]
      unresolved = true   # an Ident no type read can take: not instantiated
      return n
    if n.kind == nnkSym:
      let i = names.find(n.strVal)
      if i >= 0: return args[i]
      # A type symbol of the alias's own body (`int` of `Table[T, int]`):
      # typed as the symbol, not as a type, so `getTypeInst` of it is
      # `typeDesc[int]`; a copy is marked and read as the symbol it is.
      result = copyNimNode(n)
      syntheticTypes.add result
      return
    if n.kind == nnkBracketExpr:
      result = newNimNode(nnkBracketExpr)
      for c in n: result.add substAliasArgs(c)
      syntheticTypes.add result
      return
    n
  result = substAliasArgs(d[2])
  if unresolved: result = nil

proc tabScanType(cur: NimNode; depth: int; found: var string)

proc tabParamUserEq(t: NimNode; depth: int; found: var string) =
  ## RFC-0016 PRC-05n step 4e. A Table (any flavour, by value or `ref`), or
  ## (step 4f) a HashSet or OrderedSet, inside the parameter type `t`, through `var`, seqs, arrays, tuples and
  ## object fields, whose key type's `==` is the program's own: `found` is
  ## that key type's spelling. A key type with no verdict is noted for a
  ## probe (`tabEqUnprobed`).
  if found.len > 0 or depth > 5 or t == nil: return
  var ti = t
  if ti.kind == nnkVarTy and ti.len > 0: ti = ti[0]
  let inst = if isSyntheticType(ti): ti else: ti.getTypeInst
  var cur = inst
  if cur.kind in {nnkVarTy, nnkRefTy, nnkPtrTy} and cur.len > 0:
    cur = if isSyntheticType(cur[0]): cur[0] else: cur[0].getTypeInst
  tabScanType(cur, depth, found)

proc tabGenericAlias(cur: NimNode): bool =
  ## RFC-0016 INT-103. Whether `cur`, an instance `G[A1, ..]`, names a
  ## generic type whose declaration is an alias (`type G[T] = Table[T, int]`):
  ## `getTypeImpl` skips past it to the target's body, as for a plain alias,
  ## and the scan does not substitute the arguments into the alias's body.
  ## (Today the walk declines such a parameter as a type it does not model,
  ## `feUnsupportedParamType`, before this scan's answer is read.)
  let d =
    try: cur[0].getImpl
    except CatchableError: newEmptyNode()
  d.kind == nnkTypeDef and d.len > 2 and d[1].kind == nnkGenericParams and
    d[2].kind in {nnkBracketExpr, nnkSym}

proc tabScanType(cur: NimNode; depth: int; found: var string) =
  ## The body of `tabParamUserEq` past its `getTypeInst`: `cur` is a type
  ## instance.
  if found.len > 0 or depth > 5 or cur == nil: return
  if cur.kind == nnkBracketExpr and cur.len > 1 and cur[0].kind == nnkSym and
     cur[0].strVal in ["Table", "OrderedTable", "CountTable", "TableRef",
                       "OrderedTableRef", "CountTableRef", "HashSet",
                       "OrderedSet"] and
     isStdlibDecl(cur[0]):
    # Step 4f: a builtin key type too: a module-local `==` for `int` or
    # `string` is the one the instance calls where it is visible.
    let k = cur[1]
    let key = tabEqKey(k)
    if key in tabEqVerdicts:
      if not tabEqVerdicts[key]: found = k.repr
    else:
      var known = false
      for u in tabEqUnprobed:
        if tabEqKey(u) == key: known = true
      if not known: tabEqUnprobed.add k
    if cur.len > 2: tabParamUserEq(cur[2], depth + 1, found)
    return
  if cur.kind == nnkBracketExpr:
    for i in 1 ..< cur.len:
      if cur[i].kind != nnkIntLit: tabParamUserEq(cur[i], depth + 1, found)
    # RFC-0016 INT-103: an instance of a generic type of the program or a
    # library (`Box[K]`, `GTab[K]`) holds what its body holds, which its
    # arguments alone need not show (`object t: Table[K, int]`). A builtin
    # container holds only its arguments.
    if found.len > 0 or cur.len == 0 or cur[0].kind != nnkSym or
       cur[0].strVal in ["seq", "array", "set", "openArray", "varargs",
                         "range", "sink", "lent", "UncheckedArray", "ptr",
                         "ref", "typedesc", "static"]:
      return
    # RFC-0016 INT-106: a generic alias instance is the type it names,
    # its parameters replaced by the arguments.
    let named = instantiateGenericAlias(cur)
    if named != nil:
      tabScanType(named, depth + 1, found)
      return
    if tabGenericAlias(cur):
      found = "a generic alias (" & cur.repr & ") the scan does not read"
      return
  if cur.kind == nnkSym:
    # RFC-0016 INT-103: an alias (`type T = Table[K, V]`, `type T = U`) is
    # read through its declaration: `getTypeImpl` skips past it to the
    # target's body (a Table's own object), where no `Table[...]` is seen.
    let d =
      try: cur.getImpl
      except CatchableError: newEmptyNode()
    if d.kind == nnkTypeDef and d.len > 2 and
       d[2].kind in {nnkBracketExpr, nnkSym} and d[2] != cur:
      tabParamUserEq(d[2], depth + 1, found)
      return
  let impl = cur.getTypeImpl
  case impl.kind
  of nnkTupleTy, nnkTupleConstr:
    for c in impl:
      let ty = if c.kind == nnkIdentDefs: c[^2] else: c
      tabParamUserEq(ty, depth + 1, found)
  of nnkObjectTy:
    if impl.len > 2 and impl[2].kind == nnkRecList:
      for c in impl[2]:
        if c.kind == nnkIdentDefs: tabParamUserEq(c[^2], depth + 1, found)
  of nnkRefTy, nnkPtrTy, nnkDistinctTy:
    if impl.len > 0: tabParamUserEq(impl[0], depth + 1, found)
  of nnkBracketExpr:
    # RFC-0016 INT-103: an alias of a seq, array, set, range or openArray
    # (`type Rows = seq[Table[K, V]]`) is read as the bracket above reads it:
    # its type arguments; an index range (`0 .. 1`) holds no type.
    for i in 1 ..< impl.len:
      if impl[i].kind notin {nnkIntLit, nnkInfix}:
        tabParamUserEq(impl[i], depth + 1, found)
  of nnkSym, nnkEnumTy, nnkProcTy, nnkIteratorTy:
    discard   # a builtin scalar or string, an enum, a routine: no Table
  else:
    # RFC-0016 INT-103: a type implementation the scan does not read may
    # hold a Table; the routine declines as for a program `==`.
    found = "an unlisted type implementation (" & $impl.kind & ")"

proc tabParamsUserEq*(formalParams: NimNode): string =
  ## RFC-0016 PRC-05n step 4e. The first parameter's Table key type whose
  ## `==` is the program's own (`tabParamUserEq`), "" for none.
  for i in 1 ..< formalParams.len:
    let d = formalParams[i]
    if d.kind != nnkIdentDefs: continue
    for j in 0 ..< d.len - 2:
      var f = ""
      # RFC-0016 INT-119: a name may be `k {.inject.}` (a PragmaExpr, no
      # type of its own) and a macro product's parameter may carry no type
      # on the name at all. Read the name's symbol, then the declared type
      # expression; a type neither gives is a decline, never a skip: it may
      # hold a Table with a program `==`.
      var nm = d[j]
      if nm.kind == nnkPragmaExpr: nm = nm[0]
      var ty: NimNode = nil
      if nm.kind == nnkSym:
        try: ty = nm.getTypeInst
        except CatchableError: ty = nil
      if ty == nil and d[^2].kind != nnkEmpty:
        try: ty = d[^2].getTypeInst
        except CatchableError: ty = nil
      if ty == nil:
        return "a parameter whose type is not readable"
      tabParamUserEq(ty, 0, f)
      if f.len > 0: return f
  ""

proc setEqProbes*(): NimNode =
  ## RFC-0016 HRV-81e. nil when every record element type the parse met has
  ## a verdict; otherwise a probe of each, semchecked in the caller's scope
  ## before the entry macro expands again. A probe that does not compile
  ## (no `hash` for `T` in scope) finds nothing and the verdict is false.
  var probes = newStmtList()
  var keys: seq[string]
  for t in setEqUnprobed:
    let k = setEqKey(t)
    if k in setEqVerdicts or k in keys: continue
    keys.add k
    let body = eqProbeBody(t)
    if k in setEqRefKeys:   # RFC-0016 HRV-81i
      probes.add newCall(bindSym"symexSetEqProbe", newLit(k), body,
                         newLit(false), newLit(true))
    else:
      probes.add newCall(bindSym"symexSetEqProbe", newLit(k), body)
  setEqUnprobed.setLen(0)
  setEqRefKeys.setLen(0)
  # RFC-0016 PRC-05n step 4e: a Table parameter's key type, its `==` alone.
  for t in tabEqUnprobed:
    let k = tabEqKey(t)
    if k in tabEqVerdicts or k in keys: continue
    keys.add k
    probes.add newCall(bindSym"symexTabEqProbe", newLit(k), eqProbeBody(t))
  tabEqUnprobed.setLen(0)
  if probes.len == 0: nil else: probes

const userRoutineSymKinds* = {nskProc, nskFunc, nskMethod, nskConverter,
                             nskIterator}

const envOwnerSymKinds* = {nskProc, nskFunc, nskMethod, nskConverter}
  ## RFC-0016 W3-z R11/R12. The routines that can enclose a nested routine and
  ## so own a closure environment: `procValueSymKinds` plus methods and
  ## converters.

const procValueSymKinds* = {nskProc, nskFunc}
  ## RFC-0005 S8bn (item 6). The routines a proc-typed value (a proc field's
  ## assignment, `dsl_parser.pfProcSym`) can name directly.

type SymSet* = object
  ## Symbol-identity membership in O(1) expected. A symbol has no hash of its
  ## own (`signatureHash` is type-derived, so two same-typed locals collide),
  ## so the buckets are keyed on spelling and declaration site, and a hit in
  ## a bucket is confirmed with `==` (symbol identity for `nnkSym`): identity
  ## decides, the key only narrows. Equal symbols have equal keys, so no
  ## member is missed. RFC-0016 INT-71: a routine's reach can be the whole of
  ## an imported library, and a linear scan of a seq of thousands, once per
  ## name read, exceeded the compile-time VM's iteration limit.
  buckets: Table[string, seq[NimNode]]

proc symBucket(n: NimNode): string = n.strVal & "@" & n.lineInfo

proc symHas*(s: SymSet; n: NimNode): bool =
  let k = symBucket(n)
  if k notin s.buckets: return false
  for m in s.buckets[k]:
    if m == n: return true
  false

proc symIncl*(s: var SymSet; n: NimNode): bool =
  ## True when `n` was not a member (and now is).
  if symHas(s, n): return false
  s.buckets.mgetOrPut(symBucket(n), @[]).add n
  true

proc isUserRoutine*(sym: NimNode): bool =
  ## RFC-0005 S8c. True iff `sym` resolves to a routine declared OUTSIDE the
  ## stdlib -- the SUT's own procs, a nimble package's, nelli's. Such a call
  ## is never a builtin model, whatever its name: the parser walks it like
  ## any other user call (the precise answer). A proc-valued VARIABLE
  ## (`nskLet`/`nskParam`/...) is not a routine symbol and is left to the
  ## closure-call arms; an unresolved `nnkIdent` (the untyped isolation entry
  ## point, ADR-0002) is not a symbol at all. A routine with no locatable
  ## declaration (`getImpl` nil) is conservatively NOT claimed user here --
  ## no such routine reaches the parser in real compiler output (every
  ## routine symbol in the typed AST carries its impl).
  sym.kind == nnkSym and sym.symKind in userRoutineSymKinds and
    sym.getImpl.kind != nnkNilLit and not isStdlibDecl(sym)

# ---- RFC-0005 S8d: type heads resolved by SYMBOL, not by name ----------------
#
# The same substitution one level down. `classifyType` and the parser's
# type-dependent arms recognised `seq`/`Table`/`HashSet`/`range`/`array`/
# `sink`/`lent`/`owned`, the scalar spellings (`int8`, `bool`, `Natural`,
# `byte`, ...) and `unicode.Rune` by the type's NAME. A user type spelled the
# same way -- a user generic `Table[K, V]`, an alias `Natural = int`, a
# `Rune = distinct RuneImpl` of the user's own -- was modelled as the stdlib
# type, with nothing recorded. The typed AST carries the type's symbol, so the
# question is again answerable exactly.

proc isStdlibTypeSym*(sym: NimNode): bool =
  ## RFC-0005 S8d, the type-symbol analogue of `isStdlibDecl`. True iff `sym`
  ## is a type symbol that is either a compiler builtin or declared under the
  ## compiler's `lib/` tree. The builtins (`int`, `int8`, `char`, `float`,
  ## `string`, and the `seq`/`set`/`array`/`range`/`openArray` heads of an
  ## instance) have NO declaration at all -- `getImpl` is nil, probe-confirmed
  ## on this toolchain -- whereas every user-declared type has its `TypeDef`,
  ## so a nil impl is the builtin's signature, not an unknown. Everything
  ## else (`Natural`, `byte`, `bool`, `Table`, `HashSet`, `Rune`, `sink`, ...)
  ## is decided by the declaring file, as for callees.
  if sym.kind != nnkSym or sym.symKind != nskType: return false
  sym.getImpl.kind == nnkNilLit or isStdlibDecl(sym)

proc isBuiltinTypeHead*(head: NimNode; names: openArray[string]): bool =
  ## RFC-0005 S8d. True iff the type head `head` is spelled as one of `names`
  ## AND is the stdlib type of that name. An `nnkSym` head must resolve to the
  ## stdlib (`isStdlibTypeSym`); a user type of the same name is not the
  ## builtin. An `nnkIdent` head is unresolved -- the untyped isolation entry
  ## point (ADR-0002) -- and carries no symbol to check, so its spelling is
  ## all there is (S8c's rule for an `nnkIdent` callee, `isUserRoutine`). The
  ## typed pipeline never presents a user type that way: every type head in a
  ## typed formal, a `getTypeInst` result or a `getImpl` body is an `nnkSym`
  ## (probe-confirmed, including generic formals' `sink`/`lent`/`array`).
  if head.kind notin {nnkIdent, nnkSym} or head.strVal notin names:
    return false
  head.kind == nnkIdent or isStdlibTypeSym(head)

proc typeTreeNamesLongDouble(t: NimNode; seen: var seq[string]): bool =
  ## RFC-0016 K2. True iff the type tree `t` names `c_longdouble` anywhere
  ## (`array[2, c_longdouble]`, `ptr c_longdouble`, `(c_longdouble, int)`).
  ## int6: a named type is expanded (`type P = array[2, c_longdouble]`, an
  ## object with such a field), each once (`seen`: a recursive type ends).
  if t == nil: return false
  if isBuiltinTypeHead(t, ["c_longdouble", "clongdouble"]): return true
  if t.kind == nnkSym:
    if t.symKind != nskType: return false
    let key = t.strVal & "@" & $t.lineInfoObj
    if key in seen: return false
    seen.add key
    return typeTreeNamesLongDouble(t.getTypeImpl, seen)
  for c in t:
    if typeTreeNamesLongDouble(c, seen): return true
  false

proc typeTreeNamesLongDouble(t: NimNode): bool =
  var seen: seq[string]
  typeTreeNamesLongDouble(t, seen)

proc containerHoldsLongDouble(n: NimNode): bool =
  ## RFC-0016 K2. An element, tuple slot or dereference reads a value out of
  ## its container, and the element node carries no type of its own to read:
  ## true iff the container is typed with `c_longdouble` somewhere in its
  ## structure. Over-approximate on purpose (a tuple `(c_longdouble, int)`
  ## indexed at the `int` slot is true too): the caller declines, which is the
  ## safe side. The container is read off the nearest symbol on the way to
  ## the root: a field (`b.xs[i]`, the field's type), the root symbol, or a
  ## call's result. int6: a root that yields one of its branches (an `if`,
  ## `case`, `block` or statement-list expression, a conversion) is read
  ## through each value it may yield (probed:
  ## `tsymex_0016_k2_longdouble_sentinel`, where each of them reached
  ## `weInternalWalkerFault` past a false here).
  var r = n
  while r != nil and r.kind in {nnkBracketExpr, nnkDerefExpr, nnkHiddenDeref,
                                 nnkHiddenAddr, nnkAddr, nnkDotExpr,
                                 nnkCheckedFieldExpr, nnkPragmaExpr,
                                 nnkPar, nnkHiddenStdConv, nnkHiddenSubConv} and
        r.len > 0:
    if r.kind == nnkDotExpr and r.len == 2 and r[1].kind == nnkSym and
       r[1].symKind == nskField:
      return typeTreeNamesLongDouble(r[1].getTypeInst)
    r = if r.kind in {nnkHiddenStdConv, nnkHiddenSubConv}: r[^1] else: r[0]
  if r == nil: return false
  case r.kind
  of nnkSym:
    if r.symKind notin {nskVar, nskLet, nskParam, nskConst, nskResult,
                        nskForVar, nskField, nskTemp}:
      return false
    typeTreeNamesLongDouble(r.getTypeInst)
  of nnkCall, nnkCommand, nnkInfix, nnkPrefix:
    if r.len == 0 or r[0].kind != nnkSym or
       r[0].symKind notin {nskProc, nskFunc, nskMethod, nskConverter}:
      return false  # k2: n/a: a callee that is no routine symbol is a closure value, whose call the walk declines before any element of its result is read (probed: tsymex_0016_k2_longdouble_sentinel, closure call)
    let sig = r[0].getTypeInst
    sig.kind == nnkProcTy and sig.len > 0 and sig[0].kind == nnkFormalParams and
      sig[0].len > 0 and typeTreeNamesLongDouble(sig[0][0])
  of nnkConv, nnkCast:
    r.len == 2 and (typeTreeNamesLongDouble(r[0]) or
                    containerHoldsLongDouble(r[1]))
  of nnkIfExpr, nnkIfStmt:
    for b in r:
      if b.len > 0 and containerHoldsLongDouble(b[^1]): return true
    false
  of nnkCaseStmt:
    for i in 1 ..< r.len:
      if r[i].kind in {nnkOfBranch, nnkElse, nnkElifBranch} and r[i].len > 0 and
         containerHoldsLongDouble(r[i][^1]):
        return true
    false
  of nnkBlockExpr, nnkBlockStmt:
    r.len == 2 and containerHoldsLongDouble(r[1])
  of nnkStmtListExpr, nnkStmtList:
    r.len > 0 and containerHoldsLongDouble(r[^1])
  else:
    false  # k2: n/a: a literal or constructor root holds values the program wrote, never a c_longdouble the declared sites have not declined

proc isLongDoubleTyped*(n: NimNode): bool =
  ## RFC-0016 INT-76. True iff the typed node `n` (an expression, or a
  ## declared name) has the type `c_longdouble`: the C target's `long double`,
  ## which the compiler aliases to `float64`, so its `typeKind` is a float's
  ## and only the type head names it. A node with no type is not.
  ##
  ## Read off symbols only: a value's own symbol, a field's, a conversion's
  ## head, a call's callee signature. The node itself may carry no type (the
  ## isolation parser's untyped input, a node the parser builds such as a
  ## `nnkHiddenAddr`, a `case` branch's range), and `getTypeInst` on such a
  ## node stops the whole compile ("node has no type") while its `typeKind`
  ## is not reliable either (`isResolvedBoolAndOr`). A symbol always has its
  ## type.
  if n == nil: return false
  var t: NimNode
  case n.kind
  of nnkSym:
    if n.symKind notin {nskVar, nskLet, nskParam, nskConst, nskResult,
                        nskForVar, nskField, nskTemp}:
      return false
    t = n.getTypeInst
  of nnkPragmaExpr, nnkCheckedFieldExpr:
    return n.len > 0 and isLongDoubleTyped(n[0])
  of nnkDotExpr:
    return n.len == 2 and n[1].kind == nnkSym and isLongDoubleTyped(n[1])
  of nnkConv, nnkCast:
    if n.len != 2: return false
    t = n[0]
  of nnkBracketExpr, nnkDerefExpr, nnkHiddenDeref:
    # k2: fail-closed: an element, slot or dereference of a container typed
    # with c_longdouble is read as one (the node carries no type of its own)
    return n.len > 0 and containerHoldsLongDouble(n)
  of nnkCall, nnkCommand, nnkInfix, nnkPrefix:
    if n.len == 0 or n[0].kind != nnkSym or
       n[0].symKind notin {nskProc, nskFunc, nskMethod, nskConverter}:
      return false
    let sig = n[0].getTypeInst
    if sig.kind != nnkProcTy or sig.len == 0 or
       sig[0].kind != nnkFormalParams or sig[0].len == 0:
      return false
    t = sig[0][0]
  else:
    return false  # k2: n/a: probed, a literal, a statement or a type node carries no c_longdouble value; an if, case, block or statement-list expression yields one of its branches, each read here on its own node, and an element or dereference of one is read through containerHoldsLongDouble (tsymex_0016_k2_longdouble_sentinel: if/block/case/stmt-list roots, an if dereferenced, named and field containers, call roots)
  if t != nil and t.kind == nnkVarTy and t.len == 1: t = t[0]
  t != nil and isBuiltinTypeHead(t, ["c_longdouble", "clongdouble"])

proc typeSpelling*(t: NimNode): string =
  ## RFC-0005 S8d. The spelling a name-keyed type table (the parser's
  ## `intTyNames`/`fltTyNames`, the `low`/`high` fold, `"bool"`, the
  ## `byte`/`uint8` literal unwrap) may match. A stdlib type symbol (or an
  ## unresolved `nnkIdent`, see `isBuiltinTypeHead`) is its own name; any
  ## other symbol -- a user type, or a VALUE symbol (`low(someArray)`) -- is
  ## tagged `user:` so it can never equal a builtin spelling while still
  ## reading naturally in a decline message.
  case t.kind
  of nnkIdent: t.strVal
  of nnkSym: (if isStdlibTypeSym(t): t.strVal else: "user:" & t.strVal)
  else: t.repr

proc isStdlibRuneSym*(sym: NimNode): bool =
  ## RFC-0005 S8d. True iff `sym` is `std/unicode.Rune` itself. The A7
  ## intercept (a Rune is an int over int32, RFC-0016 INT-72) matched the name
  ## pair `Rune`/`RuneImpl`, so a user `type RuneImpl = int32; Rune =
  ## distinct RuneImpl` -- any int32, negatives included -- was pinned too.
  ## Shared by `classifyType` and the parser's `isRuneTyped`, so the two
  ## sites cannot disagree.
  sym.kind == nnkSym and sym.strVal == "Rune" and isStdlibTypeSym(sym)

proc nominalId*(n: NimNode): string =
  ## Canonical, symbol-unique nominal type identity for a named object type or
  ## generic instantiation. Stable across call sites (`signatureHash` of the
  ## type symbol), and distinguishes generic instantiations by their type ARGS
  ## (`Box[int]` vs `Box[string]`) — the head symbol's hash is identical, the
  ## args disambiguate. Populated onto `IRType.nominalId` at construction; NOT
  ## yet consumed anywhere (Cluster H Step A is a pure no-op — Step B wires this
  ## into `refPointeeTypeId`). NOTE: `signatureHash` on an `nnkBracketExpr` node
  ## itself is a hard compile error, hence the `.kind` dispatch.
  case n.kind
  of nnkSym: signatureHash(n)
  of nnkBracketExpr:
    var s = signatureHash(n[0])
    for i in 1 ..< n.len: s.add "|" & nominalId(n[i])
    s
  else: n.repr

proc exnRootResolvedBody*(sym, obj: NimNode): NimNode =
  ## RFC-0016 HRV-21e. `system.Exception`'s field list holds a `when`
  ## (`when defined(js): trace: string else: trace: seq[StackTraceEntry]`),
  ## which ended its inheritance chain (`inheritInfo`) and made it an
  ## uninterpreted record (`classifyObjectRecordFields`, S8bo). Its body is
  ## read instead from the type as the compiler built it (`getTypeImpl`), in
  ## which only the branch this build takes is left: every exception type
  ## then holds `parent`, `name`, `msg`, `trace` and `up` and shares one
  ## `Ref_` sort. Before, each exception type keyed its own sort (a
  ## `ref ValueError` local holding a `ref HCErr` was an ill-sorted term,
  ## `weInternalWalkerFault`), and `msg` was in no type's fields, so a read
  ## of it was a free string (a false `sxSat`). Any other object keeps its
  ## declared body (`obj`), `when` included. Nil-safe: `obj` unchanged when
  ## the resolved body is not a plain object record.
  result = obj
  ## `StackTraceEntry` (the element of `trace`, whose `frameMsg`,
  ## `procnameStr` and `filenameStr` sit under `when NimStackTraceMsgs`) is
  ## read the same way, so a new exception's `trace` has its zero (empty).
  if sym.kind != nnkSym or sym.strVal notin ["Exception", "StackTraceEntry"] or
     not isStdlibDecl(sym):
    return
  if obj.kind != nnkObjectTy or obj.len < 3 or obj[2].kind != nnkRecList:
    return
  let t = sym.getTypeImpl
  if t.kind != nnkObjectTy or t.len < 3 or t[2].kind != nnkRecList: return
  for d in t[2]:
    if d.kind != nnkIdentDefs: return
  result = t

proc inheritObjectBody(sym: NimNode): tuple[nomSym, obj: NimNode] =
  ## RFC-0005 S8bh (item 3). The `nnkObjectTy` body a type symbol names and
  ## the symbol `classifyType` keys its nominal id on: the symbol itself for
  ## `type T = object ...` / `type T = ref object ...`, the object's own
  ## symbol for `type T = ref Obj`. `(nil, nil)` for anything else (a
  ## generic, a non-object).
  if sym.kind != nnkSym: return (nil, nil)
  let impl = sym.getImpl
  if impl.kind != nnkTypeDef or impl.len < 3: return (nil, nil)
  if impl[1].kind == nnkGenericParams: return (nil, nil)
  let u = impl[2]
  if u.kind == nnkObjectTy: return (sym, exnRootResolvedBody(sym, u))
  if u.kind in {nnkRefTy, nnkPtrTy} and u.len == 1:
    if u[0].kind == nnkObjectTy: return (sym, u[0])
    if u[0].kind == nnkSym: return inheritObjectBody(u[0])
  (nil, nil)

proc isInheritableRoot(sym: NimNode): bool =
  ## RFC-0005 S8bn (item 8). `sym` names a type declared `{.inheritable.}`
  ## (a hierarchy root without `of`).
  if sym.kind != nnkSym: return false
  let impl = sym.getImpl
  if impl.kind != nnkTypeDef or impl.len < 1 or impl[0].kind != nnkPragmaExpr:
    return false
  for pr in impl[0][1]:
    if pr.kind in {nnkIdent, nnkSym} and pr.strVal == "inheritable": return true
  false

proc typeDeclChain*(sym: NimNode): seq[NimNode] =
  ## The `nnkTypeDef` of the type `sym` names, then, while that declaration
  ## is an alias (`type A = T`, `type A = G[int]`), the declaration of the
  ## type it names, and so on (at most 8 hops). The last entry declares the
  ## type's own body: its pragmas (`{.union.}`, `{.packed.}`) are the type's,
  ## which an alias's own declaration does not repeat and `getTypeImpl`
  ## skips past. Empty when `sym` is not a type symbol with a declaration.
  var s = sym
  for _ in 0 .. 8:
    if s.kind != nnkSym: break
    let d =
      try: s.getImpl
      except CatchableError: newEmptyNode()
    if d.kind != nnkTypeDef: break
    result.add d
    if d.len < 3: break
    var nx = d[2]
    if nx.kind == nnkBracketExpr and nx.len > 0: nx = nx[0]
    if nx.kind != nnkSym or nx == s: break
    s = nx

proc layoutPragmaOf*(sym: NimNode; recList: NimNode): string =
  ## RFC-0016 PRC-07 slice B. The pragma on `sym`'s declaration, or on one
  ## of its fields, that changes the object's C layout; "" for none. The
  ## names are Nim's (`packed`, `union`, `align`, `bitsize`, `importc`,
  ## `header`, `incompleteStruct`, `completeStruct`, `exportc`); the one
  ## `variant_layout` derives is `packed`, every other one declines there.
  ##
  ## RFC-0016 K2F-2. Every entry is read, and a layout pragma other than
  ## `packed` wins over it: `{.packed.}` on the type with an `align` field
  ## (or `union` beside it) is not the packed layout `variant_layout`
  ## derives. An entry of a shape `pragmaName` cannot name answers
  ## `unnamedPragma`, which `variant_layout` declines as any other name.
  const layoutPragmas = ["packed", "union", "align", "importc", "header",
                         "incompleteStruct", "completeStruct", "exportc",
                         "bitsize"]
  var found = ""
  proc note(pr: NimNode) =
    let nm = pragmaName(pr)
    let hit = if nm == unnamedPragma: nm
              elif nm in layoutPragmas: nm else: ""
    if hit.len == 0: return
    if found.len == 0 or found == "packed": found = hit
  if sym.kind == nnkSym:
    let impl = sym.getImpl
    if impl.kind == nnkTypeDef and impl.len >= 1 and
       impl[0].kind == nnkPragmaExpr and impl[0].len >= 2:
      for pr in impl[0][1]: note(pr)
    # `type T {.packed.} = object` sits on the TypeDef; `object {.packed.}`
    # on the ObjectTy's own pragma node
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkObjectTy and impl[2].len >= 1 and
       impl[2][0].kind == nnkPragma:
      for pr in impl[2][0]: note(pr)
  proc fieldPragma(n: NimNode) =
    case n.kind
    of nnkRecList, nnkRecCase, nnkRecWhen, nnkElifBranch, nnkOfBranch,
       nnkElse:
      for c in n: fieldPragma(c)
    of nnkIdentDefs:
      for i in 0 ..< n.len - 2:
        if n[i].kind == nnkPragmaExpr and n[i].len >= 2:
          for pr in n[i][1]: note(pr)
    else: discard
  # Any container kind: a body that is one `case` is a RecCase, not a RecList.
  fieldPragma(recList)
  found

proc inheritInfo*(sym: NimNode): tuple[chain, ownedNames, ownedIds: seq[string];
                                       parent: NimNode] =
  ## RFC-0005 S8bh (item 3). For a type declared `of` another (`RootObj`
  ## included): the nominal ids from the hierarchy's root down to `sym`'s
  ## type (`IRType.inheritChain`), every field of the chain with the id of
  ## the type declaring it (`ownedFieldNames`/`ownedFieldIds`), and the
  ## direct user parent's symbol (nil under `RootObj`). All empty for a type
  ## without `of`, and for a chain this cannot follow (a generic parent, a
  ## `case` object in the chain): those keep their pre-S8bh per-type keying.
  ## Reads names only -- never a field's type -- so a recursion placeholder
  ## (`namedRefPlaceholder`) can call it without recursing.
  ##
  ## RFC-0005 S8bn (item 8): one level of the chain may hold a `case` part
  ## (a case object under `RootObj`, or a type derived from one): its plain
  ## fields are owned as any level's; its discriminator and branch fields
  ## key on the root through the variant's own keys. A chain with two
  ## levels holding one keeps per-type keying.
  var cur = sym
  var levels: seq[tuple[id: string; names: seq[string]]]
  var first = true
  var caseLevels = 0
  while true:
    let (nomSym, obj) = inheritObjectBody(cur)
    if obj == nil or obj.len < 3: return
    var names: seq[string]
    if obj[2].kind == nnkRecList:
      var hasCase = false
      for d in obj[2]:
        if d.kind == nnkRecCase:
          if hasCase: return            # two axes: a multi-variant
          hasCase = true
          inc caseLevels
          if caseLevels > 1: return
          continue
        if d.kind != nnkIdentDefs: return
        for i in 0 ..< d.len - 2:
          var nn = d[i]
          if nn.kind == nnkPostfix: nn = nn[1]
          if nn.kind == nnkPragmaExpr: nn = nn[0]
          if nn.kind notin {nnkIdent, nnkSym}: return
          names.add nn.strVal
    levels.insert((nominalId(nomSym), names), 0)
    let inh = obj[1]
    if inh.kind != nnkOfInherit or inh.len != 1:
      # RFC-0005 S8bn (item 8): a `{.inheritable.}` type is a hierarchy's
      # root, as `RootObj`'s child is.
      if isInheritableRoot(nomSym) or isInheritableRoot(cur): break
      return                    # no `of`: not a hierarchy
    let par = inh[0]
    # RFC-0005 S8bn (item 8): `of RootRef` (`ref RootObj`) roots one too.
    if par.kind == nnkSym and par.strVal in ["RootObj", "RootRef"]: break
    if par.kind != nnkSym: return
    if first: result.parent = par
    first = false
    cur = par
  for lv in levels:
    result.chain.add lv.id
    for nm in lv.names:
      result.ownedNames.add nm
      result.ownedIds.add lv.id

proc withInheritInfo(t: IRType, sym: NimNode): IRType =
  ## RFC-0005 S8bh (item 3). Stamp `inheritInfo(sym)` onto the freshly built
  ## tuple `t` (placeholder or full) and return it.
  if t.kind != itTuple: return t
  let info = inheritInfo(sym)
  if info.chain.len == 0: return t
  t.inheritChain = info.chain
  t.ownedFieldNames = info.ownedNames
  t.ownedFieldIds = info.ownedIds
  t

var valueOfRoots* {.compileTime.}: Table[string, bool]
  ## RFC-0016 PRC-HEAPC (W-45b). The roots (`inheritChain[0]`) of the
  ## hierarchies whose value objects carry the hidden run-type tag in this
  ## program: those the program tests with `of` against a proper descendant
  ## of the operand's static type. Set by the entry parse before any type is
  ## classified (`gateValueOf`); empty keeps every term as it was.

proc withValueTag(t: IRType): IRType =
  ## RFC-0016 PRC-HEAPC. The value object `t` of a gated hierarchy with the
  ## hidden tag fields `@lvl1 .. @lvl<valueTagCap>` appended; `t` itself when
  ## its hierarchy is not gated. A hierarchy deeper than the cap declines by
  ## name (an unsupported type).
  if t.kind != itTuple or t.inheritChain.len == 0 or
     not valueOfRoots.getOrDefault(t.inheritChain[0]): return t
  if t.inheritChain.len - 1 > valueTagCap:
    return tUninterp("__unsupported:" & t.objectName &
      " (an inheritance hierarchy deeper than the value run-type tag covers)")
  if t.hasValueTag: return t
  let sameOffs = t.cFieldOffsets.len == t.fields.len
  for j in 1 .. valueTagCap:
    t.fields.add tInt(64, signed = true)
    t.fieldNames.add valueTagPrefix & $j
    if sameOffs: t.cFieldOffsets.add -1
  t

var witnessTypeSyms {.compileTime.}: Table[string, NimNode]
  ## RFC-0005 S8e. `IRType.typeKey` -> the symbol of the named user type it
  ## was classified from. Never cleared: an entry is a fact about a symbol,
  ## and a cached parse may emit its witness long after the classification.

proc keyedBySym*(ty: IRType, sym: NimNode): IRType =
  ## RFC-0005 S8e. Record `sym` as the symbol that names `ty` in a witness and
  ## return `ty` (freshly built by the caller, so the stamp touches no shared
  ## node). The witness emitter (`symex.emitTyAndReader`) builds its value in
  ## the CALLER's scope, where the type's spelling may be undeclared (the
  ## caller imported only the SUT proc) or bound to a different type (a user
  ## `OrderedTable` object, beside `std/tables.OrderedTable`). A symbol names
  ## its own type in any scope. A node that is not a symbol records nothing:
  ## the emitter then keeps its spelling.
  if sym.kind == nnkSym:
    let key = nominalId(sym)
    witnessTypeSyms[key] = sym
    ty.typeKey = key
  ty

proc witnessTypeSym*(ty: IRType): NimNode =
  ## RFC-0005 S8e. The symbol recorded for `ty` by `keyedBySym`, or nil.
  if ty.typeKey.len == 0: nil
  else: witnessTypeSyms.getOrDefault(ty.typeKey)

var pointeeRootsOfParse {.compileTime.}: seq[IRType]
  ## RFC-0016 HRV-114ab9a. Every type the current program parse holds that
  ## may name a placeholder pointee: each placeholder as it is built, and
  ## each cached type the parse reuses (`notePointeeRoot`). Reset at the
  ## start of every parse (`resetPointeeRoots`), so the program's
  ## `pointeeShapes` covers every placeholder its IR can carry, not only
  ## those its entry parameters reach.

proc notePointeeRoot*(t: IRType): IRType {.discardable.} =
  ## RFC-0016 HRV-114ab9a. Record `t` for the current parse; returns `t`.
  if t != nil: pointeeRootsOfParse.add t
  t

proc resetPointeeRoots*() =
  ## RFC-0016 HRV-114ab9a. Start a new parse's record.
  pointeeRootsOfParse.setLen 0

proc pointeeRoots*(): seq[IRType] =
  ## RFC-0016 HRV-114ab9a. The current parse's record.
  pointeeRootsOfParse

var hierPointees {.compileTime.}: Table[string, seq[IRType]]
  ## RFC-0016 INT-81. Every object type of an inheritance hierarchy whose
  ## run-type tag a walk tests (`of`, a down-conversion, a method dispatch),
  ## by the hierarchy's root id: the dynamic types a witness cell may need
  ## to be built as (`emitWitnessTuple` registers them with the
  ## `RefWitness`). Never cleared: an entry is a fact about a type.

proc registerHierPointee*(t: IRType) =
  ## RFC-0016 INT-81. Record the hierarchy object type `t` (a no-op for a
  ## type outside a hierarchy, or one already recorded).
  let c = hierChain(t)
  if c.len == 0: return
  for x in hierPointees.getOrDefault(c[0]):
    if hierChain(x) == c: return
  hierPointees.mgetOrPut(c[0], @[]).add t

proc hierFamily*(root: string): seq[IRType] =
  ## RFC-0016 INT-81. The types `registerHierPointee` recorded under `root`.
  hierPointees.getOrDefault(root)

type
  ClassifiedType* = object
    ty*:    IRType
    range*: tuple[hasRange: bool, lo, hi: int64]

proc unranged(ty: IRType): ClassifiedType =
  ClassifiedType(ty: ty, range: (false, 0'i64, 0'i64))

proc ranged(ty: IRType, lo, hi: int64): ClassifiedType =
  ## Issue #162: the bounds go onto the TYPE as well as into the
  ## `ClassifiedType.range` tuple. The tuple feeds `IRParam`, which only ever
  ## reaches top-level params; the type travels everywhere a type travels —
  ## into object fields, nested objects, array and seq elements — and that is
  ## the only route by which a range-typed FIELD can be constrained at all.
  ## Both are populated rather than one being removed: the param path also
  ## carries ASSERTION-derived ranges (#134), which are not type-level facts.
  ClassifiedType(ty: (if ty.kind == itInt: ty.withRange(lo, hi) else: ty),
                 range: (true, lo, hi))

proc parseRangeBracket(rangeNode: NimNode): tuple[lo, hi: int64] =
  ## Parse `range[lo .. hi]` (already known to be the right shape).
  ## `rangeNode` is the nnkBracketExpr; index 1 is the `lo .. hi` infix.
  let body = rangeNode[1]
  body.expectKind nnkInfix
  if body[0].strVal != "..":
    error("symex (Phase 2): expected `..` in range bound", body)
  result.lo = body[1].intVal
  result.hi = body[2].intVal

proc floatBound(n: NimNode): Option[tuple[v: float64, f32: bool]] =
  ## RFC-0016 INT-77. A float range bound as semcheck leaves it: a float
  ## literal (its node kind names the width), a negated one, or one under a
  ## conversion node. none for anything else (an int or char bound).
  case n.kind
  of nnkFloatLit, nnkFloat64Lit: some((n.floatVal.float64, false))
  of nnkFloat32Lit: some((n.floatVal.float64, true))
  of nnkPrefix:
    if n.len == 2 and n[0].kind in {nnkIdent, nnkSym} and n[0].strVal == "-":
      let b = floatBound(n[1])
      if b.isSome: return some((-b.get.v, b.get.f32))
    none(tuple[v: float64, f32: bool])
  of nnkHiddenStdConv, nnkConv, nnkPar, nnkStmtListExpr:
    if n.len > 0: floatBound(n[^1]) else: none(tuple[v: float64, f32: bool])
  else: none(tuple[v: float64, f32: bool])  # k2: fail-closed: none: classifyFloatRange returns none and the range is read as an integer one, which declines a float bound

proc classifyFloatRange(rangeNode: NimNode): Option[ClassifiedType] =
  ## RFC-0016 INT-77. `range[lo .. hi]` over a float: the base float type
  ## refined with the closed interval (`withFloatRange`). `parseRangeBracket`
  ## read every bound as an integer, so a float range did not compile. The
  ## width is the bounds' (`range[-1.5'f32 .. 2.5'f32]` is a float32 range);
  ## the int `range` tuple stays unset, which feeds integer machinery only.
  if rangeNode.len != 2 or rangeNode[1].kind != nnkInfix or
     rangeNode[1].len != 3:
    return none(ClassifiedType)
  let lo = floatBound(rangeNode[1][1])
  let hi = floatBound(rangeNode[1][2])
  if lo.isNone or hi.isNone: return none(ClassifiedType)
  let base = if lo.get.f32 and hi.get.f32: tFloat32() else: tFloat64()
  some(unranged(base.withFloatRange(lo.get.v, hi.get.v)))

proc rangeBaseType(bound: NimNode): IRType =
  ## Issue #162. A `range[lo .. hi]` is a SUBTYPE — of `int32` in
  ## `range[0'i32 .. 100_000'i32]`, of `int` in `range[0 .. 1000]`. Nim
  ## performs arithmetic on the subtype in its BASE type and checks overflow
  ## against the base type's window, so the base type is what the walker has
  ## to model: `mul32(100_000, 100_000)` raises `OverflowDefect` at runtime
  ## precisely because `typeof(a * b)` is `int32` and 1e10 does not fit.
  ## Classifying every range as 64-bit checked that multiply against a window
  ## where it fits, and a real reachable defect disappeared in BOTH integer
  ## modes (`isExact` too — this sits upstream of any promotion decision).
  ##
  ## The base type is recoverable from a bound literal's own NODE KIND, which
  ## semcheck stamps and which survives on both routes into this module: the
  ## instantiated formal (`getTypeInst`) and the named alias (`getImpl`).
  ## Reading the kind rather than calling `getTypeInst` on the literal matters
  ## for the alias route, where the bound comes from the type DEFINITION's AST
  ## and need not carry a type at all.
  ##
  ## Unmatched kinds — `nnkIntLit`/`nnkInt64Lit` (base `int`/`int64`) and
  ## `nnkCharLit` — keep the historical `tInt(64, signed = true)`. That is the
  ## right answer for the int family and a harmless one for `char`: Nim has no
  ## `+` on chars, so a char range carries no arithmetic obligation to get
  ## wrong.
  ##
  ## Signedness is recovered as well as width. An unsigned base is not merely
  ## a different window — it is different SEMANTICS: Nim wraps unsigned
  ## arithmetic silently instead of raising, so `a + b` over a uint8 base can
  ## be less than `a`. Modelled as signed 64-bit, that path was unreachable.
  ## See `allocateSym`'s `promoteSound` guard for the matching rule on the
  ## representation side.
  case bound.kind
  of nnkInt8Lit:   tInt(8,  signed = true)
  of nnkInt16Lit:  tInt(16, signed = true)
  of nnkInt32Lit:  tInt(32, signed = true)
  of nnkUInt8Lit:  tInt(8,  signed = false)
  of nnkUInt16Lit: tInt(16, signed = false)
  of nnkUInt32Lit: tInt(32, signed = false)
  of nnkUIntLit, nnkUInt64Lit:
                   tInt(64, signed = false)
  else:            tInt(64, signed = true)

proc enumOrdBitsNeeded(minOrd, maxOrd: int64, signed: bool): int =
  ## Issue #163 review R2. Smallest of the four widths `IRType.width` ever
  ## takes (8/16/32/64 — see `bvVar`'s width-exhaustive `case ty.width` in
  ## `runtime.nim`) whose window losslessly holds `[minOrd, maxOrd]` under
  ## the given signedness. Sizing off ordinal MAGNITUDE rather than member
  ## COUNT matters: a 3-member enum with one `= 300` ordinal needs 16 bits,
  ## not 8 — an 8-bit window would force the bound-literal construction
  ## downstream (`mkBitVec[8]`, which truncates mod 2^8 per its own doc)
  ## to silently alias 300 down to 44.
  ##
  ## Ordinal literals are read via `NimNode.intVal` (a `BiggestInt` — a
  ## 64-bit host int), so `[minOrd, maxOrd]` is always representable at
  ## width 64; this never needs to signal an unrepresentable range.
  if signed:
    if minOrd >= -128'i64 and maxOrd <= 127'i64: 8
    elif minOrd >= -32768'i64 and maxOrd <= 32767'i64: 16
    elif minOrd >= -2147483648'i64 and maxOrd <= 2147483647'i64: 32
    else: 64
  else:
    if maxOrd <= 0xFF'i64: 8
    elif maxOrd <= 0xFFFF'i64: 16
    elif maxOrd <= 0xFFFFFFFF'i64: 32
    else: 64

proc typeDefThroughAliases*(tySym: NimNode): NimNode =
  ## RFC-0016 INT-05. The `nnkTypeDef` a type symbol's alias chain ends at:
  ## `type E1 = E; E2 = E1` gives `E`'s definition for `E2`. A definition
  ## whose right side is not a bare type symbol ends the chain (an enum, an
  ## object, a `distinct`, which stays its own type). Nil when `tySym` is
  ## not a type symbol with a definition, or the chain returns on itself.
  if tySym.kind != nnkSym: return nil
  var cur = tySym
  var seen: seq[NimNode]
  while seen.len < 256:
    let impl = cur.getImpl
    if impl.kind != nnkTypeDef or impl.len < 3: return nil
    if impl[2].kind != nnkSym or impl[2] == cur or impl[2] in seen:
      return impl
    seen.add cur
    cur = impl[2]
  nil

proc enumFieldOrdinals*(enumBody: NimNode): seq[(string, int64)] =
  ## Issue #163 review round 2 (R18/R23), structural fix approved ahead of
  ## the per-finding patches: SINGLE source of truth for walking an
  ## `nnkEnumTy` body and computing each field's true ordinal. Before this,
  ## `classifyType`'s enum arm (below) and `dsl_parser.parseExpr`'s `nnkSym`
  ## arm each carried their OWN copy of this loop, kept in sync only by
  ## review discipline -- exactly the shape review finding R15 already had
  ## to fix once (the two loops disagreed on what a field's ordinal was).
  ## Routing both consumers through one function removes the divergence
  ## class outright rather than re-auditing two call sites every time this
  ## logic changes.
  ##
  ## `enumBody` is the `nnkEnumTy` node itself (`impl[2]` of the enum's
  ## `nnkTypeDef`/`nnkEnumTy` impl) -- child 0 is the empty/base-type slot,
  ## children `1 ..< len` are the fields, in declaration order.
  ##
  ## Per-field value shapes (confirmed against this exact toolchain via
  ## `scratchpad/probe_r18_enum_valueshapes.nim` and
  ## `scratchpad/probe_r18_stringonly.nim` -- not guessed):
  ##   * bare `nnkSym` (no explicit value)               -> implicit,
  ##     previous ordinal + 1 (0 for the first field).
  ##   * `nnkEnumFieldDef` with an int-literal value      -> that literal IS
  ##     the explicit ordinal (`nnkIntLit..nnkUInt64Lit`).
  ##   * `nnkEnumFieldDef` with a tuple-constructor value (R18: Nim's
  ##     `a = (1, "alpha")` form, e.g. for a custom `$`) -> `nnkTupleConstr`,
  ##     NOT an int literal, so the old int-literal-only guard silently fell
  ##     through to the implicit counter (wrong ordinal, no degrade signal).
  ##     The tuple's first element is the explicit ordinal; its second is
  ##     the display name and plays no role here.
  ##   * `nnkEnumFieldDef` with a BARE string-literal value (`a = "alpha"`,
  ##     no tuple) -> confirmed by probe: this assigns ONLY the `$`-name,
  ##     never an explicit ordinal (`ord()` of such a field is still its
  ##     positional auto-increment value) -- implicit, same as bare `nnkSym`.
  ##   * anything else (R23): Nim's own enum grammar admits no other
  ##     field-value shape. The prior parser loop's `else: continue` on an
  ##     unrecognised child advanced its OWN caller's `i` but not
  ##     `nextOrdinal`, silently desyncing it from the classifier's loop
  ##     (which had no such guard and always advanced) for every subsequent
  ##     field -- precisely the classifier/parser divergence class R15 was
  ##     written to close, just relocated to a different trigger. Since a
  ##     conforming child can never actually take this arm, "advance and
  ##     hope" and "silently keep the old ordinal" are both guesses about an
  ##     AST shape that, per Nim's own grammar, does not mean what this
  ##     proc assumes it means -- fail loudly at macro-expansion time
  ##     instead, matching this codebase's own precedent for a structurally
  ##     impossible node kind (`dsl_parser.parseExpr`'s case-arm-kind arm:
  ##     `else: error(&"...unexpected case-arm kind {arm.kind}", arm)`).
  var nextOrdinal = 0'i64
  for i in 1 ..< enumBody.len:
    let c = enumBody[i]
    if c.kind != nnkSym and c.kind != nnkEnumFieldDef:
      error("issue #163 review R23: unexpected enum-body child kind " &
            $c.kind & " (neither nnkSym nor nnkEnumFieldDef) -- Nim's own " &
            "enum grammar admits no other field shape, so enumFieldOrdinals " &
            "declines rather than risk silently desyncing from another " &
            "caller's ordinal tracking", c)
      # `error` is `{.noReturn.}` -- aborts compilation, never falls through.
    let fieldSym = if c.kind == nnkSym: c else: c[0]
    var ord = nextOrdinal
    if c.kind == nnkEnumFieldDef:
      let val = c[1]
      if val.kind in nnkIntLit..nnkUInt64Lit:
        ord = val.intVal
      elif val.kind == nnkTupleConstr and val.len >= 1 and
           val[0].kind in nnkIntLit..nnkUInt64Lit:
        ord = val[0].intVal
      # else (bare string-literal name, or any other Nim-legal literal):
      # no explicit ordinal -- `ord` already holds the implicit value.
    result.add (fieldSym.strVal, ord)
    nextOrdinal = ord + 1

proc classifyFieldType*(ty: NimNode): ClassifiedType   ## fwd decl (R9)
proc classifyType*(ty: NimNode): ClassifiedType   ## fwd decl (Cluster H Step C:
  ## `classifyObjectRecordFields` needs it for a variant discriminator's type)

proc unwrapFieldNameNode(n: NimNode): NimNode =
  ## v64 §0 clause (b) precedent (chapulin round-3), generalized: a raw
  ## `getImpl` record can carry an EXPORTED/pragma'd/quoted field name as
  ## `nnkPostfix("*", name)` / `nnkPragmaExpr(name, pragmas)` /
  ## `nnkAccQuoted(name)` instead of a bare `nnkIdent`/`nnkSym` — unwrap the
  ## known wrapper shapes so `.strVal` is safe to call on the result. A bare
  ## `.strVal` read on the wrapped node crashes macro expansion ("node lacks
  ## field: strVal"), aborting the whole file — originally fixed only for
  ## the plain-record path (below); A6 (RFC-chapulin-hardening) hit the
  ## SAME crash via a real exported case-object's discriminator/arm field
  ## names (every synthetic symex test SUT to date used unexported local
  ## types, so the variant path's three raw `.strVal` sites went
  ## unexercised against this shape until now) — extracted here so all
  ## three variant-path sites share the one fix.
  result = n
  if result.kind == nnkPragmaExpr and result.len >= 1:
    result = result[0]
  if result.kind == nnkPostfix and result.len == 2:
    result = result[1]
  if result.kind == nnkAccQuoted and result.len >= 1:
    result = result[0]

proc fieldNameStr(n: NimNode, fallbackIx: int): string =
  ## `unwrapFieldNameNode` + the same "unresolved generic param" positional
  ## fallback the plain-record path already uses (the name is never
  ## load-bearing for soundness there; an unresolved generic degrades via
  ## CR-2b's `__unsupported:` marker at allocation time regardless).
  let nameNode = unwrapFieldNameNode(n)
  if nameNode.kind in {nnkIdent, nnkSym}: nameNode.strVal
  else: "__field" & $fallbackIx

proc fieldSizeMismatchOf(recList: NimNode; names: openArray[string];
                         tys: openArray[IRType]): string =
  ## RFC-0016 0.10.0 review H6. `variant_layout.fieldSizeMismatch` & the
  ## name of the first field among `names` (typed `tys`) whose C size the
  ## layout derives (`scalarSize`) is not the compiler's (`macros.getSize`
  ## of its declared type): a `{.size: N.}` enum, a `char` range (whose size
  ## is its base's). "" when every leaf the layout sizes agrees. A field the
  ## layout does not size (0) is left to the layout, which declines it.
  var nodes: seq[(string, NimNode)]
  proc collect(n: NimNode): bool =
    ## false at a record node it does not read (the caller declines).
    case n.kind
    of nnkRecList, nnkRecCase, nnkRecWhen, nnkElse:
      for c in n:
        if not collect(c): return false
      true
    of nnkOfBranch, nnkElifBranch:
      # the branch values / the condition, then the branch's fields
      n.len == 0 or collect(n[^1])
    of nnkIdentDefs:
      for i in 0 ..< n.len - 2:
        nodes.add (fieldNameStr(n[i], i), n[^2])
      true
    of nnkEmpty, nnkNilLit, nnkCommentStmt: true
    else: false  # k2: fail-closed: false: fieldSizeMismatchOf reports a mismatch and the layout declines
  if not collect(recList): return fieldSizeMismatch & "<an unread record node>"
  for i, nm in names:
    if i >= tys.len: break
    let want = scalarSize(tys[i])
    if want == 0: continue
    for (fn, tyNode) in nodes:
      if fn != nm: continue
      let got = (if tyNode.kind == nnkEmpty: -1 else: getSize(tyNode))
      if got != want: return fieldSizeMismatch & nm
      break
  ""

proc fieldDeclineMsg(n: NimNode, note: string): string =
  ## Round-6 Bug #2 (scoped decline). Mirrors `dsl_parser.siteMsg`'s EXACT
  ## format (`<file>:<line>:<col>: {note} in \`{n.repr}\``) — duplicated
  ## rather than imported: `dsl_typebridge` is Layer 2, a dependency OF
  ## `dsl_parser` (Layer 3, which imports this module), so importing
  ## `dsl_parser` here to reuse `siteMsg` directly would create an import
  ## cycle. Captured at PARSE time, where a `NimNode` (and therefore a real
  ## source location) still exists for the DECLARED field — the eventual
  ## READ-site decline (`dsl_parser.nim`'s `nnkDotExpr` arm) renders this
  ## string VERBATIM (the same walk-time discipline `siteLoc` established for
  ## `isVariantConstructSym`'s budget-cap message), so the read decline is
  ## honest about WHERE the unsupported field was declared, not merely that
  ## some read touched it.
  let li = n.lineInfoObj
  &"{li.filename}:{li.line}:{li.column}: {note} in `" & n.repr & "`"

const maxRecursiveValueDepth* = 2
  ## RFC-0005 S8bc (item 3). How many levels of a recursive value object
  ## (`type T = object; kids: seq[T]`) below the outermost are modelled:
  ## `p.kids[i].kids[j]` is, `p.kids[i].kids[j].kids` is the depth
  ## placeholder (`seRecursiveValueDepth`).
const recursiveDepthPrefix = "__unsupported:recursive value object depth bound "
  ## RFC-0005 S8bc. The `uninterpName` prefix of the element type past the
  ## depth bound (`scopedDeclineFieldTy` keys its decline kind on it).

proc unsupportedFieldTy(fieldName: string, elemTy: IRType, n: NimNode): IRType =
  ## Round-6 Bug #2 (scoped decline, ADR/RFC fork-resolution 2026-08-15) —
  ## build the per-field UNSUPPORTED PLACEHOLDER `IRType` (see the
  ## `isUnsupportedFieldPlaceholder`/`isBackedSeqElemTy` doc block in
  ## `types.nim` for the full mechanism). Called by
  ## `classifyObjectRecordFields` in place of a real `itSeq` field type
  ## whenever `isBackedSeqElemTy` declines `elemTy`. `elemTy` (not just its
  ## `.kind`) is threaded through so `tUnsupportedFieldSeq` can still build a
  ## real, correctly-typed (if content-empty) `seq[T]` witness reader later.
  ## Round-6 N12 (message-formatting boundary): this reaches the user
  ## through `SymexResult.errors` (`declineUnsupportedFieldRead`,
  ## `dsl_parser.nim`, renders `fieldTy.seqUnsupportedFieldReason` — this
  ## string — verbatim into a `SymexErrorInfo.msg`) — route the element
  ## kind through `plainEnglishTypeKind` instead of the bare `$elemTy.kind`
  ## so internal IR vocabulary ("itTuple") does not leak into it. `.kind`
  ## (the structured `SymexErrorKind` field) is unchanged.
  tUnsupportedFieldSeq(elemTy, fieldDeclineMsg(n,
    "field `" & fieldName & "` of type seq[" & plainEnglishTypeKind(elemTy.kind) &
    "] not modeled (nested seq element type is not supported)"))

proc scopedDeclineFieldTy(rawFty: IRType, fieldNameNode: NimNode,
                          declNode: NimNode): IRType =
  ## Round-6 Bug #2. Applied to EVERY field type `classifyObjectRecordFields`
  ## derives (plain-record fields, variant plain fields, variant arm fields):
  ## if `rawFty` is a `seq[T]` with an unbacked element kind, replace it with
  ## the scoped-decline placeholder instead of the real (eagerly
  ## unallocatable) `itSeq`. Every other field type passes through
  ## unchanged. `fieldNameNode` supplies the field's own name for the decline
  ## message (falls back positionally like `fieldNameStr` does); `declNode`
  ## is the `nnkIdentDefs` group the field was declared in, for `lineInfo`.
  if rawFty.kind == itSeq and rawFty.seqElemTy.kind == itUninterp and
     rawFty.seqElemTy.uninterpName.startsWith(recursiveDepthPrefix):
    # RFC-0005 S8bc: the seq at a recursive value object's depth bound.
    tUnsupportedFieldSeq(rawFty.seqElemTy, fieldDeclineMsg(declNode,
      "field `" & fieldNameStr(fieldNameNode, 0) & "` is a recursive value " &
      "object's seq past the modelled depth (" & $maxRecursiveValueDepth &
      " levels below the outermost value)"), kind = seRecursiveValueDepth)
  elif rawFty.kind == itSeq and not isBackedSeqElemTy(rawFty.seqElemTy):
    unsupportedFieldTy(fieldNameStr(fieldNameNode, 0), rawFty.seqElemTy, declNode)
  else:
    rawFty

const unresolvedTag = low(int)  ## `tagOrdOf`'s "no ordinal" answer (W-27)

proc tagOrdOf(tagNode: NimNode;
              enumOrdinals: seq[tuple[name: string, ordinal: int]]):
              tuple[name: string, ord: int] =
  ## RFC-0005 S8z. The (name, ordinal) of one variant tag label: an enum
  ## member or an integer literal (a `range` discriminator's `of 0:`). A
  ## top-level proc taking `enumOrdinals`, not a closure over it: a nested
  ## proc capturing the per-`case` `var enumOrdinals` moved it into a
  ## closure environment the macro VM did not re-zero per `case`, so a
  ## second axis's tags doubled (a witness `case` with duplicate labels).
  let tagName =
    case tagNode.kind
    of nnkSym, nnkIdent: tagNode.strVal
    of nnkIntLit..nnkInt64Lit: ""  # unusual but legal
    else: ""  # k2: fail-closed: "": the literal's ordinal, else `unresolvedTag`
  # Resolve ordinal from enumOrdinals or, if missing, from the literal.
  var tagOrd = -1
  for eo in enumOrdinals:
    if eo.name == tagName: tagOrd = eo.ordinal; break
  # RFC-0016 W-27b: a `char` (`of 'a':`, ordinal 97) or unsigned-literal
  # label is its ordinal, as an int one is; W-27 declined both.
  if tagOrd < 0 and tagNode.kind in {nnkIntLit..nnkInt64Lit, nnkCharLit,
                                     nnkUIntLit..nnkUInt64Lit}:
    tagOrd = int(tagNode.intVal)
  if tagOrd < 0:
    # RFC-0016 W-27: a tag the walk cannot read is not a compile error: the
    # caller leaves the whole object unsupported (a named decline at run
    # time).
    tagOrd = unresolvedTag
  (tagName, tagOrd)

proc unsupportedRefKey(nameSym: NimNode): string =
  ## RFC-0016 K9c follow-up. `IRType.uninterpRefKey` of the named object
  ## `nameSym` when it is declined as `__unsupported:<name>`: the key
  ## `refPointeeTypeId` gives its recursion placeholder
  ## (`namedRefPlaceholder`: the nominal id, or the hierarchy root's under
  ## `of`), so a `ptr` to it is one sort however the type was reached.
  if nameSym.kind != nnkSym: return ""
  let info = inheritInfo(nameSym)   # a whole value, not an alias of a field
  if info.chain.len > 0: info.chain[0] else: nominalId(nameSym)

proc classifyObjectRecordFields*(nameSym: NimNode, recList: NimNode,
                                  isRefWrapped: bool = false): IRType =
  ## Cluster H Step C (ADR-0022 Round-2): shared core that builds the FULL
  ## record-field `IRType` for a named object's `nnkRecList`, keyed nominally
  ## on `nameSym`. Owns the `hasRecCase` VARIANT gate (Phase 11/14 lowering) —
  ## a `case`-having object returns `itVariant`/`itMultiVariant` exactly as
  ## before; a plain object returns `itTuple(fields, names, objectName,
  ## nominalId, nameIsRefAlias)`. Used by `classifyType`'s plain (non-ref)
  ## named-object path (`isRefWrapped = false`) AND its DIRECT named-ref/ptr
  ## path (`type Node = ref object` — `isRefWrapped = true`, since `nameSym`
  ## IS the ref alias itself: `Node(...)` construction syntax already yields a
  ## `ref Node`, so the resulting `itTuple`'s `nameIsRefAlias` flag must say
  ## so for witness rendering, `symex.nim`'s `emitTyAndReader`). NOT called
  ## for sym-indirection (`type NodeRef = ref Obj`) — that delegates to a
  ## RECURSIVE `classifyType(Obj)` call instead, where `Obj` is a genuinely
  ## separate, non-ref-aliased object name (`isRefWrapped` stays false there
  ## too, correctly). The caller wraps the result in `tRef`/`tPtr` -- a
  ## variant result too since RFC-0005 S8l (it was never wrapped under
  ## ADR-0022 sub-decision #1) — `isRefWrapped` only affects the
  ## witness-rendering flag, never the routing decision itself.
  # A genuinely ZERO-FIELD object (`type Token = object` / `type Token = ref
  # object`, no members at all) has an `nnkEmpty` body, NOT `nnkRecList` — Nim
  # omits the record-list node entirely rather than emitting an empty one.
  # Cluster H Step C surfaces this: a zero-field NAMED REF-OBJECT alias
  # (`type Token = ref object`) now reaches this shared helper via the
  # ref-wrap arm (previously only zero-field VALUE objects could reach here).
  # Treat `nnkEmpty` as "zero fields, non-variant" — the plain-record path
  # below already handles an empty `fields`/`names` seq correctly.
  if recList.kind == nnkEmpty:
    return tTuple(@[], @[], objectName =
      (if nameSym.kind in {nnkSym, nnkIdent}: nameSym.strVal else: nameSym.repr),
      nominalId = nominalId(nameSym), nameIsRefAlias = isRefWrapped).keyedBySym(nameSym)
  recList.expectKind nnkRecList
  let s = if nameSym.kind in {nnkSym, nnkIdent}: nameSym.strVal else: nameSym.repr
  # RFC-0005 S8cl (item 2). A member the walk cannot read (`when` in an object,
  # as the runtime's `RefHeader`) leaves the type unsupported: its use declines,
  # and it stopped the compile before.
  for member in recList:
    if member.kind notin {nnkIdentDefs, nnkRecCase}:
      return tUninterp("__unsupported:" & s, unsupportedRefKey(nameSym))
  # First pass: detect whether this object has any `nnkRecCase`
  # member. If it does, we build an `itVariant` (Phase 11);
  # otherwise the plain-tuple path stays.
  var hasRecCase = false
  for member in recList:
    if member.kind == nnkRecCase:
      hasRecCase = true
      break
  # RFC-0005 S8bo. A record holding a `when` (system's `Channel`, whose
  # fields depend on the build) has no one field list: it is an
  # uninterpreted type. It failed the whole compile here (an opaque
  # routine's effect summary classifies every global it names).
  for member in recList:
    if member.kind == nnkRecWhen:
      return tUninterp("__unsupported:" & s, unsupportedRefKey(nameSym))
  if hasRecCase:
    # ---- Phase 11 single-axis + Phase 14 multi-axis lowering --
    # Each `nnkRecCase` in `recList` becomes one VariantAxis.
    # Plain (non-recCase) fields are shared across all axes.
    # After the loop: 1 axis → `tVariant` (Phase 11 path);
    # 2+ axes → `mkMultiVariant` (Phase 14, ADR-0003 D1).
    var axes: seq[VariantAxis]
    var plainFieldNames: seq[string]
    var plainFieldTypes: seq[IRType]
    var unresolvedTags = false   ## RFC-0016 W-27: a tag `tagOrdOf` cannot read
    # RFC-0016 PRC-NESTVAR. A `case` part declared inside a branch of
    # another (`of ka: case j: J ...`) is an axis of its own whose guard is
    # the parent axis selecting that branch (`VariantAxis.parentTags`); the
    # axes are flattened parent-first, so a child's `parentAxis` index is
    # already assigned when the child is built. It made the type
    # unsupported before (REC-OBJ): the arm model dropped the nested part.
    proc addAxis(member: NimNode; parentAxis: int; parentTags: seq[int]) =
        # Parse one recCase into a VariantAxis. The walker reads
        # each axis independently and conjoins per-axis
        # constraints on the same `pcOut` (ADR-0003 D1).
        var discName = ""
        var discTy: IRType = nil
        var arms: seq[VariantArm]
        var nested: seq[tuple[node: NimNode, tags: seq[int]]]
        let discDef = member[0]
        discName = fieldNameStr(discDef[0], 0)
        discTy = classifyType(discDef[discDef.len - 2]).ty
        # discDef[1] is the discriminator's typedesc; its sym
        # carries the enum impl from which we read ordinal +
        # name for each tag.
        let discTypeSym = discDef[discDef.len - 2]
        # Build a name → ordinal map for the discriminator's
        # enum. The enum impl is the type-def's nnkEnumTy node.
        var enumOrdinals: seq[tuple[name: string, ordinal: int]]
        # RFC-0005 S8z: an inline anonymous `range[lo..hi]` discriminator
        # (`case d: range[0..2]`) is an `nnkBracketExpr`, not a symbol, and
        # `getImpl` on it failed the whole file's compile ("node is not a
        # symbol"). It has no enum to read; it takes the non-enum arm below,
        # exactly as a named `range` alias does.
        # RFC-0016 INT-05: an alias of the enum (`case k: E2`, `E2 = E1;
        # E1 = E`) is the enum; its definition is the enum's.
        var dImpl = newEmptyNode()
        if discTypeSym.kind == nnkSym:
          dImpl = typeDefThroughAliases(discTypeSym)
          if dImpl == nil: dImpl = discTypeSym.getImpl
        if dImpl.kind == nnkTypeDef and dImpl.len >= 3 and
           dImpl[2].kind == nnkEnumTy:
          # nnkEnumTy children: first is nnkEmpty, rest are
          # enum constants. Each is an nnkSym or nnkEnumFieldDef.
          var nextOrdinal = 0
          for i in 1 ..< dImpl[2].len:
            let c = dImpl[2][i]
            var nm = ""
            var ord = nextOrdinal
            case c.kind
            of nnkSym, nnkIdent:
              nm = c.strVal
            of nnkEnumFieldDef:
              # `kind = value` form: c[0] is name, c[1] is ordinal
              nm = c[0].strVal
              if c[1].kind in nnkIntLit..nnkInt64Lit:
                ord = int(c[1].intVal)
            else:
              error("symex Phase 11: unsupported enum constant " &
                    "shape " & $c.kind, c)
            enumOrdinals.add (nm, ord)
            nextOrdinal = ord + 1
        else:
          # Phase 14 cycle A3. Non-enum disc (e.g. `range[lo..hi]`):
          # tagOrdinals come from explicit `of N:` literals; no
          # enumOrdinals to enumerate. `else:` arms use the same
          # conjunction-of-negations the enum path uses.
          discard
        # Process arms: member[1..^1] are nnkOfBranch (or nnkElse).
        for k in 1 ..< member.len:
          let branch = member[k]
          if branch.kind notin {nnkOfBranch, nnkElse}:
            error("symex Phase 14: unsupported recCase branch kind " &
                  $branch.kind, branch)
          # nnkElse has a single child (the body); nnkOfBranch has
          # 0..^2 tag values + a body at the last child.
          let lastIx = branch.len - 1
          let body = branch[lastIx]
          # Collect this arm's plain-field group.
          var armFieldNames: seq[string]
          var armFieldTypes: seq[IRType]
          let bodyMembers = if body.kind == nnkRecList: toSeq(body.children)
                            elif body.kind == nnkIdentDefs: @[body]
                            else: @[]
          var nestedHere: seq[NimNode]
          if body.kind == nnkRecCase: nestedHere.add body
          for armMember in bodyMembers:
            if armMember.kind == nnkRecCase: nestedHere.add armMember
            if armMember.kind != nnkIdentDefs: continue
            let rawFty = classifyFieldType(armMember[armMember.len - 2]).ty  ## R9: ref field → heap ref
            let fty = scopedDeclineFieldTy(rawFty, armMember[0], armMember)  ## Bug #2
            for j in 0 ..< armMember.len - 2:
              armFieldNames.add fieldNameStr(armMember[j], j)
              armFieldTypes.add fty
          # `else:` arm — single VariantArm with isElse=true and
          # tagOrdinal=-1 sentinel. Walker computes the membership
          # constraint lazily as AND_over_non_else(disc != tagOrd).
          if branch.kind == nnkElse:
            arms.add VariantArm(
              tagOrdinal: -1, tagName: "else",
              fieldNames: armFieldNames,
              fieldTypes: armFieldTypes,
              branchIx: k,   # RFC-0005 S8f
              isElse: true)
            for nn in nestedHere: nested.add (nn, @[-1])
            continue
          # Emit one arm per tag literal listed in this branch.
          var tags: seq[tuple[name: string, ord: int]]
          for tagIx in 0 ..< lastIx:
            let tagNode = branch[tagIx]
            # RFC-0005 S8z: a range label (`of 0..1:`, `of kA..kC:`) is
            # every ordinal between its bounds -- one arm per ordinal, as if
            # each were listed. It was a compile error ("could not resolve
            # ordinal for tag ``"). `getImpl` gives it as `Infix(.., lo, hi)`
            # (`nnkRange` once semchecked).
            let bounds =
              if tagNode.kind == nnkRange and tagNode.len == 2:
                @[tagNode[0], tagNode[1]]
              elif tagNode.kind == nnkInfix and tagNode.len == 3 and
                   tagNode[0].kind in {nnkIdent, nnkSym} and
                   tagNode[0].strVal == "..":
                @[tagNode[1], tagNode[2]]
              else: @[]
            if bounds.len == 2:
              let lo = tagOrdOf(bounds[0], enumOrdinals).ord
              let hi = tagOrdOf(bounds[1], enumOrdinals).ord
              if lo == unresolvedTag or hi == unresolvedTag:
                unresolvedTags = true
              else:
                for o in lo .. hi:
                  var nm = ""
                  for eo in enumOrdinals:
                    if eo.ordinal == o: nm = eo.name; break
                  if enumOrdinals.len == 0 or nm.len > 0: tags.add (nm, o)
            else:
              let one = tagOrdOf(tagNode, enumOrdinals)
              if one.ord == unresolvedTag: unresolvedTags = true
              else: tags.add one
          for (tagName, tagOrd) in tags:
            arms.add VariantArm(
              tagOrdinal: tagOrd, tagName: tagName,
              fieldNames: armFieldNames,
              fieldTypes: armFieldTypes,
              branchIx: k)   # RFC-0005 S8f: tags of one `of` share it
          var branchOrds: seq[int]
          for (_, tagOrd) in tags: branchOrds.add tagOrd
          for nn in nestedHere: nested.add (nn, branchOrds)
        # Phase 14 cycle A2. Snapshot the disc enum's full (name,
        # ordinal) domain — walker uses ords to bound the disc
        # range when an `else:` arm is present; witness emitter
        # uses names to render `of <tagName>:` branches for
        # else-covered ordinals.
        var discTags: seq[tuple[name: string, ord: int]]
        for eo in enumOrdinals:
          discTags.add (name: eo.name, ord: eo.ordinal)
        axes.add VariantAxis(discName: discName,
                             discTy: discTy, arms: arms,
                             discTags: discTags,
                             parentAxis: parentAxis, parentTags: parentTags)
        let thisIx = axes.len - 1
        for (nn, tags) in nested: addAxis(nn, thisIx, tags)
    for member in recList:
      case member.kind
      of nnkIdentDefs:
        # Plain field group `name1, name2, ..., type, default`.
        let rawFty = classifyFieldType(member[member.len - 2]).ty  ## R9: ref field → heap ref
        let fty = scopedDeclineFieldTy(rawFty, member[0], member)  ## Bug #2
        for j in 0 ..< member.len - 2:
          plainFieldNames.add fieldNameStr(member[j], j)
          plainFieldTypes.add fty
      of nnkRecCase:
        addAxis(member, -1, @[])
      else:
        error("symex Phase 11: unsupported object member shape " &
              $member.kind, member)
    # RFC-0016 W-27: a tag label the walk cannot read leaves the object
    # unsupported (declined by name where it is used), as a `when` member does.
    if unresolvedTags:
      return tUninterp("__unsupported:" & s, unsupportedRefKey(nameSym))
    # Plain fields stay separate from arm-specific ones — the
    # walker allocates them once (shared across all arms) so
    # they survive discriminator reassignment, matching Nim's
    # runtime memory layout.
    # ADR-0003 D1 invariant: single-axis objects use itVariant;
    # multi-axis objects use itMultiVariant. The two IR kinds
    # are intentionally disjoint.
    if axes.len == 1:
      return tVariant(objectName = s,
        discName = axes[0].discName, discTy = axes[0].discTy,
        arms = axes[0].arms,
        plainFieldNames = plainFieldNames,
        plainFieldTypes = plainFieldTypes,
        discTags = axes[0].discTags,
        nominalId = nominalId(nameSym),                       # RFC-0005 S8j
        # RFC-0016 0.10.0 review H6: a field the compiler sizes otherwise
        # than the layout declines it, ahead of any pragma.
        layoutPragma = block:
          var ns = plainFieldNames & @[axes[0].discName]
          var ts = plainFieldTypes & @[axes[0].discTy]
          for arm in axes[0].arms:
            ns.add arm.fieldNames
            ts.add arm.fieldTypes
          let mis = fieldSizeMismatchOf(recList, ns, ts)
          if mis.len > 0: mis else: layoutPragmaOf(nameSym, recList)
        ).keyedBySym(nameSym)
    else:
      return mkMultiVariant(objectName = s,
        axes = axes,
        plainFieldNames = plainFieldNames,
        plainFieldTypes = plainFieldTypes,
        nominalId = nominalId(nameSym),                       # RFC-0005 S8l
        # RFC-0016 PRC-NESTVAR-f (W-71f): as the single `case`'s, over every
        # axis's discriminator and arm fields.
        layoutPragma = block:
          var ns = plainFieldNames
          var ts = plainFieldTypes
          for ax in axes:
            ns.add ax.discName
            ts.add ax.discTy
            for arm in ax.arms:
              ns.add arm.fieldNames
              ts.add arm.fieldTypes
          let mis = fieldSizeMismatchOf(recList, ns, ts)
          if mis.len > 0: mis else: layoutPragmaOf(nameSym, recList)
        ).keyedBySym(nameSym)
  # ---- Phase-4 plain-record path: only plain fields --------------
  var fields: seq[IRType]
  var names: seq[string]
  # RFC-0016 INT-90: the compiler's own layout of each field for the target
  # (`macros.getOffset` of the field symbols `getTypeImpl` holds; the
  # `getImpl` record has identifiers), -1 where it does not know it.
  var offs: seq[int]
  var compilerOffsets: Table[string, int]
  block:
    var ti =
      try: nameSym.getTypeImpl
      except CatchableError: newEmptyNode()
    if ti.kind == nnkBracketExpr and ti.len == 2:
      ti = try: ti[1].getTypeImpl
           except CatchableError: newEmptyNode()
    if ti.kind == nnkObjectTy and ti.len > 2 and ti[2].kind == nnkRecList:
      for m in ti[2]:
        if m.kind != nnkIdentDefs: continue
        for j in 0 ..< m.len - 2:
          let fs = m[j]
          if fs.kind == nnkSym and fs.symKind == nskField:
            compilerOffsets[fs.strVal] = getOffset(fs)
  for member in recList:
    member.expectKind nnkIdentDefs
    # Phase 15 R9: a ref/ptr-to-object field (e.g. recursive `next: Node`)
    # is classified as a heap REF (`tRef`/`tPtr` of a finite named
    # placeholder), NOT unwrapped to the object value — see
    # `classifyFieldType`. This breaks the self-referential compile-time
    # recursion and matches the R6 field-split heap's `Ref_T`-valued field.
    let rawFty = classifyFieldType(member[member.len - 2]).ty
    let fty = scopedDeclineFieldTy(rawFty, member[0], member)  ## Bug #2
    for j in 0 ..< member.len - 2:
      fields.add fty
      # v64 (§0 clause (b), chapulin round-3): a RAW generic `getImpl`
      # record (e.g. system's `HSlice[T, U]` reached through a slice-valued
      # expression) carries EXPORTED/pragma'd field names as
      # `nnkPostfix("*", name)` / `nnkPragmaExpr(name, pragmas)` /
      # `nnkAccQuoted(name)` — the bare `.strVal` read here crashed macro
      # expansion ("node lacks field: strVal"), aborting the whole file. See
      # `fieldNameStr`/`unwrapFieldNameNode` above (A6, RFC-chapulin-
      # hardening: the SAME fix, generalized and shared with the variant
      # path's three analogous sites).
      names.add fieldNameStr(member[j], j)
      offs.add compilerOffsets.getOrDefault(names[^1], -1)   # RFC-0016 INT-90
  # RFC-0016 INT-90: a layout pragma other than `packed` (an `importc`
  # struct, an `align` field), or a field the compiler sizes otherwise than
  # the IR, leaves the offsets unknown.
  block:
    let lp = layoutPragmaOf(nameSym, recList)
    if (lp.len > 0 and lp != "packed") or
       fieldSizeMismatchOf(recList, names, fields).len > 0:
      for o in offs.mitems: o = -1
  return tTuple(fields, names, objectName = s, nominalId = nominalId(nameSym),
                nameIsRefAlias = isRefWrapped,
                cFieldOffsets = offs).keyedBySym(nameSym)

const maxArrayIndexSpan = 4096
  ## RFC-0005 S8z. The widest index type an array is modelled over. The
  ## walker allocates one symbol per element, so an `array[int16, T]`
  ## (65536 elements) declines scoped instead of exhausting the budget.

proc arrayIndexBounds*(idx: NimNode): tuple[ok: bool, lo, hi: int64] =
  ## RFC-0005 S8z. The index range `[lo, hi]` of an array type's index node
  ## (`array[<idx>, T]`): an integer size `N` (`0 .. N-1`), a literal range
  ## `lo .. hi` (int or char bounds), a `range[lo .. hi]`, or an ordinal
  ## TYPE -- an enum, `char`/`uint8`/`int8`, a `range` alias. The
  ## walker's array is positional: Nim's index `i` is position `i - lo`.
  ## Before S8z only `N` and `lo .. hi` were read, the low bound was dropped
  ## (an `array[1..3, T]` read `a[1]` at position 1: a false `sxUnsat`), and
  ## any other index type was a macro-time `error`. `ok` is false for an
  ## index type the walker does not model, and the caller declines it
  ## scoped: one wider than `maxArrayIndexSpan`. (`bool` -- its index lowers
  ## to a Z3 Bool, which the walker's integer bounds check and element
  ## select did not take -- was in this list through RFC-0005 S8z; S8am
  ## closed it by coercing the `svBool` index to `svInt` at the two walker
  ## sites that read one, below this proc's own call sites.)
  const litKinds = {nnkCharLit} + {nnkIntLit..nnkUInt64Lit}
  var lo, hi: int64
  if idx.kind in litKinds and idx.kind != nnkCharLit:
    lo = 0; hi = idx.intVal - 1
  elif idx.kind in {nnkInfix, nnkRange} and idx.len >= 2:
    let (a, b) = if idx.kind == nnkInfix and idx.len == 3: (idx[1], idx[2])
                 else: (idx[0], idx[1])
    if idx.kind == nnkInfix and
       (idx[0].kind notin {nnkIdent, nnkSym} or idx[0].strVal != ".."):
      return (false, 0'i64, 0'i64)
    if a.kind notin litKinds or b.kind notin litKinds:
      return (false, 0'i64, 0'i64)
    lo = a.intVal; hi = b.intVal
  elif idx.kind == nnkBracketExpr and idx.len == 2 and
       isBuiltinTypeHead(idx[0], ["range"]):
    let (a, b) = parseRangeBracket(idx)
    lo = a; hi = b
  elif idx.kind == nnkSym:
    let cls = classifyType(idx)
    case cls.ty.kind
    of itInt:
      if cls.ty.hasRange:
        lo = cls.ty.rangeLo; hi = cls.ty.rangeHi
      elif cls.ty.width == 8:
        if cls.ty.signed: (lo = -128; hi = 127)
        else: (lo = 0; hi = 255)
      else:
        return (false, 0'i64, 0'i64)
    of itBool:
      # RFC-0005 S8am (S8z's remainder, item 6): `array[bool, T]` -- Nim's
      # ordinal `false`/`true`, positions 0/1. S8z's own doc comment above
      # (on this proc) listed `bool` among the index types that decline;
      # S8am closes it, now that the walker's array index lowering (below,
      # `isIndex`/`isIndexAssign`) coerces an `svBool` index to `svInt`
      # before calling `arrayIndexConds`/`arraySelect`/`arrayStore`, which
      # only ever took an int-family `SymVal`.
      lo = 0; hi = 1
    else:
      return (false, 0'i64, 0'i64)
  else:
    return (false, 0'i64, 0'i64)
  if hi < lo or hi - lo + 1 > maxArrayIndexSpan:
    return (false, 0'i64, 0'i64)
  (true, lo, hi)

proc classifyArrayBracket(arr: NimNode): ClassifiedType =
  ## RFC-0005 S8z. `array[<idx>, T]`, resolved: an `itArray` of the index
  ## type's size, or the scoped `__unsupported:` decline for an index type
  ## `arrayIndexBounds` does not model.
  # RFC-0016 K2c: an enum index is a type feature the type-class axis names.
  if arr[1].kind == nnkSym and arr[1].typeKind == ntyEnum and
     not admitTypeFeature("array/enumIndex").admitted:
    return unranged(tUninterp("__unsupported:" & arr.repr.strip))
  let b = arrayIndexBounds(arr[1])
  if not b.ok:
    return unranged(tUninterp("__unsupported:" & arr.repr.strip))
  # RFC-0005 S8am (S8z's remainder, item 5): carry the declared low bound
  # onto the TYPE (`IRType.lo`), not just this call's own `b.lo` local --
  # the witness renderer (`emitTyAndReader`) only ever sees the `IRType`,
  # never this proc's NimNode-derived bounds.
  unranged(tArray(classifyType(arr[2]).ty, int(b.hi - b.lo + 1), lo = b.lo))

proc arrayTypeImpl(n: NimNode): NimNode =
  ## RFC-0005 S8z. `n`'s type resolved to `array[<idx>, T]` (through `var`
  ## and aliases), or nil when it is not an array.
  var ty = n.getTypeImpl
  if ty.kind == nnkVarTy and ty.len == 1: ty = ty[0].getTypeImpl
  if ty.kind == nnkBracketExpr and ty.len == 3 and
     isBuiltinTypeHead(ty[0], ["array"]):
    ty
  else: nil

proc arrayIndexLow*(n: NimNode): int64 =
  ## RFC-0005 S8z. The first index of the array `n` (0 for `array[N, T]`, 1
  ## for `array[1..3, T]`, an enum's first ordinal for `array[E, T]`). Every
  ## index site subtracts it: the walker's element `k` is Nim's `lo + k`.
  let ty = arrayTypeImpl(n)
  if ty == nil: return 0
  let b = arrayIndexBounds(ty[1])
  if b.ok: b.lo else: 0

proc namedRefPlaceholder(objSym: NimNode): IRType   ## fwd decl (RFC-0005 S8ar)

const maxAliasesFollowed = 256
  ## RFC-0005 S8ct. Keeps a chain written out by hand short of the VM's call depth.
  ## Past it the type is unsupported, so the run declines.

var aliasTrail {.compileTime.}: seq[NimNode]
  ## RFC-0005 S8ct. The alias symbols `classifyType` is inside of.

var objectsInClassification {.compileTime.}: seq[string]
  ## RFC-0005 S8ar. The `nominalId`s of the named object types whose record
  ## fields `classifyType` is classifying right now, innermost last. A Nim
  ## type graph is cyclic wherever a container breaks the value nesting:
  ## `type N = ref object; kids: seq[N]` reaches `N` again through
  ## `classifyFieldType(seq[N])` -> `classifyType(N)`. R9's
  ## `namedRefPlaceholder` cut the cycle only for a DIRECT ref field
  ## (`next: N`); a ref reached through a seq/Table/HashSet/tuple/array
  ## element expanded `N` again, without end ("maximum call depth for the
  ## VM exceeded"). A named type met again while its own fields are being
  ## classified is a REFERENCE to that type, not a second expansion of it.

var borrowBaseViews* {.compileTime.}: seq[tuple[node, baseTy: NimNode]]
  ## RFC-0005 S8bc (item 2). The argument nodes of a `{.borrow.}` routine
  ## call the parser is lowering as its BASE routine right now, each with the
  ## base type it is viewed at (`parseBorrowRoutineCall`). Nim gives a
  ## borrowed routine no body: `proc len(d: DSq): int {.borrow.}` is
  ## `len(seq[int](d))`, and the base routine's arms classify their
  ## argument nodes. A macro cannot make a TYPED `seq[int](d)` node (a
  ## synthesized node has no type, and `getTypeInst` on one fails the whole
  ## compile), so the original, typed argument node is kept and classified
  ## at its base type while the rewritten call is parsed. The value side
  ## needs nothing: a conversion between a distinct and its base is a
  ## pass-through in this engine (the walker ejects an `svDistinct` where a
  ## base value is used, `ejectBase`), exactly as for a written `T(d)`.
  ## Pushed and popped by the parser around that one call; empty otherwise.

type GenericArg = tuple[name: string; ty: IRType; id, spelling: string;
                        node: NimNode]
  ## RFC-0005 S8bn (item 8). One type argument of a generic object instance:
  ## the parameter's name, the argument's classified type, and its nominal id
  ## and spelling (the instance's identity and its name in a witness).

var genericFrames {.compileTime.}: seq[seq[GenericArg]]
  ## RFC-0005 S8bn (item 8). The arguments of the generic instances being
  ## classified, innermost last: a parameter named in a body resolves in
  ## the innermost frame (`classifyType`'s first arm).
var genericInProgress {.compileTime.}: seq[string]
  ## RFC-0005 S8bn (item 8). The instance ids being classified: a field
  ## that re-enters one (`next: GNode[T]`) takes its named placeholder.

proc genericParamArg(n: NimNode): int =
  ## RFC-0005 S8bn (item 8). The innermost frame's index of the parameter
  ## `n` names, or -1.
  if genericFrames.len == 0 or n.kind notin {nnkSym, nnkIdent}: return -1
  let nm = n.strVal
  for i, a in genericFrames[^1]:
    if a.name == nm: return i
  -1

proc isOptionsDecl*(sym: NimNode): bool =
  ## RFC-0016 PRC-GEN (PRC-42). `sym` is declared in `std/options`, by its
  ## file (a user module named `options` is not).
  sym.kind == nnkSym and isStdlibDecl(sym) and
    sym.getImpl.lineInfoObj.filename.replace('\\', '/').endsWith("/options.nim")

proc isStdlibOption(head: NimNode): bool =
  ## `head` is `std/options.Option`, by symbol (a user type of the name is a
  ## user generic, not this).
  head.kind == nnkSym and head.symKind == nskType and head.strVal == "Option" and
    isOptionsDecl(head)

proc isStdlibHSlice*(head: NimNode): bool =
  ## RFC-0016 PRC-STRLIB-b (W-41b). `head` is system's `HSlice[T, U]`, by
  ## symbol: the plain object `(a: T, b: U)` a `a .. b` builds, read as a
  ## user generic object (a user type of the name is a user generic, not this).
  head.kind == nnkSym and head.symKind == nskType and head.strVal == "HSlice" and
    isStdlibDecl(head)

proc userGenericObjectImpl(head: NimNode): NimNode =
  ## RFC-0005 S8bn (item 8). The `TypeDef` of a user generic object type
  ## (`type G[T] = object ...` / `ref object ...` / `ptr object ...`), or
  ## nil. RFC-0005 S8bw (item 3): one with a `case` part too.
  if head.kind != nnkSym or head.symKind != nskType: return nil
  # RFC-0016 PRC-GEN (PRC-42). `std/options.Option` is the one stdlib
  # generic object read as a user one: its `when T is SomePointer` part is
  # chosen by `classifyGenericInstance` (`isStdlibOption`).
  let stdOpt = isStdlibOption(head)
  if isStdlibDecl(head) and not stdOpt and not isStdlibHSlice(head):
    return nil
  let impl = head.getImpl
  if impl.kind != nnkTypeDef or impl.len < 3 or
     impl[1].kind != nnkGenericParams: return nil
  var u = impl[2]
  if u.kind in {nnkRefTy, nnkPtrTy} and u.len == 1: u = u[0]
  if u.kind != nnkObjectTy or u.len < 3: return nil
  if u[2].kind == nnkRecList:
    for d in u[2]:
      if d.kind notin {nnkIdentDefs, nnkRecCase} and
         not (stdOpt and d.kind == nnkRecWhen): return nil
  impl

proc genericParamNames(impl: NimNode): seq[string] =
  for g in impl[1]:
    if g.kind in {nnkSym, nnkIdent}: result.add g.strVal
    elif g.kind == nnkIdentDefs:
      for j in 0 ..< g.len - 2: result.add g[j].strVal

proc genericArgOf(name: string; arg: NimNode): GenericArg =
  ## RFC-0005 S8bn (item 8). `arg` (a type argument as written in a typed
  ## instance, or in a body under the current frame) for the parameter
  ## `name`.
  let k = genericParamArg(arg)
  if k >= 0:
    var a = genericFrames[^1][k]
    a.name = name
    return a
  (name: name, ty: classifyType(arg).ty, id: nominalId(arg), spelling: arg.repr,
   node: arg)

proc genericInstanceId(head: NimNode; args: seq[GenericArg]): tuple[id, spelling: string] =
  var ids, sps: seq[string]
  for a in args:
    ids.add a.id
    sps.add a.spelling
  (nominalId(head) & "[" & ids.join(",") & "]",
   head.strVal & "[" & sps.join(", ") & "]")

proc classifyGenericInstance(head, impl: NimNode;
                             args: seq[GenericArg]): ClassifiedType

proc genericArgsOfInst(inst: NimNode; impl: NimNode): seq[GenericArg] =
  ## RFC-0005 S8bn (item 8). The arguments of the instance `inst`
  ## (`G[A, B]`), one per parameter of `impl`.
  let names = genericParamNames(impl)
  for i in 1 ..< inst.len:
    if i - 1 < names.len: result.add genericArgOf(names[i - 1], inst[i])

proc classifyGenericInstance(head, impl: NimNode;
                             args: seq[GenericArg]): ClassifiedType =
  ## RFC-0005 S8bn (item 8). A user generic object instance (`G[int]`):
  ## its body classified with each parameter resolved to its argument
  ## (`genericFrames`), keyed on the instance (`genericInstanceId`) and
  ## spelled as written (a witness names `G[int]`). A parent that is a
  ## generic instance (`of GBase[T]`) is classified the same way, with the
  ## arguments the derived type passes it, and joins the hierarchy as a
  ## non-generic parent does (`inheritChain`, `ownedFieldIds`): S8bh's
  ## shared address space. Before S8bn a generic object type was
  ## `feUnsupportedParamType`.
  let (id, spelling) = genericInstanceId(head, args)
  var u = impl[2]
  let wrap = if u.kind in {nnkRefTy, nnkPtrTy}: u.kind else: nnkEmpty
  if u.kind in {nnkRefTy, nnkPtrTy}: u = u[0]
  if id in genericInProgress:
    let ph = tTuple(@[], @[], objectName = spelling, nominalId = id,
                    isPlaceholder = true)
    notePointeeRoot(ph)   # RFC-0016 HRV-114ab9a
    var inst = nnkBracketExpr.newTree(head)
    for a in args: inst.add a.node
    witnessTypeSyms[id] = inst
    # HRV-114ab9a: `inst` is built here and carries no type, so a reader
    # that classifies the witness symbol (`collectPointeeShapes`) must not
    # `getTypeInst` it.
    syntheticTypes.add inst
    ph.typeKey = id
    return unranged(case wrap
      of nnkRefTy: tRef(ph)
      of nnkPtrTy: tPtr(ph)
      else: ph)
  genericInProgress.add id
  genericFrames.add args
  var fields: seq[IRType]
  var names: seq[string]
  # RFC-0005 S8bw (item 3): a generic case object is classified as a
  # non-generic one is (`classifyObjectRecordFields`), its fields' types
  # resolved in this instance's frame -- its monomorphization. It was
  # `feUnsupportedParamType` (`userGenericObjectImpl` refused a `case`).
  var variant: IRType = nil
  if u[2].kind == nnkRecList:
    for d in u[2]:
      if d.kind == nnkRecCase:
        variant = classifyObjectRecordFields(head, u[2],
                                             isRefWrapped = wrap != nnkEmpty)
        break
  if variant == nil and isStdlibOption(head):
    # `Option[T]` is `(val: T, has: bool)` for a value type. For a pointer
    # type (`ref`, `ptr`, `pointer`, `proc`) Nim stores `none` as `nil` in a
    # one-field object: not this layout, so it declines by name.
    let at = args[0].ty
    if at.kind in {itRef, itPtr}:
      # RFC-0016 PRC-42b. The one-field object `(val: T)`: `none` is the nil
      # `val`, and `options`' own bodies (`some`, `option`, `isSome`,
      # `isNone`, `get`, `==`) walk its `when T is SomePointer` branch.
      names = @["val"]
      fields = @[at]
    elif at.kind == itUninterp and at.uninterpName.startsWith("__closure"):
      discard genericFrames.pop()
      discard genericInProgress.pop()
      let a = admitStdlibBody("options.Option/pointerT", ssType,
                              absent = some(feUnsupportedParamType))
      return unranged(tUninterp("__unsupported:" & spelling &
        (if a.admitted: "" else: " [" & a.decline[1] & "]")))
    else:
      names = @["val", "has"]
      fields = @[at, tBool()]
  elif variant == nil and u[2].kind == nnkRecList:
    for d in u[2]:
      let tn = d[d.len - 2]
      let k = genericParamArg(tn)
      let fty = if k >= 0: genericFrames[^1][k].ty
                else: classifyFieldType(tn).ty
      for j in 0 ..< d.len - 2:
        names.add fieldNameStr(d[j], j)
        fields.add fty
  # The parent: a generic instance, a plain object, or a root.
  var chain: seq[string]
  var ownedNames, ownedIds: seq[string]
  var parentOk = true
  let inh = u[1]
  if inh.kind == nnkOfInherit and inh.len == 1:
    let par = inh[0]
    var parTy: IRType = nil
    if par.kind == nnkBracketExpr and par.len >= 2:
      let pimpl = userGenericObjectImpl(par[0])
      if pimpl == nil: parentOk = false
      else:
        let pargs = genericArgsOfInst(par, pimpl)
        parTy = classifyGenericInstance(par[0], pimpl, pargs).ty
    elif par.kind == nnkSym and par.strVal notin ["RootObj", "RootRef"]:
      parTy = classifyType(par).ty
    if parTy != nil:
      if parTy.kind == itRef: parTy = parTy.refPointeeTy
      elif parTy.kind == itPtr: parTy = parTy.ptrPointeeTy
      if variant != nil:
        # RFC-0005 S8bw (item 3): a generic case object below a plain
        # parent holds the parent's fields first, among its plain ones (as
        # S8bn's non-generic join does). A case part at two levels keeps
        # the decline.
        if parTy.kind != itTuple or parTy.inheritChain.len == 0 or
           variant.kind != itVariant:
          parentOk = false
        else:
          variant.vPlainFieldNames = parTy.fieldNames & variant.vPlainFieldNames
          variant.vPlainFieldTypes = parTy.fields & variant.vPlainFieldTypes
          chain = parTy.inheritChain
          ownedNames = parTy.ownedFieldNames
          ownedIds = parTy.ownedFieldIds
      elif parTy.kind == itVariant and parTy.vInheritChain.len > 0:
        # RFC-0005 S8bw (item 3): a generic object below a generic case
        # object is a variant: the parent's discriminator and branches,
        # its own fields added to the plain ones.
        variant = tVariant(objectName = spelling,
          discName = parTy.vDiscName, discTy = parTy.vDiscTy,
          arms = parTy.vArms,
          plainFieldNames = parTy.vPlainFieldNames & names,
          plainFieldTypes = parTy.vPlainFieldTypes & fields,
          discTags = parTy.vDiscTags, nominalId = id)
        chain = parTy.vInheritChain
        ownedNames = parTy.vOwnedFieldNames
        ownedIds = parTy.vOwnedFieldIds
        names = parTy.vPlainFieldNames & names
      elif parTy.kind != itTuple or parTy.inheritChain.len == 0:
        parentOk = false
      else:
        fields = parTy.fields & fields
        names = parTy.fieldNames & names
        chain = parTy.inheritChain
        ownedNames = parTy.ownedFieldNames
        ownedIds = parTy.ownedFieldIds
    if parentOk:
      chain.add id
      let own = if variant != nil and variant.kind == itVariant:
                  variant.vPlainFieldNames
                else: names
      for nm in own[min(ownedNames.len, own.len) .. ^1]:
        ownedNames.add nm
        ownedIds.add id
  discard genericFrames.pop()
  discard genericInProgress.pop()
  if not parentOk:
    return unranged(tUninterp("__unsupported:" & spelling))
  if variant != nil:
    # RFC-0005 S8bw (item 3): keyed on the instance and named as written.
    var inst = nnkBracketExpr.newTree(head)
    for a in args: inst.add a.node
    witnessTypeSyms[id] = inst
    variant.typeKey = id
    if variant.kind == itVariant:
      variant.vObjectName = spelling
      variant.vNominalId = id
      if chain.len > 0:
        variant.vInheritChain = chain
        variant.vOwnedFieldNames = ownedNames
        variant.vOwnedFieldIds = ownedIds
    else:
      variant.mvObjectName = spelling
      variant.mvNominalId = id
    return unranged(case wrap
      of nnkRefTy: tRef(variant)
      of nnkPtrTy: tPtr(variant)
      else: variant)
  var t = tTuple(fields, names, objectName = spelling, nominalId = id,
                 nameIsRefAlias = wrap != nnkEmpty)
  # The witness names the instance by its head symbol applied to the
  # arguments' own nodes (`userTypeName`), as a symbol names a plain type.
  var inst = nnkBracketExpr.newTree(head)
  for a in args: inst.add a.node
  witnessTypeSyms[id] = inst
  t.typeKey = id
  if chain.len > 0:
    t.inheritChain = chain
    t.ownedFieldNames = ownedNames
    t.ownedFieldIds = ownedIds
  unranged(case wrap
    of nnkRefTy: tRef(t)
    of nnkPtrTy: tPtr(t)
    else: t)

proc borrowViewBase(n: NimNode): NimNode =
  ## RFC-0005 S8bl (item 4). The base type node `n` is viewed at while a
  ## borrowed routine's rewrite parses (`borrowBaseViews`), or nil.
  for i in countdown(borrowBaseViews.high, 0):
    if borrowBaseViews[i].node == n: return borrowBaseViews[i].baseTy
  nil

proc viewTypeKind*(n: NimNode): NimTypeKind =
  ## RFC-0005 S8bl (item 4). `std/macros.typeKind`, through the borrow
  ## views: an argument of a borrowed routine is of its distinct's base
  ## type while the base routine's arms parse it. S8bc consulted the views
  ## in `classifyType` and `valueTypeName` only, so an arm that read
  ## `typeKind` / `getTypeInst` / `getTypeImpl` saw the distinct
  ## (`dsl_parser` reads all three through these).
  let b = borrowViewBase(n)
  if b != nil: macros.typeKind(b) else: macros.typeKind(n)

proc viewTypeInst*(n: NimNode): NimNode =
  ## RFC-0005 S8bl (item 4). `std/macros.getTypeInst`, through the borrow
  ## views (`viewTypeKind`).
  let b = borrowViewBase(n)
  if b != nil: macros.getTypeInst(b) else: macros.getTypeInst(n)

proc viewTypeImpl*(n: NimNode): NimNode =
  ## RFC-0005 S8bl (item 4). `std/macros.getTypeImpl`, through the borrow
  ## views (`viewTypeKind`).
  let b = borrowViewBase(n)
  if b != nil: macros.getTypeImpl(b) else: macros.getTypeImpl(n)
proc classifyEnumSubrange(rangeNode: NimNode): Option[ClassifiedType] =
  ## RFC-0005 S8bv. `range[a1..a2]` over an enum: the enum (`classifyType` of
  ## a bound, whose type is the enum) narrowed to the subrange's ordinals,
  ## marked `enumRange`. `rangeNode` is a typed `range[lo .. hi]`; its
  ## bounds are ordinal literals typed with the enum, on the formal's
  ## `getTypeInst` and an alias's `getTypeImpl` alike. Before S8bv the
  ## inline spelling classified as an `int` range (its witness did not
  ## compile) and the alias spelling, whose definition names the members,
  ## was unsupported.
  let body = rangeNode[1]
  if body.kind != nnkInfix or body.len != 3: return none(ClassifiedType)
  let (lo, hi) = (body[1], body[2])
  if lo.kind notin {nnkIntLit .. nnkUInt64Lit} or
     hi.kind notin {nnkIntLit .. nnkUInt64Lit} or
     lo.typeKind != ntyEnum:
    return none(ClassifiedType)
  let base = classifyType(lo).ty
  if base.kind != itInt or base.enumName.len == 0:
    return none(ClassifiedType)
  some(ClassifiedType(ty: base.withEnumRange(lo.intVal, hi.intVal),
                      range: (true, lo.intVal, hi.intVal)))

proc classifyResolvedType(resolved: NimNode): ClassifiedType   ## fwd decl (INT-05)

proc classifyType*(ty: NimNode): ClassifiedType =
  ## Map a typed-AST type node to a `ClassifiedType`.
  # RFC-0005 S8bc: an argument of a borrowed routine, viewed at its base.
  for i in countdown(borrowBaseViews.high, 0):
    if borrowBaseViews[i].node == ty:
      return classifyType(borrowBaseViews[i].baseTy)
  # RFC-0005 S8bn (item 8): a generic object's parameter, in its body, is
  # the argument of the instance being classified.
  block:
    let k = genericParamArg(ty)
    if k >= 0: return unranged(genericFrames[^1][k].ty)
  # RFC-0005 S8bn (item 8): an instance written in a generic body (`seq[T]`
  # is typed there; `GBase8[T]` is not) of a user generic object.
  if ty.kind == nnkBracketExpr and ty.len >= 2 and genericFrames.len > 0:
    let gimpl = userGenericObjectImpl(ty[0])
    if gimpl != nil:
      return classifyGenericInstance(ty[0], gimpl, genericArgsOfInst(ty, gimpl))
  # `var T` strip (lvalue parameter).
  if ty.kind == nnkVarTy and ty.len == 1:
    return classifyType(ty[0])
  # Phase 15 G3: a monomorphised `sink T` / `lent T` formal arrives as an
  # nnkCommand `[sink|lent, concreteType]` which carries NO type, so
  # `getTypeInst` below would raise "node has no type". Strip the ownership
  # wrapper on the RAW node first and classify the concrete inner type.
  if ty.kind == nnkCommand and ty.len == 2 and
     isBuiltinTypeHead(ty[0], ["sink", "lent"]):   ## RFC-0005 S8d: by symbol
    return classifyType(ty[1])
  # Phase 15 Cluster R (R1a, ADR-0010, Breadth-LOW-L4). `owned T` is an
  # ownership annotation out of scope for the ref cluster — map to the
  # `__ownership:owned` placeholder so `allocateSym` raises the classified
  # `heUnsupportedOwnership` (sxUnknown, Invariant 3) at walk time. `owned T`
  # presents as an nnkCommand `[owned, T]` on the RAW node (no type), so match it
  # before `getTypeInst`.
  if ty.kind == nnkCommand and ty.len == 2 and
     isBuiltinTypeHead(ty[0], ["owned"]):   ## RFC-0005 S8d: by symbol
    # RFC-0016 K2c: the `owned` feature row (STY-04) decides; it is `never`.
    if not admitTypeFeature("owned").admitted:
      return unranged(tUninterp("__ownership:owned"))
    return classifyType(ty[1])
  # Phase 15 G7: a `static[N]`-dimensioned array formal `array[N, T]` is
  # monomorphized (by `monomorphize`, with `N → nnkIntLit`) into a SYNTHESIZED
  # `nnkBracketExpr[Ident "array", IntLit n, T]` that carries NO type — so
  # `getTypeInst` below would raise "node has no type". Match it structurally on
  # the RAW node first (size is the literal dimension directly; the element type
  # recurses through the normal path).
  if ty.kind == nnkBracketExpr and ty.len == 3 and
     isBuiltinTypeHead(ty[0], ["array"]) and   ## RFC-0005 S8d: by symbol
     ty[1].kind in nnkIntLit..nnkInt64Lit:
    let elemCls = classifyType(ty[2])
    return unranged(tArray(elemCls.ty, int(ty[1].intVal)))
  # Phase 15 Cluster C (C2b): a proc-typed formal (`f: proc(x: T): T`) of a
  # monomorphized generic (e.g. `applyTwice[T]`) arrives as a SYNTHESIZED
  # `nnkProcTy` on the RAW node that carries NO type — `getTypeInst` below would
  # raise "node has no type". Match it structurally first and map to the
  # "__closure" placeholder (the same target as the resolved-node arm below); a
  # proc-valued PARAM is resolved at the call site as an svClosure, never read
  # back as a top-level witness (Invariant 3).
  if ty.kind == nnkProcTy:
    return unranged(tUninterp("__closure"))
  var resolved = if isSyntheticType(ty): ty else: ty.getTypeInst
  if resolved.kind == nnkVarTy and resolved.len == 1:
    resolved = resolved[0]
  classifyResolvedType(resolved)

proc classifyResolvedType(resolved: NimNode): ClassifiedType =
  ## `classifyType` past its `getTypeInst`: `resolved` is a type node as the
  ## compiler resolved it. RFC-0016 INT-05: the alias arm enters here with
  ## the symbol an alias names, since the typed node on an alias's right
  ## resolves (`getTypeInst`) back to the alias itself.
  # RFC-0016 K2c (STY-06): `c_longdouble` is Nim's spelling of the C target's
  # `long double` (x87 80-bit on x86-64, 64-bit on MSVC and some ARM). It
  # aliases `float64` for the compiler, so the alias walk below would model it
  # as an IEEE double. The type-class axis says what the walker does with a
  # float128: the row refuses it, and the type declines through the row.
  if isBuiltinTypeHead(resolved, ["c_longdouble", "clongdouble"]):
    let a = admitTypeClass(ntyFloat128, tcClassify)
    if not a.admitted:
      return unranged(tUninterp("__unsupported:c_longdouble"))
  # RFC-0005 S8bn (item 8): a user generic object instance (`G[int]`).
  if resolved.kind == nnkBracketExpr and resolved.len >= 2:
    let gimpl = userGenericObjectImpl(resolved[0])
    if gimpl != nil:
      return classifyGenericInstance(resolved[0], gimpl,
                                     genericArgsOfInst(resolved, gimpl))
  # RFC-0016 INT-106: a generic alias instance (`GTab[int]` of `type GTab[T]
  # = Table[T, int]`) is the type it names.
  if resolved.kind == nnkBracketExpr and resolved.len >= 2:
    let named = instantiateGenericAlias(resolved)
    if named != nil:
      return classifyResolvedType(named)
  # Phase 15 Z3c / G3: `sink T` / `lent T` are ownership annotations; symex is
  # by-value, so strip the wrapper and classify T. The node shape varies:
  # `sink[T]` / `lent[T]` is an nnkBracketExpr, but a GENERIC `sink T` formal
  # (Cluster G) presents as an nnkCommand `[sink|lent, T]` — handle both (there
  # is no nnkSinkTy/nnkLentTy node). After monomorphization the inner `T` is the
  # concrete type, so this recurses to the right IRType (e.g. `sink int`→itInt).
  if resolved.kind in {nnkBracketExpr, nnkCommand} and resolved.len == 2 and
     isBuiltinTypeHead(resolved[0], ["sink", "lent"]):   ## RFC-0005 S8d
    return classifyType(resolved[1])
  # ---- structural match: range[lo .. hi] ----
  if resolved.kind == nnkBracketExpr and
     resolved.len == 2 and
     isBuiltinTypeHead(resolved[0], ["range"]):   ## RFC-0005 S8d
    let fr = classifyFloatRange(resolved)   ## RFC-0016 INT-77
    if fr.isSome: return fr.get
    let sub = classifyEnumSubrange(resolved)   ## RFC-0005 S8bv
    if sub.isSome: return sub.get
    let (lo, hi) = parseRangeBracket(resolved)
    return ranged(rangeBaseType(resolved[1][1]), lo, hi)
  # ---- structural match: array[N, T] ----
  if resolved.kind == nnkBracketExpr and
     resolved.len == 3 and
     isBuiltinTypeHead(resolved[0], ["array"]):   ## RFC-0005 S8d
    # resolved[1] is the index range (typically `0..N-1` from Nim's
    # array literal sugar); we want its size. RFC-0005 S8z: any ordinal
    # index type (`arrayIndexBounds`); its low bound is read back at each
    # index site (`arrayIndexLow`). One the walker does not model declines
    # scoped (it was a macro-time `error`, failing the whole file).
    return classifyArrayBracket(resolved)
  # ---- structural match: anonymous tuples ----
  # `(int, int)` parses to nnkTupleConstr; `tuple[a, b: int]` parses
  # to nnkTupleTy after semcheck.
  if resolved.kind == nnkTupleConstr:
    var fields: seq[IRType]
    var names: seq[string]
    for child in resolved:
      fields.add classifyType(child).ty
      names.add ""
    return unranged(tTuple(fields, names))
  if resolved.kind == nnkTupleTy:
    # Each child is an nnkIdentDefs `[name1, name2, ..., type, default]`.
    var fields: seq[IRType]
    var names: seq[string]
    for id in resolved:
      let fty = classifyType(id[id.len - 2]).ty
      for j in 0 ..< id.len - 2:
        fields.add fty
        names.add id[j].strVal
    return unranged(tTuple(fields, names))
  # ---- nominal object / enum: nnkSym → getImpl yields nnkTypeDef ----
  if resolved.kind == nnkSym:
    let s = resolved.strVal
    let impl = resolved.getImpl
    # Phase 15 G4 (ADR-0008 D4). `type Foo = distinct Bar` → the typed AST's
    # `getImpl` yields `nnkTypeDef[name, genericParams, nnkDistinctTy[Bar]]`.
    # Map to `itDistinct(name = Foo, base = classify(Bar))` — a fresh
    # uninterpreted Z3 sort allocated at walk time. The base recurses, so a
    # nested `type KiloMeters = distinct Meters` classifies to an itDistinct
    # whose base is itself an itDistinct ("Meters"). Checked BEFORE the
    # object/enum/alias paths because a distinct over an object/enum base must
    # be walled off (the wall is the whole point), not unwrapped to the base.
    # RFC-0005 S8z: an array type alias (`type Arr3 = array[3, int]`) is
    # the array. It reached the text-match catch-all below and classified
    # `__unsupported:Arr3`, so a value of the alias was opaque.
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkBracketExpr and impl[2].len == 3 and
       isBuiltinTypeHead(impl[2][0], ["array"]):
      let arr = arrayTypeImpl(resolved)
      if arr != nil: return classifyArrayBracket(arr)
    # RFC-0005 S8bc: a named tuple type (`type P = tuple[x, y: int]`) is the
    # tuple. It reached the text-match catch-all below and classified
    # `__unsupported:P`, and a literal of it (`s.add((a, b))` into a
    # `seq[P]`) aborted the compile (`mkTupleLit`'s itTuple assertion). A
    # tuple is structural, so the witness spells it `tuple[x: int, ...]`,
    # the same type.
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkTupleTy:
      var fields: seq[IRType]
      var names: seq[string]
      for id in impl[2]:
        let fty = classifyType(id[id.len - 2]).ty
        for j in 0 ..< id.len - 2:
          fields.add fty
          names.add id[j].strVal
      return unranged(tTuple(fields, names))
    # RFC-0016 INT-73: an alias of an anonymous tuple (`type TE = (D,
    # int)`) is the tuple too. It classified `__unsupported:TE`, and a
    # conversion to it (`TE((D(v: k), 5))`) aborted the compile in
    # `mkTupleLit`.
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkTupleConstr:
      var fields: seq[IRType]
      var names: seq[string]
      for child in impl[2]:
        fields.add classifyType(child).ty
        names.add ""
      return unranged(tTuple(fields, names))
    # RFC-0005 S8bq: a set type alias (`type CharSet = set[char]`) is the
    # set, as an array alias is the array.
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkBracketExpr and impl[2].len == 2 and
       isBuiltinTypeHead(impl[2][0], ["set"]):
      let ety = classifyType(impl[2][1]).ty
      if bitSetDomain(ety).ok:
        return unranged(tBitSet(ety))
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkDistinctTy and impl[2].len == 1:
      # A7 (ADR-0017 Path B): `Rune` from std/unicode → svInt over int32.
      # Rune = distinct RuneImpl = distinct int32. RFC-0005 S8d: intercepted
      # by SYMBOL (`isStdlibRuneSym`); a user `Rune` falls through to the
      # ordinary distinct arm below.
      # RFC-0016 INT-72: the range is int32, Rune's native domain. It was
      # [0, 0x10FFFF], and no Rune constructor checks a code point: a caller
      # passes any int32, so a free Rune pinned to code points made
      # `r.ord > 0x10FFFF` (and `r.ord < 0`) a false `sxUnsat`.
      # Path B is ADDITIVE: the byte-faithful string model (ADR-0006 S-cluster) is untouched.
      if isStdlibRuneSym(resolved):
        return ranged(tInt(64, signed = true), int64(low(int32)),
                      int64(high(int32)))
      let baseCls = classifyType(impl[2][0])
      return unranged(tDistinct(s, baseCls.ty).keyedBySym(resolved))
    # Phase 14 cycle A3. Named-alias for `range[lo..hi]` with int
    # literal bounds — used as a variant discriminator since Nim
    # rejects plain `int` discs (low(T) must be 0). Aliases with
    # symbolic bounds (e.g. `Natural = range[0..high(int)]`) fall
    # through to the dedicated Natural/Positive handlers below.
    #
    # Issue #162: this is the SECOND route into a range — a named alias
    # resolves through `getImpl`, the inline formal through `getTypeInst` —
    # and it carried its own copy of the "every range is 64-bit signed"
    # answer, so fixing only the formal left the identical defect one `type`
    # declaration away. The literal-kind guard widens to the UNSIGNED kinds
    # at the same time: it admitted only `nnkIntLit..nnkInt64Lit`, so a
    # `type Weight = range[0'u16..60_000'u16]` param did not merely classify
    # wrongly, it fell through to the unsupported-type path and degraded the
    # whole run to `sxUnknown`.
    #
    # Issue #163 (audit finding W3): `nnkCharLit` is NOT in
    # `nnkIntLit..nnkUInt64Lit` (it sorts before `nnkIntLit` in the
    # `NimNodeKind` enum), so a char-bounded alias — `type Letter =
    # range['a'..'z']` — fell through this guard the same way the unsigned
    # kinds used to: not to a wrong classification, but off the cliff into
    # the `__unsupported:` catch-all, degrading the WHOLE run to `sxUnknown`.
    # The inline spelling (`proc f(c: range['a'..'z'])`) reaches the
    # structural arm above, which has no kind guard at all, so only the
    # alias route was broken. Admit `nnkCharLit` explicitly (as a set union
    # rather than widening the range literal, since it is not adjacent to
    # the int-literal kinds) so both spellings take the same route.
    # `rangeBaseType` already maps `nnkCharLit` to the historical 64-bit
    # signed answer deliberately — Nim has no `+` on chars, so a char range
    # carries no arithmetic obligation to get wrong — this widening only
    # stops the alias route from declining before it reaches that mapping.
    # RFC-0005 S8bv: an enum subrange alias (`type SE = range[a1..a2]`):
    # its definition names the members, so it is read off the type's typed
    # implementation, whose bounds are the enum's ordinals.
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkBracketExpr and impl[2].len == 2 and
       isBuiltinTypeHead(impl[2][0], ["range"]):
      let ti = resolved.getTypeImpl
      if ti.kind == nnkBracketExpr and ti.len == 2 and
         isBuiltinTypeHead(ti[0], ["range"]):
        let fr = classifyFloatRange(ti)   ## RFC-0016 INT-77
        if fr.isSome: return fr.get
        let sub = classifyEnumSubrange(ti)
        if sub.isSome: return sub.get
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkBracketExpr and
       impl[2].len == 2 and
       isBuiltinTypeHead(impl[2][0], ["range"]) and   ## RFC-0005 S8d
       impl[2][1].kind == nnkInfix and
       impl[2][1][1].kind in ({nnkCharLit} + {nnkIntLit..nnkUInt64Lit}) and
       impl[2][1][2].kind in ({nnkCharLit} + {nnkIntLit..nnkUInt64Lit}):
      let (lo, hi) = parseRangeBracket(impl[2])
      return ranged(rangeBaseType(impl[2][1][1]), lo, hi)
    # Enum: lift to BV[w] integer with type-derived range `[minOrd, maxOrd]`.
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind == nnkEnumTy and
       not (s == "bool" and isStdlibTypeSym(resolved)):
      # Enum lifts to BV[w]. Skip `bool` — it has an enum-shaped impl
      # but is handled below as itBool. RFC-0005 S8d: only SYSTEM's `bool`;
      # a user enum named `bool` is the enum it declares.
      #
      # Issue #163 (audit finding W7). This USED to return `unranged(...)`,
      # with the comment "don't attach hasRange to avoid promotion routing
      # unsigned readers to intVals".
      #
      # CAUTION, corrected by /code-review round 2 (finding R20). The
      # original justification said `promoteSound` "requires `p.ty.signed`
      # and closes that door on its own regardless". That was true only
      # while every enum was `signed = false`. Review finding R2 now derives
      # `signed := minOrd < 0`, so a NEGATIVE-ORDINAL enum param satisfies
      # all three of `promoteSound`'s conditions (`hasRange`, `signed`,
      # `fitsBVWindow`) and IS promoted to a Z3Int — under `isOptimised`,
      # which is the DEFAULT (`types.nim`'s SymexSettings). The door is
      # open, not closed. No wrong verdict has been found through it (the
      # promoted-Int route is exercised by ordinary signed ranged params,
      # and the same sparse-domain imprecision applies identically to the
      # BV route), but it is an untested path in the default mode: see
      # ledger row R20 in `docs/issue-0163-opaque-call-taint.handoff.md`.
      #
      # Left unranged, a plain (non-discriminator) enum param/field was an
      # unconstrained BV, so out-of-domain ordinals were model-reachable —
      # variant DISCRIMINATORS get an ordinal disjunction (see the
      # `promotedDisc`/`ordSet` construction above), plain enum values got
      # nothing. `allocateSym`'s `itInt` arm already asserts `bvRangeConds`
      # off `ty.hasRange` for every int allocation (fields, nested fields,
      # array/seq elements included) — attaching the range here is
      # sufficient; no new plumbing needed.
      #
      # `[minOrd, maxOrd]` — computed from the actual ordinals rather than
      # `0 .. (nValues - 1)` — is a sound REFINEMENT, not exact, for a
      # sparse/holed enum (explicit `= N` values): it excludes nothing legal
      # but admits ordinals that fall in the holes. Exact modelling would
      # need a discTags-style disjunction (as the variant-discriminator path
      # has) and is out of scope here.
      #
      # Issue #163 review finding R2 (three defects, one root cause — all in
      # this arm):
      #   (a) `minOrd` was never tracked; the floor was the literal `0'i64`,
      #       so a NEGATIVE-ordinal enum (`enum roLess = -1, ...`) excluded
      #       its own legal member -1 from the domain the solver enforces.
      #   (b) `bits` was sized from member COUNT (`nValues`), not from the
      #       ordinal MAGNITUDE in play. A 3-member enum with an explicit
      #       `= 300` ordinal got `bits = 8`; the literal construction that
      #       asserts that bound (`mkBitVec[8]`) truncates mod 2^8 (its own
      #       doc: `mkBitVec[8](-1'i8) # = 0xFF`), silently aliasing the
      #       declared bound to 44 and excluding every legal value 45..255.
      #   (c) The literal-kind guard (`nnkIntLit..nnkInt64Lit`) excluded
      #       unsigned-suffixed literals (`nnkUIntLit..nnkUInt64Lit`, the
      #       adjacent range in `NimNodeKind`) the same way the range-alias
      #       guard above once did — widened here to match, defensively;
      #       `getImpl` in practice always normalizes an enum field's value
      #       node to `nnkIntLit` regardless of source suffix, so this has
      #       no live repro through this arm today, but the guard should not
      #       silently disagree with the alias route's.
      #
      # Fix: track both `minOrd` and `maxOrd`; derive `signed` from whether
      # any real ordinal is negative; size `bits` from the magnitude
      # `[minOrd, maxOrd]` actually needs under that signedness (never from
      # arity). `ranged`'s own `withRange` call puts the (possibly negative)
      # bounds on the type, and `bvRangeConds` (`runtime.nim`) already
      # dispatches signed vs. unsigned comparisons off `ty.signed` — the same
      # split a `range[-5..5]`-shaped alias has used since #162, so a
      # negative-ordinal enum joins an already-proven mechanism rather than
      # opening a new one.
      # Issue #163 review round 2 (R18): this loop used to carry its own
      # copy of the ordinal-tracking logic, with an int-literal-only guard
      # that silently fell through to the implicit counter for a
      # tuple-valued field (`a = (1, "alpha")`) -- wrong ordinal, no
      # degrade. Route through `enumFieldOrdinals` (above), the single
      # source of truth both this arm and `dsl_parser.parseExpr`'s
      # `nnkSym` arm now share.
      let fields = enumFieldOrdinals(impl[2])
      var minOrd = fields[0][1]
      var maxOrd = fields[0][1]
      for (_, ord) in fields:
        if ord < minOrd: minOrd = ord
        if ord > maxOrd: maxOrd = ord
      let enumSigned = minOrd < 0
      let bits = enumOrdBitsNeeded(minOrd, maxOrd, enumSigned)
      var cls = ranged(tInt(bits, signed = enumSigned), minOrd, maxOrd)
      # Issue #163 (rev item 1): stamp the enum's own name onto the lifted
      # `itInt` so witness reconstruction (`symex.emitTyAndReader`) can emit
      # `s(readUInt8(...))` instead of a raw reader Nim will not implicitly
      # convert back into an enum-typed slot -- see `IRType.enumName`'s field
      # doc for the full mechanism this unblocks (an enum-typed OBJECT FIELD
      # could not even reach `symexFind`: the generated witness constructor
      # failed to COMPILE).
      cls.ty = cls.ty.withEnumName(s).keyedBySym(resolved)
      # RFC-0016 INT-84: a holey enum's declared ordinals. The range above
      # spans its holes, which no caller can pass (`IRType.enumOrds`).
      if int64(fields.len) <= maxOrd - minOrd:
        var ords: seq[int64]
        for (_, o) in fields: ords.add o
        ords.sort()
        cls.ty = cls.ty.withEnumOrds(ords)
      return cls
    # #136 FLIPPED (Cluster H Step C, ADR-0022): a NAMED `ref T`/`ptr T` alias
    # whose pointee is a plain (non-variant) object now classifies as
    # `itRef`/`itPtr(FULL pointee)` — true heap identity — instead of
    # unwrapping to the pointee's value shape. RFC-0005 S8l: a VARIANT pointee
    # (case fields, one axis or several) is no longer exempted. ADR-0022
    # sub-decision #1 exempted it because the field-split heap then declined
    # variant reads; ADR-0013 Slices 1-3 (single axis) and S8l (multi-axis,
    # `runtime_heap.mvAxisView`) model them, while the exemption erased the
    # `ref`: a value-modelled `VB = ref object case ...` param faulted on
    # `p != nil` (weInternalWalkerFault), had no aliasing, and declined its
    # constructor (`ctorIsRefAliasedVariant`).
    var underObj: NimNode = nil
    var refWrapNode: NimNode = nil   # non-nil (the nnkRefTy/nnkPtrTy node) iff
                                      # this alias directly wraps `ref object`/
                                      # `ptr object`.
    if impl.kind == nnkTypeDef and impl.len >= 3:
      underObj = impl[2]
      if underObj.kind in {nnkRefTy, nnkPtrTy} and underObj.len == 1:
        let inner = underObj[0]
        if inner.kind == nnkObjectTy:
          refWrapNode = underObj
          underObj = inner
        elif inner.kind == nnkSym:
          # Sym-indirection (`type NodeRef = ref Obj`) — ADR-0022 Round-2
          # CRITICAL fix. Delegate to Obj's OWN classify (dispatches
          # enum/distinct/variant/plain-object exactly as classifyType always
          # has for a named sym), then wrap a plain (non-variant) OBJECT
          # result in `itRef`/`itPtr` so `NodeRef` gets the same heap
          # treatment a direct `type Node = ref object` gets — keyed on OBJ's
          # OWN nominal id (`classifyObjectRecordFields` already stamped it,
          # via this same recursive `classifyType(inner)` call, since `Obj`'s
          # own dispatch reaches the plain-record arm with `nameSym = inner`).
          # A non-object result is returned UNCHANGED — identical to the
          # pre-H1 `return classifyType(inner)`. RFC-0005 S8l: a variant
          # (`VRef = ref VObj`) is wrapped too; it used to be returned
          # unchanged, value-modelling the ref (see the flip note below).
          # RFC-0005 S8ar: `inner` met again inside its own fields (a
          # `seq[NodeRef]` field of `Obj`) is a reference to `Obj`, keyed as
          # `classifyFieldType` keys a direct `NodeRef` field (S8l).
          if nominalId(inner) in objectsInClassification:
            let ph = namedRefPlaceholder(inner)
            return unranged(if underObj.kind == nnkPtrTy: tPtr(ph) else: tRef(ph))
          let objCls = classifyType(inner)
          if objCls.ty.kind in {itTuple, itVariant, itMultiVariant}:   # RFC-0005 S8l: + variants
            return unranged(if underObj.kind == nnkPtrTy: tPtr(objCls.ty)
                             else: tRef(objCls.ty))
          else:
            return objCls
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       underObj != nil and underObj.kind == nnkObjectTy:
      let recList = exnRootResolvedBody(resolved, underObj)[2]  # RFC-0016 HRV-21e
      # RFC-0005 S8ar: a type met again while its own fields are classified.
      # A ref/ptr type is a heap reference to itself (the R9 placeholder,
      # sharing its `Ref_` sort through `nominalId`). A VALUE object can only
      # recur through a container (`type O = object; kids: seq[O]`), so its
      # value is unbounded in depth: it declines scoped, as any type the
      # walker does not model (`__unsupported:`, `feUnsupportedParamType`),
      # and `scopedDeclineFieldTy` turns the enclosing seq field into its
      # per-field read decline.
      let oid = nominalId(resolved)
      if oid in objectsInClassification and refWrapNode != nil:
        let ph = namedRefPlaceholder(resolved)
        return unranged(if refWrapNode.kind == nnkPtrTy: tPtr(ph) else: tRef(ph))
      # RFC-0005 S8bc (item 3): a value object met again is UNROLLED, to
      # `maxRecursiveValueDepth` levels below the outermost (a seq of a tree
      # element is leaf-split now, so each level is a real seq of the next).
      # Was the placeholder at the first recurrence (S8ar), so no element
      # of the seq was ever read. Past the bound the element type is the
      # depth placeholder (`recursiveDepthPrefix`), and
      # `scopedDeclineFieldTy` turns the enclosing seq field into a
      # placeholder declining with `seRecursiveValueDepth`. Each level is
      # its own IR type (the next level's `seqElemTy` differs), so a value
      # built at one level and stored at another is conformed or declined by
      # the walker (`conformSV`).
      if objectsInClassification.count(oid) > maxRecursiveValueDepth:
        # Keyed on the type's symbol, so the witness still spells the
        # field's element type (an empty `seq[O]`, never read).
        return unranged(tUninterp(recursiveDepthPrefix &
                                  s).keyedBySym(resolved))
      objectsInClassification.add oid
      var pointee = classifyObjectRecordFields(resolved, recList,
                                               isRefWrapped = refWrapNode != nil)
      objectsInClassification.setLen(objectsInClassification.len - 1)
      if pointee.kind in {itTuple, itVariant}:
        # RFC-0005 S8bh (item 3). A type declared `of` a user type holds its
        # ancestors' fields first, as Nim lays them out: they were missing
        # (`new Derived` never zeroed an inherited field -- a false `sxSat`
        # -- and a witness could not set one). The chain and owners key the
        # sort and field heaps (`refPointeeTypeId`, `fieldHeapKey`).
        # RFC-0005 S8bn (item 8): a case object of the chain makes every type
        # at and below it a variant: the case object's own fields, or its
        # discriminator and branches with the derived type's fields added to
        # the plain ones.
        let info = inheritInfo(resolved)
        if info.chain.len > 0:
          var parTy: IRType = nil
          if info.parent != nil:
            parTy = classifyType(info.parent).ty
            if parTy.kind in {itRef, itPtr}:
              parTy = if parTy.kind == itRef: parTy.refPointeeTy
                      else: parTy.ptrPointeeTy
            parTy = withoutValueTag(parTy)   # RFC-0016 PRC-HEAPC
          if pointee.kind == itTuple and parTy != nil and
             parTy.kind == itVariant:
            var v = tVariant(objectName = pointee.objectName,
              discName = parTy.vDiscName, discTy = parTy.vDiscTy,
              arms = parTy.vArms,
              plainFieldNames = parTy.vPlainFieldNames & pointee.fieldNames,
              plainFieldTypes = parTy.vPlainFieldTypes & pointee.fields,
              discTags = parTy.vDiscTags,
              nominalId = pointee.nominalId).keyedBySym(resolved)
            pointee = v
          elif pointee.kind == itVariant and parTy != nil and
               parTy.kind == itTuple:
            pointee.vPlainFieldNames = parTy.fieldNames & pointee.vPlainFieldNames
            pointee.vPlainFieldTypes = parTy.fields & pointee.vPlainFieldTypes
          elif pointee.kind == itTuple and parTy != nil and
               parTy.kind == itTuple:
            pointee.fields = parTy.fields & pointee.fields
            pointee.fieldNames = parTy.fieldNames & pointee.fieldNames
          if pointee.kind == itTuple:
            pointee.inheritChain = info.chain
            pointee.ownedFieldNames = info.ownedNames
            pointee.ownedFieldIds = info.ownedIds
          else:
            pointee.vInheritChain = info.chain
            pointee.vOwnedFieldNames = info.ownedNames
            pointee.vOwnedFieldIds = info.ownedIds
      if refWrapNode != nil:   # RFC-0005 S8l: variants too
        return unranged(if refWrapNode.kind == nnkPtrTy: tPtr(pointee)
                         else: tRef(pointee))
      # A non-ref object (plain or variant). RFC-0016 PRC-HEAPC: a plain one
      # of a gated hierarchy carries the hidden run-type tag.
      if pointee.kind == itTuple: pointee = withValueTag(pointee)
      return unranged(pointee)
  # ---- structural match: Nim's builtin set[T] ----
  # RFC-0005 S8bq (item 2). `set[T]` over a base type with at most 2^16
  # values (`bitSetDomain`: `bool`, `char`, an enum, an 8- or 16-bit int, a
  # range) is one bit-vector. It reached the `__unsupported:` catch-all
  # below, so every set-typed parameter or value declined. Nim rejects any
  # other base type, so the fall-through is a defensive one.
  if resolved.kind == nnkBracketExpr and resolved.len == 2 and
     isBuiltinTypeHead(resolved[0], ["set"]):
    let ety = classifyType(resolved[1]).ty
    if bitSetDomain(ety).ok:
      return unranged(tBitSet(ety))
  # ---- structural match: seq[T] / Table[K, V] / HashSet[T] ----
  # RFC-0005 S8d: the container models apply only to the STDLIB head
  # (`system.seq`, `tables.Table`, `sets.HashSet`, ...). A user generic of the
  # same name -- `type Table[K, V] = array[3, V]` -- is a user generic
  # instance like any other and reaches the `__unsupported:` catch-all below
  # (a recorded `feUnsupportedParamType`), never the hash-table model.
  if resolved.kind == nnkBracketExpr and
     isBuiltinTypeHead(resolved[0],
                       ["seq", "Table", "OrderedTable", "CountTable",
                        "HashSet", "OrderedSet", "Atomic", "openArray",
                        "Deque", "varargs"]):
    let head = resolved[0].strVal
    case head
    of "seq", "openArray", "varargs":
      # RFC-0005 S8bu: an `openArray[T]` is a view of a seq, an array or a
      # `toOpenArray` slice; the walk holds it as the `seq[T]` the view
      # reads (the call site builds it, `openArrayView` in the parser).
      # RFC-0016 HRV-81c: a `varargs[T]` is passed as an `openArray[T]`
      # (the call builds the array of its arguments, or passes a seq or
      # an array whole). `varargs[T, conv]`'s conversion is applied at the
      # call site by sem (each element is `conv(arg)` in the typed tree), so
      # the formal holds `T`s: the head's third operand is not read.
      if head == "varargs" and resolved.len == 3:
        return unranged(tSeq(classifyType(resolved[1]).ty))
      if resolved.len != 2:
        error("symex (Phase 5): seq type must be `seq[T]`", resolved)
      let elem = classifyType(resolved[1]).ty
      return unranged(tSeq(elem))
    of "Table":
      if resolved.len != 3:
        error("symex (Phase 5): Table type must be `Table[K, V]`", resolved)
      let kty = classifyType(resolved[1]).ty
      let vty = classifyType(resolved[2]).ty
      return unranged(tTable(kty, vty))
    of "Deque":
      # RFC-0016 PRC-42c. The elements front to back, as a seq holds them.
      if resolved.len != 2:
        error("symex (PRC-42c): Deque type must be `Deque[T]`", resolved)
      return unranged(tDeque(classifyType(resolved[1]).ty))
    of "OrderedTable":
      # RFC-0016 PRC-42b. The same map as `Table`; insertion order (the
      # iteration order, `$`, `==`) is not modelled.
      if resolved.len != 3:
        error("symex (PRC-42b): OrderedTable type must be `OrderedTable[K, V]`",
              resolved)
      return unranged(tTable(classifyType(resolved[1]).ty,
                             classifyType(resolved[2]).ty, tfOrdered))
    of "OrderedSet":
      # RFC-0016 114ac''. The ordered map of its elements to `true`
      # (`tOrderedSet`): its insertion order is the OrderedTable's.
      if resolved.len != 2:
        error("symex (114ac''): OrderedSet type must be `OrderedSet[T]`",
              resolved)
      return unranged(tOrderedSet(classifyType(resolved[1]).ty))
    of "CountTable":
      # RFC-0016 PRC-42b. `Table[K, int]` whose absent key reads 0.
      if resolved.len != 2:
        error("symex (PRC-42b): CountTable type must be `CountTable[K]`",
              resolved)
      return unranged(tTable(classifyType(resolved[1]).ty,
                             tInt(64, signed = true), tfCount))
    of "HashSet":
      if resolved.len != 2:
        error("symex (Phase 5): HashSet type must be `HashSet[T]`", resolved)
      let ety = classifyType(resolved[1]).ty
      # RFC-0016 HRV-81e: a record element is backed only once a probe in
      # the caller's scope has shown its `==` and `hash` are the stdlib's
      # (`symexSetEqProbe`); until then it is noted for one (`setEqProbes`)
      # and declines.
      # RFC-0016 HRV-81i: a ref element likewise, once the probe has shown
      # its `==` is system's (identity) and its `hash` reads the address
      # alone (`refAddrHashOk`).
      let isRef = ety.kind == itRef and ety.refPointeeTy != nil
      if isSetRecordShapeTy(ety) or isRef:
        let k = setEqKey(resolved[1])
        if setEqVerdicts.getOrDefault(k, false):
          let e = IRType()
          e[] = ety[]
          if e.kind == itDistinct: e.distinctStdEq = true   # HRV-81f
          elif e.kind == itRef: e.refAddrHash = true        # HRV-81i
          else: e.recStdEq = true
          return unranged(tSet(e))
        if k notin setEqVerdicts:
          var known = false
          for u in setEqUnprobed:
            if setEqKey(u) == k: known = true
          if not known:
            setEqUnprobed.add resolved[1]
            if isRef: setEqRefKeys.add k
      return unranged(tSet(ety))
    of "Atomic":
      # Phase 15 Cluster R (R1a, ADR-0010, Breadth-LOW-L4). `Atomic[T]`
      # (`std/atomics`) is out of scope for the ref cluster — map to an
      # `__ownership:*` placeholder so `allocateSym` raises the classified
      # `heUnsupportedOwnership` (sxUnknown, Invariant 3) at walk time rather
      # than a compile error. RFC-0005 S8d: the `WeakRef` spelling this arm
      # also matched is removed -- Nim's lib has no `WeakRef` type, so under
      # the by-symbol rule it could only ever match a USER type of that name
      # (a name-only model, as S8c's `replaceAll`/`bytes`). A user `WeakRef`
      # is a user generic: the `__unsupported:` catch-all below.
      # RFC-0016 K2c: the `atomic` feature row (STY-04) decides; it is `never`.
      if not admitTypeFeature("atomic").admitted:
        return unranged(tUninterp("__ownership:" & head))
      return unranged(tUninterp("__unsupported:" & head))
    else: discard
  # Phase 15 Cluster R (R1a, ADR-0010). Inline `ref T` / `ptr T` — classify to
  # `tRef`/`tPtr` of the pointee (REPLACING the pre-R unwrap-to-pointee
  # behaviour, reconciliation §A:128). The walker STUBS these via
  # `allocateSym(itRef/itPtr)` → `heUnresolvedRef` (sxUnknown) until R1+ land the
  # logical-heap semantics.
  # RFC-0016 INT-83: Nim's untyped `pointer` is an address of its own sort
  # (`pointerPointeeTy`), related to every typed one by the casts.
  if isBuiltinTypeHead(resolved, ["pointer"]):
    return unranged(tPtr(pointerPointeeTy()))
  if resolved.kind == nnkRefTy and resolved.len == 1:
    return unranged(tRef(classifyType(resolved[0]).ty))
  if resolved.kind == nnkPtrTy and resolved.len == 1:
    return unranged(tPtr(classifyType(resolved[0]).ty))
  # Phase 15 Cluster C (C2a): a proc/closure type (`proc(...): T`) — a closure
  # as a top-level SUT param/result type is UNSUPPORTED (Invariant 3). Map it to
  # an `itUninterp` placeholder with the recognisable "__closure" marker name;
  # `emitTyAndReader` renders a proc placeholder + `{.warning.}` for it rather
  # than crashing (closures are constructed in-body — C2a — but never
  # reconstructed as a top-level witness).
  if resolved.kind == nnkProcTy:
    return unranged(tUninterp("__closure"))
  # ---- otherwise: text match on the resolved type name ----
  let s = resolved.repr.strip
  # RFC-0005 S8d: the spellings below are the BUILTIN types. A user type of
  # the same name -- `type Natural = int` (no lower bound), `type int8 = int`
  # (64 bits), `type string = seq[char]` -- is not one of them, and a user
  # alias or generic instance has no structural arm above, so it takes the
  # catch-all's recorded `feUnsupportedParamType`, exactly as a user alias
  # of any other name always has. `typeSpelling` tags a non-stdlib symbol
  # `user:`, which no arm matches.
  case (if resolved.kind in {nnkIdent, nnkSym}: typeSpelling(resolved) else: s)
  of "bool":     unranged(tBool())
  of "string":   unranged(tString())
  of "cstring":  unranged(tCString())   ## RFC-0016 INT-87: held by value
  of "char":     unranged(tInt(8,  signed = false, isChar = true))  ## Phase 15
                                                     ## Z3c: char = uint8;
                                                     ## RFC-0005 S8am: `isChar`
                                                     ## distinguishes it from
                                                     ## `byte`/`uint8` at
                                                     ## witness-render time.
  of "byte":     unranged(tInt(8,  signed = false))  ## Phase 15 S7a: byte = uint8
                                                     ## (bytes(s) element type)
  of "float", "float64": unranged(tFloat64())        ## Phase 15 F1
  of "float32":  unranged(tFloat32())                ## Phase 15 F1
  of "int":      unranged(tInt(64, signed = true))
  of "int8":     unranged(tInt(8,  signed = true))
  of "int16":    unranged(tInt(16, signed = true))
  of "int32":    unranged(tInt(32, signed = true))
  of "int64":    unranged(tInt(64, signed = true))
  of "uint":     unranged(tInt(64, signed = false))
  of "uint8":    unranged(tInt(8,  signed = false))
  of "uint16":   unranged(tInt(16, signed = false))
  of "uint32":   unranged(tInt(32, signed = false))
  of "uint64":   unranged(tInt(64, signed = false))
  of "Natural":  ranged(tInt(64, signed = true), 0'i64, high(int64))
  of "Positive": ranged(tInt(64, signed = true), 1'i64, high(int64))
  else:
    # RFC-0005 S8bl (item 4). A plain alias -- `type Hash* = int`
    # (std/hashes), `type IntSeq = seq[int]`, a user `Natural = int` -- IS
    # the type it names: Nim gives the two one identity. It reached this
    # catch-all and declined (`feUnsupportedParamType`), so a `Hash` local
    # held a placeholder and every value of a user alias was opaque. The
    # aliased type node is classified, by its own symbol (S8d's rule: a
    # user `Natural = int` is a plain `int`, not `system.Natural`).
    if resolved.kind == nnkSym:
      let aliasImpl = resolved.getImpl
      # RFC-0016 PRC-13: a named proc type (`type Cl = proc (x: int): int`)
      # is the proc type it names: the same `__closure` placeholder as the
      # spelled-out one, so a value of it takes the routine-or-closure-or-nil
      # model.
      if aliasImpl.kind == nnkTypeDef and aliasImpl.len >= 3 and
         aliasImpl[2].kind == nnkProcTy:
        return unranged(tUninterp("__closure"))
      if aliasImpl.kind == nnkTypeDef and aliasImpl.len >= 3 and
         aliasImpl[2].kind in {nnkSym, nnkBracketExpr} and
         aliasImpl[2] != resolved and resolved notin aliasTrail and
         aliasTrail.len < maxAliasesFollowed:
        # RFC-0005 S8ct: the typed node on an alias's right can name the alias.
        # With `Lock = SysLock; SysLock = SysLockObj`, and any alias of an
        # object (`type A = O`, S8cq; `B = A; A = O`), `getTypeInst` of the
        # symbol on the right is the alias being classified (or one on the
        # trail), so classifying it through `classifyType` came back to where
        # it began. RFC-0016 INT-05: that symbol is classified as it stands
        # (`classifyResolvedType`, no `getTypeInst`), so the chain is followed
        # by its definitions to the type it ends at; before, the arm declined
        # (`feUnsupportedParamType`) every alias of an object. A symbol
        # already on the trail is a real cycle, and the catch-all declines it.
        let rhs = aliasImpl[2]
        var direct = false
        if rhs.kind == nnkSym:
          let back = rhs.getTypeInst
          direct = back.kind == nnkSym and (back == resolved or back in aliasTrail)
        aliasTrail.add resolved
        result = if direct: classifyResolvedType(rhs) else: classifyType(rhs)
        discard aliasTrail.pop()
        return
    # RFC-chapulin-hardening CR-2b (Cluster 2 — Crash-totality, round-2
    # Option 2). This text-match catch-all used to `error()` at MACRO-
    # EXPANSION time, aborting compilation of the whole test file before any
    # proc body was walkable — strictly worse than `sxUnknown`, and unlike
    # CR-2a's expression-position catch-all there is no `ctx`/`preamble` to
    # taint here (`classifyType` takes neither), so no sound dummy value is
    # possible. Instead, map to an `itUninterp` placeholder carrying the
    # recognisable `"__unsupported:" & s` marker name, mirroring the
    # `WeakRef`/`Atomic` -> `__ownership:*` precedent above (~404-410) and
    # the `nnkProcTy` -> `__closure` precedent (~427-428). `allocateSym`'s
    # `itUninterp` arm special-cases this prefix and raises the classified
    # `SymexClassifiedDegradeError` (kind `feUnsupportedParamType`) at
    # PARAMETER-ALLOCATION time — before the body is walked — so the whole
    # run degrades to `sxUnknown` rather than crashing or aborting the build.
    # RFC-0016 K4c (W-47): a stdlib generic object is declined by its row in
    # the stdlib-body axis, and the decline names the cell.
    var marker = s
    if resolved.kind == nnkBracketExpr and resolved.len > 0 and
       resolved[0].kind == nnkSym and isStdlibTypeSym(resolved[0]):
      let a = admitStdlibBody(moduleStemOf(resolved[0]) & "." &
                              resolved[0].strVal, ssType,
                              absent = some(feUnsupportedParamType))
      if not a.admitted: marker = s & " [" & a.decline[1] & "]"
    unranged(tUninterp("__unsupported:" & marker))

proc namedRefPlaceholder(objSym: NimNode): IRType =
  ## Phase 15 R9 (ADR-0010). Build the `tRef`/`tPtr` POINTEE for a ref/ptr-typed
  ## OBJECT FIELD (e.g. the recursive `next: Node` of a linked list). The pointee
  ## is an EMPTY-fielded named `itTuple` placeholder carrying ONLY the object's
  ## name — NOT the object's full field structure. This is deliberate: a
  ## self-referential type (`Node` whose `next: Node`) would make the IR cyclic,
  ## and `$`/`==` over `IRType` recurse STRUCTURALLY into every field — a cyclic
  ## IR would infinite-loop both at compile time (this classifier) and at runtime
  ## (`refPointeeTypeId` = `$pointee`). The walker never needs the pointee's
  ## fields for a ref-typed field: the `Ref_<name>` SORT keys on this stable name
  ## (`refPointeeTypeId`), the field VALUE sort comes from `dElemTy` (the field's
  ## own type, resolved from the TYPED AST at the access site), and the field
  ## type at a deeper `.field` comes from `classifyType(wholeDotExpr)` (again the
  ## typed AST), so an empty-fielded named placeholder is sufficient and FINITE.
  let nm = if objSym.kind in {nnkSym, nnkIdent}: objSym.strVal else: objSym.repr
  tTuple(@[], @[], objectName = nm, nominalId = nominalId(objSym),
         isPlaceholder = true).keyedBySym(objSym).withInheritInfo(objSym).
    notePointeeRoot   # RFC-0016 HRV-114ab9a

proc isObjectTypeSym(sym: NimNode): bool =
  ## CR-19: Returns true iff `sym` (a nnkSym/nnkIdent) refers to a user-defined
  ## OBJECT type (nnkTypeDef over nnkObjectTy). Primitive built-in types (`int`,
  ## `float`, `bool`, etc.) have `getImpl` returning nnkEmpty or a non-TypeDef
  ## node, so they return false. This guards the placeholder arm in
  ## `classifyFieldType` — only object pointees should use the named placeholder
  ## (to break self-referential cycles); primitive pointees (`ref int`, `ref float`)
  ## should fall through to `classifyType(ty)` which produces `tRef(tInt(64,true))`
  ## etc. via the inline-nnkRefTy arm at lines 411-414 — the same IR as the
  ## deref site's `dElemTy`, keeping the Z3 sort names byte-identical.
  if sym.kind notin {nnkSym, nnkIdent}: return false
  let impl = try: sym.getImpl except: return false
  if impl.kind != nnkTypeDef or impl.len < 3: return false
  impl[2].kind == nnkObjectTy

proc classifyFieldType*(ty: NimNode): ClassifiedType =
  ## Phase 15 R9 (ADR-0010). Classify an OBJECT FIELD's type. A field whose type
  ## is a `ref`/`ptr` to an object (named `type N = ref object` OR an inline
  ## `ref Obj`) is classified as `tRef`/`tPtr` of a finite NAMED PLACEHOLDER
  ## (`namedRefPlaceholder`) rather than UNWRAPPED to the object value. This is
  ## the R9 ref-typed-field extension: a ref-typed field is a ref (a heap address
  ## modelled as `Ref_<name>`), stored/loaded through the R6 field-split heap as
  ## a `Ref_T` value — and crucially it BREAKS the compile-time infinite recursion
  ## a self-referential field (`next: Node`) would otherwise cause in
  ## `classifyType`'s named-`ref object` unwrap. Non-ref/ptr fields delegate to
  ## the ordinary `classifyType` (a plain value field is modelled by value, as
  ## before — no behaviour change for Phase-4 record fields).
  ##
  ## CR-19: for `ref PRIMITIVE` fields (e.g. `p: ref int`), the pointee sym was
  ## previously matched by the `inner.kind in {nnkSym, nnkIdent}` guard and
  ## received the named-tuple placeholder — producing sort `Ref_int__` — while
  ## the deref site's `dElemTy` produced `tInt(64,true)` → sort `Ref_i64_s`,
  ## causing a Z3SortMismatchError → sxUnknown. Fix: gate the placeholder on
  ## `isObjectTypeSym` — only actual object types get the placeholder; primitives
  ## fall through to `classifyType(ty)` which produces `tRef(tInt(64,true))` etc.
  # A NAMED ref/ptr object type, reached either as the field-type node directly
  # (`next: Node`) OR as the resolved TYPE of a derived ref-valued expression
  # (`getTypeInst` of `n.next` yields the `Node` sym). In both cases the sym's
  # `getImpl` is `nnkTypeDef[name, _, nnkRefTy|nnkPtrTy]`.
  var nameSym: NimNode = nil
  if ty.kind == nnkSym:
    nameSym = ty
  else:
    let inst = ty.getTypeInst
    if inst.kind == nnkSym:
      nameSym = inst
  if nameSym != nil:
    let impl = nameSym.getImpl
    if impl.kind == nnkTypeDef and impl.len >= 3 and
       impl[2].kind in {nnkRefTy, nnkPtrTy} and impl[2].len == 1:
      let inner = impl[2][0]
      # Only OBJECT pointees route to the heap-ref model here; a `ref int`-style
      # named alias still has a primitive pointee and the existing `classifyType`
      # ref arms (R1a) handle it. We detect the object case structurally.
      # CR-19: `inner.kind in {nnkSym, nnkIdent}` previously matched primitive
      # syms too (e.g. `int`). Now gate on `isObjectTypeSym` to match only real
      # object types and let primitive pointees fall to `classifyType(ty)`.
      if inner.kind == nnkObjectTy or isObjectTypeSym(inner):
        # RFC-0005 S8l: a sym-indirection alias (`NodeRef = ref Obj`) keys
        # the placeholder on `Obj`, as `classifyType` keys the pointee of a
        # `NodeRef` param (`tRef(classifyType(Obj))`). Keyed on the alias,
        # a `NodeRef` field and every other `NodeRef` position named two
        # `Ref_` sorts for one Nim type -- a Z3 sort error on the first
        # cross-use (`h.p != nil and h.p.x == 5`), for a plain object as for
        # the case object S8l now heap-models.
        let placeholder = namedRefPlaceholder(
          if inner.kind == nnkSym: inner else: nameSym)
        return if impl[2].kind == nnkRefTy: unranged(tRef(placeholder))
               else: unranged(tPtr(placeholder))
  # An INLINE `ref Obj` / `ptr Obj` field (the type node is itself nnkRefTy/PtrTy
  # over an object sym).
  # CR-19: gate inner-sym case on `isObjectTypeSym` (not just `nnkSym/nnkIdent`)
  # so inline `ref int` / `ref float` etc. fall through to `classifyType(ty)`.
  let resolved = ty.getTypeInst
  if resolved.kind in {nnkRefTy, nnkPtrTy} and resolved.len == 1:
    let inner = resolved[0]
    if inner.kind == nnkObjectTy or isObjectTypeSym(inner):
      let nm = if inner.kind in {nnkSym, nnkIdent}: inner.strVal else: ""
      let placeholder = tTuple(@[], @[], objectName = nm,
                               nominalId = (if inner.kind in {nnkSym, nnkIdent}: nominalId(inner) else: ""),
                               isPlaceholder = true).keyedBySym(inner).withInheritInfo(inner).
        notePointeeRoot   # RFC-0016 HRV-114ab9a
      return if resolved.kind == nnkRefTy: unranged(tRef(placeholder))
             else: unranged(tPtr(placeholder))
  classifyType(ty)

