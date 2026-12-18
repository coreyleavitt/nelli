## nelli/concolic — the opt-in concolic-assist door.
##
## RFC-z3-optional. `import nelli` is Z3-free; concolic fuzzing needs the
## symbolic-execution walker, so it lives behind this extra import. That is
## the whole seam: **this module is the only place in the fuzz stack that
## imports `./symex`** (and therefore `z3`), and the only producer of a
## non-nil `ConcolicAssist.bridge`.
##
## Why a macro and not a proc: the walker's ONLY ingestion door is a typed
## proc SYMBOL (`fn: typed` -> `getImpl` -> `parseProc` -> `walk`,
## `symex.nim:461`/`:1627`), and `concolicFlip` is itself a macro that
## splices a `SymexProgram` IR literal into its caller. A runtime proc value
## carries none of that. So the assist is built at the CALL SITE, at
## compile time, from the captured strategy/property expressions — exactly
## the contract `fuzz(...)` (fuzzmacro.nim) already uses for worker
## re-entry, moved to the module the caller opts into.
##
## **Import direction, stated so it is not rediscovered:** `concolic ->
## fuzzmacro` (for the shared `propFormalParams`/`countFormalParams`/
## `liftPropIfNeeded`/`requireSingleParam` capture helpers) is the ONLY edge
## that ever exists.
## The reverse — `fuzzmacro -> concolic` — must never be added: with the
## shared-helper edge in place it is an immediate circular import, confirmed
## empirically in this tree (RFC §S1a, round 3). Core does not call into
## this module; callers do.
##
## **`export symex` is hygiene-forced, not an API choice.** `concolicAssist`
## splices generated code into the CALLER's module, and that code carries
## free identifiers — IR constructors, `IRExprKind` values like `iekStrLen`,
## `ConcolicParamBinding`, `concolicFlip` itself — which resolve against the
## caller's scope, not this one. Without the re-export every caller would
## also have to `import nelli/symex` by hand. A future "narrow the
## re-export" cleanup would break every caller at a distance.
import std/[macros, options, sequtils, monotimes, times, enumutils]
import ./serialize
import ./symex
export symex
import ./fuzz
import ./fuzzmacro
import ./smt/transparency
from ./strategy import Strategy, generate
from ./datasource import DataSource, newReplaySource, newDataSource
from ./rng import initSplitMix64
from ./choice import ChoiceNode
# RFC-z3-optional S1b2, for `SoftlinkError` alone — see
# `guardSolverUnavailable`. This module is already the Z3-bound side of the
# seam, so naming softlink here costs nothing; naming it in `fuzz.nim`
# would break the property this RFC restores.
import softlink

# --- G6: transparency-descriptor AST classification -------------------------
#
# RFC-z3-optional S1a: COPIED verbatim from `fuzzmacro.nim` (the G6 cluster
# plus both bridge-emission arms). The copy is deliberate and temporary in
# exactly one direction: core still auto-wires a bridge from its own
# originals until S1b1 deletes them in the same slice that removes the
# auto-wiring. Deleting them here-and-now instead would force the forbidden
# `fuzzmacro -> concolic` edge (see the module doc).
#
# The section doc below is the original's, unchanged — it documents the
# classifier's recognized shapes and its deliberate scope cuts.
#
#
# RFC-fuzzer-nextgen G6. The G1b/G3 classifier (`fuzzmacro`'s
# `countFormalParams` doc) was positional-only: every property parameter got `cbDrawLinked`
# regardless of what actually produced it, so `integers().map(f)` already
# broke the symbolic link at the FIRST combinator (Z3 would solve for the
# wrong equation — the raw draw, not `f(draw)` — and the replay would
# disprove it, silently zeroing yield for every mapped/filtered strategy).
#
# This section walks the CAPTURED strategy-construction expression (the
# SAME typed AST `stratExpr`/`stratCopyForEntry` already is — the macro's own
# `typed` parameter, proven walkable by direct inspection: a chain like
# `s.map(f)` types as `nnkCall(sym"map", s, f)`, `f` (an inline
# `proc(x: T): U = …` literal) arrives wrapped in `nnkHiddenStdConv` around
# an `nnkLambda`, whose single-expression body compiles to
# `nnkAsgn(sym"result", <expr>)` at index 6 of the 8-child lambda layout) and
# classifies it into `smt/transparency`'s `TransparencyDescriptor` via the
# SAME composition algebra G6 C1 proved closed. Only `map`/`filter`/`flatMap`
# are recognized combinators (the RFC's own "Classification from the
# captured AST" scope); anything else (a bare strategy constructor call, a
# strategy referenced by a pre-built `let` variable, an unrecognized
# combinator) classifies as `dkIdentity` — the SAME assumption the pre-G6
# code always made for every param, so this is never a regression, only an
# upgrade for the chains this cycle DOES recognize.
#
# Scope cuts (deliberate, not silent): (1) only the SINGLE-STRATEGY,
# single-property-parameter shape is classified this way. A genuinely
# multi-parameter property (2+ formals, not the tuple idiom) can no longer
# reach this classifier at all — `requireSingleParam` (`fuzzmacro.nim`)
# rejects it at compile time before `concolicAssistImpl` runs (RFC-z3-
# optional R1-4). CORRECTION: this scope cut used to read "a multi-param
# property's N-ary applicative `map(sa, sb, …, f)` strategy expression
# falls back to the pre-G6 positional classifier unchanged" — describing
# `concolicAssistImpl`'s `paramCount != 1` arm, which existed at the time
# but was dead code: every property reaching a campaign is funneled through
# `inProcessTarget*[T](prop: proc(x: T))` (`fuzz.nim`), arity exactly 1, so
# that arm's `paramCount != 1` premise could never actually hold. It has
# since been deleted outright (decomposing an N-ary product back into its
# own per-component chains remains additional AST-walking the RFC's
# headline never required — that residual scope cut still stands, just
# unreachable now rather than reachable-but-unclassified); (2)
# `flatMap`/`branching` is
# CLASSIFIED (produces a real `dkBranching` descriptor for a simple 2-way
# `if`/`else` over an affine-comparable guard) but not yet WIRED into a
# runtime binding — a resolved-branching binding needs the CONCRETE trace to
# pick the taken case (only known at bridge-invocation time), which is a
# real further increment; wiring falls back to the pre-G6 `cbDrawLinked`
# for a `dkBranching` result, same as `dkOpaque`, so BOTH are safe no-worse-
# than-before defaults. `identity`/`affine`/`predicated` (the RFC's own
# headline category) ARE fully wired.

proc unwrapValueExpr(n: NimNode; vars = true): NimNode =
  ## Peel wrapper nodes that carry no semantic content of their own down to
  ## the expression they wrap: `nnkHiddenStdConv`/`nnkHiddenCallConv` (last
  ## child is the real value), `nnkStmtListExpr`/`nnkStmtList` (last
  ## non-Empty child — the "value" of a Nim statement list).
  var cur = n
  while true:
    case cur.kind
    of nnkHiddenStdConv, nnkHiddenCallConv:
      cur = cur[^1]
    of nnkStmtListExpr, nnkStmtList:
      var last = newEmptyNode()
      for c in cur:
        if c.kind != nnkEmpty: last = c
      if last.kind == nnkEmpty: return cur
      cur = last
    of nnkSym:
      # RFC-0016 HRV-13e item 2: a strategy bound by `let` (or `const`) is its
      # initializer, which an immutable binding cannot change between the
      # binding and the use. A `var` can (it may be reassigned before the
      # run); HRV-13h resolves it too, as a HYPOTHESIS the bridge confirms
      # against the value the native run received. A parameter and a field
      # stay unresolved. A `var` is resolved only where the expression is a
      # strategy or a function VALUE (`vars`); a lambda body's own locals are
      # never replaced by their initializers.
      if cur.symKind notin {nskLet, nskConst} and
         not (vars and cur.symKind == nskVar): return cur
      let impl = cur.getImpl
      if impl.kind notin {nnkIdentDefs, nnkConstDef} or impl.len != 3 or
         impl[2].kind == nnkEmpty:
        return cur
      cur = impl[2]
    else:
      return cur

proc procShapeOf(raw: NimNode): tuple[ok: bool, paramName: string, body: NimNode] =
  ## `raw` is a `map`/`filter`/`flatMap` fn ARGUMENT node — either an inline
  ## `proc(x: T): U = …` lambda literal (wrapped in `nnkHiddenStdConv`) or a
  ## reference to a named proc/closure (`nnkSym`, resolved via `getImpl`).
  ## Returns `ok = false` for anything else (a runtime closure VALUE with no
  ## recoverable body — the same opaque-closure boundary `validateCapture`
  ## already names) or a proc whose shape this cycle doesn't recognize
  ## (more than one parameter — `map`/`filter`/`flatMap`'s fn is always
  ## unary by the combinator's own signature, so this only guards against a
  ## malformed match).
  let unwrapped = unwrapValueExpr(raw)
  var procNode: NimNode
  if unwrapped.kind in {nnkLambda, nnkProcDef}:
    procNode = unwrapped
  elif unwrapped.kind == nnkSym and unwrapped.symKind == nskProc:
    procNode = unwrapped.getImpl
  else:
    return (false, "", newEmptyNode())
  let formalParams = procNode.params
  if formalParams.len != 2 or formalParams[1].len != 3:
    return (false, "", newEmptyNode())
  let paramName = formalParams[1][0].strVal
  var body = procNode.body
  # `proc(x: T): U = expr` compiles its single-expression body to
  # `result = expr` (an `nnkAsgn`) — unwrap to the VALUE expression itself;
  # an explicit `return expr` unwraps the same way.
  if body.kind == nnkStmtList and body.len >= 1:
    var last = body[^1]
    if last.kind == nnkAsgn and last[0].kind == nnkSym and last[0].strVal == "result":
      body = last[1]
    elif last.kind == nnkReturnStmt:
      body = last[0]
    else:
      body = last
  elif body.kind == nnkAsgn and body[0].kind == nnkSym and body[0].strVal == "result":
    body = body[1]
  (true, paramName, unwrapValueExpr(body, vars = false))

proc affineOf(e: NimNode, paramName: string): Option[tuple[a, b: int64]] =
  ## Recognize a literal-affine expression (`+`/`-`/`*` over the sole param
  ## and integer literals) — `x`, `x*2+1`, `2*x+1`, `x-3`, `-x`, a bare
  ## constant, etc. Anything outside this closed shape (another free
  ## identifier, a non-`+`/`-`/`*` op, `param*param`) returns `none` — the
  ## caller degrades to `dkOpaque`, never guesses.
  let e = unwrapValueExpr(e, vars = false)
  case e.kind
  of nnkSym, nnkIdent:
    if e.strVal == paramName: some((1'i64, 0'i64)) else: none((int64, int64))
  of nnkIntLit..nnkInt64Lit:
    some((0'i64, e.intVal))
  of nnkPrefix:
    if e.len == 2 and e[0].kind in {nnkSym, nnkIdent} and e[0].strVal == "-":
      let inner = affineOf(e[1], paramName)
      if inner.isSome: some((-inner.get.a, -inner.get.b)) else: none((int64, int64))
    else: none((int64, int64))
  of nnkInfix:
    if e.len != 3 or e[0].kind notin {nnkSym, nnkIdent}: return none((int64, int64))
    let opStr = e[0].strVal
    let lhs = affineOf(e[1], paramName)
    let rhs = affineOf(e[2], paramName)
    if lhs.isNone or rhs.isNone: return none((int64, int64))
    case opStr
    of "+": some((lhs.get.a + rhs.get.a, lhs.get.b + rhs.get.b))
    of "-": some((lhs.get.a - rhs.get.a, lhs.get.b - rhs.get.b))
    of "*":
      if lhs.get.a == 0: some((lhs.get.b * rhs.get.a, lhs.get.b * rhs.get.b))
      elif rhs.get.a == 0: some((rhs.get.b * lhs.get.a, rhs.get.b * lhs.get.b))
      else: none((int64, int64))
    else: none((int64, int64))
  else: none((int64, int64))  # k2: fail-closed: none: the caller degrades to dkOpaque

proc flipPredOp(op: PredOp): PredOp =
  case op
  of poEq: poEq
  of poNe: poNe
  of poLt: poGt
  of poLe: poGe
  of poGt: poLt
  of poGe: poLe

proc negatePredOp(op: PredOp): PredOp =
  case op
  of poEq: poNe
  of poNe: poEq
  of poLt: poGe
  of poLe: poGt
  of poGt: poLe
  of poGe: poLt

proc predOpOf(opStr: string): Option[PredOp] =
  case opStr
  of "==": some(poEq)
  of "!=": some(poNe)
  of "<":  some(poLt)
  of "<=": some(poLe)
  of ">":  some(poGt)
  of ">=": some(poGe)
  else: none(PredOp)

proc predicateOf(e: NimNode, paramName: string): Option[PredicateSpec] =
  ## Recognize `affineExpr op literal` (either operand order — Nim's
  ## typed AST rewrites `x > 5` to `5 < x` via `>`'s own template
  ## definition, so BOTH orders occur in practice; the literal side is
  ## whichever one reduces to `a == 0` under `affineOf`) for the closed
  ## comparison-op set. `not (…)` unwraps and negates (best-effort — covers
  ## a `!=` that itself desugars through a `not`).
  let e = unwrapValueExpr(e, vars = false)
  if e.kind == nnkPrefix and e.len == 2 and e[0].kind in {nnkSym, nnkIdent} and e[0].strVal == "not":
    let inner = predicateOf(e[1], paramName)
    if inner.isSome:
      let p = inner.get
      return some(PredicateSpec(a: p.a, b: p.b, op: negatePredOp(p.op), lit: p.lit))
    return none(PredicateSpec)
  if e.kind != nnkInfix or e.len != 3 or e[0].kind notin {nnkSym, nnkIdent}:
    return none(PredicateSpec)
  let opOpt = predOpOf(e[0].strVal)
  if opOpt.isNone: return none(PredicateSpec)
  let lhs = affineOf(e[1], paramName)
  let rhs = affineOf(e[2], paramName)
  if lhs.isNone or rhs.isNone: return none(PredicateSpec)
  if rhs.get.a == 0 and lhs.get.a != 0:
    some(PredicateSpec(a: lhs.get.a, b: lhs.get.b, op: opOpt.get, lit: rhs.get.b))
  elif lhs.get.a == 0 and rhs.get.a != 0:
    some(PredicateSpec(a: rhs.get.a, b: rhs.get.b, op: flipPredOp(opOpt.get), lit: lhs.get.b))
  else:
    none(PredicateSpec)

proc classifyStrategyExpr(n: NimNode): TransparencyDescriptor
  ## Forward-declared: mutually recursive with `classifyBranching` (a
  ## `flatMap` case's own body is itself a strategy expression to classify).

proc classifyBranching(paramName: string, ifExprNode: NimNode): Option[seq[BranchingCase]] =
  ## Bounded recognizer: a simple 2-way `if cond: … else: …` EXPRESSION
  ## (`nnkIfExpr`/`nnkElifExpr`/`nnkElseExpr` — the typed-AST shape an
  ## `if` used as a proc's return value takes, distinct from the
  ## `nnkIfStmt` control-flow shape) whose guard is affine-comparable and
  ## whose branches are themselves classifiable strategy expressions. Any
  ## wider shape (3+ arms, a non-affine-comparable guard such as `mod`,
  ## a missing `else`) returns `none` — the caller degrades to `dkOpaque`,
  ## matching the RFC's own "falls back to opaque the instant the split
  ## isn't finite/enumerable [or a case is itself opaque]" rule.
  if ifExprNode.kind != nnkIfExpr or ifExprNode.len != 2: return none(seq[BranchingCase])
  if ifExprNode[0].kind != nnkElifExpr or ifExprNode[1].kind != nnkElseExpr:
    return none(seq[BranchingCase])
  let guard = predicateOf(ifExprNode[0][0], paramName)
  if guard.isNone: return none(seq[BranchingCase])
  let thenDesc = classifyStrategyExpr(unwrapValueExpr(ifExprNode[0][1]))
  let elseDesc = classifyStrategyExpr(unwrapValueExpr(ifExprNode[1][0]))
  if thenDesc.kind == dkOpaque or elseDesc.kind == dkOpaque: return none(seq[BranchingCase])
  some(@[
    BranchingCase(guard: guard.get, then: thenDesc),
    BranchingCase(guard: PredicateSpec(a: guard.get.a, b: guard.get.b,
                                       op: negatePredOp(guard.get.op), lit: guard.get.lit),
                  then: elseDesc),
  ])

proc classifyStrategyExpr(n: NimNode): TransparencyDescriptor =
  ## Walk a strategy-construction expression's typed AST and classify it —
  ## see the section doc comment above for the recognized shapes and scope
  ## cuts. The base case (anything not a recognized `map`/`filter`/`flatMap`
  ## call — a bare `integers(0, 1000)`, a `let`-bound strategy variable, an
  ## unrecognized combinator) is `dkIdentity`: the pre-G6 assumption for
  ## every parameter, kept as the floor so this classifier only ever adds
  ## precision, never removes it.
  let n = unwrapValueExpr(n)
  if n.kind == nnkCall and n.len >= 2 and n[0].kind == nnkSym:
    let name = n[0].strVal
    if name == "map" and n.len == 3:
      let inner = classifyStrategyExpr(n[1])
      let shape = procShapeOf(n[2])
      if shape.ok:
        let aff = affineOf(shape.body, shape.paramName)
        if aff.isSome:
          return compose(inner, dAffine(aff.get.a, aff.get.b))
      return dOpaque()
    elif name == "filter" and n.len == 3:
      let inner = classifyStrategyExpr(n[1])
      let shape = procShapeOf(n[2])
      if shape.ok:
        let pred = predicateOf(shape.body, shape.paramName)
        if pred.isSome:
          return compose(inner, dPredicated(dIdentity(), @[pred.get]))
      return dOpaque()
    elif name == "flatMap" and n.len == 3:
      let inner = classifyStrategyExpr(n[1])
      let shape = procShapeOf(n[2])
      if shape.ok and shape.body.kind == nnkIfExpr:
        let cases = classifyBranching(shape.paramName, shape.body)
        if cases.isSome:
          return compose(inner, dBranching(cases.get))
      return dOpaque()
  dIdentity()

proc bindingExprFor(desc: TransparencyDescriptor, drawIndexLit: NimNode): NimNode =
  ## Flatten a FINISHED (fully composed) `TransparencyDescriptor` into the
  ## NimNode for a runtime `ConcolicParamBinding` construction, emitted
  ## directly into the macro's generated code (primitive int64/enum
  ## literals only — `runtime.nim` never sees this module's descriptor
  ## tree at all, macro-side only). `identity`
  ## is `cbTransformLinked` with `tA=1,tB=0` (equivalent to `cbDrawLinked`
  ## but expressed through the same new binding kind, so a chain that
  ## STARTS with a genuine transform and later composes back to identity —
  ## e.g. `.map(x=>x+1).map(x=>x-1)` — still routes through one consistent
  ## mechanism). `opaque`/`branching` (not yet wired — see the section doc)
  ## fall back to the pre-G6 `cbDrawLinked`, byte-identical to today.
  case desc.kind
  of dkIdentity:
    quote do: ConcolicParamBinding(kind: cbTransformLinked, tDrawIndex: `drawIndexLit`,
                                   tA: 1'i64, tB: 0'i64, tConjuncts: @[])
  of dkAffine:
    let aLit = newLit(desc.a)
    let bLit = newLit(desc.b)
    quote do: ConcolicParamBinding(kind: cbTransformLinked, tDrawIndex: `drawIndexLit`,
                                   tA: `aLit`, tB: `bLit`, tConjuncts: @[])
  of dkPredicated:
    # `base` is restricted to {identity, affine} for this cycle's classifier
    # (never span-composite — that category has no AST producer yet); a
    # `base` of any other kind here would be a classifier bug, not a
    # runtime possibility, so it is asserted rather than silently mis-
    # flattened.
    doAssert desc.base.kind in {dkIdentity, dkAffine}
    let aLit = newLit(if desc.base.kind == dkAffine: desc.base.a else: 1'i64)
    let bLit = newLit(if desc.base.kind == dkAffine: desc.base.b else: 0'i64)
    var conjNodes: seq[NimNode]
    for c in desc.conjuncts:
      let cA = newLit(c.a)
      let cB = newLit(c.b)
      let cLit = newLit(c.lit)
      let cOp = newLit(case c.op
        of poEq: ccoEq
        of poNe: ccoNe
        of poLt: ccoLt
        of poLe: ccoLe
        of poGt: ccoGt
        of poGe: ccoGe)
      conjNodes.add(quote do: ConcolicConjunct(drawIndex: `drawIndexLit`, a: `cA`, b: `cB`,
                                               op: `cOp`, lit: `cLit`))
    let conjSeq = newTree(nnkBracket, conjNodes)
    quote do: ConcolicParamBinding(kind: cbTransformLinked, tDrawIndex: `drawIndexLit`,
                                   tA: `aLit`, tB: `bLit`, tConjuncts: @(`conjSeq`))
  of dkOpaque, dkBranching:
    # the draw stands in for a value the assist cannot state: assumed, not exact
    quote do: ConcolicParamBinding(kind: cbDrawLinked, drawIndex: `drawIndexLit`,
                                   assumed: true)


# --- RFC-0016 HRV-13d: the draw layout of a compound strategy ----------------
#
# A compound parameter (a tuple, an array, a seq) is not one draw, so the
# scalar descriptor above cannot bind it. The strategy expression is typed by
# the time `concolicAssist` sees it: the product `map(sa, sb, ..)` is a macro
# and arrives EXPANDED, as `newStrategy(proc(src: var DataSource): auto =
# (let v0 = sa.run(src); let v1 = sb.run(src); (v0, v1)))` (the named form
# builds `(x: v0, y: v1)`), so it is recognised from that expansion; `lists`,
# `arrays` and `bytes` are procs and arrive as calls. Each component must be
# one of these again or a one-draw leaf (`integers`, `booleans`, `floats`,
# `strings`, and a `map`/`filter` over one); anything else (a `let`-bound
# strategy, the product's combining-function form, a `flatMap`, a user
# combinator) has a draw count this cannot see, and the parameter keeps the
# scalar binding (bound free at run time). Only nelli's own `strategy` module
# symbols are recognised: a user proc named `lists` is not this one.

proc isNelliStrategySym(n: NimNode, names: openArray[string]): bool =
  if n.kind != nnkSym or n.strVal notin names: return false
  var o = n.owner
  for _ in 0 ..< 4:
    if o.kind == nnkNilLit: return false
    if o.symKind == nskModule: return o.strVal == "strategy"
    o = o.owner
  false

proc intLitOf(n: NimNode): Option[int64] =
  let n = unwrapValueExpr(n)
  if n.kind in {nnkIntLit .. nnkInt64Lit}: some(n.intVal.int64)
  else: none(int64)

proc leafDomainOf(n: NimNode): Option[(int64, int64)] =
  ## RFC-0016 HRV-13e item 3. The literal `[lo, hi]` of the `integers` draw
  ## under a `map`/`filter` chain, if it is spelled as two literals.
  let n = unwrapValueExpr(n)
  if n.kind != nnkCall or n.len < 1: return none((int64, int64))
  if isNelliStrategySym(n[0], ["integers"]) and n.len >= 3:
    let lo = intLitOf(n[1])
    let hi = intLitOf(n[2])
    if lo.isSome and hi.isSome: return some((lo.get, hi.get))
  elif n[0].kind == nnkSym and n[0].strVal in ["map", "filter"] and n.len == 3:
    return leafDomainOf(n[1])
  none((int64, int64))

proc leafLayoutBase(n: NimNode): NimNode

var flatMapBinder {.compileTime.}: string
  ## Slice 114w: the parameter name of the `flatMap` function whose dependent
  ## strategy is being laid out ("" outside one). A list element's filter that
  ## compares the element with it is a `crBinder` conjunct.

proc affine2Of(e: NimNode, xName, yName: string): Option[tuple[ax, ay, c: int64]] =
  ## A literal-affine expression in two names (`+`, `-`, `*` by a literal).
  ## Anything else, a product of the two names included, is none.
  let e = unwrapValueExpr(e, vars = false)
  let none0 = none(tuple[ax, ay, c: int64])
  case e.kind
  of nnkSym, nnkIdent:
    if e.strVal == xName: some((1'i64, 0'i64, 0'i64))
    elif e.strVal == yName: some((0'i64, 1'i64, 0'i64))
    else: none0
  of nnkIntLit..nnkInt64Lit:
    some((0'i64, 0'i64, e.intVal))
  of nnkPrefix:
    if e.len == 2 and e[0].kind in {nnkSym, nnkIdent} and e[0].strVal == "-":
      let i = affine2Of(e[1], xName, yName)
      if i.isSome: some((-i.get.ax, -i.get.ay, -i.get.c)) else: none0
    else: none0
  of nnkInfix:
    if e.len != 3 or e[0].kind notin {nnkSym, nnkIdent}: return none0
    let l = affine2Of(e[1], xName, yName)
    let r = affine2Of(e[2], xName, yName)
    if l.isNone or r.isNone: return none0
    let lc = l.get
    let rc = r.get
    case e[0].strVal
    of "+": some((lc.ax + rc.ax, lc.ay + rc.ay, lc.c + rc.c))
    of "-": some((lc.ax - rc.ax, lc.ay - rc.ay, lc.c - rc.c))
    of "*":
      if lc.ax == 0 and lc.ay == 0:
        some((lc.c * rc.ax, lc.c * rc.ay, lc.c * rc.c))
      elif rc.ax == 0 and rc.ay == 0:
        some((rc.c * lc.ax, rc.c * lc.ay, rc.c * lc.c))
      else: none0
    else: none0
  else: none(tuple[ax, ay, c: int64])  # k2: fail-closed: none: the caller leaves the element free

type BinderLeaf = object
  ## Slice 114w': a one-draw `integers(..)` under a `map`/`filter` chain whose
  ## filters are linear in the element and (some of them) in the enclosing
  ## `flatMap` parameter. The leaf's value is `lA*x + lB` of the raw draw
  ## `x`; each `conj` is a `ConcolicConjunct` literal over the RAW draw.
  lA, lB: int64
  conj: seq[NimNode]
  hasRef: bool

type BinderPred = tuple[op: PredOp, dv, dy, dc: int64]

proc binderPredOf(e: NimNode, vName, yName: string): Option[BinderPred] =
  ## `l op r` with both sides literal-affine in the filter's parameter `v` and
  ## the binder `y`, as `dv*v + dy*y + dc op 0`. `not (..)` negates the
  ## comparison, which is how `!=` is spelled in the typed AST.
  let e = unwrapValueExpr(e, vars = false)
  if e.kind in {nnkPrefix, nnkCall} and e.len == 2 and
     e[0].kind in {nnkSym, nnkIdent} and e[0].strVal == "not":
    let inner = binderPredOf(e[1], vName, yName)
    if inner.isNone: return none(BinderPred)
    let p = inner.get
    return some((negatePredOp(p.op), p.dv, p.dy, p.dc))
  if e.kind != nnkInfix or e.len != 3 or e[0].kind notin {nnkSym, nnkIdent}:
    return none(BinderPred)
  let opOpt = predOpOf(e[0].strVal)
  if opOpt.isNone: return none(BinderPred)
  let l = affine2Of(e[1], vName, yName)
  let r = affine2Of(e[2], vName, yName)
  if l.isNone or r.isNone: return none(BinderPred)
  some((opOpt.get, l.get.ax - r.get.ax, l.get.ay - r.get.ay, l.get.c - r.get.c))

type PredCnf = seq[seq[BinderPred]]
  ## Slice 114w6: a filter predicate in conjunctive normal form: the AND of
  ## clauses, each the OR of linear comparisons.

proc predCnfOf(e: NimNode, vName, yName: string, neg: bool,
               budget: var int): Option[PredCnf] =
  ## The predicate `e` (negated when `neg`) as CNF over linear comparisons.
  ## `not` is pushed to the leaves by De Morgan and flips the comparison; `and`
  ## concatenates clauses, `or` distributes. Anything else (a call, a
  ## non-linear term) is none: the leaf stays free. `budget` bounds the
  ## comparisons, and the clause product is bounded by the caller.
  let e = unwrapValueExpr(e, vars = false)
  let none0 = none(PredCnf)
  if e.kind in {nnkPrefix, nnkCall} and e.len == 2 and
     e[0].kind in {nnkSym, nnkIdent} and e[0].strVal == "not":
    return predCnfOf(e[1], vName, yName, not neg, budget)
  if e.kind in {nnkInfix, nnkCall} and e.len == 3 and
     e[0].kind in {nnkSym, nnkIdent} and e[0].strVal in ["and", "or"]:
    let l = predCnfOf(e[1], vName, yName, neg, budget)
    if l.isNone: return none0
    let r = predCnfOf(e[2], vName, yName, neg, budget)
    if r.isNone: return none0
    if (e[0].strVal == "and") != neg:
      return some(l.get & r.get)
    var prod: PredCnf
    for cl in l.get:
      for cr in r.get:
        prod.add cl & cr
        if prod.len > 8: return none0
    return some(prod)
  dec budget
  if budget < 0: return none0
  let p = binderPredOf(e, vName, yName)
  if p.isNone: return none0
  var q = p.get
  if neg: q.op = negatePredOp(q.op)
  some(@[@[q]])

proc binderLeafOf(n: NimNode, yName: string): Option[BinderLeaf] =
  ## The `BinderLeaf` of `integers(..)` under any chain of literal-affine
  ## `map`s and linear `filter`s, else none (fail closed: the leaf stays
  ## `clFree`). A filter on the mapped value `v = A*x + B` is restated over the
  ## raw draw: `dv*(A*x + B) + dy*y + dc op 0`. One conjunct per filter, so a
  ## chain is their conjunction.
  let n = unwrapValueExpr(n)
  let none0 = none(BinderLeaf)
  if n.kind != nnkCall or n.len < 1: return none0
  if isNelliStrategySym(n[0], ["integers"]):
    return some(BinderLeaf(lA: 1, lB: 0))
  if n[0].kind != nnkSym or n[0].strVal notin ["map", "filter"] or n.len != 3:
    return none0
  let inner = binderLeafOf(n[1], yName)
  if inner.isNone: return none0
  var cur = inner.get
  let shape = procShapeOf(n[2])
  if not shape.ok or shape.paramName == yName: return none0
  if n[0].strVal == "map":
    let aff = affineOf(shape.body, shape.paramName)
    if aff.isNone: return none0
    cur.lB = aff.get.a * cur.lB + aff.get.b
    cur.lA = aff.get.a * cur.lA
    return some(cur)
  var budget = 8   # Slice 114w6: at most 8 comparisons, 8 clauses
  let cnf = predCnfOf(shape.body, shape.paramName, yName, false, budget)
  if cnf.isNone or cnf.get.len > 8: return none0
  proc opLitOf(op: PredOp): NimNode =
    newLit(case op
      of poEq: ccoEq
      of poNe: ccoNe
      of poLt: ccoLt
      of poLe: ccoLe
      of poGt: ccoGt
      of poGe: ccoGe)
  proc conjOf(pr: BinderPred, a, b: int64): NimNode =
    let opLit = opLitOf(pr.op)
    let aLit = newLit(a)
    let bLit = newLit(b)
    if pr.dy == 0:
      quote do:
        ConcolicConjunct(drawIndex: 0, a: `aLit`, b: `bLit`, op: `opLit`, lit: 0'i64)
    else:
      let rLit = newLit(-pr.dy)
      quote do:
        ConcolicConjunct(drawIndex: 0, a: `aLit`, b: `bLit`, op: `opLit`, lit: 0'i64,
                         refKind: crBinder, refA: `rLit`)
  for clause in cnf.get:
    var lits: seq[NimNode]
    for pr in clause:
      let a = pr.dv * cur.lA
      if a == 0: return none0
      lits.add conjOf(pr, a, pr.dv * cur.lB + pr.dc)
      if pr.dy != 0: cur.hasRef = true
    # the head clause literal carries the rest as `alts`
    var head = lits[0]
    if lits.len > 1:
      let alts = newTree(nnkBracket, lits[1 .. ^1])
      head = quote do:
        block:
          var nelliC = `head`
          nelliC.alts = @(`alts`)
          nelliC
    cur.conj.add head
  some(cur)

proc leafLayoutOf(n: NimNode): NimNode =
  ## The `ConcolicLayout` literal of a one-draw strategy, or nil.
  let base = leafLayoutBase(n)
  if base == nil: return nil
  let dom = leafDomainOf(n)
  if dom.isNone: return base
  let lo = newLit(dom.get[0])
  let hi = newLit(dom.get[1])
  return quote do:
    block:
      var nelliL = `base`
      if nelliL.kind == clLeaf:
        nelliL.lHasDom = true
        nelliL.lLo = `lo`
        nelliL.lHi = `hi`
      nelliL

proc concolicLeafDraw*[T](s: Strategy[T]): seq[ChoiceNode] =
  ## RFC-0016 slice 114ab10'. The draws of a bare `floats(..)` /
  ## `strings(..)` call, sampled once from a fixed seed: the one node's
  ## declared constraints are the strategy's domain (`ConcolicLayout.lDraw`).
  ## Empty when the strategy raises (a constructor whose arguments are
  ## inconsistent): the leaf then carries no domain, and `freshLeafNode`
  ## binds nothing fresh over it.
  try:
    var ds = newDataSource(initSplitMix64(0'u64))
    discard s.generate(ds)
    result = ds.recorded
  except CatchableError:
    result = @[]

proc closedArg(n: NimNode): bool =
  ## Slice 114ab10'. `n` names no local, parameter or variable: literals,
  ## constants, routines and types only, so it can be evaluated where the
  ## layout is built (outside any lambda the strategy sits in).
  case n.kind
  of nnkSym:
    n.symKind in {nskConst, nskProc, nskFunc, nskConverter, nskType,
                  nskEnumField, nskTemplate, nskMacro, nskGenericParam}
  of nnkCharLit..nnkUInt64Lit, nnkFloatLit..nnkFloat64Lit,
     nnkStrLit..nnkTripleStrLit, nnkNilLit:
    true
  of nnkCall, nnkCommand, nnkInfix, nnkPrefix, nnkPar, nnkTupleConstr,
     nnkBracket, nnkCurly, nnkDotExpr, nnkBracketExpr, nnkObjConstr,
     nnkExprColonExpr, nnkExprEqExpr, nnkHiddenStdConv, nnkConv, nnkCast,
     nnkOpenSymChoice, nnkClosedSymChoice:
    for c in n:
      if not closedArg(c): return false
    true
  else: false  # k2: fail-closed: false leaves the leaf without lDraw, so its payload is never fresh-bound

proc leafLayoutBase(n: NimNode): NimNode =
  let n = unwrapValueExpr(n)
  if n.kind != nnkCall or n.len < 1: return nil
  if isNelliStrategySym(n[0], ["floats", "strings"]):
    # Slice 114ab10': a bare float or string leaf carries its domain, a
    # sampled draw of the strategy itself, when its arguments are closed.
    var closed = true
    for k in 1 ..< n.len:
      if not closedArg(n[k]): closed = false
    if closed:
      let call = copyNimTree(n)
      return quote do:
        ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                       lDraw: concolicLeafDraw(`call`))
  if isNelliStrategySym(n[0], ["integers", "booleans", "floats", "float32s", "strings"]):
    return quote do: ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])
  if n[0].kind == nnkSym and n[0].strVal in ["map", "filter"] and n.len == 3 and
     leafLayoutOf(n[1]) != nil:
    let desc = classifyStrategyExpr(n)
    case desc.kind
    of dkIdentity:
      return quote do: ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])
    of dkAffine:
      let aLit = newLit(desc.a)
      let bLit = newLit(desc.b)
      return quote do: ConcolicLayout(kind: clLeaf, lA: `aLit`, lB: `bLit`, lConjuncts: @[])
    of dkPredicated:
      # `bindingExprFor`'s flattening, with the conjuncts' draw index
      # relative to the leaf (0 = the leaf's own draw).
      let flat = bindingExprFor(desc, newLit(0))
      let fSym = genSym(nskLet, "nelliLeaf")
      return quote do:
        block:
          let `fSym` = `flat`
          ConcolicLayout(kind: clLeaf, lA: `fSym`.tA, lB: `fSym`.tB,
                         lConjuncts: `fSym`.tConjuncts)
    of dkOpaque, dkBranching:
      # Slice 114w/114w': a filter chain over `integers(..)` that compares the
      # element with the enclosing `flatMap`'s parameter `y`: conjuncts
      # against that draw's shared variable.
      # Slice 114w6: and likewise a literal-only filter the single-comparison
      # classifier declined (`and`/`or`/`not` over several comparisons).
      block:
        let bl = binderLeafOf(n, flatMapBinder)
        if bl.isSome and (bl.get.hasRef or bl.get.conj.len > 0):
          let lA = newLit(bl.get.lA)
          let lB = newLit(bl.get.lB)
          let cs = newTree(nnkBracket, bl.get.conj)
          return quote do:
            ConcolicLayout(kind: clLeaf, lA: `lA`, lB: `lB`, lConjuncts: @(`cs`))
      return quote do: ConcolicLayout(kind: clFree)
  nil

# --- RFC-0016 HRV-13e item 2: a strategy that is a user function of its draws

var userComboDepth {.compileTime.} = 0

proc straightLineValue(procNode: NimNode; allowCase = false): NimNode =
  ## The single value expression a proc returns when its body is straight-line
  ## (let bindings, then `result = e` or `e`); nil for any other body (a
  ## branch, a loop, a `return`, a raise: the value is not one expression).
  ## `allowCase`: a `case` expression is a value (a named combining proc's:
  ## the follow walk joins an ordinal one to nested `ite`s); an arm that
  ## raises or assigns is still not.
  var body = procNode.body
  var last: NimNode = nil
  proc bad(n: NimNode): bool =
    if n.kind in {nnkLambda, nnkProcDef, nnkFuncDef}: return false
    if n.kind in {nnkReturnStmt, nnkIfStmt, nnkWhileStmt, nnkForStmt,
                  nnkTryStmt, nnkRaiseStmt, nnkBlockStmt, nnkAsgn, nnkVarSection}:
      return true
    if n.kind == nnkCaseStmt and not allowCase: return true
    for c in n:
      if bad(c): return true
    false
  if body.kind == nnkStmtList:
    for k in 0 ..< body.len - 1:
      if body[k].kind notin {nnkLetSection, nnkConstSection, nnkCommentStmt,
                             nnkEmpty, nnkDiscardStmt}: return nil
      if bad(body[k]): return nil
    last = body[^1]
  else:
    last = body
  if last.kind == nnkAsgn and last[0].kind == nnkSym and last[0].strVal == "result":
    last = last[1]
  if bad(last): return nil
  unwrapValueExpr(last, vars = false)

proc hasCtl(n: NimNode): bool =
  ## Slice 114u'. A statement-level control form inside a value.
  if n.kind in {nnkLambda, nnkProcDef, nnkFuncDef}: return false
  if n.kind in {nnkReturnStmt, nnkIfStmt, nnkWhileStmt, nnkForStmt, nnkTryStmt,
                nnkRaiseStmt, nnkBlockStmt, nnkAsgn, nnkVarSection,
                nnkCaseStmt}: return true
  for c in n:
    if hasCtl(c): return true
  false

proc branchValue(procNode: NimNode): NimNode

proc armValue(n: NimNode): NimNode =
  ## Slice 114u'. The value of one arm body of a statement-form branch: a bare
  ## expression, `result = e`, `return e`, or a nested branch; nil for a body
  ## with any other statement.
  var b = n
  while b.kind in {nnkStmtList, nnkStmtListExpr}:
    var kept: seq[NimNode]
    for c in b:
      if c.kind notin {nnkEmpty, nnkCommentStmt}: kept.add c
    if kept.len != 1: return nil
    b = kept[0]
  if b.kind == nnkReturnStmt:
    b = b[0]
    if b.kind == nnkEmpty: return nil
  if b.kind == nnkAsgn:
    if b[0].kind != nnkSym or b[0].strVal != "result": return nil
    b = b[1]
  if b.kind in {nnkIfStmt, nnkCaseStmt}:
    return branchValue(newTree(nnkLambda, newEmptyNode(), newEmptyNode(),
                               newEmptyNode(), newEmptyNode(), newEmptyNode(),
                               newEmptyNode(), b))
  if hasCtl(b): return nil
  unwrapValueExpr(b, vars = false)

proc endsInReturn(n: NimNode): bool =
  var b = n
  while b.kind in {nnkStmtList, nnkStmtListExpr} and b.len > 0: b = b[^1]
  b.kind == nnkReturnStmt

proc caseToIf(c: NimNode): NimNode =
  ## Slice 114u'. A `case` over integer literals, ranges and comma lists with
  ## an `else`, as the equivalent `if`/`elif`/`else` expression; nil for any
  ## other `case`.
  let sel = c[0]
  if sel.getType.typeKind notin {ntyInt .. ntyInt64, ntyEnum}: return nil
  result = newTree(nnkIfExpr)
  var hasElse = false
  for k in 1 ..< c.len:
    let b = c[k]
    if b.kind == nnkElse:
      let v = armValue(b[0])
      if v == nil or k != c.len - 1: return nil
      result.add newTree(nnkElseExpr, v)
      hasElse = true
    elif b.kind == nnkOfBranch and b.len >= 2:
      var cond: NimNode = nil
      for j in 0 ..< b.len - 1:
        let o = b[j]
        var t: NimNode
        if o.kind in {nnkIntLit .. nnkInt64Lit} or
           (o.kind == nnkSym and o.symKind == nskEnumField):
          t = newTree(nnkInfix, ident("=="), sel, o)
        elif o.kind == nnkRange and o.len == 2 and
             o[0].kind in {nnkIntLit .. nnkInt64Lit} and
             o[1].kind in {nnkIntLit .. nnkInt64Lit}:
          t = newTree(nnkInfix, ident("and"),
                      newTree(nnkInfix, ident(">="), sel, o[0]),
                      newTree(nnkInfix, ident("<="), sel, o[1]))
        else: return nil
        cond = if cond == nil: t else: newTree(nnkInfix, ident("or"), cond, t)
      let v = armValue(b[^1])
      if v == nil: return nil
      result.add newTree(nnkElifExpr, cond, v)
    else: return nil
  if not hasElse and sel.getType.typeKind == ntyEnum and result.len >= 2:
    # An enum `case` is exhaustive (the compiler enforces it): its last
    # branch is the `else`.
    let last = result[result.len - 1]
    result[result.len - 1] = newTree(nnkElseExpr, last[1])
    hasElse = true
  if not hasElse or result.len < 2: return nil

proc stmtsValue(sts: seq[NimNode]): NimNode =
  if sts.len == 0: return nil
  let st = sts[0]
  if st.kind == nnkIfStmt:
    result = newTree(nnkIfExpr)
    var hasElse = false
    for k in 0 ..< st.len:
      let b = st[k]
      if b.kind == nnkElifBranch and b.len == 2:
        let v = armValue(b[1])
        if v == nil: return nil
        if sts.len > 1 and not endsInReturn(b[1]): return nil
        result.add newTree(nnkElifExpr, b[0], v)
      elif b.kind == nnkElse and b.len == 1 and k == st.len - 1:
        let v = armValue(b[0])
        if v == nil or sts.len > 1: return nil
        result.add newTree(nnkElseExpr, v)
        hasElse = true
      else: return nil
    if not hasElse:
      # The early-return form: `if c: return A` then the rest.
      let rest = stmtsValue(sts[1 .. ^1])
      if rest == nil: return nil
      result.add newTree(nnkElseExpr, rest)
    return
  if sts.len != 1: return nil
  if st.kind == nnkCaseStmt: return caseToIf(st)
  armValue(st)

proc branchValue(procNode: NimNode): NimNode =
  ## Slice 114u'. The value expression of a proc whose body is a statement-
  ## form branch (`if`/`case` with `return` or `result =` arms, or the
  ## early-return form), normalised to an `if` expression; nil for any other
  ## body.
  var sts: seq[NimNode]
  var body = procNode.body
  # An implicit final value is spelled `result = (stmts; value)`.
  if body.kind == nnkAsgn and body[0].kind == nnkSym and
     body[0].strVal == "result" and body[1].kind == nnkStmtListExpr:
    body = body[1]
  if body.kind in {nnkStmtList, nnkStmtListExpr}:
    for c in body: sts.add c
  else: sts.add body
  var lead = 0
  while lead < sts.len and sts[lead].kind in {nnkLetSection, nnkConstSection,
                                              nnkCommentStmt, nnkEmpty}:
    if hasCtl(sts[lead]): return nil
    inc lead
  let v = stmtsValue(sts[lead .. ^1])
  if v == nil or v.kind != nnkIfExpr: return nil
  v

proc substituteSyms(n: NimNode, formals, actuals: seq[NimNode]): NimNode =
  if n.kind == nnkSym:
    for k in 0 ..< formals.len:
      if n == formals[k]: return actuals[k]
    return n
  result = n.copyNimNode
  for c in n: result.add substituteSyms(c, formals, actuals)

proc userStrategyBody(n: NimNode): NimNode =
  ## A call of a user proc (not nelli's own) that returns a strategy and is a
  ## straight-line value, with its parameters replaced by the call's
  ## arguments; nil otherwise. A recursive combinator stops at a depth bound.
  if n.kind != nnkCall or n.len < 1 or n[0].kind != nnkSym or
     n[0].symKind != nskProc or isNelliStrategySym(n[0], [n[0].strVal]):
    return nil
  if userComboDepth >= 6: return nil
  let impl = n[0].getImpl
  if impl.kind != nnkProcDef or impl[2].kind != nnkEmpty: return nil
  var formals: seq[NimNode]
  for k in 1 ..< impl.params.len:
    for j in 0 ..< impl.params[k].len - 2: formals.add impl.params[k][j]
  if formals.len != n.len - 1: return nil
  var v = straightLineValue(impl)
  if v == nil: v = branchValue(impl)
  if v == nil: return nil
  var actuals: seq[NimNode]
  for k in 1 ..< n.len: actuals.add n[k]
  substituteSyms(v, formals, actuals)

proc fnCalleeOf(f: NimNode): NimNode =
  ## A combining function the walker can read: a named proc, or an inline
  ## lambda (bound to a local in the wrapper, not lifted: its parameters stay
  ## owned by it). nil for a closure value, whose body is not recoverable.
  let u = unwrapValueExpr(f)
  if u.kind == nnkSym and u.symKind in {nskProc, nskFunc}: return u
  if u.kind == nnkLambda: return u
  nil

proc inlineNamedCombiner(sym: NimNode; actuals: seq[NimNode];
                         stmts: var seq[NimNode]; value: var NimNode): string =
  ## RFC-0016 HRV-13e item 2. The walker reads a call of a routine as an opaque
  ## result constant, so a branch on it is undecided and no flip moves it; a
  ## lambda bound in the wrapper is read in place. A named combining proc is
  ## given the same shape: its straight-line body, its parameters replaced by
  ## the wrapper's draws. Returns "" when inlined (`stmts` the body's lets,
  ## `value` its result), else the named reason it is not (the call stays,
  ## opaque, and nothing is claimed over it).
  let impl = sym.getImpl
  if impl.kind != nnkProcDef: return "not a plain proc"
  if impl[2].kind != nnkEmpty: return "generic"
  if impl[4].kind == nnkPragma:
    for pr in impl[4]:
      let nm = (if pr.kind == nnkExprColonExpr: pr[0] else: pr)
      if nm.kind in {nnkSym, nnkIdent} and
         nm.strVal in ["importc", "importcpp", "importobjc", "dynlib", "header"]:
        return "foreign (importc): its body is not Nim"
  if impl.body.kind == nnkEmpty: return "no body"
  var formals: seq[NimNode]
  for k in 1 ..< impl.params.len:
    if impl.params[k][^2].kind == nnkVarTy: return "a var parameter"
    for j in 0 ..< impl.params[k].len - 2:
      let f = impl.params[k][j]
      # An instance of a generic proc can read as a plain proc whose formals
      # still have the generic parameter's type: its body is the generic's,
      # not typed at the call's type, so it is not inlined.
      if f.getTypeInst.typeKind in {ntyGenericParam, ntyGenericBody, ntyGenericInvocation}:
        return "generic: its formals are not typed at the call's types"
      formals.add f
  if formals.len != actuals.len: return "arity"
  let v = straightLineValue(impl, allowCase = true)
  if v == nil: return "not straight-line (it branches, loops, assigns or returns early)"
  let body = impl.body
  if body.kind == nnkStmtList:
    for k in 0 ..< body.len - 1:
      if body[k].kind == nnkLetSection:
        stmts.add substituteSyms(body[k], formals, actuals)
  value = substituteSyms(v, formals, actuals)
  ""

proc depStrategyOf(f: NimNode): NimNode =
  ## The strategy expression a `flatMap` function returns, when it is one
  ## straight-line value; nil otherwise.
  let u = unwrapValueExpr(f)
  var pn: NimNode
  if u.kind == nnkLambda: pn = u
  elif u.kind == nnkSym and u.symKind == nskProc: pn = u.getImpl
  else: return nil
  if pn.kind notin {nnkLambda, nnkProcDef} or pn.params.len != 2: return nil
  let v = straightLineValue(pn)
  if v != nil: return v
  branchValue(pn)

proc enumDecl(t: NimNode): tuple[readable, valued: bool] =
  ## Whether the declaration of the enum type `t` can be read, and whether it
  ## gives explicit values (a holey or explicitly valued enum, whose ordinal
  ## differs from its member index). `getTypeImpl` rebuilds the members as
  ## bare symbols and never shows an `nnkEnumFieldDef`, so the declaration is
  ## read through the named type's `getImpl`.
  let t = if t.kind == nnkSym: t else: t.getTypeInst
  if t.kind != nnkSym: return (false, true)
  let d = t.getImpl
  if d.kind != nnkTypeDef or d.len < 3 or d[2].kind != nnkEnumTy:
    return (false, true)
  for c in d[2]:
    if c.kind == nnkEnumFieldDef: return (true, true)
  (true, false)

proc enumHasValues(t: NimNode): bool =
  ## True when the enum type `t` is declared with explicit values; an enum
  ## whose declaration cannot be read counts as valued.
  enumDecl(t).valued

proc enumOrdinalTable*[E: enum](): seq[int64] =
  ## RFC-0016 slice 114ab7. The declared ordinals of `E` in member order:
  ## entry `i` is the value `enums[E]()` yields for the drawn index `i`
  ## (the same `enumutils.items` enumeration the strategy samples).
  for e in E.items: result.add int64(ord(e))

proc enumLeafLayout(n: NimNode; table = false): NimNode =
  ## Slice 114u''. The leaf of `enums[E]()`: the draw is the member index.
  ## For a consecutive enum the index is the ordinal (the identity leaf).
  ## Slice 114ab7: with `table`, a holey or explicitly valued enum whose
  ## declaration is readable is a table leaf, the value `lTable[draw]` of its
  ## declared ordinals. nil for anything else (an unreadable declaration, or
  ## a valued enum where no table is admitted: a `flatMap` guard compares
  ## the draw itself).
  let n = unwrapValueExpr(n)
  if n.kind != nnkCall or n.len != 1 or
     not isNelliStrategySym(n[0], ["enums"]): return nil
  let ti = n.getTypeInst
  if ti.kind != nnkBracketExpr or ti.len != 2: return nil
  let impl = ti[1].getTypeImpl
  if impl.kind != nnkEnumTy: return nil
  let d = enumDecl(ti[1])
  if not d.readable: return nil
  if not d.valued:
    return quote do: ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[])
  if not table: return nil
  let e = ti[1]
  quote do:
    ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64, lConjuncts: @[],
                   lTable: enumOrdinalTable[`e`]())

proc enumOrdinal(sym: NimNode): int =
  ## Slice 114u''. The ordinal of an enum field of a consecutive enum (no
  ## explicit values: the `enums` strategy's index is its ordinal); -1 else.
  let impl = sym.getType.getTypeImpl
  if impl.kind != nnkEnumTy or enumHasValues(sym.getTypeInst): return -1
  var idx = -1
  var pos = 0
  for c in impl:
    if c.kind == nnkEmpty: continue
    if c.kind == nnkSym and c.strVal == sym.strVal: idx = pos
    inc pos
  idx

proc intProg(e: NimNode, paramName: string): Option[seq[NimNode]] =
  ## Slice 114u''. A postfix program (`GuardOp` literals) for a pure integer
  ## expression of the parameter: literals, the parameter, a `let` bound to
  ## such an expression, `+ - * div mod shl shr and or xor`, `abs`, unary
  ## minus. The runtime evaluates it concretely over the recorded draw, so a
  ## zero divisor, an overflow or a bad shift declines THAT bind. Anything
  ## else (a call, a `var`, a captured variable) is none.
  let e = unwrapValueExpr(e, vars = false)
  let none0 = none(seq[NimNode])
  let tk = e.getType.typeKind
  if tk notin {ntyInt, ntyInt64, ntyEnum}: return none0
  if e.kind in {nnkIntLit .. nnkInt64Lit} and tk != ntyEnum:
    let v = newLit(e.intVal.int64)
    return some(@[quote do: GuardOp(kind: gkConst, ival: `v`)])
  if e.kind in {nnkIntLit .. nnkInt64Lit} and tk == ntyEnum:
    # An enum constant in a `case` branch is an enum-typed int literal: its
    # value is its ordinal when the enum is consecutive.
    let impl = e.getType.getTypeImpl
    if impl.kind != nnkEnumTy or enumHasValues(e.getTypeInst): return none0
    let v = newLit(e.intVal.int64)
    return some(@[quote do: GuardOp(kind: gkConst, ival: `v`)])
  if e.kind == nnkSym:
    if e.strVal == paramName and e.symKind == nskParam:
      return some(@[quote do: GuardOp(kind: gkX)])
    if e.symKind == nskEnumField:
      let o = enumOrdinal(e)
      if o < 0: return none0
      let v = newLit(o.int64)
      return some(@[quote do: GuardOp(kind: gkConst, ival: `v`)])
    return none0
  if tk == ntyEnum: return none0
  if e.kind == nnkPrefix and e.len == 2 and e[0].kind in {nnkSym, nnkIdent} and
     e[0].strVal == "-":
    let a = intProg(e[1], paramName)
    if a.isNone: return none0
    return some(a.get & @[quote do: GuardOp(kind: gkNeg)])
  if e.kind == nnkCall and e.len == 2 and e[0].kind == nnkSym and
     e[0].strVal == "abs":
    let a = intProg(e[1], paramName)
    if a.isNone: return none0
    return some(a.get & @[quote do: GuardOp(kind: gkAbs)])
  if e.kind == nnkInfix and e.len == 3 and e[0].kind in {nnkSym, nnkIdent}:
    let a = intProg(e[1], paramName)
    let b = intProg(e[2], paramName)
    if a.isNone or b.isNone: return none0
    let kn = case e[0].strVal
      of "+": "gkAdd"
      of "-": "gkSub"
      of "*": "gkMul"
      of "div": "gkDiv"
      of "mod": "gkMod"
      of "shl": "gkShl"
      of "shr": "gkShr"
      of "and": "gkBitAnd"
      of "or": "gkBitOr"
      of "xor": "gkBitXor"
      else: ""
    if kn == "": return none0
    let kid = ident(kn)
    let op = quote do: GuardOp(kind: `kid`)
    return some(a.get & b.get & @[op])
  none0

proc cmpProg(e: NimNode, paramName: string): Option[seq[NimNode]] =
  ## Slice 114u''. A comparison of two `intProg` operands, as a program.
  let none0 = none(seq[NimNode])
  if e.kind != nnkInfix or e.len != 3 or e[0].kind notin {nnkSym, nnkIdent}:
    return none0
  let op = e[0].strVal
  if op notin ["==", "<", "<=", ">", ">="]: return none0
  let a = intProg(e[1], paramName)
  let b = intProg(e[2], paramName)
  if a.isNone or b.isNone: return none0
  let swap = op in [">", ">="]
  let kid = ident(case op
                  of "==": "gkEq"
                  of "<", ">": "gkLt"
                  else: "gkLe")
  let g = quote do: GuardOp(kind: `kid`)
  if swap: some(b.get & a.get & @[g]) else: some(a.get & b.get & @[g])

proc guardOf(e: NimNode, paramName: string): Option[seq[NimNode]] =
  ## Slice 114u'. A postfix guard program (`GuardOp` literals) for a boolean
  ## combination (`and`, `or`, `not`) of affine comparisons of the parameter,
  ## or the parameter itself when it is a bool; none for anything else.
  let e = unwrapValueExpr(e, vars = false)
  let none0 = none(seq[NimNode])
  if e.kind == nnkSym and e.strVal == paramName and
     e.getType.typeKind == ntyBool:
    return some(@[quote do: GuardOp(kind: gkBool)])
  if e.kind == nnkPrefix and e.len == 2 and e[0].kind in {nnkSym, nnkIdent} and
     e[0].strVal == "not":
    let a = guardOf(e[1], paramName)
    if a.isNone: return none0
    return some(a.get & @[quote do: GuardOp(kind: gkNot)])
  if e.kind == nnkInfix and e.len == 3 and e[0].kind in {nnkSym, nnkIdent} and
     e[0].strVal in ["and", "or"]:
    let a = guardOf(e[1], paramName)
    let b = guardOf(e[2], paramName)
    if a.isNone or b.isNone: return none0
    let op = if e[0].strVal == "and": quote do: GuardOp(kind: gkAnd)
             else: quote do: GuardOp(kind: gkOr)
    return some(a.get & b.get & @[op])
  let g = predicateOf(e, paramName)
  if g.isNone: return cmpProg(e, paramName)
  let ga = newLit(g.get.a)
  let gb = newLit(g.get.b)
  let gop = newLit(g.get.op)
  let glit = newLit(g.get.lit)
  some(@[quote do: GuardOp(kind: gkPred,
          pred: PredicateSpec(a: `ga`, b: `gb`, op: `gop`, lit: `glit`))])

type IfArms = object
  ok: bool
  conds, vals: seq[NimNode]
  elseVal: NimNode

proc ifArmsOf(n: NimNode): IfArms =
  ## Slice 114u. The arms of an `if`/`elif`/`else` EXPRESSION (the typed AST
  ## spells the arms `ElifExpr`/`ElseExpr` when parenthesised and
  ## `ElifBranch`/`Else` when not); `ok` is false for any other shape, a
  ## missing `else` included.
  if n.kind != nnkIfExpr or n.len < 2: return
  for k in 0 ..< n.len:
    let b = n[k]
    if k < n.len - 1:
      if b.kind notin {nnkElifExpr, nnkElifBranch} or b.len != 2: return
      result.conds.add b[0]
      result.vals.add b[1]
    else:
      if b.kind notin {nnkElseExpr, nnkElse} or b.len != 1: return
      result.elseVal = b[0]
  result.ok = true

proc foldConst(n: NimNode): Option[tuple[isBool: bool, v: int64]] =
  ## Slice 114u. The compile-time value of an int/bool expression over
  ## literals and `const`s (or `let`s bound to them): `+ - *`, the six
  ## comparisons, `not`, `and`, `or`. Anything else (a parameter, a call, a
  ## `var`) is `none`: the caller declines, never guesses.
  let e = unwrapValueExpr(n, vars = false)
  const none0 = none(tuple[isBool: bool, v: int64])
  case e.kind
  of nnkIntLit .. nnkInt64Lit:
    # A folded `const` of type bool is an int literal typed bool.
    some((e.getType.typeKind == ntyBool, e.intVal.int64))
  of nnkSym:
    if e.symKind == nskEnumField and e.strVal == "true": some((true, 1'i64))
    elif e.symKind == nskEnumField and e.strVal == "false": some((true, 0'i64))
    else: none0
  of nnkPrefix:
    if e.len != 2 or e[0].kind notin {nnkSym, nnkIdent}: return none0
    let a = foldConst(e[1])
    if a.isNone: return none0
    case e[0].strVal
    of "not":
      if a.get.isBool: some((true, 1'i64 - a.get.v)) else: none0
    of "-":
      if not a.get.isBool: some((false, -a.get.v)) else: none0
    else: none0
  of nnkInfix:
    if e.len != 3 or e[0].kind notin {nnkSym, nnkIdent}: return none0
    let a = foldConst(e[1])
    let b = foldConst(e[2])
    if a.isNone or b.isNone or a.get.isBool != b.get.isBool: return none0
    let x = a.get.v
    let y = b.get.v
    if a.get.isBool:
      case e[0].strVal
      of "and": some((true, x and y))
      of "or": some((true, x or y))
      of "==": some((true, int64(x == y)))
      of "!=": some((true, int64(x != y)))
      else: none0
    else:
      case e[0].strVal
      of "+": some((false, x + y))
      of "-": some((false, x - y))
      of "*": some((false, x * y))
      of "==": some((true, int64(x == y)))
      of "!=": some((true, int64(x != y)))
      of "<": some((true, int64(x < y)))
      of "<=": some((true, int64(x <= y)))
      of ">": some((true, int64(x > y)))
      of ">=": some((true, int64(x >= y)))
      else: none0
  else: none(tuple[isBool: bool, v: int64])  # k2: fail-closed: none makes the caller decline the lowering, never guess

proc foldIfArm(n: NimNode): NimNode =
  ## Slice 114u. The arm of an `if` expression whose guards all fold at
  ## compile time, or nil: a guard that does not fold before the first true
  ## one leaves the choice open.
  let arms = ifArmsOf(n)
  if not arms.ok: return nil
  for k in 0 ..< arms.conds.len:
    let c = foldConst(arms.conds[k])
    if c.isNone or not c.get.isBool: return nil
    if c.get.v != 0: return arms.vals[k]
  arms.elseVal

proc parseProductLam(n: NimNode): tuple[ok: bool, comps, vars: seq[NimNode],
                                         last: NimNode] =
  ## The expanded `map(sa, sb, ..)`: `newStrategy(proc(src) = (let v0 =
  ## sa.run(src); ..; <last>))`, with `last` the tuple of the draws or the
  ## combining call.
  let n = unwrapValueExpr(n)
  if n.kind != nnkCall or n.len != 2 or not isNelliStrategySym(n[0], ["newStrategy"]):
    return
  let lam = unwrapValueExpr(n[1])
  if lam.kind != nnkLambda or lam.len < 7: return
  var body = lam[6]
  if body.kind == nnkAsgn and body.len == 2: body = body[1]
  if body.kind notin {nnkStmtListExpr, nnkStmtList} or body.len < 2: return
  var comps, vars: seq[NimNode]
  for k in 0 ..< body.len - 1:
    let st = body[k]
    if st.kind != nnkLetSection or st.len != 1 or st[0].len != 3: return
    let call = st[0][2]
    if call.kind != nnkCall or call.len != 2 or call[0].kind != nnkDotExpr or
       call[0].len != 2 or call[0][1].kind != nnkSym or call[0][1].strVal != "run":
      return
    comps.add call[0][0]
    vars.add st[0][0]
  (true, comps, vars, body[body.len - 1])

proc productComponents(n: NimNode): seq[NimNode] =
  ## The component strategies of an expanded `map(sa, sb, ..)` product (its
  ## tuple form, positional or named), in draw order; empty for any other
  ## shape (the combining-function form included).
  let pl = parseProductLam(n)
  if not pl.ok: return @[]
  let tup = pl.last
  if tup.kind notin {nnkTupleConstr, nnkPar} or tup.len != pl.vars.len: return @[]
  for k in 0 ..< tup.len:
    let e = if tup[k].kind == nnkExprColonExpr: tup[k][1] else: tup[k]
    if e.kind != nnkSym or e != pl.vars[k]: return @[]
  pl.comps

proc objectCtorFits(callee: NimNode, nParams: int): bool =
  ## Slice 114ab. `callee` is a proc (or lambda) that builds an object or
  ## `ref` object of exactly `nParams` fields from its parameters, one per
  ## field, in the type's declaration order, covering every field of a plain
  ## (non-variant, non-subtype) object.
  var fn = fnCalleeOf(callee)
  if fn == nil: return false
  if fn.kind == nnkSym: fn = fn.getImpl
  if fn.kind notin {nnkLambda, nnkProcDef} or fn[2].kind != nnkEmpty:
    return false
  var params: seq[NimNode]
  for i in 1 ..< fn.params.len:
    let d = fn.params[i]
    for j in 0 ..< d.len - 2: params.add d[j]
  if params.len != nParams: return false
  let val = straightLineValue(fn)
  if val == nil or val.kind != nnkObjConstr or val.len != params.len + 1:
    return false
  var impl = val.getTypeImpl
  while impl.kind == nnkRefTy and impl.len == 1: impl = impl[0]
  if impl.kind == nnkSym: impl = impl.getTypeImpl
  if impl.kind == nnkRefTy and impl.len == 1: impl = impl[0]
  if impl.kind == nnkSym: impl = impl.getTypeImpl
  if impl.kind != nnkObjectTy or impl.len < 3 or impl[1].kind != nnkEmpty or
     impl[2].kind != nnkRecList:
    return false
  var fields: seq[string]
  for d in impl[2]:
    if d.kind != nnkIdentDefs: return false
    for j in 0 ..< d.len - 2: fields.add d[j].strVal
  if fields.len != params.len: return false
  for k in 0 ..< params.len:
    let e = val[k + 1]
    if e.kind != nnkExprColonExpr or e[0].kind != nnkSym or
       e[0].strVal != fields[k] or e[1].kind != nnkSym or e[1] != params[k]:
      return false
  true

proc objectProductComponents(n: NimNode): seq[NimNode] =
  ## Slice 114ab. The component strategies of `map(s1, .., sn, ctor)` when
  ## `ctor` builds an object (or `ref` object) from exactly its parameters,
  ## one per field, in the object's declaration order -- the shape `derive`
  ## emits. Such a value IS the product of its components: field `k` is draw
  ## `k`, so it binds as a tuple of those draws. Any other combining function
  ## (a different order, a fixed or computed field, a case object, a subtype)
  ## is empty: the layout declines rather than bind a prefix or a permutation.
  let pl = parseProductLam(n)
  if not pl.ok or pl.vars.len < 2: return @[]
  let call = pl.last
  if call.kind != nnkCall or call.len != pl.vars.len + 1: return @[]
  for k in 0 ..< pl.vars.len:
    if call[k + 1] != pl.vars[k]: return @[]
  if not objectCtorFits(call[0], pl.vars.len): return @[]
  pl.comps

var layoutEnv {.compileTime.}: seq[(NimNode, NimNode)]
  ## The strategy parameters of an `extend` being unrolled, each with the
  ## layout of the strategy it stands for.

proc bracketItems(n: NimNode): seq[NimNode] =
  ## The elements of an `openArray`/`seq` literal argument, or empty.
  var a = n
  while a.kind in {nnkHiddenStdConv, nnkHiddenCallConv, nnkConv}: a = a[^1]
  if a.kind == nnkCall and a.len == 2 and a[0].kind == nnkSym and
     a[0].strVal == "@": a = a[1]
  while a.kind in {nnkHiddenStdConv, nnkHiddenCallConv, nnkConv}: a = a[^1]
  if a.kind == nnkBracket:
    for c in a: result.add c

proc isOptionsProc(s: NimNode, name: string): bool =
  ## Slice 114ab10. `s` is `std/options`' routine `name`, by the file that
  ## declares it (a user routine of the name is not).
  if s.kind != nnkSym or s.strVal != name: return false
  let impl = s.getImpl
  if impl.kind == nnkNilLit: return false
  var f = impl.lineInfoObj.filename
  for c in f.mitems:
    if c == '\\': c = '/'
  const suffix = "/options.nim"
  f.len >= suffix.len and f[f.len - suffix.len .. ^1] == suffix

proc peelConv(n: NimNode): NimNode =
  ## Slice 114ab10. `n` under its type conversions and range checks.
  result = n
  while true:
    case result.kind
    of nnkConv, nnkHiddenSubConv, nnkHiddenStdConv:
      if result.len == 0: return
      result = result[^1]
    of nnkChckRange, nnkChckRange64:
      if result.len == 0: return
      result = result[0]
    else: return  # k2: n/a: the end of the peel; every caller matches the node it returns exactly

proc rangeBoundsOf(t: NimNode): Option[(int64, int64)] =
  ## Slice 114ab10. The literal bounds of an integer `range[lo .. hi]` type.
  let impl = t.getTypeImpl
  var r: NimNode = nil
  if impl.kind == nnkBracketExpr and impl.len == 2: r = impl[1]
  elif impl.kind == nnkRange: r = impl
  if r == nil: return none((int64, int64))
  var lo, hi: Option[int64]
  if r.kind == nnkInfix and r.len == 3:
    lo = intLitOf(r[1]); hi = intLitOf(r[2])
  elif r.kind == nnkRange and r.len == 2:
    lo = intLitOf(r[0]); hi = intLitOf(r[1])
  if lo.isSome and hi.isSome: some((lo.get, hi.get)) else: none((int64, int64))

proc mapFnOf(n: NimNode): tuple[inner, fimpl: NimNode, shape: tuple[ok: bool, paramName: string, body: NimNode]] =
  ## Slice 114ab10. `map(s, f)` with a recoverable unary `f`: `s`, `f`'s
  ## routine and its shape. `inner` is nil for anything else.
  let u = unwrapValueExpr(n)
  if u.kind != nnkCall or u.len != 3 or u[0].kind != nnkSym or
     u[0].strVal != "map": return
  let shape = procShapeOf(u[2])
  if not shape.ok: return
  let fnode = unwrapValueExpr(u[2])
  let fimpl = if fnode.kind == nnkSym: fnode.getImpl else: fnode
  if fimpl.kind notin {nnkLambda, nnkProcDef} or fimpl.params.len != 2:
    return
  (u[1], fimpl, shape)

proc valueMapInner(n: NimNode): NimNode =
  ## Slice 114ab10. `map(s, proc(u: B): T = T(u))` whose function only
  ## converts its parameter to a type of the same value: a `distinct B` (a
  ## distinct's value representation is its base's), or an integer
  ## `range[lo .. hi]` of `B` when `s` draws inside it (`leafDomainOf`, so the
  ## conversion never raises). `s`, else nil.
  let m = mapFnOf(n)
  if m.inner == nil: return nil
  let body = peelConv(m.shape.body)
  if body.kind != nnkSym or body.strVal != m.shape.paramName: return nil
  let pt = m.fimpl.params[1][1]
  let rt = m.fimpl.params[0]
  if pt.kind == nnkEmpty or rt.kind == nnkEmpty: return nil
  let rimpl = rt.getTypeImpl
  if rimpl.kind == nnkDistinctTy and rimpl.len == 1:
    if not sameType(rimpl[0], pt.getTypeInst): return nil
    return m.inner
  if pt.getTypeInst.typeKind notin {ntyInt .. ntyInt64}: return nil
  let rb = rangeBoundsOf(rt)
  if rb.isNone: return nil
  let d = leafDomainOf(m.inner)
  if d.isNone or d.get[0] < rb.get[0] or d.get[1] > rb.get[1]: return nil
  m.inner

proc optionSomeInner(n: NimNode): NimNode =
  ## Slice 114ab10. `map(s, proc(x: T): Option[T] = some(x))`, the some arm
  ## of a derived `Option[T]`: `s`, else nil.
  let m = mapFnOf(n)
  if m.inner == nil: return nil
  let b = m.shape.body
  if b.kind notin nnkCallKinds or b.len != 2: return nil
  var callee = b[0]
  if callee.kind == nnkBracketExpr and callee.len >= 1: callee = callee[0]
  if not isOptionsProc(callee, "some"): return nil
  let a = peelConv(b[1])
  if a.kind != nnkSym or a.strVal != m.shape.paramName: return nil
  m.inner

proc isOptionsNone(v: NimNode): bool =
  ## Slice 114ab10. `v` is `none(T)` / `none[T]()` of `std/options`.
  var v = peelConv(unwrapValueExpr(v, vars = false))
  if v.kind notin nnkCallKinds or v.len < 1: return false
  var callee = v[0]
  if callee.kind == nnkBracketExpr and callee.len >= 1: callee = callee[0]
  isOptionsProc(callee, "none")

proc enumOrdinalOf(enumTy, lab: NimNode): int64 =
  ## Slice 114ab''. The ordinal of the enum member `lab` (a member symbol or
  ## its folded literal) of `enumTy`'s implementation, or -1.
  if lab.kind in {nnkIntLit .. nnkUInt64Lit}: return lab.intVal
  if lab.kind notin {nnkSym, nnkIdent} or enumTy.kind != nnkEnumTy: return -1
  var nextOrd = 0'i64
  for c in enumTy[1 ..^ 1]:
    var name = c
    if c.kind == nnkEnumFieldDef:
      name = c[0]
      if c[1].kind in {nnkIntLit .. nnkUInt64Lit}: nextOrd = c[1].intVal
      elif c[1].kind == nnkTupleConstr and c[1].len == 2 and
           c[1][0].kind in {nnkIntLit .. nnkUInt64Lit}:
        nextOrd = c[1][0].intVal
    if name.kind in {nnkSym, nnkIdent} and name.strVal == lab.strVal:
      return nextOrd
    inc nextOrd
  -1

proc variantCtorTag(val: NimNode, params: seq[NimNode]): (int64, int) =
  ## Slice 114ab''. `val` is `T(kind: <tag>, c1: p1, .., a1: .., ..)` over a
  ## case object `T` with ONE top-level `case` over an enum and no `else:`:
  ## the discriminator a literal member, then exactly `params`, one per
  ## field, the common fields in declaration order then the fields of the
  ## arm `<tag>` selects. The tag's ordinal and the number of common
  ## fields, else `(-1, -1)`.
  result = (-1'i64, -1)
  if val == nil or val.kind != nnkObjConstr or val.len != params.len + 2:
    return
  var impl = val.getTypeImpl
  if impl.kind != nnkObjectTy or impl.len < 3 or impl[1].kind != nnkEmpty or
     impl[2].kind != nnkRecList:
    return
  var common: seq[string]
  var rc: NimNode = nil
  for d in impl[2]:
    case d.kind
    of nnkIdentDefs:
      for j in 0 ..< d.len - 2: common.add d[j].strVal
    of nnkRecCase:
      if rc != nil: return
      rc = d
    else: return  # k2: fail-closed: (-1, -1): not the constructor shape, so variantArmLayoutOf has no layout and the arm declines
  if rc == nil: return
  let disc = val[1]
  if disc.kind != nnkExprColonExpr or disc[0].kind != nnkSym or
     disc[0].strVal != rc[0][0].strVal:
    return
  var tagLit = disc[1]
  while tagLit.kind in {nnkHiddenStdConv, nnkHiddenSubConv, nnkConv} and
        tagLit.len > 0:
    tagLit = tagLit[^1]
  let enumTy = rc[0][1].getTypeImpl
  if enumTy.kind != nnkEnumTy: return
  let tag = enumOrdinalOf(enumTy, tagLit)
  if tag < 0: return
  var armFields: seq[string]
  var found = false
  for br in rc[1 ..^ 1]:
    if br.kind != nnkOfBranch: return
    var hit = false
    for i in 0 ..< br.len - 1:
      if enumOrdinalOf(enumTy, br[i]) == tag: hit = true
    if not hit: continue
    found = true
    let fs = br[^1]
    var defs: seq[NimNode]
    case fs.kind
    of nnkRecList:
      for d in fs:
        if d.kind == nnkIdentDefs: defs.add d
        elif d.kind notin {nnkNilLit, nnkEmpty}: return
    of nnkIdentDefs: defs.add fs
    of nnkNilLit, nnkEmpty: discard
    else: return  # k2: fail-closed: (-1, -1): an arm this cannot read, so variantArmLayoutOf has no layout and the arm declines
    for d in defs:
      for j in 0 ..< d.len - 2: armFields.add d[j].strVal
  if not found: return
  let fields = common & armFields
  if fields.len != params.len: return
  for k in 0 ..< params.len:
    let e = val[k + 2]
    if e.kind != nnkExprColonExpr or e[0].kind != nnkSym or
       e[0].strVal != fields[k] or e[1].kind != nnkSym or e[1] != params[k]:
      return
  result = (tag, common.len)

proc partLayoutOf(n: NimNode): NimNode

proc variantArmLayoutOf(n: NimNode): NimNode =
  ## Slice 114ab''. One arm of a derived case object's per-tag `oneOf`:
  ## `just(T(kind: tag))`, `map(s, ctor)` or `map(s1, .., sn, ctor)` whose
  ## constructor is `variantCtorTag`'s shape. A `clVariantArm` over the
  ## components' layouts, else nil.
  let u = unwrapValueExpr(n)
  if u.kind != nnkCall or u.len < 2: return nil
  var comps: seq[NimNode]
  var val: NimNode = nil
  var params: seq[NimNode]
  if u.len == 2 and isNelliStrategySym(u[0], ["just"]):
    var v = u[1]
    while v.kind in {nnkHiddenStdConv, nnkHiddenSubConv, nnkConv} and v.len > 0:
      v = v[^1]
    val = v
  else:
    var callee: NimNode = nil
    if u.len == 3 and u[0].kind == nnkSym and u[0].strVal == "map":
      comps = @[u[1]]
      callee = u[2]
    else:
      let pl = parseProductLam(n)
      if not pl.ok or pl.vars.len < 2: return nil
      let call = pl.last
      if call.kind != nnkCall or call.len != pl.vars.len + 1: return nil
      for k in 0 ..< pl.vars.len:
        if call[k + 1] != pl.vars[k]: return nil
      comps = pl.comps
      callee = call[0]
    var fn = fnCalleeOf(callee)
    if fn == nil: return nil
    if fn.kind == nnkSym: fn = fn.getImpl
    if fn.kind notin {nnkLambda, nnkProcDef} or fn[2].kind != nnkEmpty:
      return nil
    for i in 1 ..< fn.params.len:
      let d = fn.params[i]
      for j in 0 ..< d.len - 2: params.add d[j]
    if params.len != comps.len: return nil
    val = straightLineValue(fn)
  let (tag, nCommon) = variantCtorTag(val, params)
  if tag < 0: return nil
  var parts: seq[NimNode]
  for c in comps:
    let l = partLayoutOf(c)
    if l == nil: return nil
    parts.add l
  let arr = newTree(nnkBracket, parts)
  let tagLit = newLit(tag)
  let ncLit = newLit(nCommon.int64)
  quote do:
    ConcolicLayout(kind: clVariantArm, parts: @(`arr`), pA: `tagLit`,
                   pB: `ncLit`)

const recursiveUnrollMax = 5

proc layoutOf(n: NimNode): NimNode

proc partLayoutOf(n: NimNode): NimNode =
  ## The layout of one part of a derived object's product: any strategy
  ## `layoutOf` reads, or an enum's index draw (`enums[E]()`; a holey or
  ## valued enum's through its ordinal table, slice 114ab7). Kept out of `layoutOf` itself so
  ## a whole-parameter `enums` or `distinct` strategy binds as it always did.
  let u = unwrapValueExpr(n)
  if u.kind == nnkCall and u.len == 3 and u[0].kind == nnkSym and
     u[0].strVal == "map" and objectCtorFits(u[2], 1):
    # Slice 114ab'. `map(s, ctor)` of a one-field object: the product of `s`.
    let l = partLayoutOf(u[1])
    if l == nil: return nil
    return quote do: ConcolicLayout(kind: clProduct, parts: @[`l`])
  # Slice 114ab10: a `distinct` (or an in-domain `range`) field's conversion
  # map is the layout of the value it converts.
  let conv = valueMapInner(n)
  if conv != nil: return partLayoutOf(conv)
  result = layoutOf(n)
  if result == nil: result = enumLeafLayout(n, table = true)

proc layoutOf(n: NimNode): NimNode =
  ## The `ConcolicLayout` literal of a compound or one-draw strategy, or nil.
  # Slice 114ab10: `map(s, x => some(x))`, the some arm of an `Option[T]`
  # over the payload's layout (before `leafLayoutOf`, which reads the map
  # as an opaque one-draw leaf).
  # Slice 114ab'': one per-tag arm of a derived case object (before
  # `leafLayoutOf`, which reads a one-field arm's map as an opaque leaf).
  let arm = variantArmLayoutOf(n)
  if arm != nil: return arm
  let someInner = optionSomeInner(n)
  if someInner != nil:
    let pl = partLayoutOf(someInner)
    if pl == nil: return nil
    return quote do: ConcolicLayout(kind: clOptSome, parts: @[`pl`])
  let leaf = leafLayoutOf(n)
  if leaf != nil: return leaf
  let n = unwrapValueExpr(n)
  if n.kind == nnkSym:
    for (s, l) in layoutEnv:
      if s == n: return l
    return nil
  # Slice 114u: a branching user combinator whose guards fold at compile time
  # (its arguments are literals or consts) is the selected arm's layout.
  if n.kind == nnkIfExpr:
    let arm = foldIfArm(n)
    if arm == nil: return nil
    return layoutOf(arm)
  # Slice 114ab9: `just(nil)` draws nothing and is nil (a ref field's nil
  # arm). A `just` of any other value is not known to be nil: no layout.
  if n.kind == nnkCall and n.len == 2 and isNelliStrategySym(n[0], ["just"]):
    var v = n[1]
    while v.kind in {nnkHiddenStdConv, nnkHiddenSubConv, nnkHiddenCallConv,
                     nnkConv} and v.len > 0:
      v = v[^1]
    if v.kind == nnkNilLit:
      return quote do: ConcolicLayout(kind: clNil)
    # Slice 114ab10: `just(none(T))`, the none arm of an `Option[T]`.
    if isOptionsNone(n[1]):
      return quote do: ConcolicLayout(kind: clOptNone)
    return nil
  # `oneOf(branches)`: mute booleans, the index, then the chosen branch.
  if n.kind == nnkCall and n.len == 2 and isNelliStrategySym(n[0], ["oneOf"]):
    let items = bracketItems(n[1])
    if items.len == 0: return nil
    var parts: seq[NimNode]
    for it in items:
      let l = layoutOf(it)
      if l == nil: return nil
      parts.add l
    let arr = newTree(nnkBracket, parts)
    return quote do: ConcolicLayout(kind: clOneOf, parts: @(`arr`))
  # `recursive(base, extend, depth)` is `extend` applied `depth` times to
  # `base`: unrolled, each application's parameter standing for the layout
  # built so far. An `extend` whose body is not one straight-line strategy
  # (or a closure value) declines.
  if n.kind == nnkCall and n.len >= 3 and isNelliStrategySym(n[0], ["recursive"]):
    let depthOpt = if n.len >= 4: intLitOf(n[3]) else: some(4'i64)
    if depthOpt.isNone or depthOpt.get < 0 or depthOpt.get > recursiveUnrollMax:
      return nil
    var cur = layoutOf(n[1])
    if cur == nil: return nil
    let ext = unwrapValueExpr(n[2])
    var pn: NimNode
    if ext.kind == nnkLambda: pn = ext
    elif ext.kind == nnkSym and ext.symKind == nskProc: pn = ext.getImpl
    else: return nil
    if pn.kind notin {nnkLambda, nnkProcDef} or pn.params.len != 2 or
       pn.params[1].len != 3 or pn[2].kind != nnkEmpty: return nil
    let body = straightLineValue(pn)
    if body == nil: return nil
    let formal = pn.params[1][0]
    for _ in 0 ..< int(depthOpt.get):
      layoutEnv.add (formal, cur)
      cur = layoutOf(body)
      layoutEnv.setLen layoutEnv.len - 1
      if cur == nil: return nil
    return cur
  # `inner.map(x => a * x + b)` over a layout that is not one draw.
  if n.kind == nnkCall and n.len == 3 and n[0].kind == nnkSym and
     n[0].strVal == "map":
    let shape = procShapeOf(n[2])
    if not shape.ok: return nil
    let fnode = unwrapValueExpr(n[2])
    let fimpl = if fnode.kind == nnkSym: fnode.getImpl else: fnode
    if fimpl.kind notin {nnkLambda, nnkProcDef} or
       fimpl.params[1][1].getTypeInst.typeKind notin {ntyInt .. ntyInt64}:
      return nil
    let aff = affineOf(shape.body, shape.paramName)
    if aff.isNone: return nil
    let inner = layoutOf(n[1])
    if inner == nil: return nil
    let aLit = newLit(aff.get.a)
    let bLit = newLit(aff.get.b)
    return quote do:
      ConcolicLayout(kind: clAffine, parts: @[`inner`], pA: `aLit`, pB: `bLit`)
  var comps = productComponents(n)
  if comps.len == 0: comps = objectProductComponents(n)
  if comps.len > 0:
    var parts: seq[NimNode]
    for c in comps:
      let l = partLayoutOf(c)
      if l == nil: return nil
      parts.add l
    let arr = newTree(nnkBracket, parts)
    return quote do: ConcolicLayout(kind: clProduct, parts: @(`arr`))
  if n.kind != nnkCall or n.len < 1: return nil
  # A user combinator that is one straight-line strategy expression.
  let inlined = userStrategyBody(n)
  if inlined != nil:
    inc userComboDepth
    let r = layoutOf(inlined)
    dec userComboDepth
    return r
  # `flatMap(s, f)`: the first draw is read by `f` alone, the property sees
  # only the dependent strategy's value, so a flip never moves it.
  var firstLeaf = if isNelliStrategySym(n[0], ["flatMap"]) and n.len == 3:
                    leafLayoutOf(n[1]) else: nil
  let enumFirst = (if firstLeaf == nil and n.len == 3 and
                      isNelliStrategySym(n[0], ["flatMap"]):
                     enumLeafLayout(n[1]) else: nil)
  if isNelliStrategySym(n[0], ["flatMap"]) and n.len == 3 and
     (firstLeaf != nil or enumFirst != nil):
    let dep = depStrategyOf(n[2])
    if dep == nil: return nil
    if firstLeaf == nil and dep.kind != nnkIfExpr: return nil
    if firstLeaf == nil: firstLeaf = enumFirst
    if dep.kind == nnkIfExpr:
      # Slice 114u: one layout per arm; the runtime binds the arm the
      # recorded first draw selects (`clThen` pins that draw).
      let shape = procShapeOf(n[2])
      let arms = ifArmsOf(dep)
      if not shape.ok or not arms.ok: return nil
      var parts = @[firstLeaf]
      var gs: seq[NimNode]
      # Slice 114w': the arms' element filters on the parameter are stated
      # against the first draw, which the runtime keeps PINNED to its recorded
      # value while guards exist (the arm bound is the one that value selects).
      # `var`, not `let`: the compile-time VM aliases a `let` copy of a global
      # string, so the assignment below would rewrite the "saved" value too and
      # the restore would leave the binder set for the next strategy laid out.
      var savedArmBinder = flatMapBinder
      flatMapBinder = shape.paramName
      defer: flatMapBinder = savedArmBinder
      for k in 0 ..< arms.conds.len:
        let g = guardOf(arms.conds[k], shape.paramName)
        if g.isNone: return nil
        let opArr = newTree(nnkBracket, g.get)
        gs.add quote do: @(`opArr`)
        let l = layoutOf(arms.vals[k])
        if l == nil: return nil
        parts.add l
      let le = layoutOf(arms.elseVal)
      if le == nil: return nil
      parts.add le
      let parr = newTree(nnkBracket, parts)
      let garr = newTree(nnkBracket, gs)
      return quote do:
        ConcolicLayout(kind: clThen, parts: @(`parr`), guards: @(`garr`))
    # `var`, not `let`: the compile-time VM aliases a `let` copy of a global
    # string, so the assignment below would rewrite the "saved" value too and
    # the restore would leave the binder set for the next strategy laid out.
    var savedBinder = flatMapBinder
    let depShape = procShapeOf(n[2])
    flatMapBinder = if depShape.ok: depShape.paramName else: ""
    let inner = layoutOf(dep)
    flatMapBinder = savedBinder
    if inner == nil: return nil
    let pre = firstLeaf
    return quote do: ConcolicLayout(kind: clThen, parts: @[`pre`, `inner`])
  # `tables(k, v, ..)` and `sets(e, ..)` of one-draw leaves: the draws are a
  # continue boolean and the entry, as a list's, folded through the insert.
  # The literal `maxSize` (default 16) bounds the entries a flip may add; a
  # spelling that is not a literal leaves it unknown (0: no growth).
  # Slice 114ac: `orderedTables` draws as `tables` does; the binding reads
  # the parameter's flavor and carries the insertion order for it.
  if isNelliStrategySym(n[0], ["tables", "orderedTables"]) and n.len >= 3:
    let kl = leafLayoutOf(n[1])
    let vl = leafLayoutOf(n[2])
    if kl == nil or vl == nil: return nil
    let mx = if n.len >= 5: intLitOf(n[4]) else: some(16'i64)
    let mxLit = newLit(int(mx.get(0)))
    return quote do:
      ConcolicLayout(kind: clTable, parts: @[`kl`, `vl`], listMax: `mxLit`)
  # Slice 114ac'': `orderedSets` draws as `sets` does; the binding reads
  # the parameter's type (an OrderedSet is the ordered map, `tOrderedSet`).
  if isNelliStrategySym(n[0], ["sets", "orderedSets"]) and n.len >= 2:
    let el = leafLayoutOf(n[1])
    if el == nil: return nil
    let mx = if n.len >= 4: intLitOf(n[3]) else: some(16'i64)
    let mxLit = newLit(int(mx.get(0)))
    return quote do:
      ConcolicLayout(kind: clSet, parts: @[`el`], listMax: `mxLit`)
  if isNelliStrategySym(n[0], ["lists", "arrays"]) and n.len >= 2:
    let el = layoutOf(n[1])
    if el == nil: return nil
    if n[0].strVal == "lists":
      let mx = if n.len >= 4: intLitOf(n[3]) else: none(int64)
      let mxLit = newLit(int(mx.get(0)))
      return quote do: ConcolicLayout(kind: clList, parts: @[`el`], listMax: `mxLit`)
    return quote do: ConcolicLayout(kind: clRepeat, parts: @[`el`])
  if isNelliStrategySym(n[0], ["bytes"]):
    # `lists(integers(0, 255), ..)` mapped elementwise to `byte`: each
    # element is its draw.
    let mx = if n.len >= 3: intLitOf(n[2]) else: none(int64)
    let mxLit = newLit(int(mx.get(0)))
    return quote do:
      ConcolicLayout(kind: clList, listMax: `mxLit`,
                     parts: @[ConcolicLayout(kind: clLeaf, lA: 1'i64, lB: 0'i64,
                                             lConjuncts: @[], lHasDom: true,
                                             lLo: 0'i64, lHi: 255'i64)])
  nil

proc compoundLayoutOf(n: NimNode): NimNode =
  ## A layout worth a `cbLayout` binding: a product, array or list (a
  ## one-draw leaf keeps the scalar descriptor), or nil.
  let n2 = unwrapValueExpr(n)
  if leafLayoutOf(n2) != nil: return nil
  layoutOf(n2)

# --- missing-libz3 degradation (S1b2) ----------------------------------------

proc guardSolverUnavailable*(inner: ConcolicBridgeEntry): ConcolicBridgeEntry =
  ## RFC-z3-optional S1b2. Wrap a concolic bridge so that a solver that
  ## cannot be LOADED degrades the assist instead of killing the campaign.
  ##
  ## The baseline this replaces is a hard abort: neither `tryConcolicBridge`
  ## nor `runConcolicFlipImpl` has a `try`/`except`, and `SoftlinkError` is
  ## not a `Z3Error`, so the walker's own Z3-error policy does not sit on
  ## this path at all. A consumer who opted into the assist on a machine
  ## where `libz3` will not load lost their whole fuzzing campaign to an
  ## OPTIONAL feature.
  ##
  ## **Only `SoftlinkError` is caught, deliberately.** Catching
  ## `CatchableError` would contradict the tree's standing policy that
  ## walker `ValueError`/`AssertionDefect` are real bugs and must propagate
  ## — and would have masked exactly the R1 `materializeConcolicModel`
  ## `ValueError` class `tfuzzconcolicbridge_real.nim` exists to prove
  ## aborts loudly. "The library is missing" and "the solver computed
  ## something wrong" are not the same event and must not share a handler.
  ##
  ## **The latch is what makes this cheap.** A bridge is offered up to
  ## `maxBranchAttempts` times per stall round, every stall round; without
  ## a latch a broken load is re-attempted (and re-raised, and re-caught)
  ## hundreds of times across one campaign. After the first failure the
  ## wrapper answers `cfoSolverUnavailable` directly and never re-enters
  ## `inner`. It suppresses the RE-ATTEMPT, not the REPORTING: every
  ## subsequent call still folds an outcome, so the yield tally records how
  ## often the assist was actually wanted, not just that it broke once.
  ##
  ## Latch scope is one wrapped bridge, i.e. one assist value. Since
  ## `fuzzConcolic`/`concolicAssist` build a fresh assist per call site,
  ## that is per-campaign in every ordinary use.
  ##
  ## Exported rather than buried inside the macro's codegen so a test can
  ## drive the REAL guard around a fake raising bridge — the degrade is
  ## then falsifiable in a container that ships libz3, which is every
  ## container this project has (`tests/tfuzzconcolicdegrade.nim`).
  var unavailable = false
  result = proc(trace: seq[ChoiceNode];
                targetBranchIndex: int): ConcolicBridgeResult {.closure.} =
    if unavailable:
      return ConcolicBridgeResult(flip: oneShotFlip(cfoSolverUnavailable, ccoNotApplicable),
                                  construct: wckIf)
    try:
      inner(trace, targetBranchIndex)
    except SoftlinkError:
      unavailable = true
      ConcolicBridgeResult(flip: oneShotFlip(cfoSolverUnavailable, ccoNotApplicable),
                           construct: wckIf)

# --- the assist builder ------------------------------------------------------

type MappedPlan = object
  ## RFC-0016 HRV-13e item 2. A strategy whose value is a user function of its
  ## draws is walked through a wrapper property over the draws, so the walker
  ## reads the function: `proc(t: Draws) = prop(f(t))`.
  ok: bool
  defs: seq[NimNode]   ## the lifted function and the wrapper
  wrapSym: NimNode
  layout: NimNode

proc mappedPlanOf(strat, propSym: NimNode): MappedPlan =
  let n = unwrapValueExpr(strat)
  var fn: NimNode
  var paramTy: NimNode
  var layout: NimNode
  var combine = false
  let pl = parseProductLam(n)
  if pl.ok and pl.last.kind == nnkCall and pl.last.len == pl.vars.len + 1 and
     pl.vars.len >= 2:
    for k in 0 ..< pl.vars.len:
      if pl.last[k + 1] != pl.vars[k]: return
    fn = pl.last[0]
    var parts, tys: seq[NimNode]
    for k in 0 ..< pl.vars.len:
      let l = partLayoutOf(pl.comps[k])
      if l == nil: return
      parts.add l
      tys.add pl.vars[k].getTypeInst
    let arr = newTree(nnkBracket, parts)
    layout = quote do: ConcolicLayout(kind: clProduct, parts: @(`arr`))
    paramTy = newTree(nnkTupleConstr, tys)
    combine = true
  elif n.kind == nnkCall and n.len == 3 and isNelliStrategySym(n[0], ["map"]) and
       objectCtorFits(n[2], 1):
    # Slice 114ab'. A one-field object: the product of its one draw.
    fn = n[2]
    let l = partLayoutOf(n[1])
    if l == nil: return
    layout = quote do: ConcolicLayout(kind: clProduct, parts: @[`l`])
    let st = n[1].getTypeInst
    if st.kind != nnkBracketExpr or st.len != 2: return
    paramTy = newTree(nnkTupleConstr, @[st[1]])
    combine = true
  elif n.kind == nnkCall and n.len == 3 and isNelliStrategySym(n[0], ["map"]):
    # `map(s, f)` over a compound `s` (a leaf keeps the scalar descriptor).
    if compoundLayoutOf(n[1]) == nil: return
    layout = compoundLayoutOf(n[1])
    fn = n[2]
    let st = n[1].getTypeInst
    if st.kind != nnkBracketExpr or st.len != 2: return
    paramTy = st[1]
  else:
    return
  let fcallee = fnCalleeOf(fn)
  if fcallee == nil:
    hint("concolicAssist: the combining function is not a named proc or a " &
         "lambda (an overload the strategy's types leave open, or a closure " &
         "value): not walked", strat)
    return
  let t = genSym(nskParam, "nelliDraws")
  let wrap = genSym(nskProc, "nelliMappedProp")
  var wbody = newStmtList()
  var fsym = fcallee
  if fcallee.kind == nnkLambda:
    fsym = genSym(nskLet, "nelliMapFn")
    wbody.add newLetStmt(fsym, fcallee)
  var call = newCall(fsym)
  var actuals: seq[NimNode]
  if combine:
    for k in 0 ..< paramTy.len: actuals.add newTree(nnkBracketExpr, t, newLit(k))
  else:
    actuals.add t
  for a in actuals: call.add a
  var inlinedValue: NimNode = nil
  if fcallee.kind == nnkSym:
    var pre: seq[NimNode]
    let why = inlineNamedCombiner(fcallee, actuals, pre, inlinedValue)
    if why.len == 0:
      for st in pre: wbody.add st
    else:
      inlinedValue = nil
      hint("concolicAssist: the combining proc `" & fcallee.strVal &
           "` is not walked: " & why, strat)
  # The value is bound before the property reads it: the walker takes a call
  # in argument position only through a binding it can name.
  let val = genSym(nskLet, "nelliMapped")
  wbody.add newLetStmt(val, (if inlinedValue != nil: inlinedValue else: call))
  wbody.add newCall(propSym, val)
  let wdef = quote do:
    proc `wrap`(`t`: `paramTy`) = `wbody`
  result.defs.add wdef
  result.wrapSym = wrap
  result.layout = layout
  result.ok = true

type
  FlipMemo* = object
    ## RFC-0016 HRV-13h (slice 114g). The flips one `concolicAssist` bridge
    ## has solved, by identity of the flip. A flip is a function of the
    ## property and bindings (fixed by the bridge), the trace, the target
    ## index and the solve bounds (fixed by the bridge's macro defaults), so
    ## the key is the trace's bytes and the target; the solves are bounded by
    ## a step limit, so the same flip gets the same verdict. Owned by one
    ## bridge, so it lives and dies with one run.
    keys: seq[string]
    results: seq[ConcolicFlipResult]

proc flipMemoKey(trace: seq[ChoiceNode]; target: int): string =
  var b = toBytes(trace)
  result = newString(b.len)
  for i, x in b: result[i] = char(x)
  result.add "|" & $target

proc memoLookup*(m: var FlipMemo; trace: seq[ChoiceNode]; target: int;
                 hit: var ConcolicFlipResult): bool =
  ## A hit is the stored result, answering without a solve: the attempt still
  ## counts in the outcome tallies it carries (`byOutcome`, `byCoverage`),
  ## `solvesRun` is 0 and `memoHits` 1.
  let k = flipMemoKey(trace, target)
  let i = m.keys.find(k)
  if i < 0: return false
  hit = m.results[i]
  hit.flipCounters.solvesRun = 0
  hit.flipCounters.memoHits = 1
  true

proc memoStore*(m: var FlipMemo; trace: seq[ChoiceNode]; target: int;
                r: ConcolicFlipResult; started: MonoTime;
                z3TimeoutMs: uint; queryTimeoutMs: uint) =
  ## Remember `r` only when no wall clock can have shaped it: no `z3TimeoutMs`,
  ## and the whole flip (collect, every solve, the replay) finished inside the
  ## settings' `queryTimeoutMs` (0 means none), so no solve was cut by it.
  if z3TimeoutMs != 0'u: return
  if queryTimeoutMs != 0'u and
     (getMonoTime() - started).inMilliseconds >= int64(queryTimeoutMs): return
  let k = flipMemoKey(trace, target)
  if k in m.keys: return
  m.keys.add k
  m.results.add r

proc newFlipQueryMemo*(): FlipQueryMemo = FlipQueryMemo()

proc memoizedFlipBridge*(solve: proc (trace: seq[ChoiceNode]; target: int;
                                      queryMemo: FlipQueryMemo
                                     ): ConcolicFlipResult {.closure.};
                         queryMemo: FlipQueryMemo;
                         z3TimeoutMs: uint; queryTimeoutMs: uint
                        ): ConcolicBridgeEntry =
  ## The bridge of one `concolicAssist`: `solve` behind the flip memo. The memo
  ## is a local of THIS proc, so the returned closure's environment owns it
  ## and it lives as long as the bridge does (the generated code must not
  ## declare it itself: see `concolicAssistImpl`).
  var memo: FlipMemo
  result = proc (trace: seq[ChoiceNode];
                 targetBranchIndex: int): ConcolicBridgeResult {.closure.} =
    var flip: ConcolicFlipResult
    if not memo.memoLookup(trace, targetBranchIndex, flip):
      let started = getMonoTime()
      flip = solve(trace, targetBranchIndex, queryMemo)
      memo.memoStore(trace, targetBranchIndex, flip, started,
                     z3TimeoutMs, queryTimeoutMs)
    ConcolicBridgeResult(flip: flip, construct: wckIf)

proc drawMapOf*[T](s: Strategy[T]): ConcolicDrawMap =
  ## RFC-0016 HRV-114v. The strategy's own value for one recorded integer
  ## draw: `s` run on a replay of that node. This is how an opaque `map` (a
  ## closure VALUE whose body the walker cannot read) is still evaluated by
  ## the assist, concretely. It calls the user's closure once per evaluation,
  ## the way generation already does; a raise, a rejection or a run that does
  ## not consume exactly one draw is `ok = false` (the assist declines), and
  ## nothing here ever raises. Only an integer-valued strategy has one.
  when T is SomeInteger:
    result = proc (node: ChoiceNode): tuple[ok: bool, val: int64] {.closure.} =
      try:
        var src = newReplaySource(@[node])
        let v = s.run(src)
        if src.recorded.len == 1: (true, int64(v))
        else: (false, 0'i64)
      except CatchableError, Defect:
        (false, 0'i64)
  else:
    result = nil

proc drawMapFOf*[T](s: Strategy[T]): ConcolicDrawMapF =
  ## RFC-0016 HRV-114v'. `drawMapOf` for a float-valued strategy.
  when T is SomeFloat:
    result = proc (node: ChoiceNode): tuple[ok: bool, val: float64] {.closure.} =
      try:
        var src = newReplaySource(@[node])
        let v = s.run(src)
        if src.recorded.len == 1: (true, float64(v))
        else: (false, 0.0)
      except CatchableError, Defect:
        (false, 0.0)
  else:
    result = nil

proc drawMapSOf*[T](s: Strategy[T]): ConcolicDrawMapS =
  ## RFC-0016 HRV-114v'. `drawMapOf` for a string-valued strategy.
  when T is string:
    result = proc (node: ChoiceNode): tuple[ok: bool, val: string] {.closure.} =
      try:
        var src = newReplaySource(@[node])
        let v = s.run(src)
        if src.recorded.len == 1: (true, v)
        else: (false, "")
      except CatchableError, Defect:
        (false, "")
  else:
    result = nil

proc concolicAssistImpl(strat, prop, stallRoundsExpr, maxBranchAttemptsExpr: NimNode): NimNode =
  ## RFC-z3-optional: build a `ConcolicAssist` — a real, Z3-backed
  ## `ConcolicBridgeEntry` plus the activation policy that makes it fire —
  ## from the captured strategy/property expressions.
  ##
  ## The emitted closure is the same one `fuzzmacro` emits today (S1a is a
  ## copy), with one deliberate difference: it is a VALUE the caller holds,
  ## not something core wires behind their back.
  ##
  ## CORRECTION (RFC-z3-optional R1-4): this doc used to describe a
  ## `paramCount` dispatch with two arms here — a `paramCount == 1` arm
  ## using G6's classified transparency binding, and a `paramCount != 1`
  ## arm keeping a pre-G6 minimal positional `cbDrawLinked` list, both
  ## "reproduced" from `fuzzMacroImpl`. The `!= 1` arm was dead code: every
  ## property that reaches a campaign is funneled through
  ## `inProcessTarget*[T](prop: proc(x: T))` (`fuzz.nim`), arity exactly 1,
  ## unconditionally, so `paramCount` could never actually be anything but
  ## 1 here — a 2+-parameter property fails to compile at that
  ## macro-internal `inProcessTarget(...)` line first, with an error that
  ## does not name the real constraint. `requireSingleParam` (below) now
  ## rejects that shape at THIS call site, before any of this runs, with a
  ## message that does. The single-classifier path is the only one left.
  requireSingleParam(prop, propFormalParams(prop), "concolicAssist")
  let (liftedDef, propSym) = liftPropIfNeeded(prop)

  var stmts = newStmtList()
  # RFC §The coherence invariant: `concolicAssist` performs its OWN lift of
  # an inline-lambda property, so the walker walks a distinct-but-identical
  # symbol from the one `fuzz` lifts. Sound (same AST), and compile-time
  # only — the generated closure evaluates neither `strat` nor `prop`.
  if liftedDef.kind != nnkEmpty:
    stmts.add liftedDef

  # RFC-0016 HRV-13d: a compound strategy binds from its draw layout.
  var layoutNode = compoundLayoutOf(strat)
  var walkSym = propSym
  let mapped = mappedPlanOf(strat, propSym)
  if mapped.ok:
    for d in mapped.defs: stmts.add d
    walkSym = mapped.wrapSym
    layoutNode = mapped.layout
  let predictLit = newLit(mapped.ok)
  var drawMapSym, drawMapFSym, drawMapSSym: NimNode = nil
  let bindingNode =
    if layoutNode != nil:
      quote do: ConcolicParamBinding(kind: cbLayout, layout: `layoutNode`,
                                     predictOutput: `predictLit`)
    else:
      let desc = classifyStrategyExpr(strat)
      let base = bindingExprFor(desc, newLit(0))
      # Slice 114w6': a boolean filter chain over one `integers(..)` draw the
      # single-comparison classifier declined: the same clause list the
      # element filters carry (`binderLeafOf`, with no enclosing binder).
      let bl = if desc.kind == dkOpaque: binderLeafOf(strat, "")
               else: none(BinderLeaf)
      if bl.isSome and bl.get.conj.len > 0:
        let tA = newLit(bl.get.lA)
        let tB = newLit(bl.get.lB)
        let cs = newTree(nnkBracket, bl.get.conj)
        quote do: ConcolicParamBinding(kind: cbTransformLinked, tDrawIndex: 0,
                                       tA: `tA`, tB: `tB`, tConjuncts: @(`cs`))
      elif desc.kind == dkOpaque:
        # HRV-114v: the strategy value is in hand, so the opaque map can be
        # evaluated and inverted instead of assumed away.
        drawMapSym = genSym(nskLet, "nelliDrawMap")
        drawMapFSym = genSym(nskLet, "nelliDrawMapF")
        drawMapSSym = genSym(nskLet, "nelliDrawMapS")
        let dm = drawMapSym
        let dmf = drawMapFSym
        let dms = drawMapSSym
        quote do:
          block:
            var nelliB = `base`
            nelliB.drawMap = `dm`
            nelliB.drawMapF = `dmf`
            nelliB.drawMapS = `dms`
            nelliB
      else:
        base
  if drawMapSym != nil:
    stmts.add newLetStmt(drawMapSym, newCall(bindSym"drawMapOf", strat))
    stmts.add newLetStmt(drawMapFSym, newCall(bindSym"drawMapFOf", strat))
    stmts.add newLetStmt(drawMapSSym, newCall(bindSym"drawMapSOf", strat))
  # The solve is a closure literal handed straight to `memoizedFlipBridge`,
  # and the bridge the call returns goes straight into the `ConcolicAssist`:
  # no `var`/`let` of this block holds anything the bridge reads. The memo is
  # a local of that proc, so the closure's environment owns it. A memo
  # declared HERE (a `var` of the generated block) is destroyed at the end of
  # that block while the bridge, which outlives it, still reads it: at module
  # level a block-scoped `var` is not lifted into an environment.
  # RFC-0016 HRV-13h cost: the bridge's flip-query verdicts, shared by every
  # flip the bridge asks (a flip's context is fresh, its query often the same
  # as the last trace's). A ref, so the bridge's closure and the assist's
  # `queryMemo` (the tallies a test reads) share one object.
  let queryMemoSym = genSym(nskLet, "nelliQueryMemo")
  stmts.add newLetStmt(queryMemoSym, newCall(bindSym"newFlipQueryMemo"))
  stmts.add quote do:
    ConcolicAssist(
      queryMemo: `queryMemoSym`,
      bridge: guardSolverUnavailable(memoizedFlipBridge(
        proc (nelliTrace: seq[ChoiceNode];
              nelliTargetBranchIndex: int;
              nelliQueryMemo: FlipQueryMemo): ConcolicFlipResult {.closure.} =
          let nelliBindings = @[`bindingNode`]
          concolicFlip(`walkSym`, nelliTrace, nelliBindings, nelliTargetBranchIndex,
                       queryMemo = nelliQueryMemo),
        `queryMemoSym`, defaultZ3TimeoutMs, defaultSymexSettings().budget.queryTimeoutMs)),
      stallRounds: `stallRoundsExpr`,
      maxBranchAttempts: `maxBranchAttemptsExpr`)

  result = stmts

macro concolicAssist*(strat, prop: typed;
                      stallRounds: untyped = 1;
                      maxBranchAttempts: untyped = 8): ConcolicAssist =
  ## Build the concolic assist for one `(strategy, property)` pair.
  ##
  ##     import nelli
  ##     import nelli/concolic
  ##
  ##     let assist = concolicAssist(integers(0, 0xFFFFFFFF), magicGate)
  ##
  ## **Argument order is `(strat, prop)`, matching `fuzz`.** A transposition
  ## across the two spellings is the coherence bug (the assist classifies
  ## bindings from one strategy chain while the campaign draws from
  ## another) with a worse error message.
  ##
  ## `strat`/`prop` are independent `typed` macro parameters, so they carry
  ## the same overloaded-proc / generic-proc resolution constraints
  ## `fuzz(...)`'s own arguments carry today: a bare overloaded name with no
  ## disambiguating context can fail to resolve.
  ##
  ## `stallRounds` defaults to `1`, not `0`: an assist you went out of your
  ## way to build is an assist you want to fire. The defaults are the active
  ## values, by design.
  concolicAssistImpl(strat, prop, stallRounds, maxBranchAttempts)

template fuzzConcolic*(s, p: untyped; settings: untyped = FuzzSettings();
                       stallRounds: untyped = 1;
                       maxBranchAttempts: untyped = 8): FuzzReport =
  ## **The default form for concolic-assisted fuzzing.**
  ##
  ##     import nelli
  ##     import nelli/concolic
  ##
  ##     let report = fuzzConcolic(integers(0, 0xFFFFFFFF), magicGate,
  ##                               FuzzSettings(seed: 42'u64, maxIterations: 60))
  ##
  ## Identical to `fuzz(s, p, settings, assist = concolicAssist(s, p, ...))`,
  ## and that is the point: `s` and `p` are named ONCE and generated TWICE,
  ## so the strategy the campaign draws from and the strategy the assist
  ## classifies bindings for cannot diverge. That is not a style preference
  ## — it is what makes the common path correct by construction (RFC
  ## §The coherence invariant).
  ##
  ## It also stops a real strategy expression from being written twice at
  ## one call site: `integers(0, 1000).map(proc(x: int): int = x * 2 + 1)`
  ## is a mouthful once.
  ##
  ## The double substitution is compile-time only. `concolicAssist` consumes
  ## `s` and `p` during classification and parse; the closure it generates
  ## evaluates neither, so there is no runtime double evaluation. An inline
  ## lambda `p` is lifted twice — once by `fuzz`, once by `concolicAssist`
  ## — which is sound (same AST, distinct-but-identical symbols) and worth
  ## knowing when reading expanded code.
  ##
  ## Defaults are the ACTIVE values: `stallRounds = 1`. Calling this and
  ## getting an inert campaign is not a state this API spells.
  fuzz(s, p, settings, assist = concolicAssist(s, p, stallRounds, maxBranchAttempts))

# =============================================================================
# RFC-0005 S8ah -- see `symex.nim`'s own trailing block for the full
# rationale (opt-in via `-d:nelliVmAliasAudit`, zero cost when off).
# `concolic.nim` gets its OWN copy, not `symex.nim`'s: this module is the
# only place in the 16-file scope that itself `import ./symex`s
# (RFC-z3-optional's documented seam), so `vm_alias_guard.nim` cannot
# `{.all.}}` import it without creating a cycle (vm_alias_guard -> concolic
# -> symex -> vm_alias_guard) -- see vm_alias_guard.nim's own header. Self-
# audit needs no `{.all.}}` import to reflect on this module's own routines.
when defined(nelliVmAliasAudit):
  import std/strutils
  import ./smt/vm_alias_guard

  const concolicSelfNames = extractTopLevelNames(currentSourcePath())
  vmGuardAuditNames(concolicSelfNames, "concolic.nim")

  const concolicSelfLetHits = block:
    var dedup: seq[string]
    for h in vmGuardLetHits:
      if h.startsWith("concolic.nim:") and h notin dedup: dedup.add h
    dedup

  const concolicSelfParamHits = block:
    var dedup: seq[string]
    for h in vmGuardParamHits:
      if h.startsWith("concolic.nim:") and h notin dedup: dedup.add h
    dedup

  const concolicSelfReachHits = block:
    var dedup: seq[string]
    for h in vmGuardReachHits:
      if h.startsWith("concolic.nim:") and h notin dedup: dedup.add h
    dedup

  # No hazard has ever been found in concolic.nim's own scope (S8x/S8ab/
  # S8af never separately called it out, and S8ah's own mechanical run
  # found none either -- see the RFC note). Empty on purpose: a future
  # value-typed save/restore added here must fail closed, same as every
  # other file in scope.
  const concolicSelfLetAllowlist: seq[string] = @[]

  static:
    var unexpectedLets: seq[string]
    for h in concolicSelfLetHits:
      if h notin concolicSelfLetAllowlist: unexpectedLets.add vmGuardLetWithLoc(h)
    var reachableGenerics: seq[string]
    for h in concolicSelfReachHits:
      let genericKey = h.split(" -> ")[^1]
      if genericKey notin reachableGenerics: reachableGenerics.add genericKey
    var unforced: seq[string]
    for g in reachableGenerics:
      if g notin vmGuardForcedGenerics: unforced.add g
    vmGuardRecordScope("concolic.nim", vmGuardWalkErrs, unexpectedLets,
      concolicSelfParamHits, unforced)
