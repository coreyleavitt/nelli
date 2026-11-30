## Symex Phase 2 — interval/range tracking + abstraction-soundness proofs.
##
## Per ADR-0001, the walker's default mode (`isOptimised`) abstracts
## fixed-width Nim integers to `Z3Int` *when a static range analysis
## proves the abstraction sound* — i.e. proves that the BV semantics
## and Int semantics agree over the variable's reachable values.
##
## This module is **pure** (no Z3 dependency). It defines `Interval`
## over `int64`, sound interval arithmetic, the BV-window
## containment predicate `fitsBVWindow`, and `tryEvalInterval`, which
## propagates intervals through an IR expression and returns `none`
## the moment it hits an operation that breaks abstraction (notably
## bit-twiddling on integer types).
##
## The current cycle uses only `Interval` itself + the "from-`range`-
## type" constructor (`fromTypeRange`). Cycles 5+ wire in the
## proof-and-promote machinery.

import std/options
import std/sets
import std/tables
import ./types

type
  RangeMap* = Table[string, Interval]

# `Interval`, `AbstractionEvidence`, `AbstractionEntry`, `AbstractionLog`
# live in `types.nim` — this module imports them and adds the pure
# arithmetic / containment / propagation surface on top.

# ---- Constructors -----------------------------------------------------------

proc interval*(lo, hi: int64): Interval =
  Interval(lo: lo, hi: hi)

proc isEmpty*(i: Interval): bool {.inline.} =
  i.lo > i.hi

proc `$`*(i: Interval): string =
  "[" & $i.lo & ".." & $i.hi & "]"

# ---- BV-window containment --------------------------------------------------
#
# For width W signed:   window = [-2^(W-1), 2^(W-1) - 1]
# For width W unsigned: window = [0,         2^W - 1]
#
# An Interval fits the BV window iff its lo/hi are within these
# bounds — which is exactly the condition under which the BV
# semantics and the unbounded-Int semantics coincide.

proc bvWindow*(width: int, signed: bool): Interval =
  ## Closed interval `[lo, hi]` containing all bit-patterns of the
  ## given width interpreted under the given signedness. For width 64
  ## the unsigned upper bound `2^64 - 1` doesn't fit `int64` — we
  ## clamp to `int64.high` and rely on the BV floor in the runtime
  ## for any value above that.
  if signed:
    if width >= 64:
      interval(low(int64), high(int64))
    else:
      let lo = -(1'i64 shl (width - 1))
      let hi =  (1'i64 shl (width - 1)) - 1
      interval(lo, hi)
  else:
    if width >= 64:
      # 2^64 - 1 doesn't fit int64; we cap at int64.high. This means
      # an Interval ranging up to int64.high abstracts soundly even
      # for uint64, but anything claiming to reach higher fails the
      # window check below.
      interval(0'i64, high(int64))
    else:
      interval(0'i64, (1'i64 shl width) - 1)

proc fitsBVWindow*(i: Interval, ty: IRType): bool =
  if ty.kind != itInt: return false
  if i.isEmpty: return false
  let w = bvWindow(ty.width, ty.signed)
  i.lo >= w.lo and i.hi <= w.hi

# ---- Interval arithmetic ----------------------------------------------------
#
# The abstract domain is `Interval ∪ {⊤}`, with `⊤` spelled
# `none(Interval)` — "this value could be anything". Every operation is a
# SOUND over-approximation: the returned interval contains every possible
# result when the operands range over their input intervals, and any case
# the domain cannot represent degrades to `⊤` rather than to a wrong
# answer.
#
# Issue #161 slice 2: the bounds themselves live in `int64`, so the
# ANALYSIS's own arithmetic can overflow — `[0..4e9] * [0..4e9]` needs
# 1.6e19, which `int64` cannot hold. Under Nim's default (and `-d:release`)
# checked arithmetic the old unguarded `a.hi * b.hi` raised
# `OverflowDefect` *inside the walker*; under `-d:danger` it silently
# wrapped, which is worse — a wrapped bound looks small and would "prove"
# a site safe that is not. Both are closed here by checking every bound
# before it is computed and returning `⊤` instead.

proc checkedAdd(a, b: int64): Option[int64] =
  if b > 0 and a > high(int64) - b: none(int64)
  elif b < 0 and a < low(int64) - b: none(int64)
  else: some(a + b)

proc checkedSub(a, b: int64): Option[int64] =
  if b < 0 and a > high(int64) + b: none(int64)
  elif b > 0 and a < low(int64) + b: none(int64)
  else: some(a - b)

proc checkedMul(a, b: int64): Option[int64] =
  ## Conservative: a product whose true value is exactly `low(int64)`
  ## reports `none`. Over-approximating "unknown" costs a solver fork,
  ## never soundness.
  if a == 0 or b == 0: return some(0'i64)
  if a == 1: return some(b)
  if b == 1: return some(a)
  if a == -1: return (if b == low(int64): none(int64) else: some(-b))
  if b == -1: return (if a == low(int64): none(int64) else: some(-a))
  # |a| >= 2 and |b| >= 2 from here, so `low(int64)` on either side
  # necessarily overflows and cannot be negated safely either.
  if a == low(int64) or b == low(int64): return none(int64)
  let sa = if a > 0: a else: -a
  let sb = if b > 0: b else: -b
  if sa > high(int64) div sb: none(int64) else: some(a * b)

proc add*(a, b: Interval): Option[Interval] =
  let lo = checkedAdd(a.lo, b.lo)
  let hi = checkedAdd(a.hi, b.hi)
  if lo.isSome and hi.isSome: some(interval(lo.get, hi.get))
  else: none(Interval)

proc sub*(a, b: Interval): Option[Interval] =
  let lo = checkedSub(a.lo, b.hi)
  let hi = checkedSub(a.hi, b.lo)
  if lo.isSome and hi.isSome: some(interval(lo.get, hi.get))
  else: none(Interval)

proc mul*(a, b: Interval): Option[Interval] =
  let ps = [checkedMul(a.lo, b.lo), checkedMul(a.lo, b.hi),
            checkedMul(a.hi, b.lo), checkedMul(a.hi, b.hi)]
  var lo = high(int64)
  var hi = low(int64)
  for p in ps:
    if p.isNone: return none(Interval)
    lo = min(lo, p.get)
    hi = max(hi, p.get)
  some(interval(lo, hi))

proc neg*(a: Interval): Option[Interval] =
  if a.lo == low(int64) or a.hi == low(int64): none(Interval)
  else: some(interval(-a.hi, -a.lo))

# ---- IR-expr interval propagation ------------------------------------------

proc tryEvalInterval*(e: IRExpr, ranges: RangeMap): Option[Interval] =
  ## Return `some(ivl)` if `e` can be shown to evaluate within `ivl`
  ## under the given variable ranges, using only sound interval
  ## arithmetic and the `iekVar` / `iekIntLit` base cases.
  ##
  ## Returns `none` (forcing the walker to keep the BV encoding) when
  ## the expression involves an operation whose interval is unknown
  ## or whose semantics aren't captured by ordinary interval
  ## arithmetic — notably `shl`/`shr`/`and`/`or`/`xor` on integers.
  if e == nil: return none(Interval)
  case e.kind
  of iekIntLit:
    some(interval(e.ival, e.ival))
  of iekBoolLit:
    none(Interval)
  of iekVar:
    if ranges.hasKey(e.vname): some(ranges[e.vname]) else: none(Interval)
  of iekFloatLit, iekConvIntToFloat, iekConvFloatToInt, iekConvIntWidth,
     iekConvIntReinterpret, iekConvFloatRange,
     iekMathCall,
     iekField, iekIndex, iekArrayLit, iekSeqLen, iekStrLit, iekContains,
     iekTabRemovedSince,
     iekSeqAdd, iekSeqDel, iekSeqInsert, iekSeqPop,
     iekTableSet, iekTableDel, iekSetIncl, iekSetExcl,
     iekStrAt, iekStrSubstr, iekStrFind, iekStrRfind, iekStrCount, iekStrContains,
     iekStrStartsWith, iekStrEndsWith, iekStrReplaceAll,
     iekStrSplit, iekStrJoin, iekStrMatch, iekStrFindRe, iekStrReplaceRe,
     iekStrCaptureRe,
     iekStrInOptionRegion,                     ## Round-6 B6: svBool result, not int.
     iekStrConcat,
     iekIntToStr, iekStrToInt, iekRadixFmt, iekStrUnsupported,
     iekStrToLower, iekStrToUpper, iekRuneToStr, ## Phase 16 A9/A7-S2: svString result, not int.
     iekStrStrip,                             ## ADR-0026: svString result, not int.
     iekStrSetAt, iekStrChars, iekStrFromChars, ## RFC-0005 S8ca: not int.
     iekSeqSlice,                             ## v67: seq-view result, not int.
     iekSeqSplice,                            ## RFC-0005 S8bu: a seq, not int.
     iekSeqConcat,                            ## RFC-0016 INT-80: a seq, not int.
     iekGetCurrentExn, iekGetCurrentExnMsg,   ## Phase 15 E8: no integer interval.
     iekBorrowOp,                             ## Phase 15 G5: distinct borrow —
                                              ## no integer-interval shape.
     iekLambda, iekClosureCall,               ## Phase 15 C1: a closure value /
                                              ## closure-call result has no
                                              ## integer-interval shape.
     iekSeqLit, iekHofCall,                   ## Phase 15 C4: a seq literal / HOF
                                              ## result is a seq, not an integer.
     iekTupleLit,                             ## RFC-chapulin-hardening P1: a
                                              ## tuple literal result is a
                                              ## record, not an integer.
     iekVariantLit,                           ## Round-6 A1: a variant
                                              ## literal result is a tagged
                                              ## record, not an integer.
     iekMultiVariantLit,                      ## RFC-0005 S8p: likewise.
     iekVariantFieldSet,                      ## RFC-0005 S8s: likewise.
     iekNil,                                  ## Phase 15 R5: a ref/ptr nil literal
     iekZeroValue,                            ## RFC-0005 S8u: a container zero
     iekSeqNew,                               ## RFC-0005 S8bc/S8bi: a seq, not an int
     iekPtrCast,                              ## RFC-0016 INT-83: an address
     iekBitSet:                               ## RFC-0005 S8bq: a builtin set,
                                              ## or a bool / card of sets
    # Phase 15 Cluster S: string ops are not integer-interval shaped.
    # `iekStrToInt` does produce a Z3Int; an interval for it (the int64
    # window) was tried and promoted nothing in `a + parseInt(s) * 0`, so it
    # stays unknown (RFC-0016 HRV-24b).
    none(Interval)
  of iekStrLen:
    # RFC-0016 HRV-25. A string's length is a non-negative `int`: no string
    # holds more than `high(int)` bytes, so the interval is sound at every
    # width the walk gives it.
    some(interval(0, high(int64)))
  of iekUnop:
    case e.uop
    of uNeg:
      let inner = tryEvalInterval(e.operand, ranges)
      if inner.isSome: neg(inner.get) else: none(Interval)
    of uNot:
      none(Interval)
  of iekBinop:
    case e.bop
    of bShl, bShr, bAnd, bOr, bXor:
      # Bit-twiddling: no interval arithmetic rule that's both sound
      # and tight enough to be useful. ADR-0001 specifies BV here.
      none(Interval)
    of bDiv, bMod:
      # Sound bounds depend on whether the divisor's interval includes
      # zero, and on signedness. For Phase 2 we punt; users with
      # div/mod-heavy code stay in BV.
      none(Interval)
    of bEq, bNe, bLt, bLe, bGt, bGe:
      # Comparisons return Bool, not an integer.
      none(Interval)
    of bAdd:
      let l = tryEvalInterval(e.lhs, ranges)
      let r = tryEvalInterval(e.rhs, ranges)
      if l.isSome and r.isSome: add(l.get, r.get) else: none(Interval)
    of bSub:
      let l = tryEvalInterval(e.lhs, ranges)
      let r = tryEvalInterval(e.rhs, ranges)
      if l.isSome and r.isSome: sub(l.get, r.get) else: none(Interval)
    of bMul:
      let l = tryEvalInterval(e.lhs, ranges)
      let r = tryEvalInterval(e.rhs, ranges)
      if l.isSome and r.isSome: mul(l.get, r.get) else: none(Interval)

# ---- Promotion ban scan ----------------------------------------------------
#
# ADR-0001 (and SYMEX_PLAN Phase 2 deliverables): variables whose
# def-use chain contains a bit-twiddling op (shl/shr/and/or/xor on
# integer operands) cannot be soundly abstracted to `Z3Int`. We
# walk the IR once before lowering and collect those variable names;
# `runSymex` consults the result when deciding whether to promote.

const BitTwiddlingOps* = {bShl, bShr, bAnd, bOr, bXor}

proc collectVarRefs*(e: IRExpr, into: var HashSet[string]) =
  ## RFC-0005 S8be: exported (the walker's `freshCallRet`).
  ## RFC-0005 S8bl: and for the parser's `writesName`.
  if e == nil: return
  case e.kind
  of iekVar:
    into.incl e.vname
  of iekBinop:
    collectVarRefs(e.lhs, into)
    collectVarRefs(e.rhs, into)
  of iekUnop:
    collectVarRefs(e.operand, into)
  of iekField:
    collectVarRefs(e.obj, into)
  of iekIndex:
    collectVarRefs(e.arr, into)
    collectVarRefs(e.idx, into)
  of iekArrayLit:
    for c in e.lelems:
      collectVarRefs(c, into)
  of iekSeqLen:
    collectVarRefs(e.lenObj, into)
  of iekSeqSlice:
    collectVarRefs(e.ssBase, into)
    collectVarRefs(e.ssLo, into)
    collectVarRefs(e.ssHi, into)
  of iekSeqSplice:   ## RFC-0005 S8bu
    collectVarRefs(e.spBase, into)
    collectVarRefs(e.spAt, into)
    collectVarRefs(e.spPart, into)
  of iekSeqConcat:   ## RFC-0016 INT-80
    collectVarRefs(e.scLeft, into)
    collectVarRefs(e.scRight, into)
  of iekStrLit:
    discard
  of iekContains:
    collectVarRefs(e.container, into)
    collectVarRefs(e.key, into)
  of iekTabRemovedSince:   # RFC-0005 S8bx (item 4)
    collectVarRefs(e.trCur, into)
    collectVarRefs(e.trBase, into)
  of iekSeqAdd, iekSetIncl, iekSetExcl, iekTableDel:
    collectVarRefs(e.mutRecv, into)
    collectVarRefs(e.mutArg, into)
  of iekSeqDel:
    collectVarRefs(e.delSeq, into); collectVarRefs(e.delIdx, into)
  of iekSeqInsert:
    collectVarRefs(e.insSeq, into); collectVarRefs(e.insVal, into)
    collectVarRefs(e.insIdx, into)
  of iekSeqPop:
    collectVarRefs(e.popSeq, into)
  of iekTableSet:
    collectVarRefs(e.tabRecv, into); collectVarRefs(e.tabKey, into)
    collectVarRefs(e.tabVal, into)
  of iekIntLit, iekBoolLit, iekFloatLit:
    discard
  of iekConvIntToFloat, iekConvFloatToInt:
    collectVarRefs(e.convOperand, into)
  of iekConvIntWidth:      ## Round-6 B2: recurse into the widened operand.
    collectVarRefs(e.ciwOperand, into)
  of iekConvIntReinterpret:  ## A1 adjudication: recurse into the operand.
    collectVarRefs(e.cirOperand, into)
  of iekConvFloatRange:      ## RFC-0016 int6
    collectVarRefs(e.cfrOperand, into)
  of iekMathCall:
    for a in e.mathArgs: collectVarRefs(a, into)
  of StrOpKinds:
    for a in e.strArgs: collectVarRefs(a, into)
  of iekGetCurrentExn, iekGetCurrentExnMsg:
    discard  ## Phase 15 E8: no-arg intrinsics reference no variables.
  of iekBorrowOp:   ## Phase 15 G5: recurse into both borrow operands.
    collectVarRefs(e.borrowLhs, into); collectVarRefs(e.borrowRhs, into)
  of iekClosureCall:   ## Phase 15 C1: the call args reference enclosing vars.
    for a in e.ccArgs: collectVarRefs(a, into)
  of iekLambda:        ## Phase 15 C1: the lambda body is a SEPARATE scope (its
                       ## own params + locals) and is walker-stubbed in C1; its
                       ## free-var references belong to the closure env, not the
                       ## enclosing bit-twiddle def-use chain. No vars surfaced.
    discard
  of iekSeqLit:        ## Phase 15 C4: the literal elements reference vars.
    for c in e.seqLitElems: collectVarRefs(c, into)
  of iekTupleLit:      ## RFC-chapulin-hardening P1: the literal elements
                       ## reference vars.
    for c in e.telems: collectVarRefs(c, into)
  of iekVariantLit:    ## Round-6 A1: the active-arm + plain field
                       ## elements reference vars.
    for c in e.vlArmFields: collectVarRefs(c, into)
    for c in e.vlPlainFields: collectVarRefs(c, into)
  of iekMultiVariantLit: ## RFC-0005 S8p: every axis's active-arm fields
                       ## and the plain fields reference vars.
    for fs in e.mvlAxisFields:
      for c in fs: collectVarRefs(c, into)
    for c in e.mvlPlainFields: collectVarRefs(c, into)
  of iekVariantFieldSet: ## RFC-0005 S8s: the receiver and the new value
                       ## reference vars.
    collectVarRefs(e.vfsRecv, into)
    collectVarRefs(e.vfsVal, into)
  of iekHofCall:       ## Phase 15 C4: the receiver seq + fold init reference
                       ## vars; the closure body is a separate scope (like
                       ## iekLambda) and surfaces no enclosing def-use vars.
    collectVarRefs(e.hofSeq, into)
    if e.hofInit != nil: collectVarRefs(e.hofInit, into)
  of iekNil:           ## Phase 15 R5: a nil literal references no variables.
    discard
  of iekZeroValue:     ## RFC-0005 S8u: nor does a zero value.
    discard
  of iekSeqNew:        ## RFC-0005 S8bc, S8bi: the length references vars.
    collectVarRefs(e.snArg, into)
  of iekBitSet:        ## RFC-0005 S8bq: so do the operands.
    for a in e.bsArgs: collectVarRefs(a, into)
  of iekPtrCast:       ## RFC-0016 INT-83: the address cast.
    collectVarRefs(e.pcArg, into)

type
  BanPolicy* = object
    ## Issue #161 slice 3. What the pre-lowering scan is looking for.
    intVars*: HashSet[string]
      ## Int-typed top-level param names — the only names promotion
      ## consults, and so the only ones worth banning.
    wrapScan*: bool
      ## Enable the UNCHECKED-arithmetic scan (below). Off for the
      ## ordinary checked run, where the obligation is handled
      ## dynamically by `overflowCondInt` and never needs a ban.
    ranges*: RangeMap
      ## Declared param ranges, for the wrap scan's interval proofs.
    window*: Interval
      ## The narrowest int window among the params — what a result
      ## interval must fit inside to be provably wrap-free.
    perNode*: bool
      ## RFC-0016 HRV-24. An unprovable node bans the int params it depends
      ## on (`prov`), not every int param. Off: the whole-program ban.
    prov*: Table[string, HashSet[string]]
      ## The names each local's value is built from (flow-insensitive: the
      ## union over every `let` and assignment), from `buildProvenance`.

proc wrapProvable(e: IRExpr, pol: BanPolicy): bool =
  ## Issue #161 slice 3. Under UNCHECKED arithmetic semantics (`acOverflow`
  ## absent from the build's checks, i.e. `-d:danger` /
  ## `--overflowChecks:off`), signed overflow WRAPS instead of raising. An
  ## unbounded `Z3Int` does not wrap, so promotion is sound only where the
  ## result provably never leaves the type's window — there is no dynamic
  ## backstop available, because the thing that would have been caught is
  ## not a defect but a defined (wrapping) result.
  let ivl = tryEvalInterval(e, pol.ranges)
  if ivl.isNone: return false
  ivl.get.lo >= pol.window.lo and ivl.get.hi <= pol.window.hi

proc provLeafOk(e: IRExpr): bool =
  ## RFC-0016 HRV-24. Whether every leaf of `e` is one whose dependencies are
  ## the variables `collectVarRefs` names: a variable, a literal, arithmetic
  ## over those, a string length. A field, an element, a call or a
  ## conversion may read a value some other statement stored, which the
  ## provenance does not follow, so a node holding one keeps the whole ban.
  if e == nil: return true
  case e.kind
  of iekVar, iekIntLit: true
  of iekBinop: provLeafOk(e.lhs) and provLeafOk(e.rhs)
  of iekUnop: provLeafOk(e.operand)
  of iekStrLen: true
  else: false

proc addProv(prov: var Table[string, HashSet[string]], name: string,
             refs: HashSet[string]) =
  if name.len == 0: return
  if not prov.hasKey(name): prov[name] = initHashSet[string]()
  for r in refs: prov[name].incl r

proc buildProvenance*(s: IRStmt, prov: var Table[string, HashSet[string]]) =
  ## RFC-0016 HRV-24. Flow-insensitive def-use over the scalar bindings:
  ## each `let` and assignment adds the names its value reads; a call
  ## ties every name its arguments read together (a callee may write a `var`
  ## argument from any other) and gives its result all of them. A name some
  ## other statement defines has no entry, which `banUnprovable` reads as
  ## "unknown" and answers with the whole-program ban.
  if s == nil: return
  case s.kind
  of isBlock:
    for c in s.stmts: buildProvenance(c, prov)
  of isIf:
    for br in s.branches: buildProvenance(br.body, prov)
    buildProvenance(s.elseBody, prov)
  of isLet:
    var r: HashSet[string]
    collectVarRefs(s.lvalue, r)
    addProv(prov, s.lname, r)
  of isAssign:
    var r: HashSet[string]
    collectVarRefs(s.avalue, r)
    addProv(prov, s.aname, r)
  of isWhile: buildProvenance(s.wbody, prov)
  of isTry:
    buildProvenance(s.tryBody, prov)
    for h in s.tryHandlers: buildProvenance(h.body, prov)
    buildProvenance(s.tryFinally, prov)
  of isCall:
    var r: HashSet[string]
    for a in s.cargs: collectVarRefs(a, r)
    for v in r: addProv(prov, v, r)
    addProv(prov, s.retName, r)
  else: discard

proc banUnprovable(e: IRExpr, pol: BanPolicy, banned: var HashSet[string]) =
  ## RFC-0016 HRV-24. `e` is arithmetic the interval proof cannot bound under
  ## unchecked semantics. Whole-program ban (every int param) unless the
  ## policy is per-node and every dependency of `e` is traced to a param:
  ## then only the int params it depends on are banned.
  if not pol.perNode or not provLeafOk(e):
    banned.incl pol.intVars
    return
  var refs: HashSet[string]
  collectVarRefs(e, refs)
  var seen: HashSet[string]
  var work: seq[string]
  for r in refs: work.add r
  while work.len > 0:
    let v = work.pop
    if v in seen: continue
    seen.incl v
    if v in pol.intVars: banned.incl v
    if pol.prov.hasKey(v):
      for d in pol.prov[v]: work.add d
    elif v notin pol.intVars:
      # A name nothing here defines (a non-int param, whose fields a store
      # may hold an int param's value in, a global, a result another
      # statement binds): unknown.
      banned.incl pol.intVars
      return

proc collectBanFromExpr(e: IRExpr,
                        pol: BanPolicy,
                        banned: var HashSet[string]) =
  if e == nil: return
  case e.kind
  of iekBinop:
    if e.bop in BitTwiddlingOps:
      var refs: HashSet[string]
      collectVarRefs(e.lhs, refs)
      collectVarRefs(e.rhs, refs)
      for v in refs:
        if v in pol.intVars:
          banned.incl v
    elif pol.wrapScan and e.bop in {bAdd, bSub, bMul} and
         not wrapProvable(e, pol):
      # Under unchecked semantics a promoted Int and a bit-vector must not
      # mix on an unprovable node, so the node bans what it depends on
      # (`banUnprovable`): the params it reads, through the locals it reads.
      # RFC-0016 HRV-24: this was the whole program (every int param), so
      # one unprovable node anywhere disabled promotion everywhere. A node
      # it cannot trace (a field, an element, a call result, a name nothing
      # defines) still bans every int param, and a policy that is not
      # `perNode` keeps the old answer.
      banUnprovable(e, pol, banned)
    collectBanFromExpr(e.lhs, pol, banned)
    collectBanFromExpr(e.rhs, pol, banned)
  of iekUnop:
    if pol.wrapScan and e.uop == uNeg and not wrapProvable(e, pol):
      banUnprovable(e, pol, banned)   ## `-low(T)` overflows; same argument
    collectBanFromExpr(e.operand, pol, banned)
  else:
    discard

proc tighten(into: var Table[string, Interval], name: string,
             lo: int64 = low(int64), hi: int64 = high(int64)) =
  ## #134: tighten an existing range or seed one if absent.
  if into.hasKey(name):
    let cur = into[name]
    into[name] = interval(max(cur.lo, lo), min(cur.hi, hi))
  else:
    into[name] = interval(lo, hi)

proc collectAssertRangesExpr(e: IRExpr, into: var Table[string, Interval]) =
  ## Mine an assertion expression for `x >= K` / `x <= K` / `x in [a..b]`
  ## shapes. Each tightens the range table.
  if e == nil: return
  case e.kind
  of iekBinop:
    case e.bop
    of bAnd:
      collectAssertRangesExpr(e.lhs, into)
      collectAssertRangesExpr(e.rhs, into)
    of bGe:
      if e.lhs.kind == iekVar and e.rhs.kind == iekIntLit:
        tighten(into, e.lhs.vname, lo = e.rhs.ival)
      elif e.rhs.kind == iekVar and e.lhs.kind == iekIntLit:
        # K >= x ⇔ x <= K
        tighten(into, e.rhs.vname, hi = e.lhs.ival)
    of bLe:
      if e.lhs.kind == iekVar and e.rhs.kind == iekIntLit:
        tighten(into, e.lhs.vname, hi = e.rhs.ival)
      elif e.rhs.kind == iekVar and e.lhs.kind == iekIntLit:
        tighten(into, e.rhs.vname, lo = e.lhs.ival)
    of bGt:
      if e.lhs.kind == iekVar and e.rhs.kind == iekIntLit:
        tighten(into, e.lhs.vname, lo = e.rhs.ival + 1)
      elif e.rhs.kind == iekVar and e.lhs.kind == iekIntLit:
        tighten(into, e.rhs.vname, hi = e.lhs.ival - 1)
    of bLt:
      if e.lhs.kind == iekVar and e.rhs.kind == iekIntLit:
        tighten(into, e.lhs.vname, hi = e.rhs.ival - 1)
      elif e.rhs.kind == iekVar and e.lhs.kind == iekIntLit:
        tighten(into, e.rhs.vname, lo = e.lhs.ival + 1)
    else: discard
  else: discard

proc collectAssertRanges*(s: IRStmt,
                          into: var Table[string, Interval]) =
  ## Walk the IR and collect assertion-derived ranges for each
  ## simply-shaped `x op K` constraint. Used by runSymex to
  ## seed the abstraction range table.
  if s == nil: return
  case s.kind
  of isBlock:
    for c in s.stmts: collectAssertRanges(c, into)
  of isIf:
    for br in s.branches:
      collectAssertRanges(br.body, into)
    if s.elseBody != nil: collectAssertRanges(s.elseBody, into)
  of isAssert, isAssume:
    ## Phase 16 SND-2 (round-2 finding): `isAssume` must contribute range
    ## facts identically to `isAssert` — dropping it here (the prior
    ## `else: discard`) was a completeness regression (assume-derived
    ## ranges silently lost from abstraction seeding).
    collectAssertRangesExpr(s.acond, into)
  of isCall:
    discard
  else: discard

proc collectBanImpl(s: IRStmt, pol: BanPolicy): HashSet[string] =
  ## Walk `s` and return the set of int-typed variable names that must NOT
  ## be promoted to `Z3Int`. Two rules, per `BanPolicy`:
  ##
  ## - ADR-0001's original: a def-use chain that hits a bit-twiddling op
  ##   (always on).
  ## - Issue #161 slice 3: under unchecked arithmetic, any add/sub/mul/neg
  ##   not provably inside the type's window (`pol.wrapScan`).
  ##
  ## The runtime consults the result before deciding to promote.
  result = initHashSet[string]()
  if s == nil: return
  case s.kind
  of isBlock:
    for c in s.stmts:
      result.incl collectBanImpl(c, pol)
  of isIf:
    for br in s.branches:
      collectBanFromExpr(br.cond, pol, result)
      result.incl collectBanImpl(br.body, pol)
    if s.elseBody != nil:
      result.incl collectBanImpl(s.elseBody, pol)
  of isLet:
    collectBanFromExpr(s.lvalue, pol, result)
  of isAssign:
    collectBanFromExpr(s.avalue, pol, result)
  of isAssert, isAssume:
    collectBanFromExpr(s.acond, pol, result)
  of isCall:
    for a in s.cargs:
      collectBanFromExpr(a, pol, result)
  of isIndex:
    collectBanFromExpr(s.ixArr, pol, result)
    collectBanFromExpr(s.ixIdx, pol, result)
  of isIndexAssign:
    collectBanFromExpr(s.iaIdx, pol, result)
    collectBanFromExpr(s.iaVal, pol, result)
  of isSeqPop:
    discard  ## no expr operands — nothing to ban-scan
  of isTabKeys:
    collectBanFromExpr(s.tkRecv, pol, result)   ## RFC-0005 S8bc
  of isSetLen:                                  ## RFC-0005 S8bl
    collectBanFromExpr(s.slBase, pol, result)
    collectBanFromExpr(s.slLen, pol, result)
  of isVariantField:
    collectBanFromExpr(s.vfRecv, pol, result)
  of isVariantReassign:
    discard
  of isVariantReassignSymbolic:
    if s.vrsRhs != nil:
      collectBanFromExpr(s.vrsRhs, pol, result)
  of isVariantConstructSym:
    ## Round-6 A3: the symbolic discriminant AND every shared plain-field
    ## expr may carry an int var that a bitwise op elsewhere bans from
    ## Z3Int abstraction.
    collectBanFromExpr(s.vcsDiscExpr, pol, result)
    for fe in s.vcsPlainFields:
      collectBanFromExpr(fe, pol, result)
  of isReturn:
    if s.retExpr != nil:
      collectBanFromExpr(s.retExpr, pol, result)
  of isWhile:
    collectBanFromExpr(s.wcond, pol, result)
    result.incl collectBanImpl(s.wbody, pol)
  of isRaise:
    if s.raiseMsg != nil:
      collectBanFromExpr(s.raiseMsg, pol, result)
  of isTry:
    result.incl collectBanImpl(s.tryBody, pol)
    for h in s.tryHandlers:
      result.incl collectBanImpl(h.body, pol)
    if s.tryFinally != nil:
      result.incl collectBanImpl(s.tryFinally, pol)
  of isDeref:   ## Phase 15 R1a: the dereffed ptr expr may carry an int var.
    collectBanFromExpr(s.dPtr, pol, result)
  of isNew:     ## Phase 15 R1a: allocation has no operand expr.
    discard
  of isDerefWrite:   ## Phase 15 R3: the ptr expr + the stored RHS may carry vars.
    collectBanFromExpr(s.dwPtr, pol, result)
    collectBanFromExpr(s.dwValue, pol, result)
  of isBreak, isContinue, isTargetLabel, isUnsupported, isUnsafeCast,
     isUndefined:
    discard

proc collectBan*(s: IRStmt, pol: BanPolicy): HashSet[string] =
  ## The public entry: the per-node policy's provenance is built here, once.
  var pol = pol
  if pol.wrapScan and pol.perNode:
    buildProvenance(s, pol.prov)
  collectBanImpl(s, pol)

proc collectBan*(s: IRStmt,
                 intVars: HashSet[string]): HashSet[string] =
  ## Bit-twiddling-only scan (ADR-0001's original rule). Equivalent to
  ## `collectBan(s, BanPolicy(intVars: intVars))` — the wrap scan is off.
  collectBan(s, BanPolicy(intVars: intVars))
