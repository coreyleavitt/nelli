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
from std/strutils import endsWith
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

const MaxStrLen* = high(int64) div 2
  ## RFC-0016 HRV-24b. The largest length `tryEvalInterval` gives a string:
  ## 2^62 - 1 bytes, more than any 64-bit address space holds.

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
     iekField, iekIndex, iekArrayLit, iekStrLit, iekContains,
     iekTabRemovedSince,
     iekSeqAdd, iekSeqDel, iekSeqInsert, iekSeqPop,
     iekTableSet, iekTableDel, iekSetIncl, iekSetExcl,
     iekStrAt, iekStrSubstr, iekStrFind, iekStrRfind, iekStrCount, iekStrContains,
     iekStrStartsWith, iekStrEndsWith, iekStrReplaceAll,
     iekStrSplit, iekStrJoin, iekStrMatch, iekStrFindRe, iekStrReplaceRe,
     iekStrCaptureRe,
     iekStrInOptionRegion,                     ## Round-6 B6: svBool result, not int.
     iekStrConcat,
     iekIntToStr, iekRadixFmt, iekStrUnsupported,
     iekStrToLower, iekStrToUpper, iekRuneToStr, ## Phase 16 A9/A7-S2: svString result, not int.
     iekStrStrip,                             ## ADR-0026: svString result, not int.
     iekStrSetAt, iekStrChars, iekStrFromChars, ## RFC-0005 S8ca: not int.
     iekStrOwned,                             ## RFC-0016 INT-112: a Bool, not int.
     iekSeqSlice,                             ## v67: seq-view result, not int.
     iekSeqSplice,                            ## RFC-0005 S8bu: a seq, not int.
     iekSeqConcat,                            ## RFC-0016 INT-80: a seq, not int.
     iekGetCurrentExn, iekGetCurrentExnMsg,   ## Phase 15 E8: no integer interval.
     iekGetCurrentExnCell,                    ## RFC-0016 PRC-38h: a ref, not int.
     iekInFlightExnOf,                        ## RFC-0016 PRC-38b: a Bool.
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
    none(Interval)
  of iekStrToInt:
    # RFC-0016 HRV-24b. A parse result is an `int`: the whole int64 window,
    # so only arithmetic that cannot leave it whatever the value (`p * 0`,
    # a comparison) is provable over it. It promoted nothing in HRV-24 only
    # because the parser hoists the call into a local, and a local carried
    # no interval (`localIntervals`, below).
    some(interval(low(int64), high(int64)))
  of iekStrLen:
    # RFC-0016 HRV-25, HRV-24b. A string's length is a non-negative `int`
    # bounded by the bytes it holds: on a 64-bit target no string reaches
    # 2^62 bytes (no address space holds 4 EiB), and on a 32-bit target the
    # bound is wider than the int window, which `wrapProvable` then refuses
    # as before. So `s.len + k` for a small `k` is provably in the window
    # (HRV-52's argument, made a fact the scan can use).
    some(interval(0, MaxStrLen))
  of iekSeqLen:
    # RFC-0016 HRV-24b. A seq's length is a non-negative `int`. Not the
    # string bound: an element may be one byte or (an empty object) nothing
    # the bound could rest on, so only the type's own window is claimed.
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

type
  ClosureFacts = object
    ## RFC-0016 HRV-24b, HRV-24c. What an expression's closures do that no
    ## statement of the body names: a lambda (`seen`) and its captures, a
    ## closure call or a higher-order call, and the names a closure call
    ## passes to a `var` formal (it writes them).
    seen: bool
    captures: HashSet[string]
      ## Every captured name: the closure's env holds its value.
    mutCaptures: HashSet[string]
      ## The captures held by reference (`lambdaMutCaptures`): whoever calls
      ## the closure, wherever, may write them.
    written: HashSet[string]
      ## Names a closure call's `var` formals write (every argument's names
      ## when the call does not say which formals are `var`).
    uses: CountTable[string]
      ## RFC-0016 HRV-24e. How often each name is read.
    cmpUses: CountTable[string]
      ## RFC-0016 HRV-24e. How often each name is read as a bare operand of
      ## `==` or `!=` whose other operand is a bare name or `nil`: an
      ## address compared that way is only read, never kept or stored.
    lambdas: seq[IRExpr]
      ## RFC-0016 HRV-24f. Every lambda of the expression: what its body
      ## does with a captured pointer is summarized (`captureStores`).

proc collectVarRefsImpl(e: IRExpr, into: var HashSet[string];
                        closure: var ClosureFacts) =
  if e == nil: return
  case e.kind
  of iekVar:
    into.incl e.vname
    closure.uses.inc e.vname
  of iekBinop:
    let l = e.lhs
    let r = e.rhs
    if e.bop in {bEq, bNe} and l != nil and r != nil and
       l.kind in {iekVar, iekNil} and r.kind in {iekVar, iekNil}:
      for side in [l, r]:
        if side.kind == iekVar: closure.cmpUses.inc side.vname
    collectVarRefsImpl(e.lhs, into, closure)
    collectVarRefsImpl(e.rhs, into, closure)
  of iekUnop:
    collectVarRefsImpl(e.operand, into, closure)
  of iekField:
    collectVarRefsImpl(e.obj, into, closure)
  of iekIndex:
    collectVarRefsImpl(e.arr, into, closure)
    collectVarRefsImpl(e.idx, into, closure)
  of iekArrayLit:
    for c in e.lelems:
      collectVarRefsImpl(c, into, closure)
  of iekSeqLen:
    collectVarRefsImpl(e.lenObj, into, closure)
  of iekSeqSlice:
    collectVarRefsImpl(e.ssBase, into, closure)
    collectVarRefsImpl(e.ssLo, into, closure)
    collectVarRefsImpl(e.ssHi, into, closure)
  of iekSeqSplice:   ## RFC-0005 S8bu
    collectVarRefsImpl(e.spBase, into, closure)
    collectVarRefsImpl(e.spAt, into, closure)
    collectVarRefsImpl(e.spPart, into, closure)
  of iekSeqConcat:   ## RFC-0016 INT-80
    collectVarRefsImpl(e.scLeft, into, closure)
    collectVarRefsImpl(e.scRight, into, closure)
  of iekStrLit:
    discard
  of iekContains:
    collectVarRefsImpl(e.container, into, closure)
    collectVarRefsImpl(e.key, into, closure)
  of iekTabRemovedSince:   # RFC-0005 S8bx (item 4)
    collectVarRefsImpl(e.trCur, into, closure)
    collectVarRefsImpl(e.trBase, into, closure)
  of iekSeqAdd, iekSetIncl, iekSetExcl, iekTableDel:
    collectVarRefsImpl(e.mutRecv, into, closure)
    collectVarRefsImpl(e.mutArg, into, closure)
  of iekSeqDel:
    collectVarRefsImpl(e.delSeq, into, closure); collectVarRefsImpl(e.delIdx, into, closure)
  of iekSeqInsert:
    collectVarRefsImpl(e.insSeq, into, closure); collectVarRefsImpl(e.insVal, into, closure)
    collectVarRefsImpl(e.insIdx, into, closure)
  of iekSeqPop:
    collectVarRefsImpl(e.popSeq, into, closure)
  of iekTableSet:
    collectVarRefsImpl(e.tabRecv, into, closure); collectVarRefsImpl(e.tabKey, into, closure)
    collectVarRefsImpl(e.tabVal, into, closure)
  of iekIntLit, iekBoolLit, iekFloatLit:
    discard
  of iekConvIntToFloat, iekConvFloatToInt:
    collectVarRefsImpl(e.convOperand, into, closure)
  of iekConvIntWidth:      ## Round-6 B2: recurse into the widened operand.
    collectVarRefsImpl(e.ciwOperand, into, closure)
  of iekConvIntReinterpret:  ## A1 adjudication: recurse into the operand.
    collectVarRefsImpl(e.cirOperand, into, closure)
  of iekConvFloatRange:      ## RFC-0016 int6
    collectVarRefsImpl(e.cfrOperand, into, closure)
  of iekMathCall:
    for a in e.mathArgs: collectVarRefsImpl(a, into, closure)
  of StrOpKinds:
    for a in e.strArgs: collectVarRefsImpl(a, into, closure)
  of iekGetCurrentExn, iekGetCurrentExnMsg, iekGetCurrentExnCell,
     iekInFlightExnOf:
    discard  ## Phase 15 E8: no-arg intrinsics reference no variables.
  of iekBorrowOp:   ## Phase 15 G5: recurse into both borrow operands.
    collectVarRefsImpl(e.borrowLhs, into, closure); collectVarRefsImpl(e.borrowRhs, into, closure)
  of iekClosureCall:   ## Phase 15 C1: the call args reference enclosing vars.
    closure.seen = true
    for i, a in e.ccArgs:
      var sub: HashSet[string]
      collectVarRefsImpl(a, sub, closure)
      # RFC-0016 HRV-24c: a `var` formal's exit value is written to the
      # actual after the call (`ccVarTys`); a by-value one is not.
      if e.ccVarTys.len != e.ccArgs.len or e.ccVarTys[i] != nil:
        closure.written.incl sub
      into.incl sub
  of iekLambda:        ## Phase 15 C1: the lambda body is a SEPARATE scope (its
                       ## own params + locals) and is walker-stubbed in C1; its
                       ## free-var references belong to the closure env, not the
                       ## enclosing bit-twiddle def-use chain. No vars surfaced.
                       ## RFC-0016 HRV-24c: its captures are reported apart.
    closure.seen = true
    closure.lambdas.add e   ## RFC-0016 HRV-24f
    for c in e.lambdaCaptures: closure.captures.incl c
    for c in e.lambdaMutCaptures:
      closure.captures.incl c
      closure.mutCaptures.incl c
  of iekSeqLit:        ## Phase 15 C4: the literal elements reference vars.
    for c in e.seqLitElems: collectVarRefsImpl(c, into, closure)
  of iekTupleLit:      ## RFC-chapulin-hardening P1: the literal elements
                       ## reference vars.
    for c in e.telems: collectVarRefsImpl(c, into, closure)
  of iekVariantLit:    ## Round-6 A1: the active-arm + plain field
                       ## elements reference vars.
    for c in e.vlArmFields: collectVarRefsImpl(c, into, closure)
    for c in e.vlPlainFields: collectVarRefsImpl(c, into, closure)
    if e.vlDiscExpr != nil:   ## RFC-0016 HRV-07e: a symbolic discriminator
      collectVarRefsImpl(e.vlDiscExpr, into, closure)
  of iekMultiVariantLit: ## RFC-0005 S8p: every axis's active-arm fields
                       ## and the plain fields reference vars.
    for fs in e.mvlAxisFields:
      for c in fs: collectVarRefsImpl(c, into, closure)
    for c in e.mvlPlainFields: collectVarRefsImpl(c, into, closure)
    for c in e.mvlAxisDiscs:   ## RFC-0016 HRV-07c: a symbolic discriminator
      if c != nil: collectVarRefsImpl(c, into, closure)
  of iekVariantFieldSet: ## RFC-0005 S8s: the receiver and the new value
                       ## reference vars.
    collectVarRefsImpl(e.vfsRecv, into, closure)
    collectVarRefsImpl(e.vfsVal, into, closure)
  of iekHofCall:       ## Phase 15 C4: the receiver seq + fold init reference
                       ## vars; the closure body is a separate scope (like
                       ## iekLambda) and surfaces no enclosing def-use vars.
    closure.seen = true
    collectVarRefsImpl(e.hofSeq, into, closure)
    # RFC-0016 HRV-24c: the lambda surfaces no variable, only its captures.
    if e.hofClosure != nil: collectVarRefsImpl(e.hofClosure, into, closure)
    if e.hofInit != nil: collectVarRefsImpl(e.hofInit, into, closure)
  of iekNil:           ## Phase 15 R5: a nil literal references no variables.
    discard
  of iekZeroValue:     ## RFC-0005 S8u: nor does a zero value.
    discard
  of iekSeqNew:        ## RFC-0005 S8bc, S8bi: the length references vars.
    collectVarRefsImpl(e.snArg, into, closure)
  of iekBitSet:        ## RFC-0005 S8bq: so do the operands.
    for a in e.bsArgs: collectVarRefsImpl(a, into, closure)
  of iekPtrCast:       ## RFC-0016 INT-83: the address cast.
    collectVarRefsImpl(e.pcArg, into, closure)

proc collectVarRefs*(e: IRExpr, into: var HashSet[string]) =
  ## RFC-0005 S8be: exported (the walker's `freshCallRet`).
  ## RFC-0005 S8bl: and for the parser's `writesName`.
  var closure: ClosureFacts
  collectVarRefsImpl(e, into, closure)

proc collectVarRefs(e: IRExpr, into: var HashSet[string];
                    closure: var ClosureFacts) =
  ## RFC-0016 HRV-24b, HRV-24c. And what `e`'s lambdas, closure calls and
  ## higher-order calls do: code that reads and writes the variables it
  ## captures, which no statement of this body names (`ClosureFacts`).
  collectVarRefsImpl(e, into, closure)

type
  CallShape* = object
    ## RFC-0016 HRV-24c. What a walked call can write in its caller: the
    ## actuals of its `var` formals (written back after the call) and, for a
    ## routine declared inside another, its captures (`ProcSig.captures`,
    ## copied out on every exit). A by-value actual it cannot write.
    varFormals*: seq[bool]
    captures*: seq[string]
    ptrStores*: seq[PtrStores]
      ## RFC-0016 HRV-24d. Per formal, what the callee can store through it
      ## when it is a by-value pointer the callee only reads and stores
      ## through (`summarizePtrFormals`); `known` false for any other formal.
    capStores*: seq[PtrStores]
      ## RFC-0016 HRV-24f. Per capture (parallel to `captures`), what the
      ## routine's body stores through it, as `ptrStores` per formal (the
      ## capture may be rebound: Nim captures by reference).

  PtrStores* = object
    ## RFC-0016 HRV-24d. The values a routine stores through one of its
    ## pointer formals, over every path: `known` when its body does nothing
    ## else with the pointer than dereference it, store through it and hand
    ## it to another such formal; `any` when some store exists, whose values
    ## all lie in `hull`. RFC-0016 HRV-24e: and copy it into a local, compare
    ## it, or return it bare (`returned`: the call's result may be it).
    known*: bool
    any*: bool
    hull*: Interval
    returned*: bool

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
      ## union over every `let` and assignment), from `buildDefUse`.
    roots*: HashSet[string]
      ## RFC-0016 HRV-24b. The non-int params: inputs the trace may stop at.
    callShapes*: Table[string, CallShape]
      ## RFC-0016 HRV-24c. Per walked callee key (`IRProgram.procs`), what a
      ## call to it writes (`CallShape`). A callee not here writes every name
      ## its arguments read.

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

const HeapName = "\0heap"
  ## RFC-0016 HRV-24b. The pseudo-variable for every location the body's own
  ## bindings do not name: the heap behind a ref or ptr, an address-taken
  ## local's cell, a global, whatever a callee keeps. Whatever is stored into
  ## one of those flows into it, and whatever is read from one depends on it.

type
  DefUse = object
    ## RFC-0016 HRV-24b. What `defUse` reads off a body, flow-insensitively.
    prov: Table[string, HashSet[string]]
      ## The names each binding's value is built from.
    defs: Table[string, seq[IRExpr]]
      ## Every value a `let` or an assignment gives a name.
    declared: HashSet[string]
      ## The names this body binds: a `let` or a statement's fresh result.
    assigned: HashSet[string]
      ## The names an assignment writes.
    otherWrites: HashSet[string]
      ## Names written other than by a `let` or an assignment (a statement's
      ## result, a call argument a callee may write, an address-taken local,
      ## an element store): `defs` is not every value such a name holds.
    shapes: Table[string, CallShape]
      ## RFC-0016 HRV-24c. `BanPolicy.callShapes`.
    captured: HashSet[string]
      ## RFC-0016 HRV-24c. Names a lambda captures: its env holds them, so
      ## they flow into the heap.
    letTys: Table[string, IRType]
      ## RFC-0016 HRV-24c. Each `let`'s declared type (`flowIntervals`).
    seen: HashSet[string]
      ## RFC-0016 HRV-24d. Every name an expression reads anywhere but in the
      ## three pointer positions below: a pointer named here may be copied,
      ## stored, compared or returned.
    bound: HashSet[string]
      ## RFC-0016 HRV-24d. Names a `let`, an assignment or a statement's
      ## result binds (an address cell's own `isNew` aside).
    ptrWrites: Table[string, seq[IRExpr]]
      ## RFC-0016 HRV-24d. Per pointer name, the values stored through it
      ## (`p[] = v`).
    ptrArgs: Table[string, seq[tuple[callee: string, idx: int]]]
      ## RFC-0016 HRV-24d. Per pointer name, the shaped calls it is handed to
      ## bare, and at which formal.
    cellOf: Table[string, string]
      ## RFC-0016 HRV-24d. An address cell (`addr x` of a scalar local) ->
      ## its local `x`.
    addrTaken: HashSet[string]
      ## RFC-0016 HRV-24d. Locals with an address cell. `settleCells` puts
      ## each in `otherWrites` unless every use of its cell is known.
    cellIvs: Table[string, seq[Interval]]
      ## RFC-0016 HRV-24d. For an address-taken local whose cell is only
      ## read, stored through and handed to summarized pointer formals: the
      ## hulls of what those callees store into it.
    copies: Table[string, seq[string]]
      ## RFC-0016 HRV-24e. Per name, the names a `let` or an assignment
      ## gives its bare value (`let q = p`): they may hold the same address.
    retArgs: seq[tuple[arg, callee: string, idx: int, ret: string]]
      ## RFC-0016 HRV-24e. A bare name handed to a shaped call that binds a
      ## result: when the callee may return that formal (`returned`), the
      ## result may hold the name's address.
    returnsBare: HashSet[string]
      ## RFC-0016 HRV-24e. Names a `return` gives back bare.
    addressed: HashSet[string]
      ## RFC-0016 HRV-24e. Every name whose address is taken (`addr p`).
    callCaptured: HashSet[string]
      ## RFC-0016 HRV-24e. Every name a shaped nested routine called here
      ## captures (`CallShape.captures`): its body reads it where no edge
      ## of this body follows. RFC-0016 HRV-24f: unless the callee's
      ## summary of that capture (`CallShape.capStores`) is known.
    capCalls: Table[string, seq[string]]
      ## RFC-0016 HRV-24f. Per name in `callCaptured`, the callees called
      ## here that capture it.
    lambdas: seq[IRExpr]
      ## RFC-0016 HRV-24f. Every lambda of the body (`ClosureFacts.lambdas`):
      ## a name in `captured` is held to what their bodies do with it.
    fieldStores: Table[string, seq[tuple[obj, field: string]]]
      ## RFC-0016 HRV-24g. Per bare name, the heap cells it is stored into as
      ## a field (`obj.field = name` through the bare name `obj`): not `seen`,
      ## an escape unless followed (`heldOk`).
    litStores: Table[string, seq[tuple[obj: string, ix: int]]]
      ## RFC-0016 HRV-24g. Per bare name, the `let` object or tuple literals
      ## holding it as a component (`let x = VBox(p: name)`): not `seen`, an
      ## escape unless followed (`heldOk`).
    objWrites: Table[string, seq[string]]
      ## RFC-0016 HRV-24g. Per bare name a store goes through, the field it
      ## writes ("": the whole pointee).
    objReads: Table[string, seq[tuple[field, ret: string]]]
      ## RFC-0016 HRV-24g. Per bare name a load goes through, the field it
      ## reads ("": the whole pointee) and the name the load binds.
    newObjs: HashSet[string]
      ## RFC-0016 HRV-24g. Names a fresh allocation binds (`new`, a ref
      ## constructor): no other name holds the cell when it is bound.
    heldBy: Table[string, seq[string]]
      ## RFC-0016 HRV-24g. Per name in `heldOk`, the names that may hold its
      ## address through the field it is kept in: each load of that field
      ## of a heap cell, or the field's own key (`fieldKey`) in a `var`
      ## object. An `aliasClassOf` edge.
    heldOk: HashSet[string]
      ## RFC-0016 HRV-24g. Names every field store of which is followed
      ## (`settleHeld`).

proc addProv(prov: var Table[string, HashSet[string]], name: string,
             refs: HashSet[string]) =
  if name.len == 0: return
  if not prov.hasKey(name): prov[name] = initHashSet[string]()
  for r in refs: prov[name].incl r

proc refsOf(du: var DefUse; e: IRExpr): HashSet[string] =
  ## RFC-0016 HRV-24c. An expression holding a lambda, a closure call or a
  ## higher-order call is traced through the heap: what it reads flows into
  ## the heap (the closure may keep it, or a callee may), its value depends
  ## on the heap, every capture flows into the heap (`buildDefUse`), and a
  ## by-reference capture or a `var` actual of a closure call is written by
  ## code no statement here names (`otherWrites`, tied to the heap). Before
  ## (HRV-24b) the whole body was untraceable.
  var closure: ClosureFacts
  collectVarRefs(e, result, closure)
  ## RFC-0016 HRV-24d; HRV-24e: a name read only in an address comparison
  ## (`p == q`, `p != nil`) is not `seen`.
  for n in result:
    if closure.uses.getOrDefault(n) > closure.cmpUses.getOrDefault(n):
      du.seen.incl n
  if closure.seen:
    addProv(du.prov, HeapName, result)
    du.captured.incl closure.captures
    du.lambdas.add closure.lambdas   ## RFC-0016 HRV-24f
    for v in closure.mutCaptures + closure.written:
      addProv(du.prov, v, toHashSet([HeapName]))
      du.otherWrites.incl v
    result.incl HeapName

proc tie(du: var DefUse; name: string; refs: HashSet[string]) =
  addProv(du.prov, name, refs)

proc bindFresh(du: var DefUse; name: string; refs: HashSet[string]) =
  ## A statement's fresh result: declared here, written only here.
  if name.len == 0: return
  du.tie(name, refs)
  du.declared.incl name
  du.otherWrites.incl name
  du.bound.incl name

proc ptrRefs(du: var DefUse; e: IRExpr): HashSet[string] =
  ## RFC-0016 HRV-24d. `refsOf` for an operand in a pointer position (a
  ## dereference, a store's target, a bare call argument): a bare name there
  ## reads the pointer and does nothing else with it, so it is not `seen`.
  if e != nil and e.kind == iekVar: toHashSet([e.vname])
  else: du.refsOf(e)

proc fieldKey(obj: string; ix: int): string =
  ## RFC-0016 HRV-24g. The name the scan gives the pointer field `ix` of
  ## the `var` object `obj` (`obj.p`): no identifier holds the separator.
  obj & "\x1F" & $ix

proc derefRefs(du: var DefUse; e: IRExpr): HashSet[string] =
  ## RFC-0016 HRV-24g. `ptrRefs` for the operand of a dereference or a
  ## store's target alone: a pointer field of a bare object (`x.p[]`) reads
  ## the field and does nothing else with `x` (the load or store is recorded
  ## under `fieldKey`). A call argument `x.p` stays a use of `x`.
  if e != nil and e.kind == iekField and e.obj != nil and e.obj.kind == iekVar:
    toHashSet([e.obj.vname])
  else: du.ptrRefs(e)

proc defUse(s: IRStmt; du: var DefUse) =
  ## RFC-0016 HRV-24, HRV-24b. Flow-insensitive def-use over the body: each
  ## `let` and assignment adds the names its value reads; a call ties every
  ## name its arguments read together and to the heap (a callee may write a
  ## `var` argument from any other, or keep one), and gives its result all of
  ## them and the heap; an element, a dereference or a field read through a
  ## statement depends on its operands and the heap; a store through a
  ## pointer, an `addr` and a call's arguments flow into the heap. A name no
  ## statement here binds has no entry, which `banUnprovable` reads as
  ## "unknown" and answers with the whole-program ban.
  if s == nil: return
  let heap = toHashSet([HeapName])
  case s.kind
  of isBlock:
    for c in s.stmts: defUse(c, du)
  of isIf:
    for br in s.branches:
      discard du.refsOf(br.cond)
      defUse(br.body, du)
    defUse(s.elseBody, du)
  of isLet:
    # RFC-0016 HRV-24e: a bare name's value is a copy (`copies`), not a
    # use that could keep an address.
    if s.lvalue != nil and s.lvalue.kind == iekVar:
      du.tie(s.lname, du.ptrRefs(s.lvalue))
      du.copies.mgetOrPut(s.lvalue.vname, @[]).add s.lname
    elif s.lvalue != nil and s.lvalue.kind == iekTupleLit:
      # RFC-0016 HRV-24g: a bare component of an object or tuple literal is
      # kept in the new value's field (`litStores`), not otherwise read.
      var r: HashSet[string]
      for i, c in s.lvalue.telems:
        if c != nil and c.kind == iekVar:
          r.incl c.vname
          du.litStores.mgetOrPut(c.vname, @[]).add (obj: s.lname, ix: i)
        else:
          r.incl du.refsOf(c)
      du.tie(s.lname, r)
      du.bound.incl s.lname
    else:
      du.tie(s.lname, du.refsOf(s.lvalue))
      du.bound.incl s.lname
    du.declared.incl s.lname
    if s.lname in du.letTys and du.letTys[s.lname] != s.lty:
      du.letTys[s.lname] = nil   ## two declarations: no one type
    else:
      du.letTys[s.lname] = s.lty
    du.defs.mgetOrPut(s.lname, @[]).add s.lvalue
  of isAssign:
    if s.avalue != nil and s.avalue.kind == iekVar:   ## RFC-0016 HRV-24e
      du.tie(s.aname, du.ptrRefs(s.avalue))
      du.copies.mgetOrPut(s.avalue.vname, @[]).add s.aname
    else:
      du.tie(s.aname, du.refsOf(s.avalue))
      du.bound.incl s.aname
    du.assigned.incl s.aname
    du.defs.mgetOrPut(s.aname, @[]).add s.avalue
  of isWhile:
    discard du.refsOf(s.wcond)
    defUse(s.wbody, du)
  of isTry:
    defUse(s.tryBody, du)
    for h in s.tryHandlers: defUse(h.body, du)
    defUse(s.tryFinally, du)
  of isCall:
    var r: HashSet[string]
    # RFC-0016 HRV-24c: the names the call may write. A walked callee with a
    # `CallShape` writes its `var` actuals and its captures (they join the
    # call's reads: the callee reads them too); any other writes every name
    # its arguments read, as before.
    var written: HashSet[string]
    let shaped = not s.opaque and du.shapes.hasKey(s.callee) and
                 du.shapes[s.callee].varFormals.len == s.cargs.len
    # RFC-0016 HRV-24d, HRV-24e: a nested routine the walk has no shape
    # for is not registered (the walk taints or halts the path, so no exact
    # verdict rides past it); an opaque call never carries a nested key (the
    # parser names it by its bare symbol) and is the opaque arm below: its
    # effect summary (`opaqueHavoc`) when inert, a tainted path otherwise.
    for i, a in s.cargs:
      # RFC-0016 HRV-24d: a bare pointer handed to a shaped call is read by
      # it (`ptrArgs`: whether it does more is the callee's summary).
      let ar = if shaped: du.ptrRefs(a) else: du.refsOf(a)
      if shaped and a != nil and a.kind == iekVar:
        du.ptrArgs.mgetOrPut(a.vname, @[]).add (callee: s.callee, idx: i)
        if s.retName.len > 0:   ## RFC-0016 HRV-24e
          du.retArgs.add (arg: a.vname, callee: s.callee, idx: i,
                          ret: s.retName)
      r.incl ar
      if not shaped or du.shapes[s.callee].varFormals[i]: written.incl ar
    if du.shapes.hasKey(s.callee) and not s.opaque:
      for c in du.shapes[s.callee].captures:
        r.incl c
        written.incl c
        du.callCaptured.incl c   ## RFC-0016 HRV-24e
        du.capCalls.mgetOrPut(c, @[]).add s.callee   ## RFC-0016 HRV-24f
    if s.opaque and s.opaqueInert:
      discard   ## #163 slice 4: its arguments are values it cannot write
    else:
      for v in r:
        du.tie(v, r)
        du.tie(v, heap)
      for v in written: du.otherWrites.incl v
      du.tie(HeapName, r)
    # RFC-0016 HRV-24e: the names an opaque call's effect summary lists
    # (`opaqueHavoc`, set only on an INERT call) hold a fresh value after
    # it (`havocOpaqueWrites`). This sat under the non-inert arm, where the
    # list is empty, so a local an inert opaque routine writes (a nested
    # one's capture, a `var` actual) kept the interval of its own `let`s.
    for h in s.opaqueHavoc:
      du.tie(h, r)
      du.tie(h, heap)
      du.otherWrites.incl h
    du.bindFresh(s.retName, r + heap)
  of isIndex:
    du.bindFresh(s.ixRetName, du.refsOf(s.ixArr) + du.refsOf(s.ixIdx) + heap)
  of isIndexAssign:
    du.tie(s.iaRecvName, du.refsOf(s.iaIdx) + du.refsOf(s.iaVal))
    du.otherWrites.incl s.iaRecvName
  of isSeqPop:
    du.bindFresh(s.spRetName, toHashSet([s.spRecvName]))
    du.otherWrites.incl s.spRecvName
  of isVariantField:
    du.bindFresh(s.vfRetName, du.refsOf(s.vfRecv) + heap)
  of isVariantReassign:
    du.otherWrites.incl s.vrObjName
  of isVariantReassignSymbolic:
    du.tie(s.vrsObjName, du.refsOf(s.vrsRhs))
    du.otherWrites.incl s.vrsObjName
  of isVariantConstructSym:
    var r = du.refsOf(s.vcsDiscExpr)
    for fe in s.vcsPlainFields: r.incl du.refsOf(fe)
    du.bindFresh(s.vcsResultVar, r)
  of isDeref:
    if s.dPtr != nil and s.dPtr.kind == iekVar:   ## RFC-0016 HRV-24g
      du.objReads.mgetOrPut(s.dPtr.vname, @[]).add (field: s.dField,
                                                    ret: s.dRetName)
    du.bindFresh(s.dRetName, du.derefRefs(s.dPtr) + heap)
  of isNew:
    if s.nAddrOf.len > 0:
      du.addressed.incl s.nAddrOf   ## RFC-0016 HRV-24e
      # `addr x`: the cell is `x`, and a store through it writes `x`.
      # RFC-0016 HRV-24d: of a scalar local, which stores reach `x` is
      # settled once every use of the cell is known (`settleCells`).
      let scalar = s.nAddrIdx == nil and s.nAddrField.len == 0
      if scalar and du.cellOf.getOrDefault(s.nRetName, s.nAddrOf) == s.nAddrOf:
        du.cellOf[s.nRetName] = s.nAddrOf
        du.tie(s.nRetName, toHashSet([s.nAddrOf]))
        du.declared.incl s.nRetName
        du.otherWrites.incl s.nRetName
        du.addrTaken.incl s.nAddrOf
      else:
        du.bindFresh(s.nRetName, toHashSet([s.nAddrOf]))
        du.otherWrites.incl s.nAddrOf
      du.tie(s.nAddrOf, heap)
      du.tie(HeapName, toHashSet([s.nAddrOf]))
    else:
      du.bindFresh(s.nRetName, initHashSet[string]())
      du.newObjs.incl s.nRetName   ## RFC-0016 HRV-24g
  of isDerefWrite:
    # RFC-0016 HRV-24d: `p[] = v` through a bare pointer name is recorded
    # (`ptrWrites`): an address cell's stores are its local's values.
    if s.dwPtr != nil and s.dwPtr.kind == iekVar:
      du.ptrWrites.mgetOrPut(s.dwPtr.vname, @[]).add s.dwValue
      du.objWrites.mgetOrPut(s.dwPtr.vname, @[]).add s.dwField   ## HRV-24g
    elif s.dwPtr != nil and s.dwPtr.kind == iekField and s.dwPtr.obj != nil and
         s.dwPtr.obj.kind == iekVar:
      # RFC-0016 HRV-24g: `x.p[] = v`, a store through a `var` object's field.
      du.ptrWrites.mgetOrPut(fieldKey(s.dwPtr.obj.vname, s.dwPtr.fieldIx),
                             @[]).add s.dwValue
    # RFC-0016 HRV-24g: a bare pointer stored into a heap cell's field is kept
    # there (`fieldStores`), not otherwise read.
    let held = s.dwField.len > 0 and s.dwPtr != nil and
               s.dwPtr.kind == iekVar and s.dwValue != nil and
               s.dwValue.kind == iekVar
    if held:
      du.fieldStores.mgetOrPut(s.dwValue.vname, @[]).add (
        obj: s.dwPtr.vname, field: s.dwField)
    du.tie(HeapName, du.derefRefs(s.dwPtr) +
      (if held: du.ptrRefs(s.dwValue) else: du.refsOf(s.dwValue)))
  of isTabKeys:
    du.bindFresh(s.tkRetName, du.refsOf(s.tkRecv))
  of isSetLen:
    du.bindFresh(s.slRetName, du.refsOf(s.slBase) + du.refsOf(s.slLen))
  of isAssert, isAssume:
    discard du.refsOf(s.acond)
  of isReturn:
    if s.retExpr != nil and s.retExpr.kind == iekVar:   ## RFC-0016 HRV-24e
      du.returnsBare.incl s.retExpr.vname
    else:
      discard du.refsOf(s.retExpr)
  of isRaise:
    discard du.refsOf(s.raiseMsg)
    discard du.refsOf(s.raiseCell)   # RFC-0016 PRC-38h
  of isUnsupported, isUnsafeCast, isBreak, isContinue, isTargetLabel,
     isUndefined:
    # RFC-0016 HRV-24d: a declined statement or an unsafe cast writes what
    # the walk does not model, but no exact verdict rides past one: the walk
    # halts the path there (`isUnsafeCast`, a halting `isUnsupported`) or
    # carries it on tainted, and a taint demotes every later hit and keeps
    # the run from `sxUnsat` (`walkUnsupported`). So only paths that never
    # execute it decide a verdict, and what it writes reaches none of them.
    discard

proc settleCells(du: var DefUse)
proc settleHeld(du: var DefUse)

proc buildDefUse(s: IRStmt; params: HashSet[string];
                 shapes: Table[string, CallShape]): DefUse =
  ## `defUse` over the body, then the names it writes but never binds (a
  ## global, a capture): a callee may write those too, so they read and feed
  ## the heap. RFC-0016 HRV-24c: and every name a lambda captures feeds the
  ## heap (the closure's env holds it, whoever calls the closure reads it).
  result.prov[HeapName] = initHashSet[string]()
  result.shapes = shapes
  defUse(s, result)
  for c in result.captured:
    result.prov[HeapName].incl c
  for n in result.assigned:
    if n notin result.declared and n notin params:
      result.prov[HeapName].incl result.prov.getOrDefault(n)
      addProv(result.prov, n, toHashSet([HeapName]))
      result.otherWrites.incl n
  result.settleHeld()   ## RFC-0016 HRV-24g
  result.settleCells()

template aliasClassOf(du: DefUse; root: string; retOk: untyped): seq[string] =
  ## RFC-0016 HRV-24e. Every name that may hold the address `root` holds:
  ## `root`, the names a bare copy gives it (`copies`), and the result of a
  ## shaped call it is handed to bare whose formal may be returned (`retOk`,
  ## over the injected `rc` callee and `ri` formal index). The closure of
  ## those edges: any other way the address reaches a name is a use that
  ## puts a member in `seen`, `captured` or `addressed`.
  var cls = @[root]
  var inCls = toHashSet([root])
  var i = 0
  while i < cls.len:
    let m = cls[i]
    inc i
    for d in du.copies.getOrDefault(m):
      if d notin inCls:
        inCls.incl d
        cls.add d
    for d in du.heldBy.getOrDefault(m):   ## RFC-0016 HRV-24g
      if d notin inCls:
        inCls.incl d
        cls.add d
    for ra in du.retArgs:
      if ra.arg == m and ra.ret notin inCls:
        let rc {.inject.} = ra.callee
        let ri {.inject.} = ra.idx
        if retOk:
          inCls.incl ra.ret
          cls.add ra.ret
  cls

proc returnsFormal(shapes: Table[string, CallShape]; callee: string;
                   idx: int): bool =
  ## RFC-0016 HRV-24e. Whether a call to `callee` may return its formal
  ## `idx` (summarized: `PtrStores.returned`).
  if not shapes.hasKey(callee): return false
  let sh = shapes[callee]
  idx < sh.ptrStores.len and sh.ptrStores[idx].known and
    sh.ptrStores[idx].returned

proc escapes(du: DefUse; m, root: string): bool =
  ## RFC-0016 HRV-24e. A name holding an address does something with it the
  ## summaries do not follow: reads it anywhere but a dereference, a store's
  ## target, a bare call argument, a bare copy, a bare `return` or an address
  ## comparison (`seen`); its own address is taken (`addressed`: a
  ## store through that rebinds it, a load through that copies it where no
  ## edge names); or, past the root, it is no local of this body (a copy
  ## into a global, a capture or a formal outlives the body; `result` is
  ## the routine's return, which the callers read as `returned`).
  ## RFC-0016 HRV-24f: a closure or a nested routine keeping it (`captured`,
  ## `callCaptured`) is no escape here: the capturing body is summarized for
  ## it (`captureStores`), and an unknown summary is the escape.
  ## RFC-0016 HRV-24g: a name kept in a field is an escape unless every
  ## such field is followed (`heldOk`).
  m in du.seen or m in du.addressed or
    ((du.fieldStores.hasKey(m) or du.litStores.hasKey(m)) and
     m notin du.heldOk) or
    (m != root and m != "result" and m notin du.declared)

proc sealedIn(du: DefUse; m: string): bool =
  ## RFC-0016 HRV-24g. `m`, a local holding a heap cell or a `var` object,
  ## is only loaded through, stored through, copied bare into a local or
  ## compared: never read otherwise (`seen`), passed, returned, captured,
  ## stored, rebound, nor its address taken.
  m != "result" and m in du.declared and m notin du.seen and
    m notin du.addressed and m notin du.assigned and
    not du.ptrArgs.hasKey(m) and m notin du.returnsBare and
    m notin du.captured and m notin du.callCaptured and
    not du.fieldStores.hasKey(m) and not du.litStores.hasKey(m)

proc settleHeld(du: var DefUse) =
  ## RFC-0016 HRV-24g. A pointer `v` kept in a field is followed through it
  ## (`heldBy`, `heldOk`) when every field it is kept in is one of:
  ## - a field `f` of a fresh heap cell (`newObjs`: `Box(p: addr n)`) every
  ##   name of whose alias class (bare copies) is `sealedIn`, written only by
  ##   that store (no other store of `f`, no store of the whole pointee) and
  ##   never loaded whole: each load of `f` binds a name that holds `v`;
  ## - a component of a `var` object or tuple literal (`VBox(p: addr n)`)
  ##   bound once, `sealedIn`, never copied or written otherwise: each load
  ##   or store through `x.p` is one through `fieldKey(x, ix)`.
  ## Flow-insensitive: a load of `f` before the store reads nil, and a load
  ## through a copy that may hold another cell joins that cell's stores too
  ## (wider, never narrower). Anything else keeps `v` an escape.
  var heldBy: Table[string, seq[string]]
  var heldOk: HashSet[string]
  for v, sts in du.fieldStores:
    var ok = true
    for (obj, f) in sts:
      if obj notin du.newObjs:
        ok = false
        break
      let cls = aliasClassOf(du, obj, false)
      var nf = 0
      var rets: seq[string]
      for m in cls:
        if not du.sealedIn(m):
          ok = false
          break
        for w in du.objWrites.getOrDefault(m):
          if w == f: inc nf
          elif w.len == 0:
            ok = false
            break
        for (rf, ret) in du.objReads.getOrDefault(m):
          if rf == f: rets.add ret
          elif rf.len == 0:
            ok = false
            break
        if not ok: break
      if not ok or nf != 1:
        ok = false
        break
      heldBy.mgetOrPut(v, @[]).add rets
    if ok: heldOk.incl v
  for v, sts in du.litStores:
    var ok = v notin du.fieldStores or v in heldOk
    for (obj, ix) in sts:
      if not ok: break
      if not du.sealedIn(obj) or du.defs.getOrDefault(obj).len != 1 or
         du.copies.hasKey(obj) or obj in du.otherWrites or
         du.objWrites.hasKey(obj) or du.objReads.hasKey(obj):
        ok = false
        break
      heldBy.mgetOrPut(v, @[]).add fieldKey(obj, ix)
    if ok: heldOk.incl v
    elif v in heldOk: heldOk.excl v
  du.heldOk = heldOk
  for v in heldOk:
    du.heldBy[v] = heldBy.getOrDefault(v)
  for v in heldOk:
    for (obj, ix) in du.litStores.getOrDefault(v):
      du.declared.incl fieldKey(obj, ix)   ## a field key is this body's local

proc globalPtrKey*(name: string): string =
  ## RFC-0016 HRV-24g. The `CallShape` key of a pointer global the scan
  ## follows (`summarizePtrGlobals`): a shape with one capture, the global,
  ## whose `capStores` is every store through it in the walked program. No
  ## routine key starts with `!`.
  "!global " & name

proc followedGlobal(du: DefUse; m: string): bool =
  ## RFC-0016 HRV-24g. `m` is a pointer global whose every store is known.
  du.shapes.hasKey(globalPtrKey(m))

proc joinStores(st: var PtrStores; sub: PtrStores) =
  ## RFC-0016 HRV-24f. `st` widened by every store `sub` may make.
  if sub.any:
    st.hull = if not st.any: sub.hull
              else: interval(min(st.hull.lo, sub.hull.lo),
                             max(st.hull.hi, sub.hull.hi))
    st.any = true

proc settledCaptureStores(du: DefUse; m: string): PtrStores

proc settleCells(du: var DefUse) =
  ## RFC-0016 HRV-24d. An address-taken scalar local `x` keeps its values
  ## known when its cell is used only in pointer positions: dereferenced,
  ## stored through (`cell[] = v`: `v` is one of `x`'s values) and handed
  ## bare to a call whose formal is summarized (`CallShape.ptrStores`: what
  ## that callee stores is). Anything else (the cell copied, stored,
  ## compared, returned, captured, rebound, or handed to an opaque or
  ## unsummarized formal) and `x` is written by code this body does not
  ## name (`otherWrites`), as before (HRV-24c: `addrCall` had no interval).
  ## RFC-0016 HRV-24e: every name of the cell's alias class
  ## (`aliasClassOf`: a bare copy, the result of a call returning the
  ## formal it was handed) is held to the same rule, and an address
  ## comparison is a read. Returning the cell from this body stays unknown.
  var bad: HashSet[string]   ## a local any of whose cells is not known
  for cell, x in du.cellOf:
    let ty = du.letTys.getOrDefault(x)
    if cell in du.bound or ty == nil or ty.kind != itInt:
      bad.incl x
      continue
    let win = bvWindow(ty.width, ty.signed)
    let cls = aliasClassOf(du, cell, du.shapes.returnsFormal(rc, ri))
    var ok = true
    var ivs: seq[Interval]
    var vals: seq[IRExpr]
    for m in cls:
      if du.followedGlobal(m):
        # RFC-0016 HRV-24g: the cell is kept in a global every store through
        # which the walked program names (`summarizePtrGlobals`).
        let gs = du.shapes[globalPtrKey(m)].capStores[0]
        if gs.any:
          if gs.hull.lo < win.lo or gs.hull.hi > win.hi:
            ok = false
            break
          ivs.add gs.hull
        continue
      if du.escapes(m, cell) or m in du.returnsBare or m == "result":
        ok = false
        break
      if m in du.captured or m in du.callCaptured:   ## RFC-0016 HRV-24f
        let cs = du.settledCaptureStores(m)
        if not cs.known or cs.returned or
           (cs.any and (cs.hull.lo < win.lo or cs.hull.hi > win.hi)):
          ok = false
          break
        if cs.any: ivs.add cs.hull
      for (callee, idx) in du.ptrArgs.getOrDefault(m):
        let sh = du.shapes.getOrDefault(callee)
        if idx >= sh.ptrStores.len or not sh.ptrStores[idx].known:
          ok = false
          break
        let st = sh.ptrStores[idx]
        if st.any:
          if st.hull.lo < win.lo or st.hull.hi > win.hi:
            ok = false     ## natively the store wraps into the local's type
            break
          ivs.add st.hull
      if not ok: break
      vals.add du.ptrWrites.getOrDefault(m)
    if not ok:
      bad.incl x
      continue
    for v in vals:
      du.defs.mgetOrPut(x, @[]).add v
    du.cellIvs.mgetOrPut(x, @[]).add ivs
  for x in du.addrTaken:
    if x in bad: du.otherWrites.incl x

proc summarizeFormal(key: string; idx: int; procs: Table[string, ProcSig];
                     shapes: Table[string, CallShape];
                     memo: var Table[(string, int), PtrStores];
                     dus: var Table[string, DefUse];
                     busy: var HashSet[(string, int)]): PtrStores

proc captureStores(du: DefUse; m: string; procs: Table[string, ProcSig];
                   shapes: Table[string, CallShape];
                   memo: var Table[(string, int), PtrStores];
                   dus: var Table[string, DefUse];
                   busy: var HashSet[(string, int)]): PtrStores

proc formalWindows(params: seq[IRParam]; du: DefUse): RangeMap =
  ## Each untouched int formal over its type's window: in an unchecked
  ## build a `range` formal may hold any value of its base type (the
  ## conversion at the call is not checked), so its declared range is not.
  for fp in params:
    if fp.ty != nil and fp.ty.kind == itInt and fp.name notin du.assigned and
       fp.name notin du.otherWrites:
      result[fp.name] = bvWindow(fp.ty.width, fp.ty.signed)

proc summarizeRoot(du: DefUse; f: string; rebinds: bool; ranges: RangeMap;
                   procs: Table[string, ProcSig];
                   shapes: Table[string, CallShape];
                   memo: var Table[(string, int), PtrStores];
                   dus: var Table[string, DefUse];
                   busy: var HashSet[(string, int)]): PtrStores =
  ## RFC-0016 HRV-24d, HRV-24e, HRV-24f. `PtrStores` of the pointer `f`
  ## holds on entry to `du`'s body: known when every name of its alias
  ## class (`aliasClassOf`) only dereferences it, stores through it (each
  ## stored value bounded over `ranges`), hands it bare to a summarized
  ## formal, copies it bare into a local, compares it, returns it bare
  ## (`returned`), or is captured by a lambda or a nested routine whose body
  ## does only that with it (`captureStores`). `rebinds`: `f` may be
  ## rebound (a `var` formal, a capture), and every store through it after
  ## is counted as one through the entry pointer, an over-approximation: the
  ## new pointer reaches the entry cell only through a member of this class
  ## or a name the caller's class already holds to the same rule.
  if f in du.otherWrites or
     (not rebinds and (f in du.bound or f in du.assigned)):
    return
  var st = PtrStores(known: true)
  let cls = aliasClassOf(du, f,
    summarizeFormal(rc, ri, procs, shapes, memo, dus, busy).returned)
  for m in cls:
    if du.followedGlobal(m):   ## RFC-0016 HRV-24g
      st.joinStores(du.shapes[globalPtrKey(m)].capStores[0])
      continue
    if du.escapes(m, f): return PtrStores()
    if m in du.returnsBare or m == "result": st.returned = true
    for v in du.ptrWrites.getOrDefault(m):
      let iv = tryEvalInterval(v, ranges)
      if iv.isNone: return PtrStores()
      st.joinStores(PtrStores(known: true, any: true, hull: iv.get))
    for (callee, j) in du.ptrArgs.getOrDefault(m):
      let sub = summarizeFormal(callee, j, procs, shapes, memo, dus, busy)
      if not sub.known: return PtrStores()
      st.joinStores(sub)
    if m in du.captured or m in du.callCaptured:
      let sub = captureStores(du, m, procs, shapes, memo, dus, busy)
      if not sub.known or sub.returned: return PtrStores()
      st.joinStores(sub)
  st

proc duOf(dus: var Table[string, DefUse]; key: string; sig: ProcSig;
          shapes: Table[string, CallShape]): DefUse =
  ## A walked routine's def-use, built once. RFC-0016 HRV-24f: its captures
  ## are inputs like its formals (an assignment to one is a rebinding, not a
  ## write to a name this body does not bind).
  if not dus.hasKey(key):
    var ps: HashSet[string]
    for fp in sig.params: ps.incl fp.name
    for c in sig.captures: ps.incl c
    dus[key] = buildDefUse(sig.body, ps, shapes)
  dus[key]

proc summarizeFormal(key: string; idx: int; procs: Table[string, ProcSig];
                     shapes: Table[string, CallShape];
                     memo: var Table[(string, int), PtrStores];
                     dus: var Table[string, DefUse];
                     busy: var HashSet[(string, int)]): PtrStores =
  ## RFC-0016 HRV-24d. `PtrStores` of `procs[key]`'s formal `idx`
  ## (`summarizeRoot`). RFC-0016 HRV-24e: a `var` formal too. RFC-0016
  ## HRV-24f: one the callee rebinds too (`rebinds`). A call cycle through
  ## the formal is not summarized. A key `procs` does not hold reads the
  ## settled summary (`CallShape.ptrStores`): `settledCaptureStores`
  ## summarizes a lambda body after `summarizePtrFormals` ran.
  if memo.hasKey((key, idx)): return memo[(key, idx)]
  if (key, idx) in busy: return
  if not procs.hasKey(key):
    let sh = shapes.getOrDefault(key)
    if idx >= 0 and idx < sh.ptrStores.len: return sh.ptrStores[idx]
    return
  let sig = procs[key]
  if idx >= sig.params.len: return
  busy.incl (key, idx)
  let du = dus.duOf(key, sig, shapes)
  result = summarizeRoot(du, sig.params[idx].name, sig.params[idx].isVar,
                         formalWindows(sig.params, du),
                         procs, shapes, memo, dus, busy)
  busy.excl (key, idx)
  memo[(key, idx)] = result

proc summarizeCapture(key, name: string; procs: Table[string, ProcSig];
                      shapes: Table[string, CallShape];
                      memo: var Table[(string, int), PtrStores];
                      dus: var Table[string, DefUse];
                      busy: var HashSet[(string, int)]): PtrStores =
  ## RFC-0016 HRV-24f. `PtrStores` of the nested routine `key`'s capture
  ## `name` (memoized as index `-(i + 1)` for `captures[i]`): what its body
  ## stores through the pointer the enclosing variable holds.
  let caps = if procs.hasKey(key): procs[key].captures
             else: shapes.getOrDefault(key).captures
  let i = caps.find(name)
  if i < 0: return
  let mk = (key, -(i + 1))
  if memo.hasKey(mk): return memo[mk]
  if mk in busy: return
  if not procs.hasKey(key):
    let sh = shapes.getOrDefault(key)
    if i < sh.capStores.len: return sh.capStores[i]
    return
  busy.incl mk
  let sig = procs[key]
  let du = dus.duOf(key, sig, shapes)
  result = summarizeRoot(du, name, true, formalWindows(sig.params, du),
                         procs, shapes, memo, dus, busy)
  busy.excl mk
  memo[mk] = result

proc summarizeLambda(lam: IRExpr; name: string;
                     procs: Table[string, ProcSig];
                     shapes: Table[string, CallShape];
                     memo: var Table[(string, int), PtrStores];
                     dus: var Table[string, DefUse];
                     busy: var HashSet[(string, int)]): PtrStores =
  ## RFC-0016 HRV-24f. `PtrStores` of `lam`'s capture `name`, over its body
  ## and every aliased body the walk may run instead (`lambdaAliasBodies`).
  var ps: HashSet[string]
  for p in lam.lambdaParams: ps.incl p.name
  for c in lam.lambdaCaptures: ps.incl c
  result = PtrStores(known: true)
  for body in @[lam.lambdaBody] & lam.lambdaAliasBodies:
    let du = buildDefUse(body, ps, shapes)
    let sub = summarizeRoot(du, name, true, formalWindows(lam.lambdaParams, du),
                            procs, shapes, memo, dus, busy)
    if not sub.known: return PtrStores()
    result.returned = result.returned or sub.returned
    result.joinStores(sub)

proc captureStores(du: DefUse; m: string; procs: Table[string, ProcSig];
                   shapes: Table[string, CallShape];
                   memo: var Table[(string, int), PtrStores];
                   dus: var Table[string, DefUse];
                   busy: var HashSet[(string, int)]): PtrStores =
  ## RFC-0016 HRV-24f. What the code capturing `m` stores through it: every
  ## lambda of the body capturing it (`summarizeLambda`) and every nested
  ## routine called here capturing it (`summarizeCapture`), joined. A
  ## capture with no recorded capturer is unknown.
  result = PtrStores(known: true)
  var found = false
  for lam in du.lambdas:
    if m in lam.lambdaCaptures:
      found = true
      let sub = summarizeLambda(lam, m, procs, shapes, memo, dus, busy)
      if not sub.known: return PtrStores()
      result.returned = result.returned or sub.returned
      result.joinStores(sub)
  if m in du.captured and not found: return PtrStores()
  if m in du.callCaptured and du.capCalls.getOrDefault(m).len == 0:
    return PtrStores()
  for callee in du.capCalls.getOrDefault(m):
    let sub = summarizeCapture(callee, m, procs, shapes, memo, dus, busy)
    if not sub.known: return PtrStores()
    result.returned = result.returned or sub.returned
    result.joinStores(sub)

proc settledCaptureStores(du: DefUse; m: string): PtrStores =
  ## RFC-0016 HRV-24f. `captureStores` once `summarizePtrFormals` has run:
  ## every walked routine's summary is read from `du.shapes`.
  var procs: Table[string, ProcSig]
  var memo: Table[(string, int), PtrStores]
  var dus: Table[string, DefUse]
  var busy: HashSet[(string, int)]
  captureStores(du, m, procs, du.shapes, memo, dus, busy)

proc globalStoresIn(du: DefUse; g: string; names: HashSet[string];
                    ranges: RangeMap; st: var PtrStores): bool =
  ## RFC-0016 HRV-24g. Joins into `st` what this body stores through the
  ## global `g` (each value bounded over `ranges`); false when it does
  ## anything else with `g` but load through it, compare it or assign it: a
  ## bare read, a copy, an argument, its address, a capture, a return, or a
  ## local, formal or capture of the same name.
  if g in names or g in du.declared or g in du.seen or g in du.addressed or
     g in du.captured or g in du.callCaptured or g in du.returnsBare or
     du.ptrArgs.hasKey(g) or du.copies.hasKey(g) or
     du.fieldStores.hasKey(g) or du.litStores.hasKey(g):   ## HRV-24g
    return false
  for v in du.ptrWrites.getOrDefault(g):
    let iv = tryEvalInterval(v, ranges)
    if iv.isNone: return false
    st.joinStores(PtrStores(known: true, any: true, hull: iv.get))
  true

proc summarizePtrGlobals*(shapes: var Table[string, CallShape];
                          procs: Table[string, ProcSig]; body: IRStmt;
                          params: seq[IRParam]; globals: seq[IRGlobal]) =
  ## RFC-0016 HRV-24g. A `ptr` global no code outside the walk may read
  ## (`IRGlobal.readClosed`, no hidden store to it) is followed when every
  ## walked body (the entry's, each routine's, each lambda's and its aliases')
  ## only stores through it, loads through it, compares it or assigns it
  ## (`globalStoresIn`): its shape (`globalPtrKey`) holds every store through
  ## it. A cell copied into it then holds its own values or one of those,
  ## flow-insensitively: a store made while it addresses another cell, or
  ## before or after the cell's lifetime, widens the join and nothing else
  ## (sound for each cell it is given, so a second cell needs no decline).
  var cands: seq[string]
  for g in globals:
    if g.isVar and g.readClosed and g.hiddenRoute.len == 0 and g.ty != nil and
       g.ty.kind == itPtr:
      cands.add g.name
  if cands.len == 0: return
  var sts = newSeq[PtrStores](cands.len)
  var ok = newSeq[bool](cands.len)
  for j in 0 ..< cands.len:
    sts[j] = PtrStores(known: true)
    ok[j] = true
  var bodies: seq[tuple[body: IRStmt; ps: seq[IRParam]; caps: seq[string]]]
  bodies.add (body: body, ps: params, caps: newSeq[string]())
  for key, sig in procs:
    bodies.add (body: sig.body, ps: sig.params, caps: sig.captures)
  var i = 0
  while i < bodies.len:
    var cur = bodies[i]   # a copy: `bodies` grows below (S8ab)
    inc i
    var names: HashSet[string]
    for p in cur.ps: names.incl p.name
    for c in cur.caps: names.incl c
    let du = buildDefUse(cur.body, names, shapes)
    for lam in du.lambdas:
      for lb in @[lam.lambdaBody] & lam.lambdaAliasBodies:
        bodies.add (body: lb, ps: lam.lambdaParams, caps: lam.lambdaCaptures)
    let ranges = formalWindows(cur.ps, du)
    for j in 0 ..< cands.len:
      if ok[j] and not globalStoresIn(du, cands[j], names, ranges, sts[j]):
        ok[j] = false
  for j in 0 ..< cands.len:
    if ok[j]:
      shapes[globalPtrKey(cands[j])] =
        CallShape(captures: @[cands[j]], capStores: @[sts[j]])

proc summarizePtrFormals*(shapes: var Table[string, CallShape];
                          procs: Table[string, ProcSig]) =
  ## RFC-0016 HRV-24d. Fills `CallShape.ptrStores` for every walked callee.
  var memo: Table[(string, int), PtrStores]
  var dus: Table[string, DefUse]
  var busy: HashSet[(string, int)]
  var sums, caps: Table[string, seq[PtrStores]]
  for key, sig in procs:
    var row, crow: seq[PtrStores]
    for i in 0 ..< sig.params.len:
      row.add summarizeFormal(key, i, procs, shapes, memo, dus, busy)
    for c in sig.captures:   ## RFC-0016 HRV-24f
      crow.add summarizeCapture(key, c, procs, shapes, memo, dus, busy)
    sums[key] = row
    caps[key] = crow
  for key, row in sums:
    if shapes.hasKey(key):
      shapes[key].ptrStores = row
      shapes[key].capStores = caps[key]

proc localIntervals(du: DefUse; pol: var BanPolicy) =
  ## RFC-0016 HRV-24b. A local's interval is the hull of every value a `let`
  ## or an assignment gives it, each evaluated over the intervals already
  ## known (a fixpoint: a local whose values read itself, directly or through
  ## another, never gets one). Only for a local this body binds and nothing
  ## else writes (`otherWrites`): flow-insensitive, so the hull holds at
  ## every point it is read. An int param that is assigned loses its
  ## declared range (it is no longer what the declaration says).
  for n in du.assigned:
    if n in pol.intVars: pol.ranges.del n
  var changed = true
  while changed:
    changed = false
    for n, vals in du.defs:
      if n in pol.ranges or n in pol.intVars or n in pol.roots or
         n notin du.declared or n in du.otherWrites:
        continue
      var hull = none(Interval)
      var vivs: seq[Option[Interval]]
      for v in vals: vivs.add tryEvalInterval(v, pol.ranges)
      # RFC-0016 HRV-24d: and what a summarized callee stores into its cell.
      for c in du.cellIvs.getOrDefault(n): vivs.add some(c)
      for iv in vivs:
        if iv.isNone:
          hull = none(Interval)
          break
        hull = (if hull.isNone: iv
                else: some(interval(min(hull.get.lo, iv.get.lo),
                                    max(hull.get.hi, iv.get.hi))))
      if hull.isSome:
        pol.ranges[n] = hull.get
        changed = true

# ---- RFC-0016 HRV-24c: flow-sensitive local intervals -----------------------
#
# `localIntervals` is flow-insensitive, so a local whose value reads itself
# (`n = n + 1`, a loop counter) never gets an interval. `flowIntervals` is a
# standard interval abstract interpreter over the body: an environment per
# program point, a branch condition refines it (`x < e` on each branch), a
# loop head is a fixpoint reached with widening (a bound still moving after
# two rounds jumps to the end of the local's type) and then narrowed by two
# descending rounds, and every value a `let` or an assignment gives a local
# is joined into that local's summary. Arithmetic is checked: a value that
# leaves int64 or the local's own type has no interval (natively it wrapped,
# so it may be anything), and a local given one has no summary. A summary
# over-approximates every value the local holds at any point, so the scan
# reads it flow-insensitively, met with `localIntervals`' (both are sound).
# Only a `flowCandidate` is tracked: a local this body binds, of a signed or
# narrower-than-64-bit int type, that only a `let` or an assignment writes --
# never one a closure captures, a call may write or whose address is taken
# (those keep no interval: the full range of their type).

const FlowVisitBudget = 200_000
  ## Statement visits before `flowIntervals` gives up (a deep loop nest
  ## re-runs its inner fixpoints per outer round); the old summaries stand.

type
  FlowEnv = object
    live: bool                       ## false: no path reaches this point
    iv: Table[string, Interval]      ## a tracked name absent: no bound known
  FlowFrame = object
    loop: bool                       ## an `isWhile` (else a labelled block)
    label: string
    exits: seq[FlowEnv]              ## the `break`s that leave it
    conts: seq[FlowEnv]              ## a loop's `continue`s
  Flow = object
    tracked: HashSet[string]         ## names a condition may refine
    cands: Table[string, Interval]   ## a candidate local -> its type window
    fallback: RangeMap               ## the flow-insensitive summaries
    frames: seq[FlowFrame]
    record: bool                     ## a final pass: defs feed `summary`
    summary: Table[string, Option[Interval]]
    visits: int
    failed: bool

proc hull(a, b: Interval): Interval =
  interval(min(a.lo, b.lo), max(a.hi, b.hi))

proc joinEnv(a, b: FlowEnv): FlowEnv =
  if not a.live: return b
  if not b.live: return a
  result.live = true
  for k, v in a.iv:
    if b.iv.hasKey(k): result.iv[k] = hull(v, b.iv[k])

proc widenEnv(f: Flow; old, nxt: FlowEnv): FlowEnv =
  ## A bound that moved since `old` jumps to the end of its name's window.
  if not old.live: return nxt
  result = nxt
  for k, v in nxt.iv:
    if not old.iv.hasKey(k): continue
    let w = f.cands.getOrDefault(k, interval(low(int64), high(int64)))
    let o = old.iv[k]
    result.iv[k] = interval((if v.lo < o.lo: w.lo else: o.lo),
                            (if v.hi > o.hi: w.hi else: o.hi))

proc meetEnv(a, b: FlowEnv): FlowEnv =
  ## Both over-approximate the same states, so their meet does too.
  if not a.live or not b.live:
    return FlowEnv(live: false)
  result = a
  for k, v in b.iv:
    if result.iv.hasKey(k):
      let c = result.iv[k]
      let m = interval(max(c.lo, v.lo), min(c.hi, v.hi))
      if m.isEmpty: return FlowEnv(live: false)
      result.iv[k] = m
    else:
      result.iv[k] = v

proc forget(f: Flow; env: var FlowEnv; name: string) =
  ## `name` may now hold anything its flow-insensitive summary allows.
  if f.fallback.hasKey(name): env.iv[name] = f.fallback[name]
  else: env.iv.del name

proc bound(f: Flow; env: FlowEnv; x: IRExpr; op: IRBinop; y: IRExpr): FlowEnv =
  ## Refine `x` by `x op y` holding.
  result = env
  if x == nil or x.kind != iekVar or x.vname notin f.tracked: return
  let yi = tryEvalInterval(y, env.iv)
  if yi.isNone: return
  let w = f.cands.getOrDefault(x.vname, interval(low(int64), high(int64)))
  var c = env.iv.getOrDefault(x.vname, w)
  let y = yi.get
  if op == bLt:
    if y.hi == low(int64): return FlowEnv(live: false)
    c.hi = min(c.hi, y.hi - 1)
  elif op == bLe:
    c.hi = min(c.hi, y.hi)
  elif op == bGt:
    if y.lo == high(int64): return FlowEnv(live: false)
    c.lo = max(c.lo, y.lo + 1)
  elif op == bGe:
    c.lo = max(c.lo, y.lo)
  elif op == bEq:
    c = interval(max(c.lo, y.lo), min(c.hi, y.hi))
  elif op == bNe and y.lo == y.hi:
    if c.lo == y.lo and c.lo < high(int64): c.lo = c.lo + 1
    elif c.hi == y.lo and c.hi > low(int64): c.hi = c.hi - 1
  if c.isEmpty: return FlowEnv(live: false)
  result.iv[x.vname] = c

proc negated(op: IRBinop): IRBinop =
  if op == bLt: bGe
  elif op == bLe: bGt
  elif op == bGt: bLe
  elif op == bGe: bLt
  elif op == bEq: bNe
  else: bEq   ## bNe

proc mirrored(op: IRBinop): IRBinop =
  if op == bLt: bGt
  elif op == bLe: bGe
  elif op == bGt: bLt
  elif op == bGe: bLe
  else: op    ## bEq, bNe

proc refine(f: Flow; env: FlowEnv; c: IRExpr; pos: bool): FlowEnv =
  ## The states of `env` in which `c` is `pos`. Another shape refines nothing.
  if not env.live or c == nil: return env
  if c.kind == iekUnop and c.uop == uNot:
    return f.refine(env, c.operand, not pos)
  if c.kind != iekBinop: return env
  if c.bop == bAnd:
    if pos: return f.refine(f.refine(env, c.lhs, true), c.rhs, true)
    return joinEnv(f.refine(env, c.lhs, false),
                   f.refine(f.refine(env, c.lhs, true), c.rhs, false))
  if c.bop == bOr:
    if pos:
      return joinEnv(f.refine(env, c.lhs, true),
                     f.refine(f.refine(env, c.lhs, false), c.rhs, true))
    return f.refine(f.refine(env, c.lhs, false), c.rhs, false)
  if c.bop notin {bLt, bLe, bGt, bGe, bEq, bNe}: return env
  let op = if pos: c.bop else: negated(c.bop)
  result = f.bound(env, c.lhs, op, c.rhs)
  result = f.bound(result, c.rhs, mirrored(op), c.lhs)

proc define(f: var Flow; env: var FlowEnv; name: string; value: IRExpr) =
  ## A `let` or an assignment gives the candidate `name` the value `value`.
  if not env.live or name notin f.cands: return
  var v = tryEvalInterval(value, env.iv)
  if v.isSome:
    let w = f.cands[name]
    if v.get.lo < w.lo or v.get.hi > w.hi: v = none(Interval)  ## it wraps
  if f.record:
    if name notin f.summary: f.summary[name] = v
    elif v.isNone or f.summary[name].isNone: f.summary[name] = none(Interval)
    else: f.summary[name] = some(hull(f.summary[name].get, v.get))
  if v.isSome:
    env.iv[name] = v.get
    if f.fallback.hasKey(name):
      let o = f.fallback[name]
      let m = interval(max(o.lo, v.get.lo), min(o.hi, v.get.hi))
      if m.isEmpty: env = FlowEnv(live: false)
      else: env.iv[name] = m
  else:
    f.forget(env, name)

proc assignedIn(s: IRStmt; into: var HashSet[string]) =
  ## Every name a `let` or an assignment under `s` writes.
  if s == nil: return
  if s.kind == isLet: into.incl s.lname
  elif s.kind == isAssign: into.incl s.aname
  elif s.kind == isBlock:
    for c in s.stmts: assignedIn(c, into)
  elif s.kind == isIf:
    for br in s.branches: assignedIn(br.body, into)
    assignedIn(s.elseBody, into)
  elif s.kind == isWhile: assignedIn(s.wbody, into)
  elif s.kind == isTry:
    assignedIn(s.tryBody, into)
    for h in s.tryHandlers: assignedIn(h.body, into)
    assignedIn(s.tryFinally, into)

proc flowStmt(f: var Flow; s: IRStmt; env: FlowEnv): FlowEnv

proc flowLoopBody(f: var Flow; s: IRStmt; head: FlowEnv):
    tuple[back: FlowEnv, exits: seq[FlowEnv]] =
  f.frames.add FlowFrame(loop: true)
  var back = f.flowStmt(s.wbody, f.refine(head, s.wcond, true))
  let fr = f.frames.pop
  for c in fr.conts: back = joinEnv(back, c)
  (back, fr.exits)

proc flowWhile(f: var Flow; s: IRStmt; entry: FlowEnv): FlowEnv =
  ## The loop head's invariant: ascend from `entry` (widening from the third
  ## round on), then two narrowing rounds. A round of the decreasing sequence
  ## from a post-fixpoint stays above the least fixpoint, so the final head
  ## over-approximates every state reaching it; only then do the body's defs
  ## feed the summary.
  let rec = f.record
  f.record = false
  var head = entry
  var round = 0
  while not f.failed:
    var nxt = joinEnv(head, joinEnv(entry, f.flowLoopBody(s, head).back))
    if round >= 2: nxt = f.widenEnv(head, nxt)
    if nxt == head: break
    head = nxt
    inc round
    if round > 40: f.failed = true
  for _ in 0 ..< 2:
    if f.failed: break
    head = meetEnv(head, joinEnv(entry, f.flowLoopBody(s, head).back))
  f.record = rec
  let exits = f.flowLoopBody(s, head).exits
  result = f.refine(head, s.wcond, false)
  for e in exits: result = joinEnv(result, e)

proc flowStmt(f: var Flow; s: IRStmt; env: FlowEnv): FlowEnv =
  result = env
  if s == nil or not env.live or f.failed: return
  inc f.visits
  if f.visits > FlowVisitBudget:
    f.failed = true
    return
  case s.kind
  of isBlock:
    if s.blkLabel.len > 0: f.frames.add FlowFrame(label: s.blkLabel)
    for c in s.stmts: result = f.flowStmt(c, result)
    if s.blkLabel.len > 0:
      for e in f.frames.pop.exits: result = joinEnv(result, e)
  of isIf:
    var cur = env
    var outs = FlowEnv(live: false)
    for br in s.branches:
      outs = joinEnv(outs, f.flowStmt(br.body, f.refine(cur, br.cond, true)))
      cur = f.refine(cur, br.cond, false)
    result = joinEnv(outs, f.flowStmt(s.elseBody, cur))
  of isLet:
    f.define(result, s.lname, s.lvalue)
  of isAssign:
    f.define(result, s.aname, s.avalue)
  of isWhile:
    result = f.flowWhile(s, env)
  of isTry:
    # A raise may leave the body anywhere, so a handler or the `finally`
    # starts from any state the body passes through: every name the
    # statement writes forgets its bound, and each part starts from that.
    var ws: HashSet[string]
    assignedIn(s, ws)
    var k = env
    for n in ws: f.forget(k, n)
    discard f.flowStmt(s.tryBody, k)
    for h in s.tryHandlers: discard f.flowStmt(h.body, k)
    result = f.flowStmt(s.tryFinally, k)
  of isBreak:
    var i = f.frames.len - 1
    while i >= 0 and (if s.brkLabel.len == 0: not f.frames[i].loop
                      else: f.frames[i].label != s.brkLabel):
      dec i
    if i < 0: f.failed = true
    else: f.frames[i].exits.add env
    result = FlowEnv(live: false)
  of isContinue:
    var i = f.frames.len - 1
    while i >= 0 and not f.frames[i].loop: dec i
    if i < 0: f.failed = true
    else: f.frames[i].conts.add env
    result = FlowEnv(live: false)
  of isReturn, isRaise:
    result = FlowEnv(live: false)
  of isAssert, isAssume, isCall, isIndex, isIndexAssign, isSeqPop, isTabKeys,
     isSetLen, isVariantField, isVariantReassign, isVariantReassignSymbolic,
     isVariantConstructSym, isDeref, isNew, isDerefWrite, isTargetLabel,
     isUnsupported, isUnsafeCast, isUndefined:
    discard   ## writes no tracked name (`flowCandidate`)

proc flowCandidate(du: DefUse; pol: BanPolicy; n: string): bool =
  n in du.declared and n notin du.otherWrites and n notin du.captured and
    n notin du.addrTaken and   ## RFC-0016 HRV-24d: a call may store into it
    n notin pol.intVars and n notin pol.roots and
    du.letTys.getOrDefault(n) != nil and du.letTys[n].kind == itInt and
    (du.letTys[n].signed or du.letTys[n].width < 64)

proc flowIntervals(s: IRStmt; du: DefUse; pol: var BanPolicy) =
  ## RFC-0016 HRV-24c. See the section head. Runs after `localIntervals`,
  ## whose summaries are the fallback and are met with these.
  var f = Flow(record: true, fallback: pol.ranges)
  for n in du.declared:
    if flowCandidate(du, pol, n):
      let t = du.letTys[n]
      f.cands[n] = bvWindow(t.width, t.signed)
      f.tracked.incl n
  for n in pol.intVars:
    if n in pol.ranges and n notin du.assigned and n notin du.otherWrites:
      f.tracked.incl n
  if f.cands.len == 0: return
  var entry = FlowEnv(live: true, iv: pol.ranges)
  for n in f.cands.keys: entry.iv.del n   ## not yet defined
  discard f.flowStmt(s, entry)
  if f.failed: return
  for n, v in f.summary:
    if v.isNone: continue
    if pol.ranges.hasKey(n):
      let o = pol.ranges[n]
      let m = interval(max(o.lo, v.get.lo), min(o.hi, v.get.hi))
      if not m.isEmpty: pol.ranges[n] = m
    else:
      pol.ranges[n] = v.get

proc banUnprovable(e: IRExpr, pol: BanPolicy, banned: var HashSet[string]) =
  ## RFC-0016 HRV-24. `e` is arithmetic the interval proof cannot bound under
  ## unchecked semantics. Whole-program ban (every int param) unless the
  ## policy is per-node, every leaf is traced (`provLeafOk`) and every dependency of `e`
  ## is traced to a param: then only the int params it depends on are
  ## banned. A non-int param (HRV-24b) is a root: its value on entry is an
  ## input no int param's value is in, and every write to it is traced.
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
    elif v notin pol.intVars and v notin pol.roots:
      # A name nothing here defines (a global, a result a statement the
      # trace does not model binds): unknown.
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
    if s.raiseCell != nil:
      collectBanFromExpr(s.raiseCell, pol, result)   # RFC-0016 PRC-38h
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
    let du = buildDefUse(s, pol.intVars + pol.roots, pol.callShapes)
    pol.prov = du.prov
    localIntervals(du, pol)
    flowIntervals(s, du, pol)   ## RFC-0016 HRV-24c
  collectBanImpl(s, pol)

proc collectBan*(s: IRStmt,
                 intVars: HashSet[string]): HashSet[string] =
  ## Bit-twiddling-only scan (ADR-0001's original rule). Equivalent to
  ## `collectBan(s, BanPolicy(intVars: intVars))` — the wrap scan is off.
  collectBan(s, BanPolicy(intVars: intVars))
