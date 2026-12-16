## RFC-fuzzer-nextgen G6 — combinator transparency descriptor + composition
## algebra (RFC §G-concolic, "Strategy-combinator transparency is the yield
## ceiling" — see `docs/rfc/0003-fuzzer-nextgen.md` ~lines 875-925).
##
## G1b/G2/G3 wired the concolic bridge with a MINIMAL draw->param classifier:
## a direct draw is transparent, anything behind a combinator concretizes.
## Since `map`/`filter` are the most common combinators, that severs the
## symbolic link at the first one written — `integers().map(f)` already
## opaques. This module is the fix's PURE half: a per-combinator
## **transparency descriptor** plus a **composition algebra** (`∘`) so a
## chain like `.map(f).map(g).filter(p)` still resolves to one COMPOSED
## descriptor from draw to branch, not just a single combinator's own.
##
## Zero Z3 dependency by design (mirrors `fuzzmacro.nim`'s own AST-capture
## module and `fuzz.nim`'s Z3-free stance) — this module is pure data +
## pure functions, usable both at macro-expansion time (`fuzzmacro.nim`
## walks the captured strategy AST and classifies each combinator through
## it) and in ordinary test code (the algebra is exercised directly, no
## walker/Z3 involved). The macro flattens a *finished* descriptor into the
## primitive fields of a `ConcolicParamBinding` (drawIndex/coefficients/
## conjunct list) at expansion time, so the Z3-facing runtime never sees
## this module's ref-based tree. Since slice 114u `smt/runtime.nim` imports
## only `PredicateSpec`/`PredOp` and the non-raising `evalPredicateChecked`
## (it is listed in the d3 census's `noWalkerSites`), so a raise or a
## threadvar added here reaches the walker unaudited: keep it pure.
##
## ---- The `∘` direction (PINNED) -------------------------------------------
##
## `compose(first, second)` means: apply `first`'s transform, THEN
## `second`'s — i.e. **left-to-right pipeline order**, matching the order a
## chain is WRITTEN: `s.map(f).map(g)` classifies as
## `compose(descriptorOf(f), descriptorOf(g))`. This is the OPPOSITE of
## standard mathematical composition notation (`g∘f` normally means "f
## first"); we still call the operator `∘` per the RFC's own naming, but
## always mean the pipeline direction. Every doc comment/rule below is
## stated in this direction; `tests/tsymex_g6_algebra.nim`'s "direction
## consistent for a 3+ combinator chain" case is the concrete pin.
##
## ---- The 5 categories -------------------------------------------------
##
## - `dkIdentity`   — transparent passthrough: value IS the root draw.
## - `dkAffine`     — value = a*root + b (map with an affine body).
## - `dkPredicated` — a transparent `base` (identity/affine)
##   PLUS a list of extra Z3 conjuncts (`filter`'s accept-path) — every
##   conjunct is maintained ROOT-RELATIVE (see below), never relative to
##   some intermediate pipeline stage, so it can be asserted directly
##   against the root draw variable at Z3-build time with no further
##   substitution needed by the runtime.
## - `dkOpaque`     — nothing is known; concretize downstream, as today.
## - `dkBranching`  — enumerable `flatMap`: the next strategy is chosen from
##   the prior draw's value over a small, statically-enumerable case set
##   (`cases`); each case pairs a guard (`PredicateSpec`, checked against
##   the DISCRIMINATOR draw) with the descriptor of what that case
##   produces (a SEPARATE, later draw — not a further transform of the
##   discriminator's own root).
##
## ---- Root-relative predicates ------------------------------------------
##
## A `PredicateSpec` is always `(a*root + b) op lit`, where `root` is the
## SAME underlying draw the whole descriptor traces back to. When a filter
## is classified in isolation its predicate is initially expressed relative
## to ITS OWN input (whatever flows in at that point in the chain); folding
## it into an accumulated descriptor via `compose` re-expresses it relative
## to the chain's root by substituting the accumulated base's own (a, b)
## through it — pure algebraic expansion, never a division, so comparison
## direction never needs flipping.

import std/sequtils

type
  DescriptorKind* = enum
    dkIdentity
    dkAffine
    dkPredicated
    dkOpaque
    dkBranching

  PredOp* = enum
    poEq, poNe, poLt, poLe, poGt, poGe

  PredicateSpec* = object
    ## `(a*root + b) op lit` — see the module doc's "root-relative
    ## predicates" section. `a == 1, b == 0` is the common case (the
    ## predicate is checked directly against an unmodified draw).
    a*, b*: int64
    op*: PredOp
    lit*: int64

  TransparencyDescriptor* = ref object
    case kind*: DescriptorKind
    of dkIdentity: discard
    of dkAffine:
      a*, b*: int64                            ## value = a*root + b
    of dkPredicated:
      base*: TransparencyDescriptor            ## dkIdentity/dkAffine
      conjuncts*: seq[PredicateSpec]           ## root-relative, ANDed
    of dkOpaque: discard
    of dkBranching:
      cases*: seq[BranchingCase]

  BranchingCase* = object
    guard*: PredicateSpec       ## checked against the DISCRIMINATOR draw
    then*: TransparencyDescriptor ## what THAT case produces (own draw(s))

# ---- constructors -----------------------------------------------------------

proc dIdentity*(): TransparencyDescriptor =
  TransparencyDescriptor(kind: dkIdentity)

proc dAffine*(a, b: int64): TransparencyDescriptor =
  TransparencyDescriptor(kind: dkAffine, a: a, b: b)

proc dPredicated*(base: TransparencyDescriptor,
                  conjuncts: seq[PredicateSpec]): TransparencyDescriptor =
  TransparencyDescriptor(kind: dkPredicated, base: base, conjuncts: conjuncts)

proc dOpaque*(): TransparencyDescriptor =
  TransparencyDescriptor(kind: dkOpaque)

proc dBranching*(cases: seq[BranchingCase]): TransparencyDescriptor =
  TransparencyDescriptor(kind: dkBranching, cases: cases)

# ---- predicate substitution --------------------------------------------------

proc substituteAffine*(p: PredicateSpec, a, b: int64): PredicateSpec =
  ## Re-express `p` (currently relative to some value `v`) relative to
  ## `v`'s OWN root, given `v = a*root + b`. Pure algebraic expansion:
  ## `(p.a*v + p.b) op p.lit` == `(p.a*a)*root + (p.a*b + p.b) op p.lit` —
  ## substitution, never division, so `p.op` never flips.
  PredicateSpec(a: p.a * a, b: p.a * b + p.b, op: p.op, lit: p.lit)

proc evalPredicate*(p: PredicateSpec, rootVal: int64): bool =
  ## Pure (non-Z3) evaluation — used for concrete branch-selection
  ## (`dkBranching` resolution against a recorded trace value) and by the
  ## algebra's own tests.
  let v = p.a * rootVal + p.b
  case p.op
  of poEq: v == p.lit
  of poNe: v != p.lit
  of poLt: v <  p.lit
  of poLe: v <= p.lit
  of poGt: v >  p.lit
  of poGe: v >= p.lit

proc affineChecked*(a, x, b: int64; r: var int64): bool =
  ## Slice 114w4'. `r = a*x + b` computed EXACTLY in 128 bits, true only when
  ## the final value lies in int64 (`r` untouched otherwise). The intermediate
  ## product `a*x` may leave int64: the affine form is an extraction of the
  ## user's code, whose own evaluation order differs (`(y-5e18)+y` against
  ## `2*y-5e18`), so only the FINAL value is the decline condition. Never
  ## raises and never wraps.
  let neg = (a < 0) != (x < 0)
  let ua = if a < 0: 0'u64 - cast[uint64](a) else: cast[uint64](a)
  let ux = if x < 0: 0'u64 - cast[uint64](x) else: cast[uint64](x)
  # |a| * |x| as a 128-bit (hi, lo) from 32-bit limbs
  let a0 = ua and 0xFFFFFFFF'u64
  let a1 = ua shr 32
  let x0 = ux and 0xFFFFFFFF'u64
  let x1 = ux shr 32
  let p00 = a0 * x0
  let p01 = a0 * x1
  let p10 = a1 * x0
  let p11 = a1 * x1
  let mid = (p00 shr 32) + (p01 and 0xFFFFFFFF'u64) + (p10 and 0xFFFFFFFF'u64)
  var lo = (p00 and 0xFFFFFFFF'u64) or (mid shl 32)
  var hi = p11 + (p01 shr 32) + (p10 shr 32) + (mid shr 32)
  if neg:  # two's complement negate of the 128-bit magnitude
    lo = not lo
    hi = not hi
    lo = lo + 1
    if lo == 0: hi = hi + 1
  # + sign-extended b
  let sum = lo + cast[uint64](b)
  if sum < lo: hi = hi + 1
  if b < 0: hi = hi + not 0'u64
  lo = sum
  # in int64 iff hi is the sign extension of lo
  let ext = if (lo shr 63) == 1: not 0'u64 else: 0'u64
  if hi != ext: return false
  r = cast[int64](lo)
  true

proc evalPredicateChecked*(p: PredicateSpec, rootVal: int64): int =
  ## Slice 114w4. `evalPredicate` without the raise: 1 true, 0 false, -1 when
  ## the FINAL value `a*rootVal + b` leaves int64 (slice 114w4': the product
  ## alone leaving int64 is no longer a decline, matching the symbolic guard
  ## term's single side condition).
  var v: int64
  if not affineChecked(p.a, rootVal, p.b, v): return -1
  let t = case p.op
    of poEq: v == p.lit
    of poNe: v != p.lit
    of poLt: v <  p.lit
    of poLe: v <= p.lit
    of poGt: v >  p.lit
    of poGe: v >= p.lit
  if t: 1 else: 0

# ---- composition algebra -----------------------------------------------------

proc compose*(first, second: TransparencyDescriptor): TransparencyDescriptor

proc composeBase(base: TransparencyDescriptor,
                  second: TransparencyDescriptor): TransparencyDescriptor =
  ## `predicated`'s `base` is restricted to {identity, affine} (never itself predicated/opaque/branching — a filter's
  ## conjuncts always fold into the OUTER `conjuncts` seq, never nest a
  ## second predicated layer). Composing it forward reuses the same total
  ## `compose` — `base`'s kind is always one `compose` already handles.
  compose(base, second)

proc compose*(first, second: TransparencyDescriptor): TransparencyDescriptor =
  # ---- identity: neutral element both directions ----
  if first.kind == dkIdentity: return second
  if second.kind == dkIdentity: return first
  # ---- opaque: absorbing both directions ----
  if first.kind == dkOpaque or second.kind == dkOpaque: return dOpaque()

  result = case first.kind
  of dkIdentity, dkOpaque: dOpaque()  # unreachable (handled above)

  of dkAffine:
    case second.kind
    of dkIdentity, dkOpaque: return dOpaque()  # unreachable
    of dkAffine:
      # affine ∘ affine = affine, coefficients composed pipeline-order:
      # y1 = a1*x+b1 ; y2 = a2*y1+b2 = (a2*a1)*x + (a2*b1+b2)
      dAffine(second.a * first.a, second.a * first.b + second.b)
    of dkPredicated:
      # affine ∘ predicated: the filter's conjuncts were classified
      # relative to ITS OWN input (== this affine's output) — re-express
      # them relative to root via the affine substitution, and carry the
      # conjunct forward per "predicated ∘ t = t (conjunct carried)",
      # mirrored for the affine-then-predicated direction.
      dPredicated(composeBase(first, second.base),
                  second.conjuncts.mapIt(substituteAffine(it, first.a, first.b)))
    of dkBranching:
      # .map(f).flatMap(g): g's guards were classified relative to f's
      # output — re-express them relative to root; each case's OWN
      # continuation is untouched (a separate, later draw).
      dBranching(second.cases.mapIt(
        BranchingCase(guard: substituteAffine(it.guard, first.a, first.b),
                       then: it.then)))

  of dkPredicated:
    case second.kind
    of dkIdentity, dkOpaque: return dOpaque()  # unreachable
    of dkAffine:
      # predicated ∘ affine = affine (conjunct carried, unchanged — the
      # affine runs AFTER the filter's condition already fired against a
      # root-relative value, so re-anchoring is a no-op for the conjunct).
      dPredicated(composeBase(first.base, second), first.conjuncts)
    of dkPredicated:
      # predicated ∘ predicated: conjoin BOTH — the second's own
      # conjuncts are relative to ITS input (== first's base's output),
      # substituted through first.base the same way affine∘predicated
      # does when first.base is affine; an identity base needs no
      # numeric adjustment (a=1,b=0 no-op).
      let carried =
        case first.base.kind
        of dkAffine: second.conjuncts.mapIt(substituteAffine(it, first.base.a, first.base.b))
        else: second.conjuncts  # identity base: unchanged
      dPredicated(composeBase(first.base, second.base), first.conjuncts & carried)
    of dkBranching:
      # .filter(p).flatMap(g): fold per-case, carrying first's conjuncts
      # forward is not representable in a single-PredicateSpec guard, so
      # (documented, sound-by-RFC's-own-stance: a wasted candidate at
      # worst, Track E re-verifies) we approximate by composing through
      # the filter's `base` only, same as the affine case.
      dBranching(second.cases.mapIt(
        (if first.base.kind == dkAffine:
           BranchingCase(guard: substituteAffine(it.guard, first.base.a, first.base.b), then: it.then)
         else:
           it)))

  of dkBranching:
    # branching ∘ anything: distribute the continuation across every
    # case — "per the enumerable rule" (RFC). Each case's OWN `then`
    # composes with `second` exactly like a plain chain-fold would.
    dBranching(first.cases.mapIt(BranchingCase(guard: it.guard, then: compose(it.then, second))))
