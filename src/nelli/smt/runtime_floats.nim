# runtime_floats.nim -- Cluster F: the float helpers and the `lower()`
# dispatch arm for `iekFloatLit`, `iekConvIntToFloat`, `iekConvFloatToInt`,
# `iekMathCall` (Cluster F, Stage 7 / Stage 8, CR-7).
#
# A real module (RFC-0016 review D3c-4): it imports `./symval` and
# `./walk_state` and names no `runtime.nim` symbol. `runtime.nim` imports it
# before `lower`'s body and calls `lowerFloatArm` directly; the verbs it
# needs that `runtime.nim` defines later (`lower`, `iteSV`) go through
# `lowerHooks`.
#   mkFloatLitSym, toBv64ForFp, lowerMathCall -- Cluster F float helpers
#   (only used by lowerFloatArm or each other).
import std/options
import std/[tables, sets]
import std/math
import std/[sets, tables]
from std/strutils import parseBiggestUInt, startsWith
import z3
import ./types
import ./symval
import ./walk_state
from ./heap_model import containerCard   ## RFC-0016 W-41m: the per-run `floatCircuitSymbolic`
import ./z3check       # `foldedBoolValue`
import ./termtable     # `abstractedGuard`: a z3-only leaf
import ./definedness
import ./stdlib_rows  ## RFC-0016 W-41h: `fmtPow10`, `fmtFloatPrecCap`
import ./heap_model   ## R2-4: `iteSV`, the SymVal merge
import ./string_lower_support  ## RFC-0016 SND-19b: `isIteApp`

proc mkFloatLitSym(v: float64, width: int): SymVal =
  ## Phase 15 F2: lower a float literal to a Z3 FP numeral, honoring
  ## NaN / ±Inf / -0.0 (ADR-0005) via Nim's `classify`.
  let cls = classify(v)
  if width == 32:
    SymVal(kind: svFloat32, fp32:
      (case cls
       of fcNan:     mkFpNaN[8, 24]()
       of fcInf:     mkFpInf[8, 24](false)
       of fcNegInf:  mkFpInf[8, 24](true)
       of fcNegZero: mkFpZero[8, 24](true)
       else:         mkFloat32(float32(v))))
  else:
    SymVal(kind: svFloat64, fp64:
      (case cls
       of fcNan:     mkFpNaN[11, 53]()
       of fcInf:     mkFpInf[11, 53](false)
       of fcNegInf:  mkFpInf[11, 53](true)
       of fcNegZero: mkFpZero[11, 53](true)
       else:         mkFloat64(v)))

proc toBv64ForFp(sv: SymVal): Z3BitVec[64] =
  ## Phase 15 F5: obtain the 64-bit bit pattern of an integer SymVal
  ## directly for an int->float conversion, WITHOUT round-tripping
  ## through the Z3 mathematical-Int sort.
  ##
  ## The earlier form `intToBv[64](toZ3Int(sv), ...)` emitted
  ## `int2bv(bv2int(x))` for a BV operand. That sandwich mixes the
  ## Int + BV + FP theories in one query: trivial for an equality
  ## goal (Z3 guesses a model), but pathological for an ordering goal
  ## (e.g. `float(x) > 1.5`), where Z3 never terminates. Operating on
  ## the bitvector directly keeps the query in QF_BVFP, which Z3 solves
  ## by bit-blasting. Narrower ints are sign-/zero-extended per signedness.
  case sv.kind
  of svBV64: sv.bv64
  of svBV32: (if sv.signed: signExtend(sv.bv32, 32) else: zeroExtend(sv.bv32, 32))
  of svBV16: (if sv.signed: signExtend(sv.bv16, 48) else: zeroExtend(sv.bv16, 48))
  of svBV8:  (if sv.signed: signExtend(sv.bv8, 56)  else: zeroExtend(sv.bv8, 56))
  of svInt:
    # CR-17(b) DEFENSIVE: a genuine Z3 unbounded Int feeding a float conversion
    # would produce `int2bv(zi)` here, then `toFpFromSigned(int2bv(zi))`.
    # If that FP value is later ordered (e.g. `float(x) > 1.5`), the query
    # becomes `fp.to.sbv(int2bv(zi))` in an ordering goal — the F5 pathology
    # (Int+BV+FP round-trip). This arm is a "last resort" that no current
    # parser arm should ever reach (all integer types lower to BV variants via
    # their abstraction layer). Classify sxUnknown (honest) rather than risking
    # the F5 hang shape.
    raise (ref SymexUnsupportedOpError)(op: "float(svInt)",  # [raise-audited: boundary-abort -- caught by runSymexCaught -> sxUnknown + feUnsupportedOpAborted; CR-17 defensive decline, an svInt operand is never silently converted]
      msg: "float() of an unbounded-Int operand (svInt) is not modeled " &
           "(CR-17: emitting int2bv(Z3Int)→FP risks the F5 ordering pathology; " &
           "the integer abstraction layer should lower integer params to BV, not svInt)")
  else:
    raise newException(ValueError,  # [raise-audited: category-c: float() takes only integer operands (Nim sem), and an integer-typed expression lowers to svBV8/16/32/64 or svInt, all handled above]
      "float(): operand is not an integer — got " & $sv.kind)

proc fpNumeralBits[E, S: static int](ctx: Z3Context;
                                     a: Z3AnyAst): Option[uint64] =
  ## RFC-0016 PRC-41b part 2. The IEEE bits of `a`, a ground FP value, or
  ## none when it does not fold to a numeral. A NaN reads as the quiet NaN
  ## (the theory has one NaN; every libm maps a NaN operand to a NaN).
  let fp = wrap[Z3Fp[E, S]](ctx, a.raw)
  case foldedBoolValue(isNaN(fp))
  of Z3_L_TRUE:
    return some(if E + S == 32: uint64(0x7fc0_0000'u32)
                else: 0x7ff8_0000_0000_0000'u64)
  of Z3_L_FALSE: discard
  else: return none(uint64)
  let b = simplifyBounded(toIeeeBv(fp))
  if not isNumeralAst(ctx, b.raw): return none(uint64)
  some(parseBiggestUInt(getNumeralString(b)))

type
  FmodDivisor = object
    ## RFC-0016 WIN-F3b. A ground `fmod` divisor's significand split as
    ## `my = odd * 2^tz` (`odd` odd), with `pow[k] = 2^k mod odd` for every
    ## `k` below the order of 2 modulo `odd` (`pow.len`).
    tz: int
    odd: uint64
    pow: seq[uint64]

proc fmodDivisor(bits: uint64; E, S: int): Option[FmodDivisor] =
  ## RFC-0016 WIN-F3b. The split of a ground divisor's significand, or none
  ## when it is a NaN, an infinity or a zero (the circuit's selects decide
  ## those), or when the order of 2 modulo its odd part is `2^E - 1` or
  ## more. The residue path selects one of `pow.len` ground residues by a
  ## `W`-bit comparison each, where the restoring circuit it replaces holds
  ## `2^E - 1` steps of an `S + 2`-bit subtraction and select each; at an
  ## order of `2^E - 1` or more the table is no smaller than that circuit,
  ## and the circuit stands (`1e22 = 5^22 * 2^22`: the order of 2 modulo
  ## `5^22` is `4 * 5^21`; `0.1`'s odd part has order 108, `7.0`'s 3).
  ## The bound is the circuit's own size, so finding the order costs at most
  ## `2^E - 1` steps of `2v mod odd` here.
  let F = S - 1
  let e = (bits shr F) and ((1'u64 shl E) - 1)
  let f = bits and ((1'u64 shl F) - 1)
  if e == (1'u64 shl E) - 1: return none(FmodDivisor)
  let my = if e == 0: f else: f or (1'u64 shl F)
  if my == 0: return none(FmodDivisor)
  var d = FmodDivisor(odd: my)
  while (d.odd and 1) == 0:
    d.odd = d.odd shr 1
    inc d.tz
  let steps = (1 shl E) - 1
  var v = 1'u64 mod d.odd
  d.pow.add v
  while true:
    v = (v * 2) mod d.odd          # `odd < 2^S <= 2^53`: `2v` fits
    if v == d.pow[0]: break
    if d.pow.len >= steps - 1: return none(FmodDivisor)
    d.pow.add v
  some(d)

proc fmodLoopLemmas[E, S: static int](r: Z3AnyAst; args: seq[Z3AnyAst]): seq[Z3Bool] =
  ## RFC-0016 PRC-41b. The `fmod` family's lemmas (`AbstractionLemmas`):
  ## facts about `r`, standing for `fmodBits`'s loop-path result over `x`
  ## and `y` (the term the select over the special cases takes when `x` and
  ## `y` are finite, `y` non-zero and `|x| >= |y|`), each true of it for
  ## EVERY `x` and `y`, so a query whose abstraction they leave
  ## unsatisfiable is unsatisfiable itself. On that path `r` is C's `fmod`
  ## (exact): finite, `|r| < |y|`, and its sign bit is `x`'s (a zero result
  ## too: `fmod(-4.0, 2.0)` is `-0.0`). Off the path the select does not
  ## take `r`, and nothing is said of it.
  const W = E + S
  let ctx = r.ctx
  let x = wrap[Z3Fp[E, S]](ctx, args[0].raw)
  let y = wrap[Z3Fp[E, S]](ctx, args[1].raw)
  let v = wrap[Z3Fp[E, S]](ctx, r.raw)
  let loop = not isNaN(x) and not isNaN(y) and not isInf(x) and
             not isInf(y) and not isZero(y) and not (abs(x) < abs(y))
  @[implies(loop, not isNaN(v) and not isInf(v)),
    implies(loop, abs(v) < abs(y)),
    implies(loop, extract(toIeeeBv(v), W - 1, W - 1) ==
                  extract(toIeeeBv(x), W - 1, W - 1))]

proc fmodLoopPath[E, S: static int](x, y: Z3Fp[E, S]; steps: int): Z3Fp[E, S] =
  ## RFC-0016 PRC-41b. The loop-path result of `fmodBits` (the circuit it
  ## documents): `|x| mod |y|` by restoring division of the aligned
  ## significands, with `x`'s sign, exact where the selects take it (`x`
  ## and `y` finite, `y` non-zero, `|x| >= |y|`). `steps < 0` builds the
  ## general circuit, `2^E - 1` steps selected by the bits of `d = ex - ey`;
  ## `steps >= 0` builds exactly `steps` steps and no select, the general
  ## circuit's value at every `x` and `y` whose exponent fields put
  ## `d == steps` (the binade refinement, `fmodRefine`). Either result is
  ## recorded in `fmodTermIds`, so a query holding it runs on the bit-level
  ## pipeline (`querySolver`).
  const W = E + S
  const F = S - 1
  const bias = (1 shl (E - 1)) - 1
  let bx = toIeeeBv(x)
  let by = toIeeeBv(y)
  proc unpack(b: Z3BitVec[W]): (Z3BitVec[S], Z3BitVec[W]) =
    let e = extract(b, W - 2, F)
    let f = extract(b, F - 1, 0)
    let sub = e == mkBitVec[E](0'u)
    let m = ite(sub, concat(mkBitVec[1](0'u), f), concat(mkBitVec[1](1'u), f))
    let ex = ite(sub, mkBitVec[W](int64(1 - bias - F)),
                 zeroExtend(e, W - E) - mkBitVec[W](int64(bias + F)))
    (m, ex)
  let (mx, ex) = unpack(bx)
  let (my, ey) = unpack(by)
  let d = ex - ey
  proc step(rb: Z3BitVec[S]): Z3BitVec[S] =
    ## `r -> (2r) mod my` for `r < my`: one compare-and-subtract.
    let s = concat(rb, mkBitVec[1](0'u))            # 2r, S+1 bits
    let t = zeroExtend(s, 1) - zeroExtend(my, 2)    # 2r - my, S+2 bits
    let borrow = extract(t, S + 1, S + 1) == mkBitVec[1](1'u)
    ite(borrow, extract(s, S - 1, 0), extract(t, S - 1, 0))
  var r = bvurem(mx, my)
  if steps < 0:
    # RFC-0016 WIN-F3b. A ground divisor whose odd part has an order of 2
    # below `2^E - 1` (`fmodDivisor`) takes the exponent gap `d` in two
    # ranges. With `my = odd * 2^tz`:
    #  * `d >= tz`: `mx * 2^d = 2^tz * (mx * 2^(d - tz))`, and for every
    #    integer `A`, `(2^tz * A) mod (2^tz * odd) = 2^tz * (A mod odd)`, so
    #    `R = 2^tz * (((mx mod odd) * (2^(d - tz) mod odd)) mod odd)`; and
    #    `2^k mod odd` is `pow[k mod n]`, `n` the order (`2^n = 1 mod odd`),
    #    a ground residue selected by `k mod n` before the one multiply and
    #    reduction. This is the same integer `R` the steps compute, so the
    #    result is unchanged.
    #  * `d < tz`: the steps run as below, but only the blocks for the bits
    #    of `d` below `tz` (`d < tz` sets no higher one), so the circuit
    #    holds `tz - 1` steps or fewer, not `2^E - 1`.
    # Measured (eos, c, Z3 4.13.4): `x > 1e20 and x mod 7.0 == 1.0` (`7.0 =
    # 7 * 2^50`, order 3) was `unknown` at the 60 s clock with the 2047
    # steps; with `E` square-and-multiply steps for `2^k mod odd` in their
    # place (no table) it was sat in 58.0 s, one 106-bit multiply and
    # reduction a step.
    var gd = none(FmodDivisor)
    block:
      let yb = fpNumeralBits[E, S](y.ctx, toAnyAst(y))
      if yb.isSome: gd = fmodDivisor(yb.get, E, S)
    var blocks = E
    if gd.isSome:
      blocks = 0
      while blocks < E and (1 shl blocks) < gd.get.tz: inc blocks
    for i in 0 ..< blocks:
      var rb = r
      for k in 0 ..< (1 shl i): rb = step(rb)
      let dbit = (lshr(d, mkBitVec[W](uint(i))) and mkBitVec[W](1'u)) ==
                 mkBitVec[W](1'u)
      r = ite(dbit, rb, r)
    if gd.isSome:
      let g = gd.get
      let n = g.pow.len
      let k = bvurem(d - mkBitVec[W](int64(g.tz)), mkBitVec[W](uint64(n)))
      var pk = mkBitVec[2 * S](g.pow[n - 1])
      for j in countdown(n - 2, 0):
        pk = ite(k == mkBitVec[W](uint64(j)), mkBitVec[2 * S](g.pow[j]), pk)
      let mr = zeroExtend(bvurem(mx, mkBitVec[S](g.odd)), S)   # 2S bits
      let rr = bvurem(mr * pk, mkBitVec[2 * S](g.odd))
      let fast = extract(rr, S - 1, 0) shl mkBitVec[S](uint64(g.tz))
      r = ite(bvsge(d, mkBitVec[W](int64(g.tz))), fast, r)
  else:
    for k in 0 ..< steps: r = step(r)
  let rw = zeroExtend(r, W - S)
  let fRb = toIeeeBv(toFpFromUnsigned(rw, Z3Fp[E, S]))
  let eR = zeroExtend(extract(fRb, W - 2, F), W - E)
  let normalBits = fRb + (ey shl mkBitVec[W](uint(F)))
  let subBits = rw shl (ey + mkBitVec[W](int64(bias + F - 1)))
  let mag = ite(r == mkBitVec[S](0'u), mkBitVec[W](0'u),
                ite(bvsge(eR + ey, mkBitVec[W](1'u)), normalBits, subBits))
  let sgn = extract(bx, W - 1, W - 1)
  result = bvToFpBits(concat(sgn, extract(mag, W - 2, 0)), Z3Fp[E, S])
  fmodTermIds.add astId(result.ctx, result.raw)

proc fmodRefine[E, S: static int](ctx: Z3Context; args: seq[Z3AnyAst];
                                  m: Z3Model): Option[AbstractionRefinement] =
  ## RFC-0016 PRC-41b (binade refinement). The `fmod` family's refinement
  ## (`AbstractionRefine`) at the operand point `m` chose: the loop-path
  ## circuit with exactly the `d = ex - ey` steps that point's exponent
  ## fields fix, under `x` and `y` keeping those fields. On that binade pair
  ## the general circuit selects just those steps, so the two terms agree
  ## at every `x` and `y` there, and a model of the query with the cheaper
  ## one is a model of the query. The lemmas say nothing that steers `x`
  ## towards a value with a given remainder (`x > 1e20 and x mod 7.0 ==
  ## 1.0`: one point in seven), so a round that only blocked the point
  ## bought nothing; the binade holds the solution whenever the model's
  ## exponent does, and a `d`-step circuit (64 at `1e20 mod 7.0`) is
  ## decided where the `2^E - 1`-step one spent the clock rewriting
  ## (Z3 4.13.4). None off the loop path: a non-finite operand or
  ## `ex < ey` (`|x| < |y|`), where the selects do not take the result.
  const W = E + S
  const F = S - 1
  const bias = (1 shl (E - 1)) - 1
  proc expField(a: Z3AnyAst): Option[uint64] =
    let v = wrap[Z3Fp[E, S]](ctx, m.eval(a, modelCompletion = true).raw)
    let e = simplifyBounded(extract(toIeeeBv(v), W - 2, F))
    var u: uint64
    if not Z3_is_numeral_ast(ctx.raw, e.raw) or
       not Z3_get_numeral_uint64(ctx.raw, e.raw, addr u): return
    some(u)
  let exo = expField(args[0])
  let eyo = expField(args[1])
  if exo.isNone or eyo.isNone: return
  const allOnes = uint64((1 shl E) - 1)
  if exo.get == allOnes or eyo.get == allOnes: return   # infinite or NaN
  proc ulpExp(e: uint64): int =
    if e == 0: 1 - bias - F else: int(e) - bias - F
  let d = ulpExp(exo.get) - ulpExp(eyo.get)
  if d < 0: return                                      # `|x| < |y|`
  let x = wrap[Z3Fp[E, S]](ctx, args[0].raw)
  let y = wrap[Z3Fp[E, S]](ctx, args[1].raw)
  some(AbstractionRefinement(term: toAnyAst(fmodLoopPath(x, y, d)),
    under: @[extract(toIeeeBv(x), W - 2, F) == mkBitVec[E](exo.get),
             extract(toIeeeBv(y), W - 2, F) == mkBitVec[E](eyo.get)]))

proc fmodBits*[E, S: static int](x, y: Z3Fp[E, S]): Z3Fp[E, S] =
  ## RFC-0016 PRC-41. C `fmod` (`math.mod` on floats, math.nim:788-789): the
  ## remainder of the TRUNCATED quotient, `x - trunc(x/y) * y`, with `x`'s
  ## sign, exact in IEEE 754 (the result is a multiple of `y`'s ulp below
  ## `|y|`, so it is representable). A bit-level model, both widths:
  ##
  ## * `|x| = mx * 2^ex`, `|y| = my * 2^ey` from the bit fields: `m` is the
  ##   significand with its hidden bit (`S` bits; a subnormal's is its fraction),
  ##   `e` the ulp exponent (`field - bias - (S-1)`; a subnormal's is the
  ##   minimum). On the loop path (`|x| >= |y|`, both finite, `y` nonzero)
  ##   `d = ex - ey >= 0`: a normal `y`'s `my >= 2^(S-1)` puts `ex < ey`
  ##   below `|y|`, and a subnormal `y` has the minimum `ey`.
  ## * `R = (mx * 2^d) mod my`, `R < my < 2^S`, by restoring division: the
  ##   state `r < my` steps `r -> (2r) mod my`, one compare-and-subtract of
  ##   `S + 2` bits, applied `d` times. The steps are grouped by the bits of
  ##   `d`: block `i` applies `2^i` steps and is taken when bit `i` of `d` is
  ##   set, so `2^E - 1` steps are built (2047 at float64, 255 at float32)
  ##   with `E` selects, rather than a select a step. `fmod` is `R * 2^ey`:
  ##   the exact float of `R` (`to_fp` of a `< 2^S` integer rounds nothing)
  ##   with `ey` added to its exponent field while the sum stays normal,
  ##   else the subnormal pattern `R << (ey - emin)`; zero when `R` is.
  ## * NaN, an infinite `x` and a zero `y` are NaN; an infinite `y` and
  ##   `|x| < |y|` (a zero `x` among them, its sign kept) return `x`.
  ##
  ## Z3's own `fp.rem` (the IEEE remainder) stood here for float32 in part 1,
  ## corrected by one `|y|`; at float64 its circuit over the 11-bit exponent
  ## did not terminate (`1e22 mod 7.0`, `5.5 mod 5e-324` ran past 100 s). A
  ## wide `bvurem` of `(mx << d)` by `my` (about 2100 bits) bit-blasts to the
  ## full `n^2` restoring divider, ten times this circuit; the step loop is
  ## the divider with only the `S + 2` live columns.
  let res = fmodLoopPath(x, y, -1)
  result = ite(isNaN(x) or isNaN(y) or isInf(x) or isZero(y), mkFpNaN[E, S](),
                ite(isInf(y) or (abs(x) < abs(y)), x, res))
  # RFC-0016 PRC-41b: the loop-path result `res` is the circuit, and every
  # use of the remainder holds it (`fpSignBit` follows the selects above
  # to it, so `signbit(a mod b)` holds `res` and not `result`). A query
  # holding it is solved by the bit-level pipeline (`querySolver`), and
  # the solve may first ask the query with it a fresh constant under
  # `fmodLoopLemmas` (`familyAbstractionCheck`), the selects kept exact,
  # and refine a refuted point to its binade pair (`fmodRefine`).
  abstractionSites.add AbstractionSite(family: "fmod", term: toAnyAst(res),
    args: @[toAnyAst(x), toAnyAst(y)], lemmas: fmodLoopLemmas[E, S],
    refine: fmodRefine[E, S])

proc noLibmLemmas(r: Z3AnyAst; args: seq[Z3AnyAst]): seq[Z3Bool] =
  ## RFC-0016 PRC-41b part 2. A libm family's lemmas over its free value:
  ## none. What C Annex F promises of every libm (the special points) is
  ## stated exactly by the selects around the free value (`libmCall`), and
  ## nothing else holds of every implementation: not monotonicity, not a
  ## range, not a sign (none is correctly rounded, and the platforms differ).
  @[]

proc libmNative[E, S: static int](ctx: Z3Context; args: seq[Z3AnyAst];
    f32: proc (v: seq[float32]): float32 {.nimcall.};
    f64: proc (v: seq[float64]): float64 {.nimcall.}): Option[Z3AnyAst] =
  ## RFC-0016 PRC-41b part 2. `f` run in this binary on the ground operands
  ## (`NativeEval`): the C library the SUT itself calls, at its width.
  var v32: seq[float32]
  var v64: seq[float64]
  for a in args:
    let bits = fpNumeralBits[E, S](ctx, a)
    if bits.isNone: return none(Z3AnyAst)
    when E + S == 32: v32.add cast[float32](uint32(bits.get))
    else: v64.add cast[float64](bits.get)
  when E + S == 32: some(toAnyAst(mkFp[E, S](ctx, f32(v32))))
  else: some(toAnyAst(mkFp[E, S](ctx, f64(v64))))

type
  LibmAt = enum
    ## RFC-0016 PRC-41b part 2. Where one operand of an Annex F point of a
    ## libm row sits (`LibmGuard.at`). An "odd integer" is a finite `x` with
    ## `roundToIntegral(x) == x` whose half is not an integer (`x * 0.5` is
    ## exact for every integer `x`: `|x| >= 1`, never subnormal).
    laAny       ## every value, a NaN included
    laZero      ## `x` is `+0` or `-0`
    laInf       ## `x` is `+inf` or `-inf`
    laPosInf    ## `x` is `+inf`
    laNegInf    ## `x` is `-inf`
    laEq        ## `x == a`
    laAbsEq     ## `|x| == a`
    laBelow     ## `x < a` (`-inf` included)
    laAbove     ## `x > a` (`+inf` included)
    laAbsBelow  ## `|x| < a`
    laAbsAbove  ## `|x| > a` (both infinities included)
    laNegInt    ## `x` a finite negative integer
    laSignClear ## `x` not a NaN, its sign bit clear (`+0` to `+inf`)
    laFinite    ## `x` finite
    laFinBelow  ## `x` finite and `x < a`
    laNonInt    ## `x` finite and not an integer
    laOddBelow  ## `x` an odd integer, `x < a`
    laOddAbove  ## `x` an odd integer, `x > a`
    laEvenBelow ## `x < a` and not an odd integer (`-inf` included)
    laEvenAbove ## `x > a` and not an odd integer (`+inf` included)
  LibmTo = enum
    ## RFC-0016 PRC-41b part 2. The value Annex F fixes at a point.
    ltNaN       ## a NaN
    ltConst     ## `c` (a signed zero or an infinity included)
    ltSigned    ## `c` with operand `k`'s sign
    ltSame      ## operand `k` itself (`sin(+-0) = +-0`)
    ltAbs       ## `|operand k|` (`hypot(x, +-0) = fabs(x)`)
  LibmGuard = tuple[at: LibmAt; a: float64]
  LibmPoint = tuple[on: seq[LibmGuard]; to: LibmTo; c: float64; k: int]
    ## A point: one guard per operand (all must hold), and its value.
  LibmRow = object
    ## RFC-0016 PRC-41b part 2. One libm function: its `std/math` name, its
    ## operand count, the Annex F points in priority order (the first whose
    ## guards hold gives the value), and the routine itself at each width,
    ## as the SUT calls it. A NaN operand gives a NaN (F.10 para 11) after
    ## the first `nanAfter` points, which are the cells Annex F states for
    ## a NaN operand too (`pow(x, +-0) = 1` "even if x is a NaN").
    name: string
    arity: int
    nanAfter: int
    points: seq[LibmPoint]
    f32: proc (v: seq[float32]): float32 {.nimcall.}
    f64: proc (v: seq[float64]): float64 {.nimcall.}

template libmRow(n: string; fn: untyped; pts: openArray[LibmPoint]): LibmRow =
  LibmRow(name: n, arity: 1, nanAfter: 0, points: @pts,
          f32: proc (v: seq[float32]): float32 {.nimcall.} = fn(v[0]),
          f64: proc (v: seq[float64]): float64 {.nimcall.} = fn(v[0]))

template libmRow2(n: string; fn: untyped; before: int;
                  pts: openArray[LibmPoint]): LibmRow =
  LibmRow(name: n, arity: 2, nanAfter: before, points: @pts,
          f32: proc (v: seq[float32]): float32 {.nimcall.} = fn(v[0], v[1]),
          f64: proc (v: seq[float64]): float64 {.nimcall.} = fn(v[0], v[1]))

template lp(g: LibmAt; to: LibmTo; c = 0.0; a = 0.0): LibmPoint =
  ## A one-operand point: guard `g` (operand `a`), value `to` (constant `c`).
  LibmPoint((@[LibmGuard((g, float64(a)))], to, float64(c), 0))

template lp2(gx, gy: LibmAt; to: LibmTo; c = 0.0; k = 0; ax = 0.0;
             ay = 0.0): LibmPoint =
  ## A two-operand point: guards `gx` (on `ax`) and `gy` (on `ay`).
  LibmPoint((@[LibmGuard((gx, float64(ax))), LibmGuard((gy, float64(ay)))],
             to, float64(c), k))

const libmRows = [
  # F.10.3.1 exp: exp(+-0) = 1; exp(+inf) = +inf; exp(-inf) = +0.
  libmRow("exp", exp, [lp(laZero, ltConst, 1.0), lp(laPosInf, ltConst, Inf),
    lp(laNegInf, ltConst, 0.0)]),
  # F.10.3.7 log: log(+-0) = -inf; log(x < 0) = NaN; log(+inf) = +inf;
  # log(1) = +0.
  libmRow("ln", ln, [lp(laZero, ltConst, -Inf), lp(laBelow, ltNaN),
    lp(laPosInf, ltConst, Inf), lp(laEq, ltConst, 0.0, a = 1.0)]),
  # F.10.3.8 log10, F.10.3.10 log2: as log.
  libmRow("log10", log10, [lp(laZero, ltConst, -Inf), lp(laBelow, ltNaN),
    lp(laPosInf, ltConst, Inf), lp(laEq, ltConst, 0.0, a = 1.0)]),
  libmRow("log2", log2, [lp(laZero, ltConst, -Inf), lp(laBelow, ltNaN),
    lp(laPosInf, ltConst, Inf), lp(laEq, ltConst, 0.0, a = 1.0)]),
  # F.10.4.1 cbrt: cbrt(+-0) = +-0; cbrt(+-inf) = +-inf.
  libmRow("cbrt", cbrt, [lp(laZero, ltSame), lp(laInf, ltSame)]),
  # F.10.1.6 sin, F.10.1.7 tan: (+-0) = +-0; (+-inf) = NaN.
  libmRow("sin", sin, [lp(laZero, ltSame), lp(laInf, ltNaN)]),
  libmRow("tan", tan, [lp(laZero, ltSame), lp(laInf, ltNaN)]),
  # F.10.1.5 cos: cos(+-0) = 1; cos(+-inf) = NaN.
  libmRow("cos", cos, [lp(laZero, ltConst, 1.0), lp(laInf, ltNaN)]),
  # F.10.2.5 sinh, F.10.2.2 asinh: (+-0) = +-0; (+-inf) = +-inf.
  libmRow("sinh", sinh, [lp(laZero, ltSame), lp(laInf, ltSame)]),
  libmRow("arcsinh", arcsinh, [lp(laZero, ltSame), lp(laInf, ltSame)]),
  # F.10.2.4 cosh: cosh(+-0) = 1; cosh(+-inf) = +inf.
  libmRow("cosh", cosh, [lp(laZero, ltConst, 1.0), lp(laInf, ltConst, Inf)]),
  # F.10.2.6 tanh: tanh(+-0) = +-0; tanh(+-inf) = +-1.
  libmRow("tanh", tanh, [lp(laZero, ltSame), lp(laInf, ltSigned, 1.0)]),
  # F.10.1.2 asin: asin(+-0) = +-0; asin(x) = NaN for |x| > 1.
  libmRow("arcsin", arcsin, [lp(laZero, ltSame),
    lp(laAbsAbove, ltNaN, a = 1.0)]),
  # F.10.1.1 acos: acos(1) = +0; acos(x) = NaN for |x| > 1.
  libmRow("arccos", arccos, [lp(laEq, ltConst, 0.0, a = 1.0),
    lp(laAbsAbove, ltNaN, a = 1.0)]),
  # F.10.1.3 atan: atan(+-0) = +-0. atan(+-inf) is +-pi/2, which no format
  # represents, so Annex F fixes no value there: it stays free.
  libmRow("arctan", arctan, [lp(laZero, ltSame)]),
  # F.10.2.1 acosh: acosh(1) = +0; acosh(x) = NaN for x < 1;
  # acosh(+inf) = +inf.
  libmRow("arccosh", arccosh, [lp(laEq, ltConst, 0.0, a = 1.0),
    lp(laBelow, ltNaN, a = 1.0), lp(laPosInf, ltConst, Inf)]),
  # F.10.2.3 atanh: atanh(+-0) = +-0; atanh(+-1) = +-inf (a pole);
  # atanh(x) = NaN for |x| > 1.
  libmRow("arctanh", arctanh, [lp(laZero, ltSame),
    lp(laAbsEq, ltSigned, Inf, a = 1.0), lp(laAbsAbove, ltNaN, a = 1.0)]),
  # F.10.5.1 erf: erf(+-0) = +-0; erf(+-inf) = +-1.
  libmRow("erf", erf, [lp(laZero, ltSame), lp(laInf, ltSigned, 1.0)]),
  # F.10.5.2 erfc: erfc(-inf) = 2; erfc(+inf) = +0.
  libmRow("erfc", erfc, [lp(laNegInf, ltConst, 2.0),
    lp(laPosInf, ltConst, 0.0)]),
  # F.10.5.4 tgamma: tgamma(+-0) = +-inf (a pole); tgamma(x) = NaN for x a
  # negative integer; tgamma(-inf) = NaN; tgamma(+inf) = +inf.
  libmRow("gamma", gamma, [lp(laZero, ltSigned, Inf), lp(laNegInt, ltNaN),
    lp(laNegInf, ltNaN), lp(laPosInf, ltConst, Inf)]),
  # F.10.5.3 lgamma: lgamma(1) = lgamma(2) = +0; lgamma(x) = +inf for x a
  # negative integer or zero (a pole); lgamma(+-inf) = +inf.
  libmRow("lgamma", lgamma, [lp(laEq, ltConst, 0.0, a = 1.0),
    lp(laEq, ltConst, 0.0, a = 2.0), lp(laZero, ltConst, Inf),
    lp(laNegInt, ltConst, Inf), lp(laInf, ltConst, Inf)]),
  # Two operands (`arctan2(y, x)` is C `atan2(y, x)`: operand 0 is `y`).
  # F.10.1.4 atan2: atan2(+-0, x) = +-0 for x = +0 or x > 0 (`+-0, +0`
  # and `+-0, x > 0`); atan2(+-y, +inf) = +-0 for finite y > 0 (and the
  # `+-0, +inf` cell, the same value). Every other cell is a multiple of
  # pi (`atan2(+-0, -0) = +-pi`, `atan2(+-inf, x) = +-pi/2`, ...), which
  # no format represents: those stay free.
  libmRow2("arctan2", arctan2, 0, [lp2(laZero, laSignClear, ltSame, k = 0),
    lp2(laFinite, laPosInf, ltSigned, 0.0, k = 0)]),
  # F.10.4.3 hypot: hypot(+-inf, y) = +inf even if y is a NaN, and
  # `hypot(x, y)`, `hypot(y, x)`, `hypot(x, -y)` are equivalent, so
  # hypot(x, +-inf) = +inf likewise (these two precede NaN propagation);
  # hypot(x, +-0) = fabs(x), and so hypot(+-0, y) = fabs(y).
  libmRow2("hypot", hypot, 2, [lp2(laInf, laAny, ltConst, Inf),
    lp2(laAny, laInf, ltConst, Inf), lp2(laAny, laZero, ltAbs, k = 0),
    lp2(laZero, laAny, ltAbs, k = 1)]),
  # F.10.4.4 pow, every cell: pow(x, +-0) = 1 for any x, even a NaN, and
  # pow(+1, y) = 1 for any y, even a NaN (these two precede NaN
  # propagation); pow(+-0, y) = +-inf for y an odd integer < 0, = +inf for
  # y < 0 not an odd integer (`-inf` included), = +-0 for y an odd integer
  # > 0, = +0 for y > 0 not an odd integer (`+inf` included); pow(-1,
  # +-inf) = 1; pow(x, y) = NaN for finite x < 0 and finite non-integer y;
  # pow(x, -inf) = +inf for |x| < 1 and +0 for |x| > 1; pow(x, +inf) = +0
  # for |x| < 1 and +inf for |x| > 1; pow(-inf, y) = -0 for y an odd
  # integer < 0, +0 for y < 0 not an odd integer, -inf for y an odd
  # integer > 0, +inf for y > 0 not an odd integer; pow(+inf, y) = +0 for
  # y < 0, +inf for y > 0.
  libmRow2("pow", pow, 2, [lp2(laAny, laZero, ltConst, 1.0),
    lp2(laEq, laAny, ltConst, 1.0, ax = 1.0),
    lp2(laZero, laOddBelow, ltSigned, Inf, k = 0),
    lp2(laZero, laEvenBelow, ltConst, Inf),
    lp2(laZero, laOddAbove, ltSame, k = 0),
    lp2(laZero, laEvenAbove, ltConst, 0.0),
    lp2(laEq, laInf, ltConst, 1.0, ax = -1.0),
    lp2(laFinBelow, laNonInt, ltNaN),
    lp2(laAbsBelow, laNegInf, ltConst, Inf, ax = 1.0),
    lp2(laAbsAbove, laNegInf, ltConst, 0.0, ax = 1.0),
    lp2(laAbsBelow, laPosInf, ltConst, 0.0, ax = 1.0),
    lp2(laAbsAbove, laPosInf, ltConst, Inf, ax = 1.0),
    lp2(laNegInf, laOddBelow, ltConst, -0.0),
    lp2(laNegInf, laEvenBelow, ltConst, 0.0),
    lp2(laNegInf, laOddAbove, ltConst, -Inf),
    lp2(laNegInf, laEvenAbove, ltConst, Inf),
    lp2(laPosInf, laBelow, ltConst, 0.0),
    lp2(laPosInf, laAbove, ltConst, Inf)]),
]

proc libmRowOf(op: string): int =
  ## The row of `math.<op>` in `libmRows`, or -1.
  for i, r in libmRows:
    if r.name == op: return i
  -1

func isLibmOp*(op: string): bool =
  ## RFC-0016 PRC-41b part 2. `math.<op>` is a libm function `libmCall`
  ## lowers (a row of `libmRows`).
  libmRowOf(op) >= 0

func libmArity*(op: string): int =
  ## RFC-0016 PRC-41b part 2. The operand count of `math.<op>`'s row.
  libmRows[libmRowOf(op)].arity

proc libmNativeEval[E, S: static int](ctx: Z3Context; family: string;
                                      args: seq[Z3AnyAst]): Option[Z3AnyAst] =
  ## RFC-0016 PRC-41b part 2. The `NativeEval` of every `libm.<op>` site:
  ## `op`'s routine at this width (`LibmRow.f32` / `f64`).
  const prefix = "libm."
  doAssert family.startsWith(prefix), "libmNativeEval: not a libm site"
  let k = libmRowOf(family[prefix.len .. ^1])
  doAssert k >= 0, "libmNativeEval: no row for " & family
  libmNative[E, S](ctx, args, libmRows[k].f32, libmRows[k].f64)

proc libmValue[E, S: static int](op: string;
                                 xs: openArray[Z3Fp[E, S]]): Z3Fp[E, S] =
  ## RFC-0016 PRC-41b part 2. The free value of `op(xs)` off its Annex F
  ## points: a fresh constant registered as an abstraction site
  ## (`abstractionSites`, family `libm.<op>`, with `libmNativeEval`), one per
  ## tuple of operand terms (a second `exp(x)` of the same `x` is the same
  ## value).
  let fam = "libm." & op
  let ctx = xs[0].ctx
  for st in abstractionSites:
    if st.family != fam or st.term.ctx.raw != ctx.raw or
       st.args.len != xs.len: continue
    var same = true
    for i, x in xs:
      if astId(ctx, st.args[i].raw) != astId(ctx, x.raw): same = false
    if same: return wrap[Z3Fp[E, S]](ctx, st.term.raw)
  result = wrap[Z3Fp[E, S]](ctx, ctx.checkErr Z3_mk_fresh_const(ctx.raw,
    cstring("libm_" & op), Z3_get_sort(ctx.raw, xs[0].raw)))
  var args: seq[Z3AnyAst]
  for x in xs: args.add toAnyAst(x)
  abstractionSites.add AbstractionSite(family: fam, term: toAnyAst(result),
    args: args, lemmas: noLibmLemmas, native: libmNativeEval[E, S])

proc libmConst[E, S: static int](ctx: Z3Context; c: float64): Z3Fp[E, S] =
  ## `c` at this width; every constant of `libmRows` (a signed zero, an
  ## infinity, 1, 2) is exact at both widths.
  if c == Inf: mkFpInf[E, S](ctx)
  elif c == -Inf: mkFpInf[E, S](ctx, negative = true)
  elif c == 0.0: mkFpZero[E, S](ctx, negative = signbit(c))
  else: mkFp[E, S](ctx, c)

proc libmOddInt[E, S: static int](x: Z3Fp[E, S]): Z3Bool =
  ## `x` is an odd integer: finite, integral, and its half (exact: an
  ## integer is `0` or at least 1 in magnitude, so halving never rounds) is
  ## not integral. Every float at or past `2^(S-1)` is even.
  let ctx = x.ctx
  let h = x * libmConst[E, S](ctx, 0.5)
  not isInf(x) and not isNaN(x) and roundToIntegral(rmRTZ(ctx), x) == x and
    roundToIntegral(rmRTZ(ctx), h) != h

proc libmGuard[E, S: static int](x: Z3Fp[E, S]; g: LibmGuard): Z3Bool =
  ## Whether operand `x` is at the guard `g`.
  let ctx = x.ctx
  template c(v: float64): Z3Fp[E, S] = libmConst[E, S](ctx, v)
  template finite(): Z3Bool = not isInf(x) and not isNaN(x)
  case g.at
  of laAny: mkTrue(ctx)
  of laZero: isZero(x)
  of laInf: isInf(x)
  of laPosInf: isInf(x) and not isNegative(x)
  of laNegInf: isInf(x) and isNegative(x)
  of laEq: x == c(g.a)
  of laAbsEq: abs(x) == c(g.a)
  of laBelow: x < c(g.a)
  of laAbove: x > c(g.a)
  of laAbsBelow: abs(x) < c(g.a)
  of laAbsAbove: abs(x) > c(g.a)
  of laNegInt:
    isNegative(x) and not isZero(x) and not isInf(x) and
      roundToIntegral(rmRTZ(ctx), x) == x
  of laSignClear: not isNaN(x) and not isNegative(x)
  of laFinite: finite()
  of laFinBelow: finite() and x < c(g.a)
  of laNonInt: finite() and roundToIntegral(rmRTZ(ctx), x) != x
  of laOddBelow: libmOddInt(x) and x < c(g.a)
  of laOddAbove: libmOddInt(x) and x > c(g.a)
  of laEvenBelow: x < c(g.a) and not libmOddInt(x)
  of laEvenAbove: x > c(g.a) and not libmOddInt(x)

proc libmAt[E, S: static int](xs: openArray[Z3Fp[E, S]];
                              p: LibmPoint): Z3Fp[E, S] =
  ## The value Annex F fixes at the point `p`.
  let ctx = xs[0].ctx
  case p.to
  of ltNaN: mkFpNaN[E, S](ctx)
  of ltConst: libmConst[E, S](ctx, p.c)
  of ltSigned: ite(isNegative(xs[p.k]), libmConst[E, S](ctx, -p.c),
                   libmConst[E, S](ctx, p.c))
  of ltSame: xs[p.k]
  of ltAbs: abs(xs[p.k])

proc libmHeld[E, S: static int](xs: openArray[Z3Fp[E, S]];
                                p: LibmPoint): Z3Bool =
  ## Whether every operand is at its guard of the point `p`.
  result = libmGuard(xs[0], p.on[0])
  for i in 1 ..< xs.len: result = result and libmGuard(xs[i], p.on[i])

proc libmCall*[E, S: static int](op: string;
                                 xs: openArray[Z3Fp[E, S]]): Z3Fp[E, S] =
  ## RFC-0016 PRC-41b part 2. A libm call on float operands (`math.<op>`, a
  ## row of `libmRows`): exact at the points C Annex F fixes for EVERY
  ## conforming libm (the row's first `nanAfter` points; then F.10 para 11,
  ## a NaN operand gives a NaN; then the rest, first match wins), the free
  ## value (`libmValue`) elsewhere.
  ##
  ## The query then holds a free constant, so its SAT is a candidate:
  ## `familyAbstractionCheck` confirms one by running the routine in this
  ## binary at the model's operands (`NativeEval`), and a SAT the hook did
  ## not confirm is `zsUnknown` (`checkCapped`). An UNSAT is exact: the
  ## selects are true of every libm, and the free value is unconstrained.
  let k = libmRowOf(op)
  doAssert k >= 0, "libmCall: no Annex F table for math." & op
  let row = libmRows[k]
  doAssert xs.len == row.arity, "libmCall: math." & op & " takes " &
    $row.arity & " operands"
  let ctx = xs[0].ctx
  result = libmValue[E, S](op, xs)
  for i in countdown(row.points.high, row.nanAfter):
    result = ite(libmHeld(xs, row.points[i]), libmAt(xs, row.points[i]),
                 result)
  var anyNaN = isNaN(xs[0])
  for i in 1 ..< xs.len: anyNaN = anyNaN or isNaN(xs[i])
  result = ite(anyNaN, mkFpNaN[E, S](ctx), result)
  for i in countdown(row.nanAfter - 1, 0):
    result = ite(libmHeld(xs, row.points[i]), libmAt(xs, row.points[i]),
                 result)

const libmCompositions* = [
  ## RFC-0016 PRC-41b part 2. The `std/math` routines that are a reciprocal
  ## composition of a libm row (math.nim:590-615, Nim 2.2.10): `(name,
  ## base, outer)`, `outer` true for `1.0 / base(x)` (`cot`), false for
  ## `base(1.0 / x)` (`arccot`). `log(x, base) = ln(x) / ln(base)`
  ## (math.nim:412) is `libmComposed`'s own arm.
  ("cot", "tan", true), ("sec", "cos", true), ("csc", "sin", true),
  ("coth", "tanh", true), ("sech", "cosh", true), ("csch", "sinh", true),
  ("arccot", "arctan", false), ("arcsec", "arccos", false),
  ("arccsc", "arcsin", false), ("arccoth", "arctanh", false),
  ("arcsech", "arccosh", false), ("arccsch", "arcsinh", false)]

func isLibmComposition*(op: string): bool =
  ## RFC-0016 PRC-41b part 2. `math.<op>` is a composition `libmComposed`
  ## lowers.
  if op == "log": return true
  for (n, _, _) in libmCompositions:
    if n == op: return true

proc libmComposed*[E, S: static int](op: string;
                                     xs: openArray[Z3Fp[E, S]]): Z3Fp[E, S] =
  ## RFC-0016 PRC-41b part 2. A composition of libm rows, lowered as
  ## `std/math`'s own body with IEEE operations (round-to-nearest-even, as
  ## the generated C computes them; `1.0` is exact at both widths), so it is
  ## bit-exact to the binary wherever its parts are.
  if op == "log":
    doAssert xs.len == 2, "libmComposed: math.log takes two operands"
    return libmCall("ln", [xs[0]]) / libmCall("ln", [xs[1]])
  doAssert xs.len == 1, "libmComposed: math." & op & " takes one operand"
  let one = libmConst[E, S](xs[0].ctx, 1.0)
  for (n, base, outer) in libmCompositions:
    if n == op:
      return (if outer: one / libmCall(base, [xs[0]])
              else: libmCall(base, [one / xs[0]]))
  doAssert false, "libmComposed: no composition math." & op

proc fmtScaledRoundWide*[WW: static int](a: SymVal; p: int): Z3BitVec[WW] =
  ## RFC-0016 W-41h. `N = round_half_even(|x| * 10^p)` of a FINITE float `x`
  ## (float32 widens to float64 first, exact), the integer behind C's
  ## `printf("%.<p>f", x)`: glibc and the MSVC UCRT print the exact binary
  ## value correctly rounded, ties to even on the exact value. With `|x| =
  ## m * 2^e` from the IEEE fields (`m` 53 bits with its hidden bit, `e =
  ## field - 1075`, a subnormal's field read as 1) and `T = m * 10^p` (below
  ## `2^93`), `N = T << e` for `e >= 0`, else `q = T >> s`, `r = T mod 2^s`
  ## (`s = -e`) and `N = q + 1` when `r > 2^(s-1)` or `r == 2^(s-1)` and `q`
  ## is odd; `s > 95` leaves `T < 2^(s-1)`, so `N = 0`. Pure bit-vector
  ## arithmetic, no reals. The value is the true `N` only for `|x| <
  ## 2^fmtMagnitudeLimitLog2(p)` (the caller guards that); NaN and the
  ## infinities are the caller's arms too. RFC-0016 W-36f: `WW` is the
  ## working width, 96 bits up to a precision of 12 (`T < 2^93`) and 128 up
  ## to `fmtFloatPrecCap` (16: `T < 2^107`); `s > WW - 1` leaves `T <
  ## 2^(s-1)` either way.
  ##
  ## RFC-0016 W-41j: the result is the whole `WW`-bit `N` (`fmtScaledRoundW`
  ## takes its low 64 bits), and `WW = 192` reaches precision 32 (`T < 2^53
  ## * 10^32 < 2^160`), for `|x| < 2^53` (`e <= 0`: the `nUp` shift is then
  ## zero). A value of 2^53 and above is an integer, `fmtIntegerDigits`.
  doAssert p >= 0 and p <= fmtFloatPrecCapF
  let x64 = (if a.kind == svFloat32: toFp(rmRNE(), a.fp32, Z3Float64)
             else: a.fp64)
  let bits = toIeeeBv(x64)
  let fld = extract(bits, 62, 52)
  let frac = extract(bits, 51, 0)
  let sub = fld == mkBitVec[11](0'u)
  let m = ite(sub, concat(mkBitVec[1](0'u), frac),
              concat(mkBitVec[1](1'u), frac))
  let eff = ite(sub, mkBitVec[11](1'u), fld)
  let t = zeroExtend(m, WW - 53) * mkBigBitVec[WW](fmtPow10Dec(p))
  let effW = zeroExtend(eff, WW - 11)
  let bias = mkBitVec[WW](1075'u)
  let upward = bvuge(effW, bias)
  let nUp = t shl (effW - bias)
  let s = bias - effW
  let tooSmall = bvugt(s, mkBitVec[WW](uint64(WW - 1)))
  let q = lshr(t, s)
  let rem = t - (q shl s)
  let half = mkBitVec[WW](1'u) shl (s - mkBitVec[WW](1'u))
  let odd = (q and mkBitVec[WW](1'u)) == mkBitVec[WW](1'u)
  let roundUp = bvugt(rem, half) or ((rem == half) and odd)
  let nDown = ite(roundUp, q + mkBitVec[WW](1'u), q)
  ite(upward, nUp, ite(tooSmall, mkBitVec[WW](0'u), nDown))

proc fmtScaledRound*(a: SymVal; p: int): Z3BitVec[64] =
  ## The low 64 bits of `fmtScaledRoundWide` at the narrowest working width
  ## that holds `m * 10^p`: `N` itself below `2^fmtMagnitudeLimitLog2(p)`.
  if p <= 12: extract(fmtScaledRoundWide[96](a, p), 63, 0)
  else: extract(fmtScaledRoundWide[128](a, p), 63, 0)

proc fmtScaledRoundBig*[WW: static int](a: SymVal; p: int):
    tuple[q, r: Z3BitVec[WW]] =
  ## RFC-0016 W-41j. `N = round_half_even(|x| * 10^p)` of a finite `|x| <
  ## 2^53` split `Q = N div 10^p`, `R = N mod 10^p`, each at the full width
  ## `WW` (128 up to precision 16, else 192): `Q < 2^53` and `R < 10^p`
  ## (below 10^32), which the 64-bit `fmtScaledRound` cannot always hold
  ## (`N` itself passes it); the caller narrows each piece.
  let n = fmtScaledRoundWide[WW](a, p)
  let ten = mkBigBitVec[WW](fmtPow10Dec(p))
  (bvudiv(n, ten), bvurem(n, ten))

var floatTextFacts* {.threadvar.}: FloatTextFacts
  ## RFC-0016 W-41k. The facts of the float-text `let` being lowered (the
  ## type lives in `walk_state`, which the walker files import).

proc fmtFloatTextBits(a: SymVal): tuple[bits: Z3BitVec[64]; fldLo, fldHi: int] =
  ## RFC-0016 W-41k. `fmtIeeeBits64(a)` under `floatTextFacts`: the fixed
  ## pattern as a constant, and the exponent-field window (0 .. 2047 when
  ## the facts are not about `a`).
  let b = fmtIeeeBits64(a)
  result = (b, 0, 2047)
  if floatTextFacts.on and floatTextFacts.bitsId == astId(b.ctx, b.raw):
    if floatTextFacts.fixed:
      result.bits = mkBitVec[64](floatTextFacts.bits)
      let f = int((floatTextFacts.bits shr 52) and 0x7FF'u64)
      result.fldLo = f
      result.fldHi = f
    else:
      result.fldLo = floatTextFacts.fldLo
      result.fldHi = floatTextFacts.fldHi

func fmtSciE0(bexp: int): int =
  ## RFC-0016 W-41k. `floor(bexp * log10 2)`, the binade estimate `E0` of
  ## `fmtSciRoundW` natively (`(bexp * 78913) >> 18`, arithmetic).
  ashr(bexp * 78913, 18)

proc fmtIntegerBitsW[W: static int](bits: Z3BitVec[64]): Z3BitVec[W] =
  ## RFC-0016 W-41j (W-41k: at a width). The value of a finite `|x| >= 2^53`
  ## as an unsigned `W`-bit integer: every such double is `m * 2^e` with `m`
  ## the 53-bit significand with its hidden bit and `e = field - 1075 >= 1`
  ## (at most 971, `m * 2^e < 2^1024`), so `|x|` is an integer with no
  ## fraction and its text needs no rounding, `m << e`. A barrel shift
  ## (about ten stages of `W` muxes), no multiplication, no division. The
  ## caller guards `|x| >= 2^53` (below it the shift amount wraps) and
  ## that the field window fits `W`; NaN and the infinities are its arms too.
  let fld = extract(bits, 62, 52)
  let m = concat(mkBitVec[1](1'u), extract(bits, 51, 0))
  let e = zeroExtend(fld, W - 11) - mkBitVec[W](1075'u)
  zeroExtend(m, W - 53) shl e

proc fmtIntegerBits*(a: SymVal): Z3BitVec[1024] =
  ## RFC-0016 W-41j. `fmtIntegerBitsW` at 1024 bits (every finite double),
  ## over the path's facts (`fmtFloatTextBits`: a fixed pattern folds).
  fmtIntegerBitsW[1024](fmtFloatTextBits(a).bits)

proc fmtIntegerNarrow*(a: SymVal): tuple[v: Z3AnyAst; bits, dLo, dHi: int] =
  ## RFC-0016 W-41l. `fmtIntegerBits` (`m << e`, a finite `|x| >= 2^53`) at
  ## the narrowest width the path's facts allow, for the wide rendering of
  ## its text (`registerWideRender`): a field at most `hi` makes the value
  ## below `2^(hi - 1022)` (`bits`), and at least `lo` at least
  ## `2^(lo - 1023)`, so its digit count lies in `dLo .. dHi` (each bound
  ## widened by one past `floor(k * log10 2) + 1`, the digits of `2^k`). The
  ## shift is built at a power-of-two width that holds `bits` (a shift
  ## amount below it, so none wraps on the path) and cut to `bits`.
  let (b, lo0, hi0) = fmtFloatTextBits(a)
  let lo = max(lo0, 1076)
  let hi = min(max(hi0, lo), 2046)
  let bits = hi - 1022
  let ctx = b.ctx
  result.bits = bits
  result.dLo = max(1, int(floor(float(lo - 1023) * log10(2.0))))
  result.dHi = int(floor(float(bits) * log10(2.0))) + 2
  template at(W: static int): Z3AnyAst =
    let x = fmtIntegerBitsW[W](b)
    if bits < W:
      wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_extract(ctx.raw, cuint(bits - 1),
                                                     0, x.raw))
    else: wrap[Z3AnyAst](ctx, x.raw)
  result.v =
    if bits <= 64: at(64)
    elif bits <= 128: at(128)
    elif bits <= 256: at(256)
    elif bits <= 512: at(512)
    else: at(1024)

proc fmtBvDecimal*[W: static int](v: Z3BitVec[W]): Z3String =
  ## RFC-0016 W-41j. The decimal digits of an unsigned bit-vector of any
  ## width, no leading zero (`0` for zero): `str.from_int` of its `bv2int`,
  ## exact at 1024 bits where the 64-bit `$mag` machinery stops.
  let ctx = v.ctx
  let i = wrap[Z3Int](ctx, ctx.checkErr Z3_mk_bv2int(ctx.raw, v.raw, false))
  toStr(i)

proc sciRoundTail[WN: static int](f: Z3BitVec[WN]; h, st: Z3Bool;
                                  e0: Z3BitVec[64]; p: int):
    tuple[n: Z3BitVec[WN]; e: Z3BitVec[64]; carried: Z3Bool] =
  ## RFC-0016 W-41i (W-41k: shared). `N` and the final exponent from `F =
  ## floor(|x| * 10^(p - E0))`, its half bit `h` and sticky bit `st`: `E =
  ## E0 + 1` exactly when `F >= 10^(p+1)`, then `N` rounds `F` or `F / 10`
  ## half to even, and a carry to `10^(p+1)` is `10^p` at `E + 1`.
  let one = mkBitVec[WN](1'u)
  let zero = mkBitVec[WN](0'u)
  let top = mkBigBitVec[WN](fmtPow10Dec(p + 1))
  let big = bvuge(f, top)
  let odd = (f and one) == one
  let n0 = f + ite(h and (st or odd), one, zero)
  let ten = mkBitVec[WN](10'u)
  let q = bvudiv(f, ten)
  let r = bvurem(f, ten)
  let five = mkBitVec[WN](5'u)
  let up1 = bvugt(r, five) or ((r == five) and (h or st or
            ((q and one) == one)))
  let n1 = q + ite(up1, one, zero)
  let nPre = ite(big, n1, n0)
  let one64 = mkBitVec[64](1'u)
  let ePre = ite(big, e0 + one64, e0)
  let carry = nPre == top
  result.carried = carry
  result.n = ite(carry, mkBigBitVec[WN](fmtPow10Dec(p)), nPre)
  result.e = ite(carry, ePre + one64, ePre)

proc fmtSciRoundW[WS, WN: static int](a: SymVal; p: int):
    tuple[n: Z3BitVec[WN]; e: Z3BitVec[64]; carried: Z3Bool] =
  ## RFC-0016 W-41i. The digits and the decimal exponent behind C's
  ## `printf("%.<p>e", x)` of a finite NONZERO `x` (float32 widens first,
  ## exact): `E = floor(log10 |x|)` and `N = round_half_even(|x| * 10^(p -
  ## E))`, `10^p <= N <= 10^(p+1)`; `N = 10^(p+1)` (the rounding carried)
  ## is `N = 10^p` at `E + 1`. `n` is `N`, `e` is the final exponent as a
  ## signed 64-bit value, `carried` whether the rounding carried (the
  ## exponent before it is `e - 1`). The value is the true one only for
  ## `2^-fmtSciLowLog2 <= |x| < 2^fmtSciHighLog2` (the caller guards that,
  ## and the zero, NaN and infinite arms).
  ##
  ## With `|x| = m * 2^e` (`m` 53 bits with its hidden bit, all normal in the
  ## window), `|x|` lies in the binade `[2^(f-1023), 2^(f-1022))` (`f` the
  ## exponent field), so `E` is `E0 = floor((f - 1023) * log10 2)` or `E0 +
  ## 1` (`2^(f-1022) <= 2 * 10^(E0+1) < 10^(E0+2)`); `E0` is `((f - 1023) *
  ## 78913) >> 18` (arithmetic), exact over the window (probed natively). The
  ## walker computes `F = floor(z)` of `z = |x| * 10^j`, `j = p - E0`, with
  ## the rounding bits of its fraction: `h` (fraction >= 1/2) and `st` (the
  ## fraction is neither 0 nor 1/2 once `h` is taken off). `j >= 0`: `z = m *
  ## 5^j * 2^(e+j)` in 160 bits (`5^j` a table, `j <= p + 31`). `j < 0` (`k
  ## = -j`): `I = floor(|x|)`, an unsigned 64-bit value, and `F = I div
  ## 10^k`, `R = I mod 10^k`, the fraction of `|x|` as a sticky bit. Then
  ## `E = E0 + 1` exactly when `F >= 10^(p+1)` (`|x| >= 10^(E0+1)`), and `N`
  ## rounds `z` or `z / 10` half to even. Pure bit-vector arithmetic.
  ## RFC-0016 W-36f: `WS` is the working width, 160 bits up to a precision
  ## of 12 (`m * 5^43 < 2^154`) and 192 up to `fmtFloatPrecCap` (16: `m *
  ## 5^47 < 2^163`); `F < 2 * 10^(p+1)` stays an unsigned 64-bit value.
  ## RFC-0016 W-41k: `WN` is the width of `F` and `N`, 64 up to precision 16
  ## and 128 above it (`F < 2 * 10^33 < 2^111` at 32), with `WS = 224` (`m *
  ## 5^63 < 2^200`). The `j < 0` arm reads `I < 2^63`, so `F` is still a
  ## 64-bit quotient there, widened.
  doAssert p >= 0 and p <= fmtFloatPrecCapF
  # RFC-0016 W-41m: the pattern under the path's facts (`fmtFloatTextBits`),
  # so a pattern the path fixes is a constant and the circuit is ground
  let (bits, fLo0, fHi0) = fmtFloatTextBits(a)
  # RFC-0016 W-41n: the exponent window `fLo .. fHi` (proven by the path,
  # `provenFloatTextFacts`; 0 .. 2047 when it proved nothing) bounds `E0`
  # (`fmtSciE0` is monotone) and so `j = p - E0`. An entry of the `5^j` or
  # `10^k` tables outside `jLo .. jHi` is never selected, and an arm that
  # `j`'s sign settles over the window is built once.
  #
  # A window wider than the `10^k` table's own span (19 decades, 64 fields)
  # shrinks neither table, so it is not used: the full window is the circuit
  # as it was, sound for any path. Measured (W-41n2, eos, c): at 109 to 120
  # fields (a witness over `(-1e6, 1e6)`) the narrowed circuit searched
  # slower, eSym 4.05M -> 5.54M, gSym 8.86M -> 10.41M units.
  let (fLo, fHi) = if fHi0 - fLo0 + 1 > 64: (0, 2047) else: (fLo0, fHi0)
  let jLo = p - fmtSciE0(fHi - 1023)
  let jHi = p - fmtSciE0(fLo - 1023)
  let sArm = jHi >= 0           # the `j >= 0` arm is reachable
  let lArm = jLo < 0            # the `j < 0` arm is reachable
  if not isNumeralAst(bits.ctx, bits.raw):
    inc containerCard.floatCircuitSymbolic
    inc containerCard.floatCircuitArms, int(sArm) + int(lArm)
    containerCard.floatCircuitWidthMax =
      max(containerCard.floatCircuitWidthMax, fHi - fLo + 1)
  let fld = extract(bits, 62, 52)
  let frac = extract(bits, 51, 0)
  let m = concat(mkBitVec[1](1'u), frac)
  # E0, signed 64-bit
  let bexp = zeroExtend(fld, 64 - 11) - mkBitVec[64](1023'u)
  let e0 = ashr(bexp * mkBitVec[64](78913'u), mkBitVec[64](18'u))
  let pB = mkBitVec[64](uint64(p))
  let jS = pB - e0                      # j, signed
  # the sign of `j`, built where the unnarrowed circuit built it (a path
  # that leaves both arms open must lower byte-identical terms to the full
  # window: the solver's search depends on term construction order)
  let zero64 = mkBitVec[64](0'u)
  let small = if sArm and lArm: bvsge(jS, zero64) else: mkBool(false)
  # e = f - 1075, signed 64-bit
  let eB = zeroExtend(fld, 64 - 11) - mkBitVec[64](1075'u)
  # ---- j >= 0: z = m * 5^j * 2^(e+j) in WS bits
  let (fS, hS, stS) = block:
    if not sArm:
      (mkBitVec[WN](0'u), mkBool(false), mkBool(false))
    else:
      let jMax = p + int(ceil(float(fmtSciLowLog2) * log10(2.0)))
      var p5 = mkBitVec[WS](1'u)
      for j in countdown(min(jMax, jHi), max(1, jLo)):
        p5 = ite(jS == mkBitVec[64](uint64(j)), mkBigBitVec[WS](fmtPow5Dec(j)), p5)
      let aSc = zeroExtend(m, WS - 53) * p5
      let bS = eB + jS                  # binary exponent of z, signed
      let up = bvsge(bS, zero64)
      let sh = zeroExtend(ite(up, bS, zero64 - bS), WS - 64)
      let fUp = aSc shl sh
      let fDn = lshr(aSc, sh)
      let oneW = mkBitVec[WS](1'u)
      let hDn = (lshr(aSc, sh - oneW) and oneW) == oneW
      let lowMask = (oneW shl (sh - oneW)) - oneW
      let stDn = (aSc and lowMask) != mkBitVec[WS](0'u)
      (extract(ite(up, fUp, fDn), WN - 1, 0), ite(up, mkBool(false), hDn),
       ite(up, mkBool(false), stDn))
  # ---- j < 0: I = floor(|x|) (unsigned 64-bit), k = -j
  let (fL, hL, stL) = block:
    if not lArm:
      (mkBitVec[WN](0'u), mkBool(false), mkBool(false))
    else:
      let up64 = bvsge(eB, zero64)
      let m64 = zeroExtend(m, 64 - 53)
      let s2 = zero64 - eB
      let iL = ite(up64, m64 shl eB, lshr(m64, s2))
      let fy = ite(up64, mkBool(false),
                   (m64 and ((mkBitVec[64](1'u) shl s2) - mkBitVec[64](1'u))) !=
                     zero64)
      let kS = zero64 - jS
      var p10 = mkBitVec[64](10'u)
      for k in countdown(min(19, -jLo), max(2, -jHi)):
        p10 = ite(kS == mkBitVec[64](uint64(k)), mkBitVec[64](fmtPow10(k)), p10)
      let fQ = bvudiv(iL, p10)
      let rL = bvurem(iL, p10)
      let halfL = lshr(p10, mkBitVec[64](1'u))
      let h = bvuge(rL, halfL)
      let st = (rL != ite(h, halfL, zero64)) or fy
      let fW = when WN == 64: fQ else: zeroExtend(fQ, WN - 64)
      (fW, h, st)
  # ---- the rounding
  if sArm and lArm:
    return sciRoundTail[WN](ite(small, fS, fL), ite(small, hS, hL),
                            ite(small, stS, stL), e0, p)
  if sArm: return sciRoundTail[WN](fS, hS, stS, e0, p)
  sciRoundTail[WN](fL, hL, stL, e0, p)

proc fmtSciRound*(a: SymVal; p: int):
    tuple[n, e: Z3BitVec[64]; carried: Z3Bool] =
  ## `fmtSciRoundW` at the narrowest working width that holds `m * 5^j`, up
  ## to `fmtFloatPrecCap` (a 64-bit `N`).
  doAssert p <= fmtFloatPrecCap
  if p <= 12: fmtSciRoundW[160, 64](a, p) else: fmtSciRoundW[192, 64](a, p)

proc fmtSciRoundWide*(a: SymVal; p: int):
    tuple[n: Z3BitVec[128]; e: Z3BitVec[64]; carried: Z3Bool] =
  ## RFC-0016 W-41k. `fmtSciRoundW` for a precision 16 to
  ## `fmtFloatPrecCapF` (`e` above 16, `g` from `P = 17`, which reads
  ## `10^(P + 3)` past 2^64): `N < 10^33` at 128 bits, `m * 5^63` at 224.
  doAssert p >= fmtFloatPrecCap and p <= fmtFloatPrecCapF
  fmtSciRoundW[224, 128](a, p)

func fmtTinyScaleRange(fldLo, fldHi, p: int): tuple[lo, hi: int] =
  ## RFC-0016 W-41k. The `j = p - E0` of `fmtSciRoundTinyW` the field
  ## window allows, within `p + 31 .. p + 325`: `E0` is read at `eB + 52`
  ## with `eB = eff - 1075 - lz`, `eff = max(field, 1)`, and `lz` 0 for a
  ## normal field and up to 52 under field 0, and it falls as `eB` does.
  let eBHi = max(fldHi, 1) - 1075
  let eBLo = max(fldLo, 1) - 1075 - (if fldLo == 0: 52 else: 0)
  result.lo = max(p - fmtSciE0(eBHi + 52), p + 31)
  result.hi = min(p - fmtSciE0(eBLo + 52), p + 325)
  if result.hi < result.lo: result.hi = result.lo

proc fmtSciRoundHugeW[WN, W: static int](bits: Z3BitVec[64]; fldLo, fldHi, p: int):
    tuple[n: Z3BitVec[WN]; e: Z3BitVec[64]; carried: Z3Bool] =
  ## RFC-0016 W-41k. `fmtSciRoundW` above its window: a finite `|x| >=
  ## 2^fmtSciHighLog2` (the caller guards it), an integer `I = m << e`
  ## (`e = f - 1075 >= 11`). `E0` is the same binade estimate (exact to
  ## `f - 1023 = 1023`). `j = p - E0 >= 0` (`E0 <= p`, so `|x| < 10^33`):
  ## `F = (m * 5^j) << (e + j)`, no fraction. Else `k = E0 - p` (1 to 307):
  ## `F = I div 10^k` and `R = I mod 10^k` over the `W`-bit `I`
  ## (`fmtIntegerBitsW`, a barrel shift) by restoring division with only the
  ## quotient's `WQ` columns (`F < 2 * 10^(p+1) < 2^WQ`): each column is
  ## one `W`-bit compare-and-subtract of `10^k << i` (a column whose
  ## shifted divisor passes 2^W is skipped by its overflow bit), so the
  ## circuit is `WQ` subtractors, not a `W`-bit divider. `10^k` is a table
  ## over `k`. The half bit is `R >= 10^k / 2`, the sticky bit `R` neither
  ## 0 nor the half.
  ##
  ## `bits` is the IEEE pattern (a constant when the path fixes it: the
  ## whole circuit is then ground) and `fldLo .. fldHi` the exponent fields
  ## the path allows, which bound the tables (`E0` is monotone in the
  ## field) and, in the caller, `W` (`I < 2^(fldHi - 1022)`).
  let fld = extract(bits, 62, 52)
  let m = concat(mkBitVec[1](1'u), extract(bits, 51, 0))
  let bexp = zeroExtend(fld, 64 - 11) - mkBitVec[64](1023'u)
  let e0 = ashr(bexp * mkBitVec[64](78913'u), mkBitVec[64](18'u))
  let pB = mkBitVec[64](uint64(p))
  let small = bvsge(pB, e0)
  let eB = zeroExtend(fld, 64 - 11) - mkBitVec[64](1075'u)
  let e0Lo = fmtSciE0(fldLo - 1023)
  let e0Hi = fmtSciE0(fldHi - 1023)
  # ---- j >= 0 (only from precision 18 up: `E0 >= 18` here); `5^0` is the
  # table's default
  var fS = mkBitVec[WN](0'u)
  if p >= 18:
    let jS = pB - e0
    var p5 = mkBitVec[WN](1'u)
    for j in countdown(min(p - e0Lo, p - 18), max(p - e0Hi, 1)):
      p5 = ite(jS == mkBitVec[64](uint64(j)), mkBigBitVec[WN](fmtPow5Dec(j)),
               p5)
    fS = (zeroExtend(m, WN - 53) * p5) shl zeroExtend(eB + jS, WN - 64)
  # ---- j < 0: restoring division of I by 10^k, `k` in the window's range
  let iBig = fmtIntegerBitsW[W](bits)
  let kS = e0 - pB
  let kLo = max(e0Lo - p, 1)
  let kHi = min(e0Hi - p, 308 - p)
  var d = mkBigBitVec[W](fmtPow10Dec(if kHi >= kLo: kLo else: 1))
  for k in countdown(kHi, kLo + 1):
    d = ite(kS == mkBitVec[64](uint64(k)), mkBigBitVec[W](fmtPow10Dec(k)), d)
  # columns: at least the bits of 2 * 10^(p+1) (one spare is harmless,
  # its `ge` is false)
  let wq = int(ceil(1.0 + float(p + 1) * log2(10.0))) + 1
  doAssert wq <= WN
  var rem = iBig
  var qv = mkBitVec[WN](0'u)
  let zeroW = mkBitVec[W](0'u)
  for i in countdown(wq - 1, 0):
    let t = d shl mkBitVec[W](uint64(i))
    let ovf = if i == 0: mkBool(false)
              else: lshr(d, mkBitVec[W](uint64(W - i))) != zeroW
    let ge = (not ovf) and bvuge(rem, t)
    rem = ite(ge, rem - t, rem)
    qv = qv or (ite(ge, mkBitVec[WN](1'u), mkBitVec[WN](0'u)) shl
                mkBitVec[WN](uint64(i)))
  let half = lshr(d, mkBitVec[W](1'u))
  let hL = bvuge(rem, half)
  let stL = rem != ite(hL, half, zeroW)
  sciRoundTail[WN](ite(small, fS, qv), ite(small, mkBool(false), hL),
                   ite(small, mkBool(false), stL), e0, p)

proc fmtSciRoundTinyW[WN, W: static int](bits: Z3BitVec[64]; fldLo, fldHi, p: int):
    tuple[n: Z3BitVec[WN]; e: Z3BitVec[64]; carried: Z3Bool] =
  ## RFC-0016 W-41k. `fmtSciRoundW` below its window: a finite NONZERO `|x|
  ## < 2^-fmtSciLowLog2` (the caller guards it), subnormals included. The
  ## significand is normalised first (`m << lz`, `lz` its leading zeros in
  ## 53 bits, 0 for a normal value), so the binade estimate `E0` holds for a
  ## subnormal too (5e-324 is `4.94e-324`, binade -1074). `j = p - E0` is
  ## `p + 31` to `p + 324`, and `z = m * 5^j * 2^(e + j)` always shifts
  ## down (`e + j < 0`): `m * 5^j < 2^880` in `W` bits (896 at most), by
  ## shift-and-add over the 53 bits of `m` (no `bvmul`: its bit-blast is
  ## the square of the width), `5^j` a table over `j`.
  ##
  ## `bits` and `fldLo .. fldHi` are as in `fmtSciRoundHugeW`: the table
  ## covers the `j` the window allows (field 0 allows every `lz`), and the
  ## caller picks `W` from the table's top.
  let fld = extract(bits, 62, 52)
  let frac = extract(bits, 51, 0)
  let sub = fld == mkBitVec[11](0'u)
  let m0 = ite(sub, concat(mkBitVec[1](0'u), frac),
               concat(mkBitVec[1](1'u), frac))
  let eff = ite(sub, mkBitVec[11](1'u), fld)
  # leading zeros of m0 (nonzero) in 53 bits
  var lz = mkBitVec[64](52'u)
  for i in countdown(51, 0):
    lz = ite(bvuge(m0, mkBitVec[53](1'u shl (52 - i))), mkBitVec[64](uint64(i)),
             lz)
  let m = m0 shl extract(lz, 52, 0)
  let eB = zeroExtend(eff, 64 - 11) - mkBitVec[64](1075'u) - lz
  let bexp = eB + mkBitVec[64](52'u)
  let e0 = ashr(bexp * mkBitVec[64](78913'u), mkBitVec[64](18'u))
  let jS = mkBitVec[64](uint64(p)) - e0
  let (jLo, jHi) = fmtTinyScaleRange(fldLo, fldHi, p)
  var p5 = mkBigBitVec[W](fmtPow5Dec(jLo))
  for j in countdown(jHi, jLo + 1):
    p5 = ite(jS == mkBitVec[64](uint64(j)), mkBigBitVec[W](fmtPow5Dec(j)), p5)
  var aSc = mkBitVec[W](0'u)
  let zeroW = mkBitVec[W](0'u)
  for i in 0 ..< 53:
    let one53 = mkBitVec[53](1'u)
    let bit = (lshr(m, mkBitVec[53](uint64(i))) and one53) == one53
    aSc = aSc + ite(bit, p5 shl mkBitVec[W](uint64(i)), zeroW)
  let oneW = mkBitVec[W](1'u)
  let sh = zeroExtend(mkBitVec[64](0'u) - (eB + jS), W - 64)
  let fDn = lshr(aSc, sh)
  let hDn = (lshr(aSc, sh - oneW) and oneW) == oneW
  let lowMask = (oneW shl (sh - oneW)) - oneW
  let stDn = (aSc and lowMask) != zeroW
  sciRoundTail[WN](extract(fDn, WN - 1, 0), hDn, stDn, e0, p)

proc fmtSciRoundTiny*(a: SymVal; p: int):
    tuple[n: Z3BitVec[128]; e: Z3BitVec[64]; carried: Z3Bool] =
  ## RFC-0016 W-41k. `fmtSciRoundTinyW` at a 128-bit `N`, any precision,
  ## over the path's facts (`fmtFloatTextBits`): the field window is
  ## clipped to the arm's (`|x| < 2^-fmtSciLowLog2`), and `W` is the least
  ## of 384, 640 and 896 bits that holds `m * 5^j` at the window's top `j`
  ## (`53 + j * log2 5` bits, under 880 at `j = p + 325`).
  let (bits, lo, hi0) = fmtFloatTextBits(a)
  let hi = min(hi0, 1023 - fmtSciLowLog2 - 1)
  let need = 54 + int(ceil(float(fmtTinyScaleRange(lo, hi, p).hi) *
                           log2(5.0)))
  if need <= 384: fmtSciRoundTinyW[128, 384](bits, lo, hi, p)
  elif need <= 640: fmtSciRoundTinyW[128, 640](bits, lo, hi, p)
  else: fmtSciRoundTinyW[128, 896](bits, lo, hi, p)

proc fmtSciRoundHuge*(a: SymVal; p: int):
    tuple[n: Z3BitVec[128]; e: Z3BitVec[64]; carried: Z3Bool] =
  ## RFC-0016 W-41k. `fmtSciRoundHugeW` at a 128-bit `N`, any precision,
  ## over the path's facts (`fmtFloatTextBits`): the field window is
  ## clipped to the arm's (`|x| >= 2^fmtSciHighLog2`, finite), and `W` is
  ## the least of 128, 256, 512 and 1024 bits that holds `I < 2^(fldHi -
  ## 1022)`.
  let (bits, lo0, hi0) = fmtFloatTextBits(a)
  let lo = max(lo0, 1023 + fmtSciHighLog2)
  let hi = max(min(hi0, 2046), lo)
  let need = hi - 1022
  if need <= 128: fmtSciRoundHugeW[128, 128](bits, lo, hi, p)
  elif need <= 256: fmtSciRoundHugeW[128, 256](bits, lo, hi, p)
  elif need <= 512: fmtSciRoundHugeW[128, 512](bits, lo, hi, p)
  else: fmtSciRoundHugeW[128, 1024](bits, lo, hi, p)

proc frexpFrac*[E, S: static int](x: Z3Fp[E, S]): Z3Fp[E, S] =
  ## RFC-0016 PRC-41. The mantissa of C `frexp` for a finite `x`: `x` with its
  ## exponent set so the magnitude lies in `[0.5, 1)`, sign kept; `x` itself
  ## for a zero (either sign), an infinity and a NaN (glibc, musl and the
  ## UCRT return them, with exponent 0). A subnormal is first scaled by
  ## `2^S`, exact, into the normal range; the fraction's exponent field is
  ## then `bias - 1`.
  let scale = mkFp[E, S](pow(2.0, float64(S)))
  let sub = isSubnormal(x)
  let y = ite(sub, x * scale, x)
  let bits = toIeeeBv(y)
  let sgn = extract(bits, E + S - 1, E + S - 1)
  let mant = extract(bits, S - 2, 0)
  let ef = mkBitVec[E](uint((1 shl (E - 1)) - 2))   # bias - 1
  let fracN = bvToFpBits(concat(concat(sgn, ef), mant), Z3Fp[E, S])
  ite(isZero(x) or isInf(x) or isNaN(x), x, fracN)

proc frexpExp*[E, S: static int](x: Z3Fp[E, S]): Z3BitVec[64] =
  ## RFC-0016 PRC-41. The exponent of C `frexp` as an `int` (64-bit), `x ==
  ## frac * 2^exp`: the biased field less `bias - 1`, less `S` for a
  ## subnormal (scaled by `2^S` first); 0 for a zero, an infinity, a NaN.
  let scale = mkFp[E, S](pow(2.0, float64(S)))
  let sub = isSubnormal(x)
  let y = ite(sub, x * scale, x)
  let bits = toIeeeBv(y)
  let ef = zeroExtend(extract(bits, E + S - 2, S - 1), 64 - E)
  let e = ef - mkBitVec[64](int64((1 shl (E - 1)) - 2)) -
          ite(sub, mkBitVec[64](int64(S)), mkBitVec[64](0'i64))
  ite(isZero(x) or isInf(x) or isNaN(x), mkBitVec[64](0'i64), e)

proc simplifyAbstracted*(b: Z3Bool): Z3Bool =
  ## RFC-0016 WIN-F6. `simplify(b)`, with each registered circuit term of `b`
  ## (`abstractionSites`, no native evaluator: `fmodBits`'s loop-path
  ## result) whose operands are not ground read as a fresh constant. A guard
  ## that simplifies to a literal then does so for every value of that term,
  ## so for the circuit's own; and the rewriter never expands the circuit
  ## over free operands. That expansion is a 314k-term rewrite that Z3 5.1
  ## does in about 2 s and Z3 4.13.4 in 55 to 170 s, per guard, and it
  ## ended `undecided` on every guard measured (`tests/probe_f6one`:
  ## `signbit(a mod b)`'s `isNaN` of the circuit and the arm's `if`), so
  ## nothing is lost: only the rewrite. A circuit over ground operands
  ## still folds (a numeral), as before. Every simplify here is WIN-F1b's
  ## `simplifyBounded` (the walker's one bounded `Z3_simplify`; integration
  ## of wip/w6-f6 with wip/w6-f1c).
  if abstractionSites.len == 0: return simplifyBounded(b)
  let ctx = b.ctx
  var byId = initTable[int, int]()
  for i, st in abstractionSites:
    if st.native == nil and st.term.ctx.raw == ctx.raw:
      byId[astId(ctx, st.term.raw)] = i
  if byId.len == 0: return simplifyBounded(b)
  let probe = mkIntVar(ctx, "__win_f6_uninterp_probe")
  let uninterp = Z3_get_decl_kind(ctx.raw, Z3_get_app_decl(ctx.raw,
                                                          Z3_to_app(ctx.raw, probe.raw)))
  proc ground(t: Z3AnyAst): bool =
    var seen = initHashSet[int]()
    var st = @[t]
    while st.len > 0:
      let u = st.pop()
      let id = astId(ctx, u.raw)
      if id in seen: continue
      seen.incl id
      if getAstKind(u) != akApp: continue
      let app = unpackApp(u)
      if app.args.len == 0 and
         Z3_get_decl_kind(ctx.raw, app.decl) == uninterp: return false
      for a in app.args: st.add a
    true
  var subs: seq[(Z3AnyAst, Z3AnyAst)]
  var seen = initHashSet[int]()
  var st = @[toAnyAst(b)]
  while st.len > 0:
    let u = st.pop()
    let id = astId(ctx, u.raw)
    if id in seen: continue
    seen.incl id
    if id in byId:
      var open = false
      for a in abstractionSites[byId[id]].args:
        if not ground(a): open = true
      if open:
        subs.add (u, wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_fresh_const(ctx.raw,
          "win_f6_fold", Z3_get_sort(ctx.raw, u.raw))))
      continue
    if getAstKind(u) != akApp: continue
    for a in unpackApp(u).args: st.add a
  if subs.len == 0: return simplifyBounded(b)
  simplifyBounded(substitute(b, subs))

proc foldedBoolValueAbstracted*(b: Z3Bool): Z3_lbool =
  ## RFC-0016 WIN-F6. `foldedBoolValue` over `simplifyAbstracted`.
  let s = simplifyAbstracted(b)
  Z3_get_bool_value(s.ctx.raw, s.raw)

proc fpAppIs[E, S: static int](t, like: Z3Fp[E, S]): bool =
  ## RFC-0016 SND-19b. `t` is an application of the same FP operator as
  ## `like` (built here over `t` itself), by declaration kind, as
  ## `isConcatApp` reads it: no Z3 ordinal is assumed.
  if Z3_get_ast_kind(t.ctx.raw, t.raw) != Z3_APP_AST or
     Z3_get_ast_kind(t.ctx.raw, like.raw) != Z3_APP_AST: return false
  let app = Z3_to_app(t.ctx.raw, t.raw)
  Z3_get_app_num_args(t.ctx.raw, app) == 1 and
    Z3_get_decl_kind(t.ctx.raw, Z3_get_app_decl(t.ctx.raw, app)) ==
      Z3_get_decl_kind(t.ctx.raw, Z3_get_app_decl(t.ctx.raw,
                                                  Z3_to_app(t.ctx.raw, like.raw)))

proc fpIteParts[E, S: static int](t: Z3Fp[E, S]):
    Option[tuple[c: Z3Bool, a, b: Z3Fp[E, S]]] =
  ## RFC-0016 SND-19b. The condition and arms of `t` when it is an `ite`.
  if not isIteApp(t.ctx, t.raw): return
  let (_, args) = unpackApp(t)
  some((c: asZ3Bool(args[0]), a: wrap[Z3Fp[E, S]](t.ctx, args[1].raw),
        b: wrap[Z3Fp[E, S]](t.ctx, args[2].raw)))

const signTrackDepth = 24
  ## RFC-0016 SND-19b. How deep `fpSignBit` follows `abs` / `-` / `ite`
  ## before it reads the sign as a leaf (a choice on a NaN): a bound on the
  ## walk over a shared `ite` DAG, never a verdict.

proc groundTerm*(ctx: Z3Context; t: Z3AnyAst): bool =
  ## `t` has no uninterpreted constant: a value.
  # the wrapper's decl-kind enum has no uninterpreted member: read the kind
  # off a probe constant, as `seqCapKinds` does
  let probe = mkIntVar(ctx, "__groundTerm_probe")
  let uninterp = ord(Z3_get_decl_kind(ctx.raw,
    Z3_get_app_decl(ctx.raw, Z3_to_app(ctx.raw, probe.raw))))
  var st = @[t]
  var seen = initHashSet[int]()
  while st.len > 0:
    let u = st.pop()
    if getAstKind(u) != akApp: continue
    if not seen.containsOrIncl(astId(ctx, u.raw)):
      let app = unpackApp(u)
      if ord(Z3_get_decl_kind(ctx.raw, app.decl)) == uninterp: return false
      for a in app.args: st.add a
  true

proc abstractSiteTerms*(ctx: Z3Context; sites: seq[int];
                        roots: openArray[Z3Bool]):
    tuple[held: seq[Z3AnyAst], subs: seq[(Z3AnyAst, Z3AnyAst)],
          abstracted: seq[Z3Bool]] =
  ## RFC-0016 PRC-41b. Each of `sites` (indices into `abstractionSites`)
  ## replaced in `roots` by a fresh constant of its sort (`Z3_substitute`
  ## replaces a site nested in another's operands too). `held` are the
  ## constants, `subs` the (term, constant) pairs, `abstracted` the roots
  ## with the substitution applied.
  for i in sites:
    let term = abstractionSites[i].term
    result.held.add wrap[Z3AnyAst](ctx, ctx.checkErr Z3_mk_fresh_const(ctx.raw,
      "prc41b_abs", Z3_get_sort(ctx.raw, term.raw)))
    result.subs.add (term, result.held[^1])
  for r in roots: result.abstracted.add substitute(r, result.subs)

proc abstractedGuard*(cond: Z3Bool): Z3Bool =
  ## `cond` with every non-ground abstraction site in it replaced by a fresh
  ## constant (`abstractSiteTerms`); `cond` itself when it holds none.
  if abstractionSites.len == 0: return cond
  var byId = initTable[int, int]()
  for i, st in abstractionSites:
    if st.term.ctx.raw == cond.ctx.raw: byId[astId(cond.ctx, st.term.raw)] = i
  if byId.len == 0: return cond
  let tt = termTableFor(cond.ctx)
  var w = tt.beginWalk([cond])
  var sites: seq[int]
  while true:
    let ix = tt.next(w)
    if ix < 0: break
    let id = tt.nodes[ix].id
    if id notin byId: continue
    let i = byId[id]
    var ground = true
    for a in abstractionSites[i].args:
      if not groundTerm(cond.ctx, a): ground = false; break
    if not ground: sites.add i
  if sites.len == 0: return cond
  abstractSiteTerms(cond.ctx, sites, [cond]).abstracted[0]

proc foldedAbstractedBool*(b: Z3Bool): Z3_lbool =
  ## RFC-0016 PRC-41b. `foldedBoolValue` of `b` with every non-ground
  ## abstraction site replaced by a fresh constant (`abstractedGuard`): Z3
  ## does not rewrite a free `fmod` circuit to learn that it cannot fold
  ## (58 s on 4.13.4 for `signbit(a mod b)`, a 2047-step `fmodBits`). Sound:
  ## a literal that holds for every value of the replaced subterm holds for
  ## the real one, and anything else is `Z3_L_UNDEF`, which every caller
  ## treats as "not decided".
  foldedBoolValue(abstractedGuard(b))

proc signLeafGuard*[E, S: static int](x: Z3Fp[E, S]): Z3Bool =
  ## RFC-0016 PRC-41b. The term `fpSignLeaf` hands the simplifier to drop
  ## the NaN choice: `isNaN(x)` with every non-ground abstraction site in
  ## it a fresh constant (`abstractedGuard`), so a free `fmod` circuit is
  ## never rewritten to learn it cannot fold (58 s on Z3 4.13.4 for
  ## `signbit(a mod b)`), and a ground one still folds. Exported for the
  ## structural pin (`tsymex_0016_prc41_libm_guard`).
  abstractedGuard(isNaN(x))

proc fpSignLeaf[E, S: static int](x: Z3Fp[E, S]): Z3Bool =
  ## RFC-0016 SND-19. The sign bit of a float the operators below do not
  ## determine: `isNegative` for every value but a NaN, whose sign is a
  ## fresh choice (`feUnsupportedOpHavoc`). See `floatSignBit`.
  let isNan = isNaN(x)
  let neg = isNegative(x)
  # The taint is per hit, not per path: the `isNaN` fact goes to the
  # `nanSignReads` sink and rides the path (`Path.nanReads`); no fork and no
  # query at the read. A hit's model decides it (`trySolve`): exact where
  # the operand is not a NaN, a replayed candidate where it is and no
  # non-NaN model exists; a refutation holds for both signs. Dropped
  # outright for an operand that cannot be a NaN. Outside a walk (no sink)
  # the whole read is tainted.
  if foldedBoolValue(signLeafGuard(x)) == Z3_L_FALSE:
    return neg
  if currentLowerSinks != nil:
    syncNanSignRead(isNan)
  else:
    queueDegrade(feUnsupportedOpHavoc, nanSignMsg)
  let choice = mkBoolVar(freshDegradeName("__nanSign"))
  (isNan and choice) or ((not isNan) and neg)

proc fpSignBit[E, S: static int](x: Z3Fp[E, S]; depth: int): Z3Bool =
  ## RFC-0016 SND-19b. The sign bit of `x`, followed through the operators
  ## that set it deterministically on every value, a NaN included (probed
  ## natively on c and cpp, default and `-d:release`: `abs` is C `fabs`,
  ## unary `-` is C `-(x)`, `copySign` is C `copysign`, lowered to
  ## `ite(sign(y), -abs(x), abs(x))`): `fp.abs` clears it, `fp.neg` flips
  ## it, an `ite` (a merge, `copySign`) takes its arms'. Anything else, the
  ## NaN an operation makes among them (compiler-dependent, SND-19), is a
  ## leaf (`fpSignLeaf`).
  if depth < signTrackDepth:
    if fpAppIs(x, abs(x)):
      return mkBool(false)
    if fpAppIs(x, -x):
      let (_, args) = unpackApp(x)
      return not fpSignBit(wrap[Z3Fp[E, S]](x.ctx, args[0].raw), depth + 1)
    let p = fpIteParts(x)
    if p.isSome:
      let q = p.get
      return ite(q.c, fpSignBit(q.a, depth + 1), fpSignBit(q.b, depth + 1))
  fpSignLeaf(x)

proc floatSignBit*(a: SymVal): Z3Bool =
  ## RFC-0016 SND-19. The sign bit of a float: `isNegative` for every value
  ## but a NaN, whose sign the IEEE theory does not hold (one NaN, and
  ## `isNegative` is false on it). Natively on x86-64 the NaN of `0.0 / 0.0`,
  ## `inf - inf`, `0 * inf` and `sqrt(-1)` is negative, `-nan`, `abs`,
  ## `copySign` and a `NaN` constant make either sign, and the sign through
  ## `x * -1.0` or a commuted `nan + nan` is the C compiler's (probed on c and
  ## cpp). So a NaN's sign is a fresh choice (`feUnsupportedOpHavoc`): a
  ## refutation holds for both signs and a candidate that needs one is
  ## replayed natively. Two reads of one NaN are two choices (an
  ## over-approximation; a spurious candidate is not confirmed).
  ## RFC-0016 SND-19b: a sign `abs`, `-` or `copySign` sets is followed
  ## to its operand's (`fpSignBit`), so `signbit(abs(0.0 / 0.0))` is false.
  if a.kind == svFloat32: fpSignBit(a.fp32, 0) else: fpSignBit(a.fp64, 0)

proc lowerMathCall(env: Env, e: IRExpr): SymVal =
  ## Phase 15 F6. Lower a std/math float op or FP predicate to its
  ## Z3-FP-native ast. Symmetric over svFloat32 / svFloat64. Deferred and
  ## unmodeled ops raise `SymexUnsupportedOpError` (caught at the runSymex
  ## boundary -> sxUnknown + feUnsupportedOp; never a silent UNSAT).
  let op = e.mathOp
  if e.mathArgs.len == 0:
    raise (ref SymexUnsupportedOpError)(op: "math." & op,  # [raise-audited: boundary-abort -- caught by runSymexCaught -> sxUnknown + feUnsupportedOpAborted; mkMathCall admits only rows with args, so a defensive decline]
      msg: "math." & op & ": zero-arg float op is unsupported")
  # RFC-0016 ADM-IR: the node exists only for a row admitted at `ssFloatCall`
  # (`mkMathCall`); the parser declines the rest.
  let a = lowerHooks.lower(env, e.mathArgs[0], none(SymVal))
  doAssert a.kind in {svFloat32, svFloat64},
    "lowerMathCall: first arg is not a float — got " & $a.kind

  # ----- RFC-0016 K2b: width conversion, `fp.to_fp` in round-nearest-even.
  # Narrowing rounds (overflow gives infinity, NaN stays NaN); widening is
  # exact. The same width is the identity.
  if op == "toFloat32":
    return (if a.kind == svFloat32: a
            else: SymVal(kind: svFloat32, fp32: toFp(rmRNE(), a.fp64, Z3Float32)))
  if op == "toFloat64":
    return (if a.kind == svFloat64: a
            else: SymVal(kind: svFloat64, fp64: toFp(rmRNE(), a.fp32, Z3Float64)))

  # ----- predicates (return svBool), width-symmetric -----
  template pred(call: untyped): SymVal =
    if a.kind == svFloat32: ofBool(call(a.fp32)) else: ofBool(call(a.fp64))
  case op
  of "signbit": return ofBool(floatSignBit(a))
  of "isNaN":   return pred(isNaN)
  else: discard

  # ----- unary float -> float ops -----
  template f32(v: untyped): SymVal = SymVal(kind: svFloat32, fp32: v)
  template f64(v: untyped): SymVal = SymVal(kind: svFloat64, fp64: v)
  case op
  of "abs":
    return (if a.kind == svFloat32: f32(abs(a.fp32)) else: f64(abs(a.fp64)))
  of "sqrt":
    return (if a.kind == svFloat32: f32(sqrt(rmRNE(), a.fp32))
            else: f64(sqrt(rmRNE(), a.fp64)))
  of "floor":
    return (if a.kind == svFloat32: f32(roundToIntegral(rmRTN(), a.fp32))
            else: f64(roundToIntegral(rmRTN(), a.fp64)))
  of "ceil":
    return (if a.kind == svFloat32: f32(roundToIntegral(rmRTP(), a.fp32))
            else: f64(roundToIntegral(rmRTP(), a.fp64)))
  of "round":
    if e.mathArgs.len == 2:
      # RFC-0016 PRC-41: math.nim:840 `round(x * mult) / mult` with `mult =
      # pow(10.0, T(places))`. Nim 2.2.10 resolves that `pow` to the float64
      # overload for float32 too (probed: 3M random `(x, places)` pairs
      # agree bit for bit), so a float32 `x` widens, the product, `round` and
      # the quotient are float64, and the result narrows: `round(2.675'f32,
      # 2) == 2.67'f32`, not the float32 product's `2.68`. `pow(10, k)` is
      # exact for `k` in 0..22 (a libm `pow` is within 1 ulp, so it returns
      # the representable value; probed), `places == 0` is `mult == 1.0`.
      # The parser declines `places` outside 0..22 path-locally; this arm is
      # the in-range value (outside it `mult` is 1.0, never observed).
      let pl = lowerHooks.lower(env, e.mathArgs[1], none(SymVal))
      doAssert pl.kind == svBV64, "math.round: places is an int"
      var mult = mkFloat64(1.0)
      for k in 1 .. 22:
        mult = ite(pl.bv64 == mkBitVec[64](int64(k)),
                   mkFloat64(pow(10.0, float64(k))), mult)
      let x64 = (if a.kind == svFloat32: toFp(rmRNE(), a.fp32, Z3Float64)
                 else: a.fp64)
      let r64 = roundToIntegral(rmRNA(), x64 * mult) / mult
      return (if a.kind == svFloat32: f32(toFp(rmRNE(), r64, Z3Float32))
              else: f64(r64))
    # C `round`: to nearest, ties away from zero (RNA), not banker's.
    return (if a.kind == svFloat32: f32(roundToIntegral(rmRNA(), a.fp32))
            else: f64(roundToIntegral(rmRNA(), a.fp64)))
  of "trunc":
    return (if a.kind == svFloat32: f32(roundToIntegral(rmRTZ(), a.fp32))
            else: f64(roundToIntegral(rmRTZ(), a.fp64)))
  of "min", "max":
    doAssert e.mathArgs.len == 2, "math." & op & " expects two args"
    let b = lowerHooks.lower(env, e.mathArgs[1], none(SymVal))
    doAssert b.kind == a.kind, "math." & op & ": float-width mismatch"
    if op == "min":
      return (if a.kind == svFloat32: f32(min(a.fp32, b.fp32))
              else: f64(min(a.fp64, b.fp64)))
    else:
      return (if a.kind == svFloat32: f32(max(a.fp32, b.fp32))
              else: f64(max(a.fp64, b.fp64)))
  of "classify":
    # Phase 16 A5: classify(f) → svBV64 (signed) ordinal matching Nim's FloatClass:
    #   fcNormal=0, fcSubnormal=1, fcZero=2, fcNegZero=3, fcNan=4, fcInf=5, fcNegInf=6
    # Priority order matches Nim's std/math classify: NaN first, then Inf (signed),
    # then zero (signed — isZero is true for ±0.0; isNegative splits them), then
    # subnormal, then normal. Built as a Z3 ite-chain over FP predicates
    # (width-symmetric) so the result stays in QF_BVFP.
    # probeProto returns svBV64 for "classify", keeping enum-ordinal comparisons
    # single-theory (BV) — no Int+BV+FP round-trip (F5 safety).
    template bv64(n: int64): Z3BitVec[64] = mkBitVec[64](n)
    if a.kind == svFloat32:
      let f = a.fp32
      let v = ite(isNaN(f), bv64(4),
                ite(isInf(f) and isNegative(f), bv64(6),
                  ite(isInf(f), bv64(5),
                    ite(isZero(f) and isNegative(f), bv64(3),
                      ite(isZero(f), bv64(2),
                        ite(isSubnormal(f), bv64(1), bv64(0)))))))
      return SymVal(kind: svBV64, bv64: v, signed: true)
    else:
      let f = a.fp64
      let v = ite(isNaN(f), bv64(4),
                ite(isInf(f) and isNegative(f), bv64(6),
                  ite(isInf(f), bv64(5),
                    ite(isZero(f) and isNegative(f), bv64(3),
                      ite(isZero(f), bv64(2),
                        ite(isSubnormal(f), bv64(1), bv64(0)))))))
      return SymVal(kind: svBV64, bv64: v, signed: true)
  of "copySign":
    # Phase 16 A5: copySign(x, y) = ite(isNegative(y), -abs(x), abs(x)).
    # abs clears the sign bit (exact, no rounding); unary `-` flips it (exact).
    # Returns a float of x's width; sign comes entirely from y (2nd arg).
    doAssert e.mathArgs.len == 2, "math.copySign expects two args"
    let b = lowerHooks.lower(env, e.mathArgs[1], none(SymVal))
    doAssert b.kind == a.kind, "math.copySign: float-width mismatch"
    if a.kind == svFloat32:
      return f32(ite(floatSignBit(b), -abs(a.fp32), abs(a.fp32)))
    else:
      return f64(ite(floatSignBit(b), -abs(a.fp64), abs(a.fp64)))
  of "mod":
    # RFC-0016 PRC-41: `math.mod`, C `fmod`, both widths (`fmodBits`).
    doAssert e.mathArgs.len == 2, "math.mod expects two args"
    let b = lowerHooks.lower(env, e.mathArgs[1], none(SymVal))
    doAssert b.kind == a.kind, "math.mod: float-width mismatch"
    return (if a.kind == svFloat32: f32(fmodBits(a.fp32, b.fp32))
            else: f64(fmodBits(a.fp64, b.fp64)))
  of "degToRad", "radToDeg":
    # RFC-0016 PRC-41: math.nim:1090 `d * T(RadPerDeg)`, :1100 `d / T(RadPerDeg)`,
    # `RadPerDeg = PI / 180.0` (a float64 constant, narrowed RNE for float32).
    let k64 = PI / 180.0
    if a.kind == svFloat32:
      let k = mkFloat32(float32(k64))
      return f32(if op == "degToRad": a.fp32 * k else: a.fp32 / k)
    else:
      let k = mkFloat64(k64)
      return f64(if op == "degToRad": a.fp64 * k else: a.fp64 / k)
  of "frexpFrac":
    return (if a.kind == svFloat32: f32(frexpFrac(a.fp32))
            else: f64(frexpFrac(a.fp64)))
  of "frexpExp":
    return SymVal(kind: svBV64, signed: true,
                  bv64: (if a.kind == svFloat32: frexpExp(a.fp32)
                         else: frexpExp(a.fp64)))
  else:
    if isLibmOp(op) or isLibmComposition(op):
      # RFC-0016 PRC-41b part 2: a libm function (`libmRows`): the Annex F
      # points exact, the rest a free value confirmed natively (`libmCall`);
      # or a composition of them, lowered as std/math's body
      # (`libmComposed`).
      var ops = @[a]
      for i in 1 ..< e.mathArgs.len:
        let b = lowerHooks.lower(env, e.mathArgs[i], none(SymVal))
        doAssert b.kind == a.kind, "math." & op & ": float-width mismatch"
        ops.add b
      doAssert not isLibmOp(op) or ops.len == libmArity(op),
        "math." & op & ": operand count"
      if a.kind == svFloat32:
        var xs: seq[Z3Float32]
        for o in ops: xs.add o.fp32
        return f32(if isLibmOp(op): libmCall(op, xs) else: libmComposed(op, xs))
      else:
        var xs: seq[Z3Float64]
        for o in ops: xs.add o.fp64
        return f64(if isLibmOp(op): libmCall(op, xs) else: libmComposed(op, xs))
    raise (ref SymexUnsupportedOpError)(op: "math." & op,  # [raise-audited: boundary-abort -- caught by runSymexCaught -> sxUnknown + feUnsupportedOpAborted, never a silent UNSAT; defensive since PRC-41b part 2: mkMathCall admits only modelled float rows and every one is lowered above, so an unmodelled math.<op> declines in the parser (tsymex_phase15_F6, D3-fix-c)]
      msg: "math." & op & " is not modeled by the symex engine")

proc lowerFloatArm*(env: Env, e: IRExpr): SymVal =
  ## Stage 7 (CR-7) Cluster F extraction. Called from `lower`'s case arm for
  ## `iekFloatLit`, `iekConvIntToFloat`, `iekConvFloatToInt`, `iekMathCall`.
  ## `proto` is NOT used by any float arm. `cmpFloat`/`arithFloat`/
  ## `reconcileFloat` are already named procs and are NOT moved here.
  ##
  ## Shared-symbol dependencies for Stage 8 include-ordering:
  ##   mkFloatLitSym, toBv64ForFp, toFpFromSigned, toFpFromUnsigned, rmRNE, rmRTZ,
  ##   Z3Float32, Z3Float64, toSbv, mkFloat32, mkFloat64,
  ##   convFloatToIntBoundConds, syncConvFloatToIntBoundCond,
  ##   rangeDefectConds, syncRangeDefectCond, bvRangeConds, bvVar, iteSV,
  ##   freshDegradeName,
  ##   lowerMathCall
  case e.kind
  of iekFloatLit:
    mkFloatLitSym(e.fval, e.fwidth)
  of iekConvIntToFloat:
    # Phase 15 F5: int -> float. signed-bv -> fp (rmRNE, OQ2). The operand
    # is already a bitvector; `toBv64ForFp` takes its 64-bit pattern directly
    # rather than via `int2bv(bv2int(x))` (which hangs Z3 on ordering goals).
    # RFC-0005 S8i: a `uint64`/`uint` operand's pattern is UNSIGNED -- read
    # as signed, every value `>= 2^63` became negative (`float(2^63'u64)`
    # modelled as `-9.2e18`; Nim gives `9.223372036854776e+18`, probed on
    # the pinned toolchain). Narrower unsigned operands are zero-extended by
    # `toBv64ForFp`, so the signed conversion of their pattern was exact.
    let sv = lowerHooks.lower(env, e.convOperand, none(SymVal))
    let bv64 = toBv64ForFp(sv)
    let unsigned64 = sv.kind == svBV64 and not sv.signed
    if e.convWidth == 32:
      SymVal(kind: svFloat32, fp32:
        (if unsigned64: toFpFromUnsigned(rmRNE(), bv64, Z3Float32)
         else: toFpFromSigned(rmRNE(), bv64, Z3Float32)))
    else:
      SymVal(kind: svFloat64, fp64:
        (if unsigned64: toFpFromUnsigned(rmRNE(), bv64, Z3Float64)
         else: toFpFromSigned(rmRNE(), bv64, Z3Float64)))
  of iekConvFloatToInt:
    # Phase 15 F5 / CR-3 / CR-4; RFC-0005 S8g (ADR-0011 R16-2 reversed).
    # float -> int(W), rmRTZ truncation (OQ2).
    #
    # Nim 2.2.10 NEVER raises here for a plain integer target: its generated
    # C casts first and range-checks the CAST value (`(NI)(f) < MIN ||
    # (NI)(f) > MAX`), which is tautological, so no check profile raises.
    # What the cast does is the `floatToIntLowering` table (read from the
    # generated C, pinned with UBSan in `tsymex_0016_k10c_ubsan`):
    #   * `int64(f)`, `int(f)` and every unsigned target are one C cast to the
    #     target (`(NU8)f`): undefined unless the truncation fits it;
    #   * a signed target narrower than the operand's natural integer is
    #     `(NI8)((NI64)f)` (int32 for a float32 operand to int8/16): the inner
    #     cast is undefined unless the truncation fits the INTERMEDIATE, and a
    #     value inside it but outside the target converts by the C integer
    #     conversion, modulo 2^n (gcc's documented, implementation-defined
    #     behaviour; `int8(300.0) == 44`). That wrap is exact, not undefined.
    # So the value is
    #   ite(domain, exact, FRESH symbol of the target type)
    # with `domain` the intermediate's range, `exact` the truncation into the
    # intermediate then its low target bits, and `domain` goes to the
    # `convFloatToIntBoundConds` sink, where `drainConvFloatToIntFresh` (the
    # first scalar-drain stage after the closure raises) decides the
    # out-of-domain side as undefined behaviour (RFC-0016 K10a-float:
    # `haltUndefined`, `ubFloatToIntRange`, the `convert/floatToInt[Via]` row
    # of the definedness axis) and continues in range, clean and exact; the
    # fresh arm of the `ite` is never reached by a surviving path. (Until
    # K10a-float the out-of-range side continued tainted
    # `feConvFloatToIntUndefined`, `dcFreshSymbol`.) The model was an
    # exact-or-raise split (R16-2): a false `sxRaised(RangeDefect)`, a live
    # `except RangeDefect`, and a false `sxUnsat` for every out-of-range
    # target.
    #
    # `domain` is `trunc(f) in [lo, hi]` of the intermediate: `f > lo - 1 and
    # f < hi + 1`, with `hi + 1` a power of two (exact in both sorts) and
    # `lo - 1` exact except for the signed 64-bit intermediate in either sort
    # and the signed 32-bit one from float32, where no float of the sort lies
    # strictly between `lo - 1` and `lo`, so `f >= lo` is the same set.
    # NaN compares false, so it is outside; +-Inf fails one bound.
    #
    # A `range` target (`Natural(f)`, `convHasRange`) converts to the base
    # type and then range-checks the converted value -- that check DOES
    # raise (`Natural(-5.0)`: "value out of range: -5 notin 0 .. ..."), so
    # its negation goes to the `rangeDefectConds` sink (acRange-gated, like
    # every range check).
    let sv = lowerHooks.lower(env, e.convOperand, none(SymVal))
    let w = e.convWidth
    let signed = e.convSigned
    let lowering = floatToIntLowering(
      (if sv.kind == svFloat32: 32 else: 64), w, signed)
    let iw = lowering.via          # the intermediate's width (== w if direct)
    let loF = if signed: -pow(2.0, float64(iw - 1)) else: 0.0
    let hiExclF = if signed: pow(2.0, float64(iw - 1)) else: pow(2.0, float64(iw))
    template convAt(fpv: typed; E, S: static int): SymVal =
      let viaBv = case iw
        of 8:
          if signed: liftBV(toSbv[E, S, 8](rmRTZ(), fpv), true)
          else: liftBV(toUbv[E, S, 8](rmRTZ(), fpv), false)
        of 16:
          if signed: liftBV(toSbv[E, S, 16](rmRTZ(), fpv), true)
          else: liftBV(toUbv[E, S, 16](rmRTZ(), fpv), false)
        of 32:
          if signed: liftBV(toSbv[E, S, 32](rmRTZ(), fpv), true)
          else: liftBV(toUbv[E, S, 32](rmRTZ(), fpv), false)
        else:
          if signed: liftBV(toSbv[E, S, 64](rmRTZ(), fpv), true)
          else: liftBV(toUbv[E, S, 64](rmRTZ(), fpv), false)
      if iw == w: viaBv else: truncBV(viaBv, w, signed)
    var domainCond: Z3Bool
    var exactV: SymVal
    case sv.kind
    of svFloat64:
      let loExact = not signed or iw <= 32
      let loOk = if loExact: sv.fp64 > mkFloat64(loF - 1.0)
                 else: sv.fp64 >= mkFloat64(loF)
      domainCond = loOk and (sv.fp64 < mkFloat64(hiExclF))
      exactV = convAt(sv.fp64, 11, 53)
    of svFloat32:
      let loExact = not signed or iw <= 16
      let loOk = if loExact: sv.fp32 > mkFloat32(float32(loF - 1.0))
                 else: sv.fp32 >= mkFloat32(float32(loF))
      domainCond = loOk and (sv.fp32 < mkFloat32(float32(hiExclF)))
      exactV = convAt(sv.fp32, 8, 24)
    else: raise newException(ValueError, "int(): operand is not a float")  # [raise-audited: category-c: the operand of int(float) is float-typed (Nim sem) and a float-typed expression lowers to svFloat32/svFloat64, both handled above]
    let fresh = bvVar(tInt(w, signed), freshDegradeName("__convFloatToIntFresh"))
    let value = iteSV(domainCond, exactV, fresh)
    let bound = convBoundOf(domainCond, e.convSite, lowering.cls)
    syncConvFloatToIntBoundCond(bound)               # CR-9 Stage 6 Group-1
    if e.convHasRange:
      var inRange = mkTrue()
      # [range-invariant: range-defect-check -- the converted value's
      # subrange membership is the CONDITION of a RangeDefect fork (Nim checks
      # the cast value against the target subrange), not a constraint
      # asserted on the path, so `rangeCondsIfNeeded` does not apply.]
      for bc in bvRangeConds(value, e.convLo, e.convHi, signed):  # [range-invariant: range-defect-check]
        inRange = inRange and bc
      syncRangeDefectCond(not inRange)
    value
  of iekConvFloatRange:
    # RFC-0016 int6. A float converted into a float `range[lo..hi]` of its
    # width: a store into a range local (`v = a`), an explicit `U(a)`, the
    # store system's `+=`, `-=`, `*=` (and float32's `/=`) make into the
    # range they are instantiated at. Nim's generated check is `x < lo or x >
    # hi` (`raiseRangeErrorF`), so NaN passes it and is stored (probed: `v =
    # NaN` and `v *= NaN` run; `v = 2.0`, `v += Inf` raise "value out of
    # range: 2.0 notin 0.0 .. 1.0"). The out-of-range side goes to the
    # `rangeDefectConds` sink, acRange-gated in its drain as every range
    # check is; the value is the operand's, which is what a build without the
    # check stores.
    let sv = lowerHooks.lower(env, e.cfrOperand, none(SymVal))
    # [range-invariant: range-defect-check -- the bounds are the CONDITION of
    # a RangeDefect fork, not a constraint on the stored value, so
    # `rangeCondsIfNeeded` does not apply.]
    case sv.kind
    of svFloat64:
      syncRangeDefectCond(sv.fp64 < mkFloat64(e.cfrLo) or
                          sv.fp64 > mkFloat64(e.cfrHi))
    of svFloat32:
      syncRangeDefectCond(sv.fp32 < mkFloat32(float32(e.cfrLo)) or
                          sv.fp32 > mkFloat32(float32(e.cfrHi)))
    else: raise newException(ValueError, "range[float](): operand is not a float")  # [raise-audited: category-c: mkFloatRangeCheck's two callers hand it a float of the range's width only -- convIntoFloatRange converts an integer operand (iekConvIntToFloat) or the other float width (toFloat32/toFloat64) first and declines any other kind at parse time, and augFloatRangeStore's value is the range slot's own float op -- which lowers to svFloat32/svFloat64]
    sv
  of iekMathCall:
    lowerMathCall(env, e)
  else:
    raise newException(ValueError,  # [raise-audited: category-c: `lower` dispatches only iekFloatLit/iekConvIntToFloat/iekConvFloatToInt/iekConvFloatRange/iekMathCall to lowerFloatArm (runtime.nim, the single call site), all handled above]
      "lowerFloatArm: unexpected e.kind=" & $e.kind &
      " (not iekFloatLit/iekConvIntToFloat/iekConvFloatToInt/iekConvFloatRange/iekMathCall)")

# RFC-0016 S8ck-r (INF-04): this module's per-thread state goes back to
# default on `releaseSymexThreadState` (src/nelli/thread_state.nim), so
# a thread that exits leaks none of it. A threadvar added to this module
# is named here, or tsymex_0016_s8ckr_threadstate_audit fails.
# `floatTextFacts` is set and cleared around one `let` by the walker
# (`provenFloatTextLet`); it holds no Z3 term.
import ../thread_state

proc releaseThreadState() {.nimcall, gcsafe, raises: [].} =
  releaseToDefault(floatTextFacts)

registerThreadStateRelease(releaseThreadState)
