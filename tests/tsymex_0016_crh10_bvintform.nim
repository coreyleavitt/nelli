## RFC-0016 CRH-10: the integer form of a nonlinear bit-vector query
## (`bvIntForm`, `walk_solve.nim`) is trusted for UNSAT, so every model of
## the bit-vector query must map to a model of it.
##
##   (1) the translation, op by op, against Z3's own bit-vector verdict:
##       every shape at width 4 (each 4-bit right-hand side), in both forms
##       (wrapped, and exact with the no-overflow facts read); a fact under
##       a disjunction, an `ite` or the wrong polarity must not unwrap; the
##       width-64 boundaries (INT_MIN, the lemma `q == 0`); and Z3's own
##       no-overflow predicates against the exact bounds the form reads.
##   (2) nonlinear SUTs judged natively (`pinFind`) over one-byte parameters,
##       so an `sxUnsat` is judged over the whole domain: signed and
##       unsigned products, `mod` / `div` by a symbolic value, mixed
##       `int32` / `int64` products, `uint64` products, and a three- and
##       four-step `x = x * x + b` chain with overflow facts.
##   (3) `a[abs(x) mod 4] = 2` after a nonlinear step (CRH-10's array form).
import std/[unittest, strutils]
import z3
import z3/ffi
import nelli
import nelli/symex
import nelli/smt/walk_solve
import ./s8cu_helpers

# ---- (1) the translation -------------------------------------------------------

const judgeRLimit = 3_000_000'u
  ## Each check's budget: a check it leaves undecided is not judged (the
  ## width-64 products are hard for both sides), and each test counts how
  ## many it did judge.

proc bvStatus(ctx: Z3Context; roots: openArray[Z3Bool]): Z3Status =
  querySolver(ctx, roots, judgeRLimit).check()

proc intStatus(ctx: Z3Context; roots: openArray[Z3Bool]): Z3Status =
  querySolver(ctx, roots, judgeRLimit).check()

type Shape = tuple[name: string; roots: seq[Z3Bool]]

proc judge(ctx: Z3Context; shapes: openArray[Shape];
           judged: var int): seq[string] =
  ## The holes: a shape whose bit-vector query is SAT while an integer form
  ## of it is UNSAT (unsound), and a complete form whose verdict differs
  ## from the query's either way (the form claims the same models).
  for (name, roots) in shapes:
    let b = bvStatus(ctx, roots)
    for exact in [true, false]:
      let f = bvIntForm(ctx, roots, exact)
      if f.roots.len == 0: continue
      let i = intStatus(ctx, f.roots)
      if b != zsUnknown and i != zsUnknown: inc judged
      if b == zsSat and i == zsUnsat:
        result.add name & " (exact=" & $exact & "): bv sat, int unsat"
      elif f.complete and b == zsUnsat and i == zsSat:
        result.add name & " (exact=" & $exact & "): bv unsat, complete int sat"


suite "CRH-10 (1): the integer form against Z3's bit-vector verdict":
  test "each op at width 4, every right-hand side, both forms":
    let ctx = newContext()
    let r = ctx.raw
    let x = mkBitVecVar[4](ctx, "x")
    let y = mkBitVecVar[4](ctx, "y")
    let z = mkBitVecVar[4](ctx, "z")
    let i = mkIntVar(ctx, "i")
    let t = x * y
    let ov = mulNoOverflow(x, y, true)
    let ud = mulNoUnderflow(x, y)
    let uov = mulNoOverflow(x, y, false)
    let aov = addNoOverflow(t, x, true)
    let aud = addNoUnderflow(t, x)
    proc bv4(v: int): Z3BitVec[4] = mkBitVec[4](ctx, v)
    proc bv8(v: int): Z3BitVec[8] = mkBitVec[8](ctx, v)
    proc ext8(s: bool; a: Z3BitVec[4]): Z3BitVec[8] =
      wrap[Z3BitVec[8]](ctx, ctx.checkErr(if s: Z3_mk_sign_ext(r, 4, a.raw)
                                          else: Z3_mk_zero_ext(r, 4, a.raw)))
    proc toInt(s: bool; a: Z3BitVec[4]): Z3Int =
      wrap[Z3Int](ctx, ctx.checkErr Z3_mk_bv2int(r, a.raw, s))
    let fromInt = wrap[Z3BitVec[4]](ctx, ctx.checkErr Z3_mk_int2bv(r, 4, i.raw))
    var shapes: seq[Shape]
    for c in 0 .. 15:
      let k = bv4(c)
      let s = " c=" & $c
      shapes.add ("mul" & s, @[t == k])
      shapes.add ("mul3" & s, @[x * y * z == k, bvsgt(z, bv4(1))])
      shapes.add ("add" & s, @[t + x == k])
      shapes.add ("sub" & s, @[t - y == k])
      shapes.add ("neg" & s, @[-t == k, bvsgt(x, bv4(0))])
      shapes.add ("ult" & s, @[bvult(t, k), bvugt(x, k)])
      shapes.add ("ule" & s, @[bvule(k, t), bvslt(y, bv4(0))])
      shapes.add ("slt" & s, @[bvslt(t, k), bvsgt(x, bv4(1)), bvsgt(y, bv4(1))])
      shapes.add ("sge" & s, @[bvsge(t, k), bvslt(x, bv4(0)), bvsgt(y, bv4(2))])
      shapes.add ("zext" & s, @[ext8(false, t) + ext8(false, x) == bv8(c + 8)])
      shapes.add ("sext" & s, @[ext8(true, t) * ext8(true, x) == bv8(c * 9)])
      shapes.add ("bv2nat" & s, @[toInt(false, t) + toInt(false, x) == mkInt(ctx, c + 3)])
      shapes.add ("sbv2int" & s, @[toInt(true, t) * toInt(true, y) == mkInt(ctx, c - 7)])
      shapes.add ("int2bv" & s, @[fromInt * x == k, i > mkInt(ctx, 20)])
      shapes.add ("ite" & s, @[ite(bvslt(x, y), t, x + y) == k])
      shapes.add ("distinct" & s, @[mkDistinct(t, k, x), bvsgt(x, bv4(1))])
      # The exact form: facts at the top, through `not` and `and`.
      shapes.add ("facts" & s, @[ov, ud, t == k])
      shapes.add ("factsAnd" & s, @[ov and ud, t + y == k])
      shapes.add ("factsNotOr" & s, @[not ((not ov) or (not ud)), t == k])
      shapes.add ("addFacts" & s, @[ov, ud, aov, aud, t + x == k])
      shapes.add ("umulFact" & s, @[uov, t == k])
      # Facts that must not unwrap: only some models satisfy them.
      shapes.add ("factsOr" & s, @[(ov and ud) or (x == bv4(7)), t == k])
      shapes.add ("factsIte" & s, @[ite(x == bv4(7), ov, ov) and
                                    ite(x == bv4(7), mkBool(ctx, true), ud), t == k])
      shapes.add ("factsImplies" & s, @[implies(x == bv4(7), ov and ud), t == k])
      shapes.add ("factsNeg" & s, @[not (ov and ud), t == k])
      shapes.add ("addFactsOr" & s, @[ov, ud, aov or aud, t + x == k])
      shapes.add ("addFactNeg" & s, @[ov, ud, not aov, t + x == k])
      # A root it cannot translate (a division): left out, never trusted
      # as complete.
      shapes.add ("udiv" & s, @[t == k, bvudiv(x, y) == bv4(3)])
      shapes.add ("srem" & s, @[t == k, bvsrem(x, y) == bv4(1)])
      shapes.add ("shl" & s, @[t == k, (x shl y) == bv4(4)])
    var nJudged = 0
    let holes = judge(ctx, shapes, nJudged)
    checkpoint holes.join("\n")
    check holes.len == 0
    echo "  judged ", nJudged, " of ", 2 * shapes.len, " forms"
    check nJudged >= shapes.len

  test "width 64: INT_MIN, the range ends, the lemma":
    let ctx = newContext()
    let x = mkBitVecVar[64](ctx, "x")
    let y = mkBitVecVar[64](ctx, "y")
    let t = x * y
    proc bv(v: int64): Z3BitVec[64] = mkBitVec[64](ctx, cast[uint64](v))
    let ov = mulNoOverflow(x, y, true)
    let ud = mulNoUnderflow(x, y)
    var shapes: seq[Shape]
    for v in [low(int64), low(int64) + 1, -1'i64, 0, 1, high(int64) - 1,
              high(int64)]:
      let s = " v=" & $v
      shapes.add ("mulGt1" & s, @[t == bv(v), bvsgt(x, bv(1)), bvsgt(y, bv(1))])
      shapes.add ("mulNeg" & s, @[t == bv(v), bvslt(x, bv(-1)), bvslt(y, bv(-1))])
      shapes.add ("negMul" & s, @[-x == x, t == bv(v)])
      shapes.add ("facts" & s, @[ov, ud, t == bv(v), bvsgt(x, bv(1))])
      shapes.add ("factsNeg" & s, @[not ov, t == bv(v), bvsgt(x, bv(1))])
      shapes.add ("ult" & s, @[bvult(t, bv(v)), bvugt(x, bv(v))])
      shapes.add ("square" & s, @[x * x == bv(v), bvsgt(x, bv(3037000499))])
    var nJudged = 0
    let holes = judge(ctx, shapes, nJudged)
    checkpoint holes.join("\n")
    check holes.len == 0
    echo "  judged ", nJudged, " of ", 2 * shapes.len, " forms"
    check nJudged > 0

  test "the facts the exact form reads are the linked Z3's exact bounds":
    # `bvIntForm` reads `bvsmul_noovfl` / `bvsmul_noudfl` / `bvumul_noovfl`
    # as `x*y <= hi`, `lo <= x*y` and `ux*uy < 2^w`, and Z3's
    # `bvadd_no_overflow` / `bvadd_no_underflow` as `x+y <= hi`, `lo <= x+y`.
    let ctx = newContext()
    let x = mkBitVecVar[8](ctx, "x")
    let y = mkBitVecVar[8](ctx, "y")
    proc wide(s: bool; a: Z3BitVec[8]): Z3BitVec[24] =
      wrap[Z3BitVec[24]](ctx, ctx.checkErr(if s: Z3_mk_sign_ext(ctx.raw, 16, a.raw)
                                           else: Z3_mk_zero_ext(ctx.raw, 16, a.raw)))
    let sp = wide(true, x) * wide(true, y)
    let up = wide(false, x) * wide(false, y)
    let ss = wide(true, x) + wide(true, y)
    let hi = mkBitVec[24](ctx, 127)
    let lo = mkBitVec[24](ctx, cast[uint64](-128'i64))
    check bvStatus(ctx, [mulNoOverflow(x, y, true) != bvsle(sp, hi)]) == zsUnsat
    check bvStatus(ctx, [mulNoUnderflow(x, y) != bvsle(lo, sp)]) == zsUnsat
    check bvStatus(ctx, [mulNoOverflow(x, y, false) !=
                         bvult(up, mkBitVec[24](ctx, 256))]) == zsUnsat
    check bvStatus(ctx, [addNoOverflow(x, y, true) != bvsle(ss, hi)]) == zsUnsat
    check bvStatus(ctx, [addNoUnderflow(x, y) != bvsle(lo, ss)]) == zsUnsat
    # And the exact form does read them (`usedFacts`), so the checks above
    # cover the shapes it relies on.
    let t = x * y
    check bvIntForm(ctx, [mulNoOverflow(x, y, true), mulNoUnderflow(x, y),
                          t == mkBitVec[8](ctx, 6)], true).usedFacts
    check bvIntForm(ctx, [addNoOverflow(t, x, true), addNoUnderflow(t, x),
                          t + x == mkBitVec[8](ctx, 6)], true).usedFacts

# ---- (2) nonlinear SUTs, judged natively ---------------------------------------

proc smulSat(a, b: int8) =
  if a > 1 and b > 1 and a * b == 91: symexTarget("hit")          # 7 * 13
proc smulUnsat(a, b: int8) =
  # 97 is prime, so never hit; an int8 product past 127 raises first.
  if a > 1 and b > 1 and a * b == 97: symexTarget("hit")
proc smulWide(a, b: int8) =
  if int(a) * int(b) == -16256: symexTarget("hit")                # -128 * 127
proc umulWrap(a, b: uint8) =
  if a > 1'u8 and b > 1'u8 and a * b == 0'u8: symexTarget("hit")  # 16 * 16
proc usquare2(a: uint8; b: int8) =
  if a * a == 2'u8 + uint8(b and 0): symexTarget("hit")           # no square is 2 mod 8
proc usquareOdd(a, b: uint8) =
  if a * a == 1'u8 and a != 1'u8 and a != 255'u8 and b == a: symexTarget("hit")  # 127
proc modSym(a, b: int8) =
  if a > 0 and b > 0 and a mod b == 3 and int(a) * int(b) == 40: symexTarget("hit")  # 8, 5
proc modSymUnsat(a, b: int8) =
  if a > 0 and b > 0 and a mod b == 7 and int(a) * int(b) == 40: symexTarget("hit")
proc divSym(a, b: int8) =
  if b != 0 and a div b == 3 and int(a) * int(b) == 75: symexTarget("hit")  # 15, 5
proc umodSym(a, b: uint8) =
  if b > 0'u8 and a mod b == 5'u8 and a * b == 66'u8: symexTarget("hit")
proc mixedSat(a: int8; b: uint8) =
  let p = int32(a) * int32(b)
  if int64(p) * int64(a) == 2_000_000'i64: symexTarget("hit")     # +-100, 200
proc mixedUnsat(a: int8; b: uint8) =
  let p = int32(a) * int32(b)
  if int64(p) * int64(a) == 2_000_001'i64: symexTarget("hit")
proc u64Unsat(a, b: uint8) =
  # 0x0101..01 is odd, so invertible mod 2^64: a nonzero a*b times it is
  # never 0 (the wrapped form must keep every quotient).
  if a > 0'u8 and b > 0'u8 and
     uint64(a) * 0x0101010101010101'u64 * uint64(b) == 0'u64: symexTarget("hit")
proc u64Sat(a, b: uint8) =
  if a > 0'u8 and b > 0'u8 and
     uint64(a) * 0x8000000000000000'u64 * uint64(b) == 0'u64: symexTarget("hit")
proc u64Ult(a, b: uint8) =
  let p = (uint64(a) shl 56) * (uint64(b) shl 8)
  if a > 0'u8 and b > 0'u8 and p < 10'u64: symexTarget("hit")     # wraps to 0
proc chain3Sat(a, b: int8) =
  var x = int(a)
  x = x * x + int(b); x = x * x + int(b); x = x * x + int(b)
  if x == 677: symexTarget("hit")                                 # 2, 1
proc chain3Unsat(a, b: int8) =
  var x = int(a)
  x = x * x + int(b); x = x * x + int(b); x = x * x + int(b)
  if x == 13: symexTarget("hit")
proc chain4Sat(a, b: int8) =
  var x = int(a)
  x = x * x + int(b); x = x * x + int(b); x = x * x + int(b); x = x * x + int(b)
  if x == 458330: symexTarget("hit")                              # 2, 1
proc chain4Unsat(a, b: int8) =
  var x = int(a)
  x = x * x + int(b); x = x * x + int(b); x = x * x + int(b); x = x * x + int(b)
  if x == 13: symexTarget("hit")

template judged(fn: untyped; want: SymexStatusKind) =
  let res = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint astToStr(fn) & ": " & $res.status & " trusted=" & $res.trusted &
    " " & $res.errors
  check res.status == want

suite "CRH-10 (2): nonlinear shapes against native":
  test "signed products":
    judged(smulSat, sxSat)
    judged(smulUnsat, sxRaised)   # 127 * 127 overflows int8 first
    judged(smulWide, sxSat)
  test "unsigned products":
    judged(umulWrap, sxSat)
    judged(usquare2, sxUnsat)
    judged(usquareOdd, sxSat)
  test "mod and div by a symbolic value":
    judged(modSym, sxSat)
    judged(modSymUnsat, sxUnsat)
    judged(divSym, sxSat)
    judged(umodSym, sxSat)
  test "mixed int32 / int64 products":
    judged(mixedSat, sxSat)
    judged(mixedUnsat, sxUnsat)
  test "uint64 products":
    judged(u64Unsat, sxUnsat)
    judged(u64Sat, sxSat)
    judged(u64Ult, sxSat)
  test "x = x * x + b chains":
    judged(chain3Sat, sxSat)
    judged(chain3Unsat, sxUnsat)
    judged(chain4Sat, sxSat)
    judged(chain4Unsat, sxRaised) # the fourth step overflows for |a| >= 56

# ---- (3) the array form --------------------------------------------------------

proc arrAbs(k: int8) =
  var a: array[4, int]
  var x = int(k)
  x = x * x + int(k)
  a[abs(x) mod 4] = 2
  if a[0] == 2 and k > 1: symexTarget("hit")                      # k = 3
proc arrAbsLinear(k: int8) =
  var a: array[4, int]
  let x = int(k) + 1
  a[abs(x) mod 4] = 2
  if a[0] == 2 and k > 1: symexTarget("hit")                      # k = 3
proc arrAbsCall(k: int8) =
  var a: array[4, int]
  let x = int(k) + 1
  a[abs(x)] = 2
  if a[0] == 2: symexTarget("hit")                                # k = -1
proc arrModOnly(k: int8) =
  var a: array[4, int]
  let x = int(k) + 1
  a[x mod 4] = 2
  if a[0] == 2 and k > 1: symexTarget("hit")                      # k = 3
proc arrLetIdx(k: int8) =
  var a: array[4, int]
  var x = int(k)
  x = x * x + int(k)
  let i = abs(x) mod 4
  a[i] = 2
  if a[0] == 2 and k > 1: symexTarget("hit")                      # k = 3

suite "CRH-10 (3): a[abs(x) mod 4] after a nonlinear step":
  ## CRH-11: these declined (`unsupported nnkAsgn shape`) until the call in the
  ## target's index was bound once; now judged natively.
  test "the five probed shapes":
    template judged(fn: untyped) =
      let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
      checkpoint astToStr(fn) & ": " & $r.status & " " & $r.errors
      check r.status == sxSat
      check r.trusted
    judged(arrAbs)
    judged(arrAbsLinear)
    judged(arrAbsCall)
    judged(arrModOnly)
    judged(arrLetIdx)
