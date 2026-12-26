## RFC-0016 WIN-F3b. Precision gaps that were `sxUnknown` on Z3 4.13.4 (the
## Windows Z3) and decided on 5.1, each re-encoded so both decide.
##
## (a) `dropImpliedByteDomains` also drops the byte-domain membership of a
## table's key cell `select(keys, i)`, and of a term a root disjunction
## equates, in every arm, to byte strings (`k == "a" or k == "b"`). Z3 4.13.4
## answered `unknown` to `k in (\x00..\xff)* and (k == "a" or k == "b") and
## len(k) > 4096` (the question whether a table key can pass the 4096 cap)
## after 20 s. The verdicts themselves are pinned in
## tsymex_0016_prc42h_orddollar (d4d).
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/runtime
import z3

suite "WIN-F3b: walker version":
  test "floor":
    check parseInt(symexWalkerVersion) >= 1005
    check parseInt(symexWalkerVersion) >= 1023   # (b) the fmod residue path

proc byteDomain(x: Z3String): Z3Bool =
  let ctx = x.ctx
  matches(x, star(range(mkString(ctx, "\x00"), mkString(ctx, "\xff"))))

proc keeps(kept: openArray[Z3Bool]; b: Z3Bool): bool =
  for k in kept:
    if astId(k.ctx, k.raw) == astId(b.ctx, b.raw): return true

suite "WIN-F3b (a): a byte-domain membership implied by a disjunction":
  test "a key cell held to two byte literals loses its membership":
    let ctx = newContext()
    let keys = mkArrayVar[Z3Int, Z3String](ctx, "keys")
    let k = keys[mkInt(ctx, 0)]
    let roots = @[byteDomain(k), (k == mkString(ctx, "a")) or
                                 (k == mkString(ctx, "b"))]
    let kept = dropImpliedByteDomains(ctx, roots)
    check kept.len == 1
    check not kept.keeps(byteDomain(k))
  test "a variable held to two byte literals loses its membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or
                                 (x == mkString(ctx, "b"))]
    check dropImpliedByteDomains(ctx, roots).len == 1
  test "an arm that is not an equation keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let p = mkBoolVar(ctx, "p")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or p]
    check dropImpliedByteDomains(ctx, roots).len == 2
  test "an arm over another term keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let y = mkStringVar(ctx, "y")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or (y == mkString(ctx, "b"))]
    check dropImpliedByteDomains(ctx, roots).len == 2
  test "an arm over an unconstrained string keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let z = mkStringVar(ctx, "z")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or (x == z)]
    check dropImpliedByteDomains(ctx, roots).len == 2

suite "WIN-F3b (a): a byte-domain membership implied by a set literal":
  test "a key cell in a literal set of byte strings loses its membership":
    let ctx = newContext()
    let keys = mkArrayVar[Z3Int, Z3String](ctx, "keys")
    let k = keys[mkInt(ctx, 0)]
    let lit = store(store(mkConstArray[Z3String, Z3Bool](ctx, mkBool(ctx, false)),
                          mkString(ctx, "b"), mkBool(ctx, true)),
                    mkString(ctx, "a"), mkBool(ctx, true))
    let roots = @[byteDomain(k), lit[k]]
    check dropImpliedByteDomains(ctx, roots).len == 1
  test "a repeated membership is dropped with its copy":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let roots = @[byteDomain(x), (x == mkString(ctx, "a")) or
                                 (x == mkString(ctx, "b")), byteDomain(x)]
    check dropImpliedByteDomains(ctx, roots).len == 1
  test "a set that also holds a false member keeps the membership":
    let ctx = newContext()
    let x = mkStringVar(ctx, "x")
    let lit = store(store(mkConstArray[Z3String, Z3Bool](ctx, mkBool(ctx, false)),
                          mkString(ctx, "b"), mkBool(ctx, false)),
                    mkString(ctx, "a"), mkBool(ctx, true))
    let roots = @[byteDomain(x), lit[x]]
    check dropImpliedByteDomains(ctx, roots).len == 2
  test "a lookup in a table of byte strings loses its membership":
    let ctx = newContext()
    let k = mkStringVar(ctx, "k")
    let tab = store(store(mkConstArray[Z3String, Z3String](ctx, mkString(ctx, "")),
                          mkString(ctx, "b"), mkString(ctx, "x")),
                    mkString(ctx, "a"), mkString(ctx, "y"))
    let roots = @[byteDomain(tab[k])]
    check dropImpliedByteDomains(ctx, roots).len == 0
  test "a lookup in a table holding a free string keeps the membership":
    let ctx = newContext()
    let k = mkStringVar(ctx, "k")
    let z = mkStringVar(ctx, "z")
    let tab = store(mkConstArray[Z3String, Z3String](ctx, mkString(ctx, "")),
                    mkString(ctx, "a"), z)
    let roots = @[byteDomain(tab[k])]
    check dropImpliedByteDomains(ctx, roots).len == 1

# ---- (b) a ground fmod divisor: the residue path ---------------------------
## `fmodBits` with a ground divisor (`my = odd * 2^tz`, `7.0 = 7 * 2^50`)
## computes the remainder for an exponent gap at or above the divisor's
## trailing zeros as a residue (`2^tz * ((mx mod odd) * (2^(d - tz) mod odd)
## mod odd)`, the power a ground residue selected by `(d - tz) mod n`, `n`
## the order of 2 modulo `odd`) and runs the restoring steps only below it;
## an order of `2^E - 1` or more keeps the restoring circuit.
## `x > 1e20 and x mod 7.0 == 1.0` was `unknown` at the 60 s clock on Z3 4.13.4 with all 2047 steps live
## (`tsymex_0016_prc41_libm_sym` modFree). The model is exact IEEE `fmod`:
## differential against the native `mod` over sampled doubles and singles,
## the divisors chosen to take the residue path and the restoring path
## below it (orders 1 to 110: `7.0` 3, `61.0` 60, `0.1` 108, `3e-320` 110,
## `1.7976931348623157e308` 53), and the restoring circuit alone (`1e22`,
## whose odd part `5^22` has order `4 * 5^21`).
import std/math
import nelli/smt/runtime_floats
import nelli/smt/z3check

proc bits64(v: float64): uint64 = cast[uint64](v)
proc bits32(v: float32): uint64 = uint64(cast[uint32](v))

proc modelBits[E, S: static int](ctx: Z3Context; x, y: Z3Fp[E, S]): uint64 =
  let b = simplify(toIeeeBv(fmodBits(x, y)))
  parseBiggestUInt(getNumeralString(b))

var lcg = 0x9E3779B97F4A7C15'u64
proc nextBits(): uint64 =
  lcg = lcg * 6364136223846793005'u64 + 1442695040888963407'u64
  lcg xor (lcg shr 29)

proc sampleX64(): seq[float64] =
  result = @[0.0, -0.0, 1.0, -1.0, 6.0, 7.0, 8.0, 1e20, 1.5e20, -1e22,
             9007199254740993.0, 4503599627370496.0, 1.7976931348623157e308,
             5e-324, 2.2250738585072014e-308, 123456.789, Inf, -Inf, NaN]
  while result.len < 60:
    let b = nextBits()
    let v = cast[float64](b)
    if v == v and abs(v) != Inf: result.add v

proc sampleY64(): seq[float64] =
  result = @[7.0, -7.0, 3.0, 5.0, 2.5, 0.75, 1.0, 2.0, 0.5, 6.0, 96.0,
             1e22, 5e-324, 3e-320, 7.0 * pow(2.0, -1060.0), 1.7976931348623157e308,
             31.0, 33.0 * pow(2.0, 300.0), 127.0 * pow(2.0, -40.0),
             61.0, 0.1]
  for odd in [9.0, 11.0, 13.0, 23.0, 47.0, 255.0]:
    let e = int(nextBits() mod 200) - 100
    result.add odd * pow(2.0, float(e))

suite "WIN-F3b (b): fmod by a ground divisor is native fmod":
  test "float64, sampled":
    let ctx = newContext()
    withContext ctx:
      var n, bad = 0
      for y in sampleY64():
        for x in sampleX64():
          let fx = mkFp[11, 53](ctx, x)
          let fy = mkFp[11, 53](ctx, y)
          inc n
          if (x mod y) != (x mod y):
            if foldedBoolValue(isNaN(fmodBits(fx, fy))) != Z3_L_TRUE: inc bad
            continue
          let want = bits64(x mod y)
          let got = modelBits(ctx, fx, fy)
          if got != want:
            inc bad
            checkpoint $x & " mod " & $y & ": native " & $want & ", model " & $got
      echo "float64 pairs: ", n
      check bad == 0
  test "float32, sampled":
    let ctx = newContext()
    withContext ctx:
      var n, bad = 0
      var xs = @[0'f32, -0'f32, 1'f32, 7'f32, 1e20'f32, -3.4028235e38'f32,
                 1e-45'f32, 16777217'f32, 12.375'f32]
      while xs.len < 40:
        let v = cast[float32](uint32(nextBits() and 0xffff_ffff'u64))
        if v == v and abs(v) != Inf: xs.add v
      let ys = @[7'f32, -7'f32, 3'f32, 2.5'f32, 1'f32, 0.75'f32, 1e-45'f32,
                 3.4028235e38'f32, 31'f32 * 1024'f32, 0.1'f32, 61'f32]
      for y in ys:
        for x in xs:
          let want = bits32(x mod y)
          let got = modelBits(ctx, mkFp[8, 24](ctx, x), mkFp[8, 24](ctx, y))
          inc n
          if got != want:
            inc bad
            checkpoint $x & " mod " & $y & ": native " & $want & ", model " & $got
      echo "float32 pairs: ", n
      check bad == 0
