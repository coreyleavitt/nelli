## RFC-0016 INT-124b. Ground integer and bit-vector terms fold where they are
## built (`nelli/smt/groundfold`, wired into the walker's operators).
##
## Part 1 is the pure folder: width-correct wraparound, signed against
## unsigned, shifts of a width or more, and division and remainder (SMT-LIB 2.6,
## the zero divisor and the most negative value over -1 included).
## Part 2 is the term layer. Part 3 is the walker's operators: a counter
## `0 + 1 + 1` is the numeral 2, not `(bvadd (bvadd 0 1) 1)`.

import std/[unittest, options]
import z3
import nelli/smt/groundfold
import nelli/smt/types
import nelli/smt/symval
import nelli/smt/lower_expr
import nelli/smt/heap_model
import nelli/smt/walk_path

suite "INT-124b: the pure folder":
  test "wraparound at each width":
    check (gu(8, 255) + gu(8, 1)).v == 0
    check (gu(8, 0) - gu(8, 1)).v == 255
    check (gu(16, 0xFFFF) * gu(16, 0xFFFF)).v == 1
    check (gu(32, 0xFFFFFFFF'u64) + gu(32, 2)).v == 1
    check (gu(64, high(uint64)) + gu(64, 1)).v == 0
    check (gu(64, 0) - gu(64, 1)).v == high(uint64)
    check (gu(64, 1'u64 shl 63) * gu(64, 2)).v == 0

  test "signed view":
    check gsigned(gu(8, 255)) == -1
    check gsigned(gu(8, 128)) == -128
    check gsigned(gu(8, 127)) == 127
    check gsigned(gu(64, 1'u64 shl 63)) == low(int64)

  test "shifts of the width or more":
    check (gu(8, 1) shl gu(8, 7)).v == 128
    check (gu(8, 1) shl gu(8, 8)).v == 0
    check (gu(8, 3) shl gu(8, 200)).v == 0
    check (gu(64, 1) shl gu(64, 64)).v == 0
    check lshr(gu(8, 128), gu(8, 8)).v == 0
    check ashr(gu(8, 128), gu(8, 1)).v == 0xC0
    check ashr(gu(8, 128), gu(8, 9)).v == 0xFF
    check ashr(gu(8, 64), gu(8, 9)).v == 0

  test "unsigned division and remainder, zero divisor per SMT-LIB":
    check bvudiv(gu(8, 200), gu(8, 7)).v == 28
    check bvurem(gu(8, 200), gu(8, 7)).v == 4
    check bvudiv(gu(8, 5), gu(8, 0)).v == 255
    check bvurem(gu(8, 5), gu(8, 0)).v == 5

  test "signed division truncates; remainder takes the dividend's sign":
    check gsigned(bvsdiv(gu(8, cast[uint64](-7'i64)), gu(8, 2))) == -3
    check gsigned(bvsrem(gu(8, cast[uint64](-7'i64)), gu(8, 2))) == -1
    check gsigned(bvsdiv(gu(8, 7), gu(8, cast[uint64](-2'i64)))) == -3
    check gsigned(bvsrem(gu(8, 7), gu(8, cast[uint64](-2'i64)))) == 1
    # the most negative value over -1 wraps to itself, remainder 0
    check bvsdiv(gu(8, 128), gu(8, 255)).v == 128
    check bvsrem(gu(8, 128), gu(8, 255)).v == 0
    check bvsdiv(gu(64, 1'u64 shl 63), gu(64, high(uint64))).v == 1'u64 shl 63
    # zero divisor (SMT-LIB 2.6)
    check bvsdiv(gu(8, 5), gu(8, 0)).v == 255
    check bvsdiv(gu(8, cast[uint64](-5'i64)), gu(8, 0)).v == 1
    check gsigned(bvsrem(gu(8, cast[uint64](-5'i64)), gu(8, 0))) == -5

  test "comparisons read the right view":
    check bvult(gu(8, 1), gu(8, 255))
    check bvslt(gu(8, 255), gu(8, 1))
    check not bvslt(gu(8, 1), gu(8, 255))
    check bvsge(gu(8, 127), gu(8, 128))
    check bvuge(gu(8, 128), gu(8, 127))

  test "integer fold declines past int64":
    check checkedIntBin('+', high(int64), 1).isNone
    check checkedIntBin('-', low(int64), 1).isNone
    check checkedIntBin('*', low(int64), -1).isNone
    check checkedIntBin('*', 1'i64 shl 32, 1'i64 shl 32).isNone
    check checkedIntBin('+', 2, 3).get == 5
    check checkedIntBin('-', 2, 3).get == -1
    check checkedIntBin('*', -4, 5).get == -20

suite "INT-124b: the term layer":
  test "numerals fold, symbols do not":
    let ctx = newContext()
    setCurrentContext(ctx)
    let a = mkBitVec[8](ctx, 250'u64)
    let b = mkBitVec[8](ctx, 10'u64)
    let s = foldBvBin(`+`, a, b)
    check isNumeralAst(ctx, s.raw)
    check getNumeralString(s) == "4"
    let x = mkBitVecVar[8]("x")
    check not isNumeralAst(ctx, foldBvBin(`+`, a, x).raw)

  test "division by a zero numeral is built, not folded":
    let ctx = newContext()
    setCurrentContext(ctx)
    let a = mkBitVec[8](ctx, 5'u64)
    let z = mkBitVec[8](ctx, 0'u64)
    check not isNumeralAst(ctx, foldBvDiv(false, bvsdiv, bvudiv, a, z).raw)
    let d = mkBitVec[8](ctx, 2'u64)
    check getNumeralString(foldBvDiv(false, bvsdiv, bvudiv, a, d)) == "2"

  test "an Int numeral pair folds; an overflow is built":
    let ctx = newContext()
    setCurrentContext(ctx)
    let r = foldIntBin('+', intNumeralTerm(ctx, 2), intNumeralTerm(ctx, -5))
    check isNumeralAst(ctx, r.raw)
    check intNumeral(r).get == -3
    let big = intNumeralTerm(ctx, high(int64))
    check not isNumeralAst(ctx, foldIntBin('+', big, intNumeralTerm(ctx, 1)).raw)

suite "INT-124b: the walker's operators":
  test "a ground counter is a numeral":
    let ctx = newContext()
    setCurrentContext(ctx)
    let ty = IRType(kind: itInt, width: 64, signed: true)
    let c0 = bvConst(ty, 0)
    let c1 = bvConst(ty, 1)
    let two = binBV(binBV(c0, c1, `+`), c1, `+`)
    check isNumeralAst(ctx, two.bv64.raw)
    check getNumeralString(two.bv64) == "2"

  test "a wrapping ground sum is the wrapped numeral":
    let ctx = newContext()
    setCurrentContext(ctx)
    let ty = IRType(kind: itInt, width: 8, signed: false)
    let r = binBV(bvConst(ty, 250), bvConst(ty, 10), `+`)
    check getNumeralString(r.bv8) == "4"

  test "a ground comparison is a literal, a ground ite its arm":
    let ctx = newContext()
    setCurrentContext(ctx)
    let ty = IRType(kind: itInt, width: 64, signed: true)
    let lt = cmpBV(bvConst(ty, -1), bvConst(ty, 1), bvslt, bvult)
    check boolLiteral(lt.bo) == some(true)
    let pick = iteSV(lt.bo, bvConst(ty, 7), bvConst(ty, 9))
    check getNumeralString(pick.bv64) == "7"

suite "INT-124b: the fold is what Z3 computes":
  ## Each operation over edge values, folded here and simplified by Z3 over
  ## the unfolded term, must give the same numeral.
  proc zval[W: static int](t: Z3BitVec[W]): string =
    let s = simplify(t)
    doAssert isNumeralAst(s.ctx, s.raw)
    getNumeralString(s)

  proc edge[W: static int](): seq[uint64] =
    let m = gmask(W)
    @[0'u64, 1, 2, 3, 7, m, m - 1, (m shr 1), (m shr 1) + 1, (m shr 1) + 2]

  proc checkWidth[W: static int]() =
    let ctx = currentContext()
    for xa in edge[W]():
      for ya in edge[W]():
        let x = mkBitVec[W](ctx, xa)
        let y = mkBitVec[W](ctx, ya)
        check getNumeralString(foldBvBin(`+`, x, y)) == zval(x + y)
        check getNumeralString(foldBvBin(`-`, x, y)) == zval(x - y)
        check getNumeralString(foldBvBin(`*`, x, y)) == zval(x * y)
        check getNumeralString(foldBvBin(`and`, x, y)) == zval(x and y)
        check getNumeralString(foldBvBin(`or`, x, y)) == zval(x or y)
        check getNumeralString(foldBvBin(`xor`, x, y)) == zval(x xor y)
        check getNumeralString(foldBvBin(`shl`, x, y)) == zval(x shl y)
        if ya != 0:
          check getNumeralString(foldBvDiv(false, bvsdiv, bvudiv, x, y)) ==
            zval(bvudiv(x, y))
          check getNumeralString(foldBvDiv(false, bvsrem, bvurem, x, y)) ==
            zval(bvurem(x, y))
          check getNumeralString(foldBvDiv(true, bvsdiv, bvudiv, x, y)) ==
            zval(bvsdiv(x, y))
          check getNumeralString(foldBvDiv(true, bvsrem, bvurem, x, y)) ==
            zval(bvsrem(x, y))
        for signed in [false, true]:
          let f = foldBvCmp(signed, bvslt, bvult, x, y)
          let z = simplify(if signed: bvslt(x, y) else: bvult(x, y))
          check boolLiteral(f) == boolLiteral(z)
          let g = foldBvCmp(signed, bvsge, bvuge, x, y)
          let zg = simplify(if signed: bvsge(x, y) else: bvuge(x, y))
          check boolLiteral(g) == boolLiteral(zg)

  test "widths 8, 16, 32, 64":
    let ctx = newContext()
    setCurrentContext(ctx)
    checkWidth[8]()
    checkWidth[16]()
    checkWidth[32]()
    checkWidth[64]()
