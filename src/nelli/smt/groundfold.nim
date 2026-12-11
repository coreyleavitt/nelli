## RFC-0016 INT-124b. Ground folding of integer and bit-vector terms at
## construction.
##
## The walker builds a loop counter as `i + 1` over bit-vector numerals, and
## Z3 keeps `(bvadd 0 1)` as a term. Every later path fact over that counter
## carries the unfolded term (under `ite` and `ubv_to_int` as well), and each
## query's Nim-side preprocessing walks every term of every root, so a nested
## loop's queries grow with the unrolled depth. A term over numerals only has
## one value; this module computes it where the term would be built.
##
## Two layers. The first is pure: `GU`, a width-tagged unsigned value, with
## the SMT-LIB operators on it (width-correct wraparound; shifts of a width or
## more; signed and unsigned division and remainder; division by zero as
## SMT-LIB 2.6 defines it). The second reads a numeral off a Z3 term and
## builds the result numeral, folding only when every operand is a numeral;
## anything else (and a zero divisor) builds the term as before.

import std/[options, strutils]
import z3

type GU* = object
  ## A bit-vector value of width `w` (1 to 64), `v` kept below `2^w`.
  w*: int
  v*: uint64

proc gmask*(w: int): uint64 {.inline.} =
  if w >= 64: high(uint64) else: (1'u64 shl w) - 1

proc gu*(w: int; v: uint64): GU {.inline.} = GU(w: w, v: v and gmask(w))

proc gsigned*(a: GU): int64 =
  ## The two's-complement value of `a`.
  if a.w >= 64: cast[int64](a.v)
  elif (a.v and (1'u64 shl (a.w - 1))) != 0: cast[int64](a.v or not gmask(a.w))
  else: cast[int64](a.v)

proc `+`*(a, b: GU): GU {.inline.} = gu(a.w, a.v + b.v)
proc `-`*(a, b: GU): GU {.inline.} = gu(a.w, a.v - b.v)
proc `*`*(a, b: GU): GU {.inline.} = gu(a.w, a.v * b.v)
proc `and`*(a, b: GU): GU {.inline.} = gu(a.w, a.v and b.v)
proc `or`*(a, b: GU): GU {.inline.} = gu(a.w, a.v or b.v)
proc `xor`*(a, b: GU): GU {.inline.} = gu(a.w, a.v xor b.v)

proc `shl`*(a, b: GU): GU =
  ## `bvshl`: a shift by the width or more is 0.
  if b.v >= uint64(a.w): gu(a.w, 0) else: gu(a.w, a.v shl b.v)

proc lshr*(a, b: GU): GU =
  if b.v >= uint64(a.w): gu(a.w, 0) else: gu(a.w, a.v shr b.v)

proc ashr*(a, b: GU): GU =
  let s = gsigned(a)
  if b.v >= uint64(a.w): gu(a.w, (if s < 0: high(uint64) else: 0'u64))
  else: gu(a.w, cast[uint64](s shr int64(b.v)))

proc bvudiv*(a, b: GU): GU =
  ## SMT-LIB: a zero divisor gives all ones.
  if b.v == 0: gu(a.w, high(uint64)) else: gu(a.w, a.v div b.v)

proc bvurem*(a, b: GU): GU =
  ## SMT-LIB: a zero divisor gives the dividend.
  if b.v == 0: a else: gu(a.w, a.v mod b.v)

proc negGU(a: GU): GU {.inline.} = gu(a.w, 0'u64 - a.v)

proc bvsdiv*(a, b: GU): GU =
  ## SMT-LIB 2.6 (the unsigned quotient of the magnitudes, negated when the
  ## signs differ): the most negative value over -1 is itself, and a zero
  ## divisor gives 1 for a negative dividend, else all ones.
  let an = gsigned(a) < 0
  let bn = gsigned(b) < 0
  let ma = if an: negGU(a) else: a
  let mb = if bn: negGU(b) else: b
  let q = bvudiv(ma, mb)
  if an != bn: negGU(q) else: q

proc bvsrem*(a, b: GU): GU =
  ## SMT-LIB 2.6: the remainder of the magnitudes, with the dividend's sign
  ## (C's `%`, Nim's `mod`); a zero divisor gives the dividend.
  let an = gsigned(a) < 0
  let bn = gsigned(b) < 0
  let ma = if an: negGU(a) else: a
  let mb = if bn: negGU(b) else: b
  let r = bvurem(ma, mb)
  if an: negGU(r) else: r

proc bvult*(a, b: GU): bool {.inline.} = a.v < b.v
proc bvule*(a, b: GU): bool {.inline.} = a.v <= b.v
proc bvugt*(a, b: GU): bool {.inline.} = a.v > b.v
proc bvuge*(a, b: GU): bool {.inline.} = a.v >= b.v
proc bvslt*(a, b: GU): bool {.inline.} = gsigned(a) < gsigned(b)
proc bvsle*(a, b: GU): bool {.inline.} = gsigned(a) <= gsigned(b)
proc bvsgt*(a, b: GU): bool {.inline.} = gsigned(a) > gsigned(b)
proc bvsge*(a, b: GU): bool {.inline.} = gsigned(a) >= gsigned(b)

proc checkedIntBin*(op: char; a, b: int64): Option[int64] =
  ## `a op b` over the integers (`+`, `-`, `*`), none when the result does not
  ## fit an int64 (the term is then built as before).
  case op
  of '+':
    if (b > 0 and a > high(int64) - b) or (b < 0 and a < low(int64) - b):
      return none(int64)
    some(a + b)
  of '-':
    if (b < 0 and a > high(int64) + b) or (b > 0 and a < low(int64) + b):
      return none(int64)
    some(a - b)
  of '*':
    if a == 0 or b == 0: return some(0'i64)
    let over =
      if a > 0: (if b > 0: a > high(int64) div b else: b < low(int64) div a)
      else: (if b > 0: a < low(int64) div b else: a < high(int64) div b)
    if over: return none(int64)
    some(a * b)
  else: none(int64)

# ---- reading a numeral off a term -------------------------------------------

proc bvNumeral*[W: static int](x: Z3BitVec[W]): Option[GU] =
  ## The value of `x` when it is a numeral.
  if not isNumeralAst(x.ctx, x.raw): return none(GU)
  try:
    some(gu(W, parseBiggestUInt(getNumeralString(x))))
  except ValueError:
    none(GU)

proc intNumeral*(x: Z3Int): Option[int64] =
  ## The value of `x` when it is a numeral that fits an int64.
  if not isNumeralAst(x.ctx, x.raw): return none(int64)
  try:
    some(parseBiggestInt(getNumeralString(x)))
  except ValueError:
    none(int64)

proc boolLiteral*(b: Z3Bool): Option[bool] =
  ## `true` or `false` when `b` is that very literal (no simplification).
  let v = Z3_get_bool_value(b.ctx.raw, b.raw)
  if v == Z3_L_TRUE: some(true)
  elif v == Z3_L_FALSE: some(false)
  else: none(bool)

# ---- the folding builders ---------------------------------------------------

template foldBvBin*[W: static int](op: untyped; x, y: Z3BitVec[W]): Z3BitVec[W] =
  ## `op(x, y)` as a numeral when both are numerals; otherwise the term.
  block:
    let gx = bvNumeral(x)
    let gy = bvNumeral(y)
    if gx.isSome and gy.isSome:
      mkBitVec[W](x.ctx, op(gx.get, gy.get).v)
    else:
      op(x, y)

template foldBvDiv*[W: static int](signed: bool; sop, uop: untyped;
                                   x, y: Z3BitVec[W]): Z3BitVec[W] =
  ## Division or remainder. Folded when both are numerals and the divisor is
  ## not zero; a zero divisor builds the term.
  block:
    let gx = bvNumeral(x)
    let gy = bvNumeral(y)
    if gx.isSome and gy.isSome and gy.get.v != 0:
      mkBitVec[W](x.ctx, (if signed: sop(gx.get, gy.get)
                          else: uop(gx.get, gy.get)).v)
    elif signed: sop(x, y)
    else: uop(x, y)

template foldBvCmp*[W: static int](signed: bool; sop, uop: untyped;
                                   x, y: Z3BitVec[W]): Z3Bool =
  ## A signed or unsigned comparison, as `true` or `false` when both are
  ## numerals.
  block:
    let gx = bvNumeral(x)
    let gy = bvNumeral(y)
    if gx.isSome and gy.isSome:
      mkBool(x.ctx, (if signed: sop(gx.get, gy.get) else: uop(gx.get, gy.get)))
    elif signed: sop(x, y)
    else: uop(x, y)

proc foldBvEq*[W: static int](x, y: Z3BitVec[W]; negate: bool): Z3Bool =
  let gx = bvNumeral(x)
  let gy = bvNumeral(y)
  if gx.isSome and gy.isSome:
    mkBool(x.ctx, (gx.get.v == gy.get.v) != negate)
  elif negate: x != y
  else: x == y

proc intNumeralTerm*(ctx: Z3Context; n: int64): Z3Int =
  ## The Int numeral `n` (`mkInt` takes a 32-bit int).
  wrap[Z3Int](ctx, ctx.checkErr Z3_mk_numeral(ctx.raw, cstring($n),
    ctx.checkErr Z3_mk_int_sort(ctx.raw)))

proc foldIntBin*(op: char; x, y: Z3Int): Z3Int =
  ## `x op y` (`+`, `-`, `*`) as a numeral when both are numerals and the
  ## result fits an int64.
  let gx = intNumeral(x)
  let gy = intNumeral(y)
  if gx.isSome and gy.isSome:
    let r = checkedIntBin(op, gx.get, gy.get)
    if r.isSome:
      return intNumeralTerm(x.ctx, r.get)
  case op
  of '+': x + y
  of '-': x - y
  else: x * y

proc foldInt2Bv*(width: int; x: Z3Int): Option[uint64] =
  ## `int2bv` of an Int numeral: the value mod `2^width` (exact two's
  ## complement for a negative one), none when `x` is not a numeral that
  ## fits an int64.
  let v = intNumeral(x)
  if v.isNone: return none(uint64)
  some(cast[uint64](v.get) and gmask(width))

proc foldIte*[W: static int](cond: Z3Bool; t, e: Z3BitVec[W]): Z3BitVec[W] =
  ## `ite(cond, t, e)`, or the arm a literal `cond` picks.
  let c = boolLiteral(cond)
  if c.isSome: (if c.get: t else: e)
  else: ite(cond, t, e)

proc foldIte*(cond, t, e: Z3Bool): Z3Bool =
  let c = boolLiteral(cond)
  if c.isSome: (if c.get: t else: e)
  else: ite(cond, t, e)
