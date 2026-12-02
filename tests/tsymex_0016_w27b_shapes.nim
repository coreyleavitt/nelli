## RFC-0016 W-27b: the three SUT shapes W-27 turned from a failed build into a
## named decline are modelled exactly.
## (1) An unsigned operator borrowed through `{.borrow.}` (`+%`, `-%`, `*%`,
## `/%`, `%%`, `<%`, `<=%`) on a `distinct` of a signed int is system's
## operator on the base: each operand reinterpreted as unsigned at the base's
## width, the operation, the result reinterpreted back at the base's
## signedness and re-boxed (arithmetic) or the bool (comparison). It wraps, it
## never raises `OverflowDefect`; `/%` and `%%` by zero divide unsigned, which
## Nim does not check: undefined behaviour (SIGFPE natively), the path halts
## naming `ubUnsignedDivZero` (RFC-0016 W1-d1b), as the unborrowed `/%`.
## (2) A prefix `..b` value is system's `HSlice[int, T](a: 0, b: b)`, the
## infix `0 .. b`: held in a `let`, read by field, or a slice index (`.. ^k`
## too); an index that is an `HSlice[int, int]` value held in a `let` is the
## slice of its two fields.
## (3) A variant object whose discriminator is a `char` (or an unsigned int)
## has 8-bit tags like any ordinal discriminator: `of 'a':` is ordinal 97. An
## unranged 8- or 16-bit discriminator with an `else:` arm admits its whole
## window (it admitted only the `of` literals: a false `sxUnsat` on an
## else-covered value of a `uint8` discriminator labelled `of 1:`, which
## classified before W-27 too), and arithmetic on such a discriminator wraps
## at its width (it was an unbounded integer: `r.k + 1 == 0` was a false
## `sxUnsat` at `r.k == 255`).
## Every verdict is pinned against the compiled run (`pinFind`), each sat with
## a refuting twin, on c and cpp.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-27b: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 711

# ---- (1) a borrowed unsigned operator ----------------------------------------

type
  Meters = distinct int
  M32 = distinct int32
  M8 = distinct int8
proc `==`(a, b: Meters): bool {.borrow.}
proc `<`(a, b: Meters): bool {.borrow.}
proc `+%`(a, b: Meters): Meters {.borrow.}
proc `-%`(a, b: Meters): Meters {.borrow.}
proc `*%`(a, b: Meters): Meters {.borrow.}
proc `/%`(a, b: Meters): Meters {.borrow.}
proc `%%`(a, b: Meters): Meters {.borrow.}
proc `<%`(a, b: Meters): bool {.borrow.}
proc `<=%`(a, b: Meters): bool {.borrow.}
proc `==`(a, b: M32): bool {.borrow.}
proc `+%`(a, b: M32): M32 {.borrow.}
proc `<%`(a, b: M32): bool {.borrow.}
proc `==`(a, b: M8): bool {.borrow.}
proc `*%`(a, b: M8): M8 {.borrow.}

proc ua1(k: int) =
  if Meters(k) +% Meters(2) == Meters(5): symexTarget("hit")
proc ua1d(k: int) =
  if Meters(k) +% Meters(1) == Meters(k): symexTarget("hit")
# wraps, no OverflowDefect: high(int) +% 1 is low(int)
proc ua2(k: int) =
  if k == high(int) and Meters(k) +% Meters(1) == Meters(low(int)):
    symexTarget("hit")
proc ua2d(k: int) =
  if Meters(k) +% Meters(1) == Meters(low(int)) and k != high(int):
    symexTarget("hit")
# the re-boxed result is the signed base again (the borrowed `<` reads it)
proc ua3(k: int) =
  let m = Meters(k) +% Meters(1)
  if m < Meters(0) and k > 0: symexTarget("hit")
proc ua3d(k: int) =
  let m = Meters(k) +% Meters(1)
  if m < Meters(0) and k >= 0 and k < high(int): symexTarget("hit")
# two symbolic operands
proc ua4(a, b: int) =
  if a == 1 and Meters(a) +% Meters(b) == Meters(0): symexTarget("hit")
proc ua4d(a, b: int) =
  if a == 1 and b != -1 and Meters(a) +% Meters(b) == Meters(0):
    symexTarget("hit")
proc us1(k: int) =
  if Meters(k) -% Meters(1) == Meters(high(int)): symexTarget("hit")
proc us1d(k: int) =
  if Meters(k) -% Meters(1) == Meters(high(int)) and k != low(int):
    symexTarget("hit")
# low(int) *% 2 wraps to 0
proc um1(k: int) =
  if k != 0 and Meters(k) *% Meters(2) == Meters(0): symexTarget("hit")
proc um1d(k: int) =
  if k != 0 and k != low(int) and Meters(k) *% Meters(2) == Meters(0):
    symexTarget("hit")
# unsigned division: (2^64 - 2) div 2 is high(int), not -1
proc ud1(k: int) =
  if k == -2 and Meters(k) /% Meters(2) == Meters(high(int)): symexTarget("hit")
proc ud1d(k: int) =
  if k == -2 and Meters(k) /% Meters(2) == Meters(-1): symexTarget("hit")
proc ud2(k: int) =
  try:
    let q = Meters(k) /% Meters(0)
    if q == Meters(7): symexTarget("never")
  except DivByZeroDefect:
    symexTarget("hit")
proc ud2d(k: int) =
  if k != 0:
    try:
      let q = Meters(k) /% Meters(k)
      if q == Meters(7): symexTarget("never")
    except DivByZeroDefect:
      symexTarget("hit")
# unsigned remainder: (2^64 - 1) mod 10 is 5, not -1
proc uo1(k: int) =
  if k == -1 and Meters(k) %% Meters(10) == Meters(5): symexTarget("hit")
proc uo1d(k: int) =
  if k == -1 and Meters(k) %% Meters(10) == Meters(-1): symexTarget("hit")
proc ul1(k: int) =
  if k < 0 and Meters(2) <% Meters(k): symexTarget("hit")
proc ul1d(k: int) =
  if k < 0 and Meters(k) <% Meters(2): symexTarget("hit")
proc ule1(k: int) =
  if Meters(-1) <=% Meters(k): symexTarget("hit")
proc ule1d(k: int) =
  if k != 0 and Meters(k) <=% Meters(0): symexTarget("hit")
# the base's own width: int32 wraps at 2^31, int8 at 2^7
proc w32a(k: int32) =
  if k == high(int32) and M32(k) +% M32(1) == M32(low(int32)):
    symexTarget("hit")
proc w32ad(k: int32) =
  if M32(k) +% M32(1) == M32(k): symexTarget("hit")
proc w32l(k: int32) =
  if k < 0 and M32(2) <% M32(k): symexTarget("hit")
proc w32ld(k: int32) =
  if k < 0 and M32(k) <% M32(2): symexTarget("hit")
proc w8m(k: int8) =
  if k != 0 and M8(k) *% M8(2) == M8(0): symexTarget("hit")
proc w8md(k: int8) =
  if k != 0 and k != low(int8) and M8(k) *% M8(2) == M8(0):
    symexTarget("hit")

suite "W-27b: a borrowed unsigned operator is the base's, unsigned":
  test "`+%`: exact, wrapping, re-boxed signed":
    check pinFind(ua1, tLabel("hit")).status == sxSat
    check pinFind(ua1d, tLabel("hit")).status == sxUnsat
    check pinFind(ua2, tLabel("hit")).status == sxSat
    check pinFind(ua2d, tLabel("hit")).status == sxUnsat
    check pinFind(ua3, tLabel("hit")).status == sxSat
    check pinFind(ua3d, tLabel("hit")).status == sxUnsat
    check pinFind(ua4, tLabel("hit")).status == sxSat
    check pinFind(ua4d, tLabel("hit")).status == sxUnsat
  test "`-%` and `*%`":
    check pinFind(us1, tLabel("hit")).status == sxSat
    check pinFind(us1d, tLabel("hit")).status == sxUnsat
    check pinFind(um1, tLabel("hit")).status == sxSat
    check pinFind(um1d, tLabel("hit")).status == sxUnsat
  test "`/%` and `%%` are unsigned; `/%` by zero halts (ubUnsignedDivZero)":
    check pinFind(ud1, tLabel("hit")).status == sxSat
    check pinFind(ud1d, tLabel("hit")).status == sxUnsat
    # `symexFind`: natively the zero divisor is SIGFPE, nothing to replay
    let z = symexFind(ud2, tLabel("hit"))
    checkpoint show(z.errors)
    check z.status == sxUnknown and not z.trusted
    check z.errors.named(ubUnsignedDivZero)
    check pinFind(ud2d, tLabel("hit")).status == sxUnsat
    check pinFind(uo1, tLabel("hit")).status == sxSat
    check pinFind(uo1d, tLabel("hit")).status == sxUnsat
  test "`<%` and `<=%` compare unsigned":
    check pinFind(ul1, tLabel("hit")).status == sxSat
    check pinFind(ul1d, tLabel("hit")).status == sxUnsat
    check pinFind(ule1, tLabel("hit")).status == sxSat
    check pinFind(ule1d, tLabel("hit")).status == sxUnsat
  test "at the base's width: distinct int32 and int8":
    check pinFind(w32a, tLabel("hit")).status == sxSat
    check pinFind(w32ad, tLabel("hit")).status == sxUnsat
    check pinFind(w32l, tLabel("hit")).status == sxSat
    check pinFind(w32ld, tLabel("hit")).status == sxUnsat
    check pinFind(w8m, tLabel("hit")).status == sxSat
    check pinFind(w8md, tLabel("hit")).status == sxUnsat

# ---- (2) a prefix `..` value -------------------------------------------------

{.push warning[Deprecated]: off.}   # system's prefix `..` is deprecated
proc ps1(k: int) =
  let r = ..k
  if r.a == 0 and r.b == 3: symexTarget("hit")
proc ps1d(k: int) =
  let r = ..k
  if r.a != 0 or r.b != k: symexTarget("hit")
proc ps2(k: int) =
  let s = @[1, 2, 3, 4]
  let r = ..1
  if s[r].len == 2 and k == 1: symexTarget("hit")
proc ps2d(k: int) =
  let s = @[1, 2, 3, 4]
  let r = ..1
  if s[r].len != 2 and k == 1: symexTarget("hit")
proc ps3(k: int) =
  let s = @[1, 2, 3, 4]
  if k >= 0 and k <= 3 and s[..k].len == 3: symexTarget("hit")
proc ps3d(k: int) =
  let s = @[1, 2, 3, 4]
  if k >= 0 and k <= 3 and s[..k].len == 5: symexTarget("hit")
proc ps4(k: int) =
  let t = "abcd"
  if k >= 0 and k <= 3 and t[..k] == "abc": symexTarget("hit")
proc ps4d(k: int) =
  let t = "abcd"
  if k >= 0 and k <= 3 and t[..k] == "bc": symexTarget("hit")
# a prefix `.. ^k`: `0 .. len - k`
proc ps5(k: int) =
  let s = @[1, 2, 3, 4]
  if s[.. ^2].len == 3 and s[.. ^2][2] == 3 and k == 1: symexTarget("hit")
proc ps5d(k: int) =
  let s = @[1, 2, 3, 4]
  if s[.. ^2].len != 3 and k == 1: symexTarget("hit")
proc ps6(k: int) =
  let t = "abcd"
  if t[.. ^2] == "abc" and k == 1: symexTarget("hit")
proc ps6d(k: int) =
  let t = "abcd"
  if t[.. ^2] == "ab" and k == 1: symexTarget("hit")
# W-27c: an HSlice VALUE whose bound is a `BackwardsIndex` declines by name
proc pd1(k: int) =
  let s = @[1, 2, 3, 4]
  let r = .. ^2
  if s[r].len == 3 and k == 1: symexTarget("hit")
proc pd2(k: int) =
  let s = @[1, 2, 3, 4]
  let r = 1 .. ^2
  if s[r].len == 2 and k == 1: symexTarget("hit")
{.pop.}

suite "W-27b: a prefix `..b` is `0 .. b`":
  test "held in a let, read by field":
    check pinFind(ps1, tLabel("hit")).status == sxSat
    check pinFind(ps1d, tLabel("hit")).status == sxUnsat
  test "held in a let, a slice index":
    check pinFind(ps2, tLabel("hit")).status == sxSat
    check pinFind(ps2d, tLabel("hit")).status == sxUnsat
  test "a slice index of a seq and a string":
    check pinFind(ps3, tLabel("hit")).status == sxSat
    check pinFind(ps3d, tLabel("hit")).status == sxUnsat
    check pinFind(ps4, tLabel("hit")).status == sxSat
    check pinFind(ps4d, tLabel("hit")).status == sxUnsat
  test "W-27c: an HSlice value with a `BackwardsIndex` bound declines by name":
    let a = symexFind(pd1, tLabel("hit"))
    checkpoint show(a.errors)
    check a.status == sxUnknown and not a.trusted
    check a.errors.named(feUnsupportedOp)        # the `..` value
    check a.errors.named(feUnsupportedExprKind)  # the index `s[r]`
    let b = symexFind(pd2, tLabel("hit"))
    checkpoint show(b.errors)
    check b.status == sxUnknown and not b.trusted
    check b.errors.named(feUnsupportedOp)
    check b.errors.named(feUnsupportedExprKind)
  test "a prefix `.. ^k` slice index of a seq and a string":
    check pinFind(ps5, tLabel("hit")).status == sxSat
    check pinFind(ps5d, tLabel("hit")).status == sxUnsat
    check pinFind(ps6, tLabel("hit")).status == sxSat
    check pinFind(ps6d, tLabel("hit")).status == sxUnsat

# ---- (3) a char- or unsigned-discriminated variant -----------------------------

type
  CharVar = object
    case k: char
    of 'a': x: int
    of 'b' .. 'z': y: bool
    else: z: int
  U8Var = object
    case k: uint8
    of 1'u8: x: int
    of 2'u8 .. 9'u8: y: bool
    else: discard
  CharMV = object   # two `case` sections: a multi-axis variant
    case k: char
    of 'a': x: int
    else: discard
    case j: bool
    of true: t: int
    of false: f: int
  U8Plain = object
    case k: uint8
    of 1: x: int
    of 2, 3: y: bool
    else: z: int

proc cv1(r: CharVar) =
  if r.k == 'c' and r.y: symexTarget("hit")
proc cv1d(r: CharVar) =
  if r.k == 'c' and r.k != 'c': symexTarget("hit")
# an else-covered tag: the witness is built on the else arm
proc cv2(r: CharVar) =
  if r.k == '0' and r.z == 7: symexTarget("hit")
proc cv2d(r: CharVar) =
  if r.k >= 'a' and r.k <= 'z' and r.k != 'a' and r.k notin {'b' .. 'z'}:
    symexTarget("hit")
proc cv3(r: CharVar) =
  case r.k
  of 'a':
    if r.x == 3: symexTarget("hit")
  of 'b' .. 'z': discard
  else: discard
proc cv3d(r: CharVar) =
  case r.k
  of 'a':
    if r.x == 3 and r.k == 'b': symexTarget("hit")
  of 'b' .. 'z': discard
  else: discard
# reading an arm field off its arm raises FieldDefect
proc cv4(r: CharVar) =
  if r.k == '!' and r.y: symexTarget("hit")
# a constructor in the body
proc cv5(c: char; b: bool) =
  let v = CharVar(k: 'm', y: b)
  if v.k == c and v.y: symexTarget("hit")
proc cv5d(c: char; b: bool) =
  let v = CharVar(k: 'm', y: b)
  if v.k == c and c == 'a': symexTarget("hit")
proc uv1(r: U8Var) =
  if r.k == 5 and r.y: symexTarget("hit")
proc uv1d(r: U8Var) =
  if r.k == 1 and r.x == 2 and r.k > 1: symexTarget("hit")
proc uv2(r: U8Var) =
  if r.k == 1 and r.x == -4: symexTarget("hit")
proc mv1(r: CharMV) =
  if r.k == 'q' and r.j and r.t == 4: symexTarget("hit")
proc mv1d(r: CharMV) =
  if r.k == 'a' and r.x == 1 and not r.j and r.t == 4: symexTarget("hit")
proc mv3d(r: CharMV) =
  if r.k != 'a' and r.j and r.t == 4 and ord(r.k) == 97: symexTarget("hit")
proc mv2(r: CharMV) =
  if r.k == 'a' and r.x == 6 and not r.j and r.f == 2: symexTarget("hit")
proc iv1(r: U8Plain) =
  if r.k == 200 and r.z == 7: symexTarget("hit")
proc iv1d(r: U8Plain) =
  if r.k > 3 and r.k < 200 and r.z == 7 and r.k + 1 == 0: symexTarget("hit")
# `uint8` arithmetic on the discriminator wraps: 255 + 1 is 0
proc iv3(r: U8Plain) =
  if r.k > 3 and r.z == 7 and r.k + 1 == 0: symexTarget("hit")
proc iv2(r: U8Plain) =
  if r.k == 3 and r.y: symexTarget("hit")

suite "W-27b: a char- or unsigned-discriminated variant has ordinal tags":
  test "a parameter, on an arm tag and on an else-covered tag":
    check pinFind(cv1, tLabel("hit")).status == sxSat
    check pinFind(cv1d, tLabel("hit")).status == sxUnsat
    check pinFind(cv2, tLabel("hit")).status == sxSat
    check pinFind(cv2d, tLabel("hit")).status == sxUnsat
  test "a case over the discriminator":
    check pinFind(cv3, tLabel("hit")).status == sxSat
    check pinFind(cv3d, tLabel("hit")).status == sxUnsat
  test "an arm field read off its arm raises":
    check pinFind(cv4, tLabel("hit")).status == sxRaised
  test "a constructor in the body":
    check pinFind(cv5, tLabel("hit")).status == sxSat
    check pinFind(cv5d, tLabel("hit")).status == sxUnsat
  test "a uint8 discriminator":
    check pinFind(uv1, tLabel("hit")).status == sxSat
    check pinFind(uv1d, tLabel("hit")).status == sxUnsat
    check pinFind(uv2, tLabel("hit")).status == sxSat
  test "a multi-axis variant with a char axis":
    check pinFind(mv1, tLabel("hit")).status == sxSat
    check pinFind(mv1d, tLabel("hit")).status == sxRaised
    check pinFind(mv3d, tLabel("hit")).status == sxUnsat
    check pinFind(mv2, tLabel("hit")).status == sxSat
  test "a uint8 discriminator with int labels: an else-covered value is reachable":
    check pinFind(iv1, tLabel("hit")).status == sxSat
    check pinFind(iv1d, tLabel("hit")).status == sxUnsat
    check pinFind(iv2, tLabel("hit")).status == sxSat
  test "arithmetic on a uint8 discriminator wraps at 8 bits":
    check pinFind(iv3, tLabel("hit")).status == sxSat

