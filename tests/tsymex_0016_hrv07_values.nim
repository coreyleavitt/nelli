## RFC-0016 HRV-07: the value shapes the row harvested at walker 272 as
## `feUnsupportedOp` declines, re-verified at head (walker 605). Each exact
## shape is pinned `pinFind` (native replay on c and cpp), a reachable twin
## `sxSat` and a refuting twin `sxUnsat`; each shape that stays declined is
## pinned by its named kind (HRV-07b).
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import ./s8cu_helpers

type
  K = enum kA, kB, kC
  Big = enum b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29
  P = object
    a, b: int
  D1 = distinct int
  D2 = distinct D1
  HD = object
    d: D2
    n: int
  V = object
    case k: K
    of kA: x: int
    of kB: y: bool
    of kC: z: string
  VE = object
    ## an `else` arm covers `kB` and `kC`
    case k: K
    of kA: x: int
    else: z: int
  VBig = object
    case k: Big
    of b0: x: int
    else: z: int
  VBool = object
    case k: bool
    of true: x: int
    of false: y: int
  RV = ref object
    case k: K
    of kA: x: int
    of kB: y: bool
    of kC: z: int
  RF = ref object
    v: int
  HolderR = object
    r: RF
  MV = object
    case k: K
    of kA: a: int
    of kB: b: int
    of kC: discard
    case j: K
    of kA: c: int
    of kB: d: int
    of kC: discard
  MG = object
    ## two tags share an arm, so a reassign inside the group changes no field
    case k: K
    of kA, kB: a: int
    of kC: discard
    case j: K
    of kA, kB: c: int
    of kC: discard

proc `==`(a, b: D1): bool {.borrow.}
proc `==`(a, b: D2): bool {.borrow.}
proc `+`(a, b: D1): D1 {.borrow.}
proc `+`(a, b: D2): D2 {.borrow.}

# 1. a composite return through a raise fork or the implicit result
proc mkPRaise(n: int): P =
  if n < 0: raise newException(ValueError, "neg")
  P(a: n, b: n + 1)
proc mkPExpr(n: int): P =
  if n > 3: raise newException(ValueError, "big")
  else: P(a: 2, b: n)
proc mkPElse(n: int): P =
  if n > 3: P(a: 1, b: n)
  else: raise newException(ValueError, "small")
proc mkPImplicit(n: int): P =
  result.a = n
  result.b = n * 2
proc mkSExpr(n: int): seq[int] =
  if n > 3: raise newException(ValueError, "x")
  result = @[n]
proc c1(n: int) =
  try:
    if mkPRaise(n).b == 5: symexTarget("hit")
  except ValueError: discard
proc c1d(n: int) =
  try:
    if n > -100 and n < 100 and mkPRaise(n).b == 5 and n < 0: symexTarget("hit")
  except ValueError: discard
proc c2(n: int) =
  try:
    if mkPExpr(n).b == 2: symexTarget("hit")
  except ValueError: discard
proc c2d(n: int) =
  try:
    if mkPExpr(n).a == 3: symexTarget("hit")
  except ValueError: discard
proc c3(n: int) =
  try: discard mkPExpr(n)
  except ValueError: symexTarget("hit")
proc c3d(n: int) =
  try: discard mkPExpr(n)
  except ValueError:
    if n < 2: symexTarget("hit")
proc c4(n: int) =
  try:
    if mkPElse(n).b == 7: symexTarget("hit")
  except ValueError: discard
proc c4d(n: int) =
  try:
    if mkPElse(n).a == 2: symexTarget("hit")
  except ValueError: discard
proc c5(n: int) =
  let p = mkPImplicit(n)
  if p.b == 6 and p.a == 3: symexTarget("hit")
proc c5d(n: int) =
  if n > -100 and n < 100:
    let p = mkPImplicit(n)
    if p.b == 6 and p.a == 4: symexTarget("hit")
proc c6(n: int) =
  try:
    if mkSExpr(n)[0] == 2: symexTarget("hit")
  except ValueError: discard
proc c6d(n: int) =
  try:
    if mkSExpr(n)[0] == 2 and n == 3: symexTarget("hit")
  except ValueError: discard

# 2. an array of proc values
proc f0(x: int): int = x + 1
proc f1(x: int): int = x * 2
proc f2(x: int): int = x - 3
proc a1(n: int) =
  let fs = [f0, f1, f2]
  if fs[1](n) == 10: symexTarget("hit")
proc a1d(n: int) =
  let fs = [f0, f1, f2]
  if n == 3 and fs[1](n) == 10: symexTarget("hit")
proc a2(i, n: int) =
  let fs = [f0, f1, f2]
  let f = fs[(if i > 0: 1 else: 2)]
  if f(n) == 10: symexTarget("hit")
proc a3(i, n: int) =
  let fs = [f0, f1, f2]
  if i >= 0 and i < 3 and fs[i](n) == 10: symexTarget("hit")
proc a3d(i, n: int) =
  let fs = [f0, f1, f2]
  if i >= 0 and i < 3 and fs[i](n) == 10 and i == 5: symexTarget("hit")
proc a4(i, n: int) =
  let fs = @[f0, f1, f2]
  if i >= 0 and i < 3 and fs[i](n) == 10: symexTarget("hit")

# 3. distinct of distinct
proc d1(n: int) =
  let d = D2(D1(n))
  if int(D1(d)) == 7: symexTarget("hit")
proc d1d(n: int) =
  let d = D2(D1(n))
  if int(D1(d)) == 7 and n == 8: symexTarget("hit")
proc d2(d: D2) =
  if int(D1(d)) == 7: symexTarget("hit")
proc d3(n: int) =
  if n > 0 and n < 10:
    let b = D2(n) + D2(1)
    if b == D2(5): symexTarget("hit")
proc d3d(n: int) =
  if n > 0 and n < 10:
    let b = D2(n) + D2(1)
    if b == D2(5) and n == 3: symexTarget("hit")
proc d4(n: int) =
  var h = HD(d: D2(n), n: 1)
  if int(D1(h.d)) == 6: symexTarget("hit")
proc d5(n: int) =
  let s = @[D2(n), D2(2)]
  if int(D1(s[0])) == 6: symexTarget("hit")
proc d5d(n: int) =
  let s = @[D2(n), D2(2)]
  if int(D1(s[1])) == 6: symexTarget("hit")

# 4. a variant constructor with a symbolic discriminator
proc v1(n: int) =
  let kk = if n > 0: kA else: kB
  let v = V(k: kk)
  if v.k == kB: symexTarget("hit")
proc v1d(n: int) =
  let kk = if n > 0: kA else: kB
  let v = V(k: kk)
  if v.k == kC: symexTarget("hit")
proc v2(k: K) =
  var v = V(k: k)
  if v.k == kC: symexTarget("hit")
proc v3(n: int) =
  var v = VBool(k: n > 0)
  if v.k and n > 5: symexTarget("hit")
proc v3d(n: int) =
  var v = VBool(k: n > 0)
  if v.k and n < 0: symexTarget("hit")
proc v4(b: bool) =
  var v = VBool(k: b)
  if not v.k: symexTarget("hit")
proc v5(k: K) =
  var v = VE(k: k)
  if v.k == kC: symexTarget("hit")
proc v5d(k: K) =
  var v = VE(k: k)
  if v.k == kC and k == kB: symexTarget("hit")
proc v6(k: K) =
  var v = VE(k: k)
  if v.k == kB and v.z == 0: symexTarget("hit")
proc v7(k: Big) =
  var v = VBig(k: k)
  if v.k == b20: symexTarget("hit")
proc m1(n: int) =
  var v = MG(k: kA, a: n, j: kA, c: 1)
  v.k = kB
  if v.k == kB and v.a == 5: symexTarget("hit")
proc m1d(n: int) =
  var v = MG(k: kA, a: n, j: kA, c: 1)
  v.k = kB
  if v.k == kA: symexTarget("hit")
proc m2(k: K) =
  var v = MV(k: k, j: kC)
  if v.k == kC and v.j == kC: symexTarget("hit")
proc m3(n: int) =
  var v = MV(k: kA, a: n, j: kC)
  v.j = kA
  v.c = 4
  if v.c == 4 and v.a == 9: symexTarget("hit")

# 5. a ref-typed field initialised from a non-address expression
proc mkRF(n: int): RF = RF(v: n)
proc r1(n: int) =
  var h = HolderR(r: RF(v: n))
  if h.r.v == 3: symexTarget("hit")
proc r1d(n: int) =
  var h = HolderR(r: RF(v: n))
  if h.r.v == 3 and n == 4: symexTarget("hit")
proc r2(n: int) =
  var h = HolderR()
  h.r = (if n > 0: RF(v: 1) else: RF(v: 2))
  if h.r.v == 2: symexTarget("hit")
proc r3(n: int) =
  var h = HolderR(r: mkRF(n))
  if h.r.v == 3: symexTarget("hit")
proc r4(n: int) =
  var h = HolderR(r: (if n > 0: RF(v: 1) else: nil))
  if h.r == nil: symexTarget("hit")
proc r4d(n: int) =
  var h = HolderR(r: (if n > 0: RF(v: 1) else: nil))
  if h.r == nil and n > 0: symexTarget("hit")

# 6. a ref variant
proc w1(k: K) =
  var r = RV(k: k)
  if r.k == kC: symexTarget("hit")
proc w1d(k: K) =
  var r = RV(k: k)
  if r.k == kC and k == kA: symexTarget("hit")
proc w2(n: int) =
  var r = RV(k: kA, x: n)
  if r.x == 3: symexTarget("hit")
proc w3(n: int) =
  var r = RV(k: kC, z: n)
  if r.z == 3: symexTarget("hit")
proc w3d(n: int) =
  var r = RV(k: kC, z: n)
  if r.z == 3 and n == 4: symexTarget("hit")

template sat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxSat
template unsat(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxUnsat
template raised(f: untyped) =
  check pinFind(f, tLabel("hit")).status == sxRaised
template declines(f: untyped; k: SymexErrorKind) =
  block:
    let r = pinFind(f, tLabel("hit"))
    check r.status == sxUnknown
    check r.errors.anyIt(it.kind == k)

suite "HRV-07: exact at head":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 605

  test "a composite return through a raise fork (statement raise, S8p/S8s/S8u)":
    sat(c1); unsat(c1d)

  test "a composite return of an if-expression with a raise arm (605)":
    sat(c2); unsat(c2d); sat(c3); unsat(c3d)
    sat(c4); unsat(c4d); sat(c6); unsat(c6d)

  test "a composite return through the implicit result":
    sat(c5); unsat(c5d)

  test "an array of proc values, literal index or index selected by a literal":
    sat(a1); unsat(a1d); sat(a2)

  test "distinct of distinct (Phase 15 G4, ejectBase)":
    sat(d1); unsat(d1d); sat(d2); sat(d3); unsat(d3d); sat(d4); sat(d5)
    unsat(d5d)

  test "a variant constructor with a symbolic discriminator":
    sat(v1); unsat(v1d); sat(v2)

  test "a bool discriminator (605)":
    sat(v3); unsat(v3d); sat(v4)

  test "an else-covered discriminator (605, was a false sxUnsat)":
    sat(v5); unsat(v5d); sat(v6)

  test "the static-tag reassign of a multi-variant":
    sat(m1); unsat(m1d)
    # a change of the active branch raises FieldDefect natively: the engine
    # says the raise is reachable and the label is not
    raised(m3)

  test "a ref-typed field from a non-address expression":
    sat(r1); unsat(r1d); sat(r2); sat(r3); sat(r4); unsat(r4d)

  test "ref variant construction":
    sat(w1); unsat(w1d); sat(w2); sat(w3); unsat(w3d)

suite "HRV-07b: what stays declined, by name":
  # the array of proc values indexed symbolically (a3, a3d, a4) and the
  # multi-case constructor (m2) are exact since HRV-07b, pinned in
  # `tsymex_0016_hrv07b_procarr`
  # HRV-07c: a symbolic discriminator over the fork budget is one value
  # (twins in `tsymex_0016_hrv07c_variant`)
  test "a symbolic discriminator over the fork budget (exact since HRV-07c)":
    check pinFind(v7, tLabel("hit")).status == sxSat
