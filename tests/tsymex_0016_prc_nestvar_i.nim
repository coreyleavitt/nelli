## RFC-0016 PRC-NESTVAR part i (W-71f, the remainder). The byte image of a
## nested `case` layout (c, `--fieldChecks:off`), pinned against the compiled
## object:
##
##  - an out-of-arm WRITE whose bytes cover an ACTIVE nested discriminator: the
##    discriminator's new value is its bytes after the write, and the axis it
##    selects, with every axis under it, is read from those bytes (value and
##    ref). Where the bytes are a bool byte other than 0 and 1 the path is
##    declined on its own (`feUnsupportedOp`); a byte no tag of an enum has
##    is the discriminator's value (W-71g, `_j`);
##    and the image an out-of-arm write leaves is the one the next
##    out-of-arm access reads (it was dropped when a later axis declared no
##    such field);
##  - a LAZY unwritten-byte taint: a move that leaves a slot holding bytes no
##    write reached no longer taints the path; a read of that slot, or `$` of
##    the object (which reads every field of the active chain), does. `==` of
##    a `case` object does not compile (system's `==` iterates `fields` of two
##    objects, which a `case` object refuses), so it is no consumer;
##  - an `int` field holding a value the walk computed in the Int sort (a
##    `find` result, a `.len`, arithmetic over it): a minted Int constant (the
##    `find` result) enters the image as its own bit-vector, not `int2bv` of
##    the Int term. `s.find('x')` moved through a value's image was a solver
##    `unknown` at the query rlimit (21.8 s) against an `unsat` in 0.2 s
##    without the image; a compound term stays `int2bv`, which is decided.
##
## cpp has no image: never the wrong side.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

type
  K2 = enum la, lb
  J2 = enum ja, jb
  J3 = enum j1, j2, j3
  Nv = object                 ## `z` is byte 8, `j`'s; `q` byte 9, padding of `la`
    case k: K2
    of la:
      case j: J2
      of ja: x: int
      of jb: y: int
    of lb:
      z: uint8
      q: uint8
      w: int64
  NRef = ref Nv
  Bv = object                 ## a bool nested discriminator under `zb`
    case k: K2
    of la:
      case b: bool
      of true: u: int16
      of false: f: float32
    of lb:
      zb: int8
  BRef = ref Bv
  Wv = object                 ## `h` covers `j` and the byte after it
    case k: K2
    of la:
      case j: J2
      of ja: x: int
      of jb: y: int
    of lb:
      h: int16
      w: int64
  Dv = object                 ## three deep: `w` covers `m`, `z` covers `j`
    case k: K2
    of la:
      case j: J2
      of ja:
        case m: J2
        of ja: x: int
        of jb: y: int
      of jb: yy: int
    of lb:
      z: uint8
      w: int64
  Ev = object                 ## enum fields only, so `$` is decided
    case k: K2
    of la:
      case j: J3
      of j1: e1: J3
      else: e2: J3
    of lb:
      ez: J3
      eq: J3
      er: J3
  Sb = object
    case k: K2
    of la:
      case j: J3
      of j1, j3: x: int
      of j2: y: int
    of lb:
      z: uint8
      w: int64
  SRef = ref Sb

let objCell = cellKey(axTypeClass, "object")

# -- (5) an out-of-arm write over an active nested discriminator: a value -----
proc wZ(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 1
  if v.j == jb and v.y == a: symexTarget("hit")
proc wZn(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 1
  if v.j != jb or v.y != a: symexTarget("hit")
proc wZ0(a: int) =
  var v = Nv(k: la, j: jb, y: a)
  v.z = 0
  if v.j == ja and v.x == a: symexTarget("hit")
proc wZ0n(a: int) =
  var v = Nv(k: la, j: jb, y: a)
  v.z = 0
  if v.j != ja or v.x != a: symexTarget("hit")
proc wZs(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    if c == 1 and v.j == jb and v.y == a: symexTarget("hit")
proc wZsn(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    if (c == 0) == (v.j == jb): symexTarget("hit")
proc wZbad(a: int) =
  # byte 5 is no tag of `J2`: still `j`'s value (W-71g), and `w` its bytes
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if v.w == a: symexTarget("hit")
proc wZbadN(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if v.w != a or v.j == ja or v.j == jb: symexTarget("hit")
proc wP(v0: Nv) =
  var v = v0
  if v.k == la and v.j == ja:
    v.z = 1
    if v.j == jb: symexTarget("hit")
proc wPn(v0: Nv) =
  var v = v0
  if v.k == la and v.j == ja:
    v.z = 1
    if v.j != jb: symexTarget("hit")
proc wH(a: int) =
  var v = Wv(k: la, j: ja, x: a)
  v.h = 0x0301
  if v.j == jb and v.y == a: symexTarget("hit")
proc wHn(a: int) =
  var v = Wv(k: la, j: ja, x: a)
  v.h = 0x0301
  if v.j != jb or v.y != a: symexTarget("hit")
proc wH0(a: int) =
  var v = Wv(k: la, j: jb, y: a)
  v.h = 0x0300
  if v.j == ja and v.x == a: symexTarget("hit")
proc wH0n(a: int) =
  var v = Wv(k: la, j: jb, y: a)
  v.h = 0x0300
  if v.j != ja or v.x != a: symexTarget("hit")
# a bool nested discriminator
proc bT(a: int16) =
  var v = Bv(k: la, b: false, f: 0.0'f32)
  v.zb = 1
  if v.b and v.u == 0: symexTarget("hit")
proc bTn(a: int16) =
  var v = Bv(k: la, b: false, f: 0.0'f32)
  v.zb = 1
  if not v.b or v.u != 0: symexTarget("hit")
proc bF(a: int16) =
  var v = Bv(k: la, b: true, u: a)
  v.zb = 0
  if not v.b: symexTarget("hit")
proc bFn(a: int16) =
  var v = Bv(k: la, b: true, u: a)
  v.zb = 0
  if v.b: symexTarget("hit")
proc bBad(a: int16) =
  var v = Bv(k: la, b: true, u: a)
  v.zb = 2
  if a == 3: symexTarget("hit")
# the image after an out-of-arm write: the next out-of-arm access reads it
proc kW(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.w = 7
  if v.w == 7 and v.x == 7: symexTarget("hit")
proc kWn(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.w = 7
  if v.w != 7: symexTarget("hit")
proc kZn(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 1
  if v.z != 1: symexTarget("hit")
# three deep
proc dW(a: int) =
  var v = Dv(k: la, j: ja, m: ja, x: a)
  v.w = 1
  if v.j == ja and v.m == jb and v.y == a: symexTarget("hit")
proc dWn(a: int) =
  var v = Dv(k: la, j: ja, m: ja, x: a)
  v.w = 1
  if v.j != ja or v.m != jb or v.y != a: symexTarget("hit")
proc dZ(a: int) =
  var v = Dv(k: la, j: ja, m: jb, y: a)
  v.z = 1
  if v.j == jb and v.z == 1: symexTarget("hit")
proc dZn(a: int) =
  var v = Dv(k: la, j: ja, m: jb, y: a)
  v.z = 1
  if v.j != jb or v.z != 1: symexTarget("hit")
proc dZyy(a: int) =
  # `yy` is `m`'s byte and the seven the constructor did not write
  var v = Dv(k: la, j: ja, m: jb, y: a)
  v.z = 1
  if v.yy == 1: symexTarget("hit")

# -- (5) through a ref ----------------------------------------------------------
proc rZ(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 1
  if r.j == jb and r.y == a: symexTarget("hit")
proc rZn(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 1
  if r.j != jb or r.y != a: symexTarget("hit")
proc rZ0(a: int) =
  let r = NRef(k: la, j: jb, y: a)
  r.z = 0
  if r.j == ja and r.x == a: symexTarget("hit")
proc rZ0n(a: int) =
  let r = NRef(k: la, j: jb, y: a)
  r.z = 0
  if r.j != ja or r.x != a: symexTarget("hit")
proc rZbad(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 5
  if r.w == a: symexTarget("hit")
proc rZbadN(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 5
  if r.w != a or r.j == ja or r.j == jb: symexTarget("hit")
proc rP(r: NRef) =
  if r != nil and r.k == la and r.j == ja:
    r.z = 1
    if r.j == jb: symexTarget("hit")
proc rPn(r: NRef) =
  if r != nil and r.k == la and r.j == ja:
    r.z = 1
    if r.j != jb: symexTarget("hit")
proc rB(a: int16) =
  let r = BRef(k: la, b: true, u: a)
  r.zb = 0
  if not r.b: symexTarget("hit")
proc rBn(a: int16) =
  let r = BRef(k: la, b: true, u: a)
  r.zb = 0
  if r.b: symexTarget("hit")
proc rZback(a: int) =
  # the moved discriminator's new arm is what a later move reads back
  let r = NRef(k: la, j: ja, x: a)
  r.z = 1
  r.k = lb
  r.k = la
  if r.j == jb and r.y == a: symexTarget("hit")
proc rZbackN(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 1
  r.k = lb
  r.k = la
  if r.j != jb or r.y != a: symexTarget("hit")

# -- (7) a lazy taint -----------------------------------------------------------
proc lzW(a: int) =
  # `q` (byte 9) is no write's; only `w` is read
  var v = Nv(k: la, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w == a: symexTarget("hit")
proc lzWn(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w != a: symexTarget("hit")
proc lzQ(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.q == 3: symexTarget("hit")
proc rlzW(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.k = lb
  if r.w == a: symexTarget("hit")
proc rlzWn(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.k = lb
  if r.w != a: symexTarget("hit")
proc rlzQ(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.k = lb
  if r.q == 3: symexTarget("hit")
proc lzD(a: int; c: uint8) =
  # `j` is `c`: under `ja` the arm of `m` is bytes no write reached; only
  # `yy` (under `jb`) is read
  if c <= 1:
    var v = Dv(k: lb, z: c, w: a)
    {.cast(uncheckedAssign).}:
      v.k = la
    if c == 1 and v.yy == a: symexTarget("hit")
proc lzDn(a: int; c: uint8) =
  if c <= 1:
    var v = Dv(k: lb, z: c, w: a)
    {.cast(uncheckedAssign).}:
      v.k = la
    if c == 1 and v.yy != a: symexTarget("hit")
proc lzCopy(a: int) =
  # a copy observes nothing; the read of the copy's `w` is clean
  var v = Nv(k: la, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = lb
  let u = v
  if u.w == a: symexTarget("hit")
proc lzCopyQ(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  {.cast(uncheckedAssign).}:
    v.k = lb
  let u = v
  if u.q == 3: symexTarget("hit")
proc lzS(a: int) =
  var v = Ev(k: la, j: j1, e1: j2)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if a == 3 and v.ez == j1: symexTarget("hit")
proc lzSn(a: int) =
  var v = Ev(k: la, j: j1, e1: j2)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if a == 3 and v.ez != j1: symexTarget("hit")
proc lzDollar(a: int) =
  # `$` reads `er`, byte 10, which no write reached
  var v = Ev(k: la, j: j1, e1: j2)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if a == 3 and ($v).len > 0: symexTarget("hit")
proc lzOut(a: int) =
  # (5) and (7) together: the write moves `j` to `jb`; `yy` is not read
  var v = Dv(k: la, j: ja, m: jb, y: a)
  v.z = 1
  if v.j == jb: symexTarget("hit")

# -- (8) an Int-computed value in the image -------------------------------------
proc iFind(s: string; a: int) =
  var v = Sb(k: la, j: j1, x: s.find('x'))
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w == a and a == -1 and s.len > 0: symexTarget("hit")
proc iFindN(s: string; a: int) =
  var v = Sb(k: la, j: j1, x: s.find('x'))
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w == a and a < -1: symexTarget("hit")
proc iFindB(s: string) =
  var v = Sb(k: la, j: j1, x: s.find('x'))
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w < -1: symexTarget("hit")
proc iLen(s: string) =
  var v = Sb(k: la, j: j1, x: s.len)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w == s.len: symexTarget("hit")
proc iLenN(s: string) =
  var v = Sb(k: la, j: j1, x: s.len)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w != s.len: symexTarget("hit")
proc iArith(s: string; a: int) =
  var v = Sb(k: la, j: j1, x: s.len * 2 + 1)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w == a and a == 5: symexTarget("hit")
proc iArithN(s: string; a: int) =
  var v = Sb(k: la, j: j1, x: s.len * 2 + 1)
  {.cast(uncheckedAssign).}:
    v.k = lb
  if v.w == a and a == 4: symexTarget("hit")
proc iOut(s: string; a: int) =
  var v = Sb(k: la, j: j1, x: a)
  v.w = s.len
  if a == s.len and v.x == a: symexTarget("hit")
proc iOutN(s: string; a: int) =
  var v = Sb(k: la, j: j1, x: a)
  v.w = s.len
  if a == s.len and v.x != a: symexTarget("hit")
proc iRef(s: string; a: int) =
  let r = SRef(k: la, j: j1, x: s.find('x'))
  r.k = lb
  if r.w == a and a == -1: symexTarget("hit")
proc iRefN(s: string; a: int) =
  let r = SRef(k: la, j: j1, x: s.find('x'))
  r.k = lb
  if r.w == a and a < -1: symexTarget("hit")
proc iFree(r: SRef; s: string) =
  if r != nil and r.k == la and r.j == j1:
    r.x = s.len
    r.k = lb
    if r.w == s.len: symexTarget("hit")
proc iFreeN(r: SRef; s: string) =
  if r != nil and r.k == la and r.j == j1:
    r.x = s.len
    r.k = lb
    if r.w != s.len: symexTarget("hit")
proc iRtN(r: SRef; s: string; a: int) =
  if r != nil and r.k == la and r.j == j1 and a == s.len:
    r.x = s.len
    r.k = lb
    r.k = la
    if r.x != a: symexTarget("hit")

template want(f: untyped; st: SymexStatusKind) =
  ## c: the verdict the compiled object gives (`pinFind` replays a sat and
  ## checks an unsat over the native domain). cpp has no image: never the
  ## wrong side.
  when defined(cpp):
    if st == sxSat: check pinFind(f, tLabel("hit")).status != sxUnsat
    else: check pinFind(f, tLabel("hit")).status != sxSat
  else:
    check pinFind(f, tLabel("hit")).status == st

template clean(f: untyped; st: SymexStatusKind) =
  ## c: `want`, trusted, and no unwritten byte observed on any path.
  when defined(cpp):
    want(f, st)
  else:
    block:
      let r = pinFind(f, tLabel("hit"))
      checkpoint show(r.errors)
      check r.status == st
      check r.trusted
      check not r.errors.named(feGlobalHavoc)

template tainted(f: untyped) =
  ## c: a read of a byte no write reached taints the path (`feGlobalHavoc`).
  when not defined(cpp):
    block:
      let r = symexFind(f, tLabel("hit"), pinSettingsConst)
      checkpoint show(r.errors)
      check r.errors.named(feGlobalHavoc)
      check not r.trusted

suite "PRC-NESTVAR-i: an out-of-arm write over an active nested discriminator":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 683
  test "a value: the discriminator is its bytes after the write":
    want(wZ, sxSat)
    want(wZn, sxUnsat)
    want(wZ0, sxSat)
    want(wZ0n, sxUnsat)
    want(wZs, sxSat)
    want(wZsn, sxUnsat)
    want(wH, sxSat)
    want(wHn, sxUnsat)
    want(wH0, sxSat)
    want(wH0n, sxUnsat)
  test "the image survives an out-of-arm write":
    want(kW, sxSat)
    want(kWn, sxUnsat)
    want(kZn, sxUnsat)
  test "a free value":
    when defined(cpp):
      check pinFind(wP, tLabel("hit")).status != sxUnsat
      check pinFind(wPn, tLabel("hit")).status != sxSat
    else:
      check pinExact(wP, objCell, domain = boundaryOf(Nv)).status == sxSat
      check pinExact(wPn, objCell, domain = boundaryOf(Nv)).status == sxUnsat
  test "a bool nested discriminator":
    want(bT, sxSat)
    want(bTn, sxUnsat)
    want(bF, sxSat)
    want(bFn, sxUnsat)
  test "three deep":
    want(dW, sxSat)
    want(dWn, sxUnsat)
    want(dZ, sxSat)
    want(dZn, sxUnsat)
  test "a byte no tag has is the enum discriminator; a bool's is declined":
    # W-71g: an enum discriminator holding a byte none of its tags has is
    # that byte (exact); a bool's other byte is undefined in C (W-71h)
    want(wZbad, sxSat)
    want(wZbadN, sxUnsat)
    want(rZbad, sxSat)
    want(rZbadN, sxUnsat)
    when not defined(cpp):
      pinDecline(bBad, objCell, feUnsupportedOp, needle = "C `bool`")
  test "through a ref":
    want(rZ, sxSat)
    want(rZn, sxUnsat)
    want(rZ0, sxSat)
    want(rZ0n, sxUnsat)
    want(rB, sxSat)
    want(rBn, sxUnsat)
    want(rZback, sxSat)
    want(rZbackN, sxUnsat)
    when not defined(cpp):
      check pinFind(rP, tLabel("hit")).status != sxUnsat
      want(rPn, sxUnsat)
    else:
      # W-71g: no image; the store over the active `j` is declined (it was
      # stored as if disjoint: `rZ` was sxUnsat, `j` is `jb` natively)
      pinDecline(rZ, objCell, feUnsupportedOp, needle = "member tracking")

suite "PRC-NESTVAR-i: a lazy unwritten-byte taint":
  test "a move taints no path that reads no unwritten byte":
    clean(lzW, sxSat)
    clean(lzWn, sxUnsat)
    clean(rlzW, sxSat)
    clean(rlzWn, sxUnsat)
    clean(lzD, sxSat)
    clean(lzDn, sxUnsat)
    clean(lzCopy, sxSat)
    clean(lzS, sxSat)
    clean(lzSn, sxUnsat)
    clean(lzOut, sxSat)
  test "a read of an unwritten byte, or `$`, taints":
    tainted(lzQ)
    tainted(rlzQ)
    tainted(lzCopyQ)
    tainted(lzDollar)
    tainted(dZyy)

suite "PRC-NESTVAR-i: an Int-computed value in the image":
  test "exact, and decided":
    want(iFind, sxSat)
    want(iFindN, sxUnsat)
    want(iFindB, sxUnsat)
    want(iLen, sxSat)
    want(iLenN, sxUnsat)
    want(iArith, sxSat)
    want(iArithN, sxUnsat)
    want(iOut, sxSat)
    want(iOutN, sxUnsat)
    want(iRef, sxSat)
    want(iRefN, sxUnsat)
    when not defined(cpp):
      check pinFind(iFree, tLabel("hit")).status != sxUnsat
      want(iFreeN, sxUnsat)
      want(iRtN, sxUnsat)
