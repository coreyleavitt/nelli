## RFC-0016 PRC-NESTVAR part j (W-71g). A nested `case` byte image (c,
## `--fieldChecks:off`) whose bytes are no value of a nested enum
## discriminator: an out-of-arm write, a move or a read leaves the
## discriminator holding a byte none of its tags has. Measured natively (Nim
## 2.2.10, c and cpp, the generated C read):
##
##  - the discriminator reads as its byte (`ord(v.j) == 5`), equal to no tag;
##    `$` of it is "" (the generated `$` is a C `switch` whose `default` leaves
##    the result empty);
##  - every field read is a plain C member load of its bytes (no field check
##    is emitted), whichever arm the byte would name: deterministic;
##  - a `case` over it with an `else` arm is a C `switch` whose `default` is
##    the `else`: deterministic;
##  - a `case` over it with no `else` (every tag named) is a C `switch` whose
##    `default` is `__builtin_unreachable()`: undefined. So is `$` of the
##    object (`std/objectdollar` dispatches on the discriminator the same
##    way). The `case` is declined by name on its own path; the `$` is an
##    indeterminate read (`ubIndeterminateRead`, W-71h item 4) and exact for
##    a byte that is a tag;
##  - a bool nested discriminator holding a byte other than 0 and 1 is a load
##    of a C `bool` with no value of it: undefined, declined (W-71h).
##
## So the byte is the discriminator's value and the path goes on; only a
## dispatch with no arm for it, or a bool, declines. The cpp walker keeps no
## image (an inactive member read is undefined in C++): never the wrong side.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

type
  K2 = enum la, lb
  J2 = enum ja, jb
  J3 = enum j1, j2, j3
  Nv = object                 ## `z` is byte 8, `j`'s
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
  El = object                 ## an `else` arm under `j`
    case k: K2
    of la:
      case j: J3
      of j1: x: int
      else: y: int
    of lb:
      z: uint8
      w: int64
  Bv = object                 ## a bool nested discriminator under `zb`
    case k: K2
    of la:
      case b: bool
      of true: u: int16
      of false: f: float32
    of lb:
      zb: int8
  BRef = ref Bv

let objCell = cellKey(axTypeClass, "object")

template undefPin(fn: untyped) =
  ## the read halts its path (`haltUndefined`), so `pinUndefined` (which wants
  ## a surviving, trusted-false sxSat label path) does not apply: `tUndefined`
  ## finds the read, untrusted, and no trusted sat of the hit may exist.
  let u = pinFind(fn, tUndefined())
  check u.status == sxSat
  check UbKind(ubIndeterminateRead) in u.soundness.undefinedKinds
  check not u.trusted
  let h = pinFind(fn, tLabel("hit"))
  check not (h.status == sxSat and h.trusted)


# -- a value: the byte is the discriminator --------------------------------------
proc oW(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if v.w == a: symexTarget("hit")
proc oWn(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if v.w != a: symexTarget("hit")
proc oJ(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c >= 2 and c <= 200:
    v.z = c
    if ord(v.j) == int(c) and v.j != ja and v.j != jb: symexTarget("hit")
proc oJn(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c >= 2 and c <= 200:
    v.z = c
    if v.j == ja or v.j == jb: symexTarget("hit")
proc oXY(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if v.x == a and v.y == a: symexTarget("hit")
proc oXYn(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if v.x != a or v.y != a: symexTarget("hit")
proc oStr(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if a == 3 and $v.j == "": symexTarget("hit")
proc oStrN(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if a == 3 and $v.j != "": symexTarget("hit")
proc oMove(a: int) =
  # the byte survives a move of `k` there and back
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  {.cast(uncheckedAssign).}:
    v.k = lb
  {.cast(uncheckedAssign).}:
    v.k = la
  if ord(v.j) == 5 and v.x == a: symexTarget("hit")
proc oMoveN(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  {.cast(uncheckedAssign).}:
    v.k = lb
  {.cast(uncheckedAssign).}:
    v.k = la
  if ord(v.j) != 5 or v.x != a: symexTarget("hit")
proc oMoveIn(a: int; c: uint8) =
  # a move into `la` over `z`'s byte: `j` is that byte, whatever it is
  var v = Nv(k: lb, z: c, q: 0, w: a)
  {.cast(uncheckedAssign).}:
    v.k = la
  if c == 9 and ord(v.j) == 9 and v.x == a: symexTarget("hit")
proc oMoveInN(a: int; c: uint8) =
  var v = Nv(k: lb, z: c, q: 0, w: a)
  {.cast(uncheckedAssign).}:
    v.k = la
  if c == 9 and (v.j == ja or v.j == jb or v.x != a): symexTarget("hit")

# -- a `case` over it --------------------------------------------------------------
proc cElse(a: int) =
  # `else` is the C `default`
  var v = El(k: la, j: j1, x: a)
  v.z = 7
  case v.j
  of j1: discard
  else:
    if v.y == a: symexTarget("hit")
proc cElseN(a: int) =
  var v = El(k: la, j: j1, x: a)
  v.z = 7
  case v.j
  of j1: symexTarget("hit")
  else:
    if v.y != a: symexTarget("hit")
proc cNone(a: int) =
  # every tag named, no `else`: `__builtin_unreachable()`
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  case v.j
  of ja: symexTarget("hit")
  of jb: symexTarget("hit")
proc cIn(a: int; c: uint8) =
  # in range the `case` is exact: no path reaches the unmatched side
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    case v.j
    of ja: discard
    of jb:
      if v.y == a: symexTarget("hit")
proc cInN(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    case v.j
    of ja:
      if c == 1: symexTarget("hit")
    of jb:
      if v.y != a: symexTarget("hit")
proc cDollar(a: int) =
  var v = Nv(k: la, j: ja, x: a)
  v.z = 5
  if a == 3 and ($v).len > 0: symexTarget("hit")
proc dIn(a: int; c: uint8) =
  # a byte that is a tag: the `$` text is exact (read natively)
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    if a == 3 and c == 0 and $v == "(k: la, j: ja, x: 3)": symexTarget("hit")
proc dInN(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    if a == 3 and c == 0 and $v == "(k: la, j: jb, y: 3)": symexTarget("hit")
proc dInB(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    if a == 3 and c == 1 and "j: jb" in $v: symexTarget("hit")
proc dInBN(a: int; c: uint8) =
  var v = Nv(k: la, j: ja, x: a)
  if c <= 1:
    v.z = c
    if a == 3 and c == 1 and "j: ja" in $v: symexTarget("hit")

# -- through a ref -----------------------------------------------------------------
proc rW(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 5
  if r.w == a: symexTarget("hit")
proc rWn(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 5
  if r.w != a: symexTarget("hit")
proc rJ(a: int; c: uint8) =
  let r = NRef(k: la, j: ja, x: a)
  if c >= 2 and c <= 200:
    r.z = c
    if ord(r.j) == int(c) and r.x == a: symexTarget("hit")
proc rJn(a: int; c: uint8) =
  let r = NRef(k: la, j: ja, x: a)
  if c >= 2 and c <= 200:
    r.z = c
    if r.j == ja or r.j == jb or r.y != a: symexTarget("hit")
proc rMove(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 5
  r.k = lb
  r.k = la
  if ord(r.j) == 5 and r.x == a: symexTarget("hit")
proc rMoveN(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 5
  r.k = lb
  r.k = la
  if ord(r.j) != 5 or r.x != a: symexTarget("hit")
proc rNone(a: int) =
  let r = NRef(k: la, j: ja, x: a)
  r.z = 5
  case r.j
  of ja: symexTarget("hit")
  of jb: symexTarget("hit")

# -- a bool: undefined -------------------------------------------------------------
proc bBad(a: int16) =
  var v = Bv(k: la, b: true, u: a)
  v.zb = 2
  if a == 3: symexTarget("hit")
proc rbBad(a: int16) =
  let r = BRef(k: la, b: true, u: a)
  r.zb = 2
  if a == 3: symexTarget("hit")

proc bBadN(a: int16) =
  var v = Bv(k: la, b: true, u: a)
  v.zb = 2
  if a == 3 and a == 4: symexTarget("hit")
proc rbBadN(a: int16) =
  let r = BRef(k: la, b: true, u: a)
  r.zb = 2
  if a == 3 and a == 4: symexTarget("hit")
# a READ of the bool holding byte 2 is a load of a C `bool` with no value of it
proc bRd(a: int16) =
  var v = Bv(k: la, b: true, u: a)
  v.zb = 2
  var seen = 0
  if v.b: seen = 1     # the load is undefined; the hit does not depend on it
  if seen >= 0: symexTarget("hit")
proc rbRd(a: int16) =
  let r = BRef(k: la, b: true, u: a)
  r.zb = 2
  var seen = 0
  if r.b: seen = 1
  if seen >= 0: symexTarget("hit")
# the byte is 0 or 1: the read is exact
proc bIn(a: int16; c: int8) =
  var v = Bv(k: la, b: true, u: a)
  if c >= 0 and c <= 1:
    v.zb = c
    if v.b == (c == 1) and a == 3: symexTarget("hit")
proc bInN(a: int16; c: int8) =
  var v = Bv(k: la, b: true, u: a)
  if c >= 0 and c <= 1:
    v.zb = c
    if v.b != (c == 1) and a == 3: symexTarget("hit")
proc rbIn(a: int16; c: int8) =
  let r = BRef(k: la, b: true, u: a)
  if c >= 0 and c <= 1:
    r.zb = c
    if r.b == (c == 1) and a == 3: symexTarget("hit")
proc rbInN(a: int16; c: int8) =
  let r = BRef(k: la, b: true, u: a)
  if c >= 0 and c <= 1:
    r.zb = c
    if r.b != (c == 1) and a == 3: symexTarget("hit")

template want(f: untyped; st: SymexStatusKind) =
  ## c: the verdict the compiled object gives (`pinFind` replays a sat and
  ## checks an unsat over the native domain). cpp has no image: never the
  ## wrong side.
  when defined(cpp):
    if st == sxSat: check pinFind(f, tLabel("hit")).status != sxUnsat
    else: check pinFind(f, tLabel("hit")).status != sxSat
  else:
    check pinFind(f, tLabel("hit")).status == st

suite "PRC-NESTVAR-j: a nested enum discriminator holding no tag's byte":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 716
    check parseInt(symexWalkerVersion) >= 1030
  test "a value: the byte is the discriminator, every field its bytes":
    want(oW, sxSat)
    want(oWn, sxUnsat)
    want(oJ, sxSat)
    want(oJn, sxUnsat)
    want(oXY, sxSat)
    want(oXYn, sxUnsat)
    want(oStr, sxSat)
    want(oStrN, sxUnsat)
  test "a move keeps the byte, and reads it":
    want(oMove, sxSat)
    want(oMoveN, sxUnsat)
    want(oMoveIn, sxSat)
    want(oMoveInN, sxUnsat)
  test "a `case` with an `else` takes it":
    want(cElse, sxSat)
    want(cElseN, sxUnsat)
  test "a `case` in range is exact":
    want(cIn, sxSat)
    want(cInN, sxUnsat)
  test "through a ref":
    want(rW, sxSat)
    want(rWn, sxUnsat)
    want(rJ, sxSat)
    want(rJn, sxUnsat)
    want(rMove, sxSat)
    want(rMoveN, sxUnsat)
  test "a `case` with no arm for the byte is declined":
    when not defined(cpp):
      pinDecline(cNone, objCell, feUnsupportedOp, needle = "__builtin_unreachable")
      pinDecline(rNone, objCell, feUnsupportedOp, needle = "__builtin_unreachable")
    else:
      check pinFind(cNone, tLabel("hit")).status != sxSat
  test "the `$` of a byte no tag has is an indeterminate read; a tag is exact (W-71h)":
    when not defined(cpp):
      undefPin(cDollar)
    else:
      check pinFind(cDollar, tLabel("hit")).status != sxSat
    want(dIn, sxSat)
    want(dInB, sxSat)
    # the wrong text is never reached, but the walker does not refute it
    # (measured: sxUnknown with the `$` fall-through's ubIndeterminateRead
    # recorded: the discriminator `$` reads is not the exact byte): pinned as
    # never the wrong side
    check pinFind(dInN, tLabel("hit")).status != sxSat
    check pinFind(dInBN, tLabel("hit")).status != sxSat
  test "a bool holding byte 2: the write is exact, a read of it is undefined (W-71h)":
    # the store of byte 2 is a plain store (native: defined, nothing reads it)
    want(bBad, sxSat)
    want(bBadN, sxUnsat)
    want(rbBad, sxSat)
    want(rbBadN, sxUnsat)
    # a load of the bool is undefined: the witness reaches it, never an
    # exact verdict
    when not defined(cpp):
      # the load halts its path (`haltUndefined`), so `pinUndefined` (which
      # wants a surviving, trusted-false sxSat label path) does not apply.
      # `v.zb = 2` is unconditional and every path through the read halts,
      # which natively is undefined behaviour: no trusted sat of the hit may
      # exist, and `tUndefined` finds the read, untrusted.
      undefPin(bRd)
      undefPin(rbRd)
    # the byte is 0 or 1: the read is exact
    want(bIn, sxSat)
    want(bInN, sxUnsat)
    want(rbIn, sxSat)
    want(rbInN, sxUnsat)
