## RFC-0016 HRV-24: interval and overflow precision with no decline to name,
## re-verified at head (walker 620 before the change, 622 with it, renumbered from 641 at landing). The file
## builds with `-d:danger` (its `.nim.cfg`, `--opt:none` as `tsymex_0016_danger`
## has): every runtime check off, signed overflow undefined, the wrap scan on.
##
## Fixed here:
##   HRV-24  one unprovable add/sub/mul/neg used to ban EVERY int param from
##           promotion. It bans the int params it depends on, traced through
##           the locals it reads; a node the trace cannot follow (a field, an
##           element, a call result) keeps the whole-program ban.
##   HRV-25  `iekStrLen` carries the interval `[0, high(int)]`, so `s.len - a`
##           is provably in the window and `a` promotes. `iekStrToInt` is kept
##           declined by name (HRV-24b).
## Walker 653 (HRV-24b, `tsymex_0016_hrv24b_interval`) lifted three pins kept
## here: `fieldBan` (a non-int param is a root of the trace), `lenUnsafe` (a
## string length is below 2^62) and `parseKept` (a local carries an interval,
## a parse result the int64 window) now promote.
## Verified exact at head, pinned (stale rows): HRV-55 (a byte-wise `xor`
## into a Sequence bound), HRV-29 / HRV-54 (narrowing and same-width
## reinterpret conversions), HRV-70 (a range conversion with the check off),
## HRV-52 (a sentinel-width product, the decision in the handoff).
## Every `sxSat` is replayed natively by `pinFind` (c and cpp) and has a
## refuting twin that is exactly `sxUnsat`.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

static:
  doAssert defined(danger), "tsymex_0016_hrv24_interval builds with -d:danger"

type Pair = object
  f: int

# ---- HRV-24 ------------------------------------------------------------------

proc safeAlone(safeP: range[0'i64..1000'i64]) =
  let s = safeP + safeP        ## <= 2000, provably safe
  if s == 10: symexTarget("hit")

proc mixedBan(safeP: range[0'i64..1000'i64],
              unsafeP: range[0'i64..4_000_000_000'i64]) =
  let s = safeP + safeP        ## still provably safe, taken alone
  if s == 10: symexTarget("hit")
  if unsafeP < 1000:           ## the scan ignores guards, the solver does not:
    let u = unsafeP * unsafeP  ## unprovable by interval, never overflows here
    discard u

proc mixedBanTwin(safeP: range[0'i64..1000'i64],
                  unsafeP: range[0'i64..4_000_000_000'i64]) =
  let s = safeP + safeP
  if s == 2001: symexTarget("hit")   ## 2 * safeP is even
  if unsafeP < 1000:
    let u = unsafeP * unsafeP
    discard u

proc depBan(safeP: range[0'i64..1000'i64],
            unsafeP: range[0'i64..4_000_000_000'i64]) =
  let u = unsafeP * unsafeP    ## unprovable
  let t = safeP + u            ## depends on `u`, and so on `unsafeP`
  if t == 7: symexTarget("hit")

proc viaLocal(safeP: range[0'i64..1000'i64],
              unsafeP: range[0'i64..4_000_000_000'i64]) =
  let s = safeP + safeP
  if s == 10: symexTarget("hit")
  let t = unsafeP + 1          ## provable, and a local: no interval of its own
  let u = t * t                ## unprovable, reads only `t`: `unsafeP` is
  discard u                    ## banned through it

proc fieldBan(safeP: range[0'i64..1000'i64], o: Pair) =
  let u = o.f * o.f            ## a field: the trace cannot follow it
  if safeP + 1 == 5 and u == 4: symexTarget("hit")

proc fieldBanTwin(safeP: range[0'i64..1000'i64], o: Pair) =
  if safeP + 1 == 5 and safeP == 7: symexTarget("hit")
  if o.f < 1000 and o.f > -1000:
    let u = o.f * o.f
    discard u

proc reassignBan(safeP: range[0'i64..1000'i64],
                 unsafeP: range[0'i64..4_000_000_000'i64]) =
  var acc = safeP
  acc = unsafeP                ## `acc` now carries `unsafeP`
  let t = acc * acc            ## unprovable, through the reassignment
  let w = safeP + 1
  if t == 9'i64 and w == 6: symexTarget("hit")

proc negBan(safeP: range[0'i64..1000'i64], p: int) =
  let n = -p                   ## `-low(int)` overflows: unprovable
  if safeP + 1 == 5 and n == -3: symexTarget("hit")

# ---- HRV-25 ------------------------------------------------------------------

proc lenSafe(s: string, a: range[0'i64..100'i64]) =
  if s.len - a == 5: symexTarget("hit")

proc lenSafeTwin(s: string, a: range[0'i64..100'i64]) =
  if s.len - a == -101: symexTarget("hit")   ## len >= 0, a <= 100

proc lenUnsafe(s: string, a: range[0'i64..100'i64]) =
  if s.len + a == 5: symexTarget("hit")      ## 2^62 + 100: provable (653)

proc parseKept(s: string, a: range[0'i64..100'i64]) =
  if a + parseInt(s) * 0 == 5: symexTarget("hit")

# ---- HRV-55, 29, 54, 70, 52: exact at head -----------------------------------

proc p55(i: int, s: string) =
  if i >= 0 and i < s.len and (i xor 1) < s.len and s[i xor 1] == 'x':
    symexTarget("hit")
proc p55t(i: int, s: string) =
  if i >= 0 and i < s.len and (i xor 1) < s.len and s[i xor 1] == 'x' and
     s[i xor 1] == 'y': symexTarget("hit")
proc p55b(a: seq[byte], i: range[0..7]) =
  if a.len > 3 and i < a.len and (a[i] xor 0xFF'u8) == 5'u8:
    symexTarget("hit")
proc p55bt(a: seq[byte], i: range[0..7]) =
  if a.len > 3 and i < a.len and (a[i] xor 0xFF'u8) == 5'u8 and
     a[i] == 7'u8: symexTarget("hit")
proc p55c(a: seq[int], i: int) =
  if i >= 0 and (i xor 3) >= 0 and (i xor 3) < a.len and a[i xor 3] == 7:
    symexTarget("hit")
proc p55ct(a: seq[int], i: int) =
  if i >= 0 and (i xor 3) >= 0 and (i xor 3) < a.len and a[i xor 3] == 7 and
     a[i xor 3] == 8: symexTarget("hit")
proc p29(x: int) =
  if x > 255 and uint8(x) == 44'u8: symexTarget("hit")
proc p29t(x: int) =
  if x > 255 and uint8(x) == 44'u8 and x == 301: symexTarget("hit")
proc p29b(x: int) =
  if x > 127 and x < 1000 and int8(x) == -50'i8: symexTarget("hit")
proc p29bt(x: int) =
  if x > 127 and x < 1000 and int8(x) == -50'i8 and x == 207:
    symexTarget("hit")
proc p54(x: int32) =
  if x < 0 and uint32(x) == 4294967295'u32: symexTarget("hit")
proc p54t(x: int32) =
  if x < 0 and uint32(x) == 4294967295'u32 and x == -2: symexTarget("hit")
proc p54b(x: uint32) =
  if x > 2147483647'u32 and int32(x) == -1'i32: symexTarget("hit")
proc p54bt(x: uint32) =
  if x > 2147483647'u32 and int32(x) == -1'i32 and x == 4294967294'u32:
    symexTarget("hit")
proc p70(x: int) =
  let n = range[0..10](x)
  if n == 20: symexTarget("hit")
proc p70t(x: int) =
  let n = range[0..10](x)
  if n == 20 and x == 21: symexTarget("hit")
proc p70b(x: int) =
  let n = Natural(x)
  if x < 0 and n == x: symexTarget("hit")
proc p70bt(x: int) =
  let n = Natural(x)
  if x == -3 and n == -4: symexTarget("hit")
proc p52(s: string) =
  if s.len * s.len == 16: symexTarget("hit")
proc p52t(s: string) =
  if s.len * s.len == 17: symexTarget("hit")

template sat(fn: untyped): untyped =
  let r = pinFind(fn, tLabel("hit"))
  check r.status == sxSat
  check r.trusted
  r

template unsat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"))
  check r.status == sxUnsat

suite "HRV-24: an unprovable node bans what it depends on":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 622

  test "the build is unchecked, so the wrap scan runs":
    check buildSemantics.danger

  test "control: a provably safe param promotes alone":
    let r = sat(safeAlone)
    check r.abstractions.len == 1

  test "an unprovable sibling no longer bans a param it shares no value with":
    let r = sat(mixedBan)
    check r.abstractions.len == 1
    check r.abstractions[0].name == "safeP"
    unsat(mixedBanTwin)

  test "a param the unprovable node reads through a local is banned":
    let r = sat(depBan)
    check r.abstractions.len == 0

  test "a param the node reaches only through a local is banned, a sibling is not":
    let r = sat(viaLocal)
    check r.abstractions.len == 1
    check r.abstractions[0].name == "safeP"

  test "a param carried through a reassignment is banned":
    let r = sat(reassignBan)
    check r.abstractions.len == 0

  test "a node over a field of a non-int param bans only what it reads (HRV-24b)":
    let r = sat(fieldBan)
    check r.abstractions.len == 1   ## walker 653: `o` is a root of the trace
    unsat(fieldBanTwin)

  test "an unprovable negation bans the whole program only if it cannot trace":
    let r = sat(negBan)
    check r.abstractions.len == 1   ## `-p` is traced to the unranged `p`
    check r.abstractions[0].name == "safeP"

suite "HRV-25: string length and parse intervals":
  test "s.len - a is provably in the window, a promotes":
    let r = sat(lenSafe)
    check r.abstractions.len == 1
    unsat(lenSafeTwin)

  test "s.len + a is in the window too, a promotes (HRV-24b)":
    let r = sat(lenUnsafe)
    check r.abstractions.len == 1   ## walker 653: a length is below 2^62

  test "a parse result carries the int64 window through its local (HRV-24b)":
    let r = pinFind(parseKept, tLabel("hit"))
    check r.status == sxSat
    check r.abstractions.len == 1   ## walker 653

suite "HRV-55, 29, 54, 70, 52: exact at head":
  test "HRV-55: xor into a sequence or string bound":
    discard sat(p55); unsat(p55t)
    discard sat(p55b); unsat(p55bt)
    discard sat(p55c); unsat(p55ct)

  test "HRV-29: narrowing conversions":
    discard sat(p29); unsat(p29t)
    discard sat(p29b); unsat(p29bt)

  test "HRV-54: same-width reinterpret conversions":
    discard sat(p54); unsat(p54t)
    discard sat(p54b); unsat(p54bt)

  test "HRV-70: a range conversion with rangeChecks off is the plain cast":
    discard sat(p70); unsat(p70t)
    discard sat(p70b); unsat(p70bt)

  test "HRV-52: a product of two sentinel-width lengths is exact":
    discard sat(p52); unsat(p52t)
