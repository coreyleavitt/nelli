## RFC-0016 HRV-24b: what HRV-24 kept declined by name in the unchecked wrap
## scan (`abstraction.nim`), at walker 631. The file builds with `-d:danger`
## (its `.nim.cfg`, `--opt:none` as `tsymex_0016_hrv24_interval` has): every
## runtime check off, signed overflow undefined, the wrap scan on.
##
## `r.abstractions.len` counts the params promoted to an unbounded Int. Before
## (walker 629) each promotion pin below promoted nothing:
##   localLen   a local carries the hull of the values it is given
##   parseOk    a parse result has the int64 window (it was hoisted into a local)
##   seqLenOk   a seq length has `[0, high(int)]`
##   lenPlus    a string length is below 2^62, so `s.len + a` is provable
##   fieldOk    an unprovable node over a field of a non-int param bans only
##              what it reads (a non-int param is a root of the trace)
##   elemOk     ... over an element of a seq param
##   tupleOk    ... over a component of a tuple param
## Each has a refuting twin that is exactly `sxUnsat` and a twin that still
## keeps the param a bit-vector (the wrap cannot be ruled out, or the trace
## reaches the param, or the body is untraceable). Every `sxSat` is replayed
## natively by `pinFind`.
##
## HRV-24c (walker 717) lifted `fieldClosure` (0 -> 1): a lambda no longer
## makes the body untraceable, only its captures are traced through the heap.
## `localLoop` (`n = n * 3`) stays 0: `3 * (2^62 - 1)` leaves int64.
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

static:
  doAssert defined(danger), "tsymex_0016_hrv24b_interval builds with -d:danger"

type Pair = object
  f: int

proc helper(x: int): int = x + 1

# ---- a local's interval ------------------------------------------------------

proc localLen(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a - n == 5: symexTarget("hit")
proc localLenTwin(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a - n == 101: symexTarget("hit")          ## a <= 100, n >= 0
proc localLoop(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  n = n * 3                                     ## reads itself: no interval
  if a - n == 5: symexTarget("hit")

# ---- a parse result ---------------------------------------------------------

proc parseOk(s: string, a: range[0'i64..100'i64]) =
  if a + parseInt(s) * 0 == 5: symexTarget("hit")
proc parseOkTwin(s: string, a: range[0'i64..100'i64]) =
  if a + parseInt(s) * 0 == 101: symexTarget("hit")
proc parseWrap(s: string, a: range[0'i64..100'i64]) =
  if a + parseInt(s) == 5: symexTarget("hit")  ## high(int) + 100: unprovable

# ---- a seq length -----------------------------------------------------------

proc seqLenOk(q: seq[int], a: range[0'i64..100'i64]) =
  if q.len - a == 5: symexTarget("hit")
proc seqLenOkTwin(q: seq[int], a: range[0'i64..100'i64]) =
  if q.len - a == -101: symexTarget("hit")
proc seqLenPlus(q: seq[int], a: range[0'i64..100'i64]) =
  if q.len + a == 5: symexTarget("hit")        ## the type's window: unprovable

# ---- a string length plus a small value --------------------------------------

proc lenPlus(s: string, a: range[0'i64..100'i64]) =
  if s.len + a == 5: symexTarget("hit")
proc lenPlusTwin(s: string, a: range[0'i64..100'i64]) =
  ## The walk's own length is unbounded, so without the guard `s.len + a`
  ## reaches its overflow halt (`ubSignedOverflow`, `sxUnknown`): the
  ## interval is the scan's, the stamp still governs the arithmetic.
  if s.len < 1000 and s.len + a == -1: symexTarget("hit")
proc lenPlusBig(s: string, a: range[0'i64..5_000_000_000_000_000_000'i64]) =
  if s.len + a == 5: symexTarget("hit")        ## 2^62 + 5e18: unprovable

# ---- a node over a field, an element, a conversion, a call ------------------

proc fieldOk(safeP: range[0'i64..1000'i64], o: Pair) =
  let u = o.f * o.f
  if safeP + 1 == 5 and u == 4: symexTarget("hit")
proc fieldOkTwin(safeP: range[0'i64..1000'i64], o: Pair) =
  if o.f < 1000 and o.f > -1000:               ## no overflow halt on the way
    let u = o.f * o.f
    if safeP + 1 == 5 and u == 4 and safeP == 7: symexTarget("hit")
proc fieldStore(safeP: range[0'i64..1000'i64], o: Pair) =
  var p = o
  p.f = int(safeP)                              ## the field now holds safeP
  let u = p.f * p.f
  if safeP + 1 == 5 and u == 16: symexTarget("hit")
proc fieldClosure(safeP: range[0'i64..1000'i64], o: Pair) =
  let k = proc (x: int): int = x + 1            ## a closure: untraceable body
  let u = o.f * o.f
  if safeP + 1 == 5 and u == 4 and k(1) == 2: symexTarget("hit")

proc elemOk(safeP: range[0'i64..1000'i64], q: seq[int]) =
  if q.len > 0:
    let u = q[0] * q[0]
    if safeP + 1 == 5 and u == 4: symexTarget("hit")
proc elemOkTwin(safeP: range[0'i64..1000'i64], q: seq[int]) =
  if q.len > 0 and q[0] < 1000 and q[0] > -1000:
    let u = q[0] * q[0]
    if safeP + 1 == 5 and u == 4 and safeP == 9: symexTarget("hit")
proc elemStore(safeP: range[0'i64..1000'i64], q: seq[int]) =
  var r = q
  if r.len > 0:
    r[0] = int(safeP)                           ## the element now holds safeP
    let u = r[0] * r[0]
    if safeP + 1 == 5 and u == 16: symexTarget("hit")

proc tupleOk(safeP: range[0'i64..1000'i64], t: (int, int)) =
  let u = t[0] * t[1]
  if safeP + 1 == 5 and u == 4: symexTarget("hit")
proc tupleOkTwin(safeP: range[0'i64..1000'i64], t: (int, int)) =
  if t[0] < 1000 and t[0] > -1000 and t[1] < 1000 and t[1] > -1000:
    let u = t[0] * t[1]
    if safeP + 1 == 5 and u == 4 and safeP == 3: symexTarget("hit")

proc callOk(safeP: range[0'i64..1000'i64], c: int) =
  let u = helper(c) * helper(c)
  if safeP + 1 == 5 and u == 4: symexTarget("hit")
proc callArg(safeP: range[0'i64..1000'i64], c: int) =
  let u = helper(int(safeP)) * helper(c)        ## the call reads safeP
  if safeP + 1 == 5 and u == 5 * (c + 1): symexTarget("hit")

template sat(fn: untyped): untyped =
  let r = pinFind(fn, tLabel("hit"))
  check r.status == sxSat
  check r.trusted
  r

template unsat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"))
  check r.status == sxUnsat

template promotes(fn: untyped; n: int) =
  let r = sat(fn)
  checkpoint astToStr(fn)
  check r.abstractions.len == n

suite "HRV-24b: intervals the wrap scan carries":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 631

  test "the build is unchecked, so the wrap scan runs":
    check buildSemantics.danger

  test "a local carries the hull of its values":
    promotes(localLen, 1)
    unsat(localLenTwin)
    promotes(localLoop, 0)

  test "a parse result has the int64 window":
    block:
      ## Not `trusted` on every witness: Z3's `str.to_int` and Nim's
      ## `parseInt` differ on a `_` separator (`seParseIntLaxSyntax`), so a
      ## witness that uses one is replay-gated. The promotion is the pin.
      let r = pinFind(parseOk, tLabel("hit"))
      check r.status == sxSat
      check r.abstractions.len == 1
    unsat(parseOkTwin)
    let w = pinFind(parseWrap, tLabel("hit"))
    check w.status == sxSat
    check w.abstractions.len == 0

  test "a seq length has [0, high(int)]":
    promotes(seqLenOk, 1)
    unsat(seqLenOkTwin)
    promotes(seqLenPlus, 0)

  test "a string length is below 2^62":
    promotes(lenPlus, 1)
    unsat(lenPlusTwin)
    promotes(lenPlusBig, 0)

suite "HRV-24b: a node over a non-int param bans what it reads":
  test "a field of a non-int param":
    promotes(fieldOk, 1)
    unsat(fieldOkTwin)
    promotes(fieldStore, 0)
    promotes(fieldClosure, 1)   ## HRV-24c: a lambda is traced, not a ban

  test "an element of a seq param":
    promotes(elemOk, 1)
    unsat(elemOkTwin)
    promotes(elemStore, 0)

  test "a component of a tuple param":
    promotes(tupleOk, 1)
    unsat(tupleOkTwin)

  test "a call result depends on its arguments":
    promotes(callOk, 1)
    promotes(callArg, 0)
