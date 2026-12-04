## RFC-0016 HRV-24d: what HRV-24c kept declined by name in the unchecked wrap
## scan (`abstraction.nim`), at walker 701 (renumbered from 728). The file builds with
## `-d:danger` (its `.nim.cfg`, `--opt:none`, as `tsymex_0016_hrv24c_interval`):
## every runtime check off, signed overflow undefined, the wrap scan on.
##
## `r.abstractions.len` counts the params promoted to an unbounded Int. Before
## (walker 699) each promotion pin below promoted nothing:
##   addrCall      `setP(addr n)`: the callee only stores through its `ptr`
##                 formal (`p[] = -1000`), so `n` holds what it held or what
##                 the callee stores (`CallShape.ptrStores`)
##   addrCond      ... a store under a condition
##   addrChain     ... the callee hands the pointer on to such a callee
##   declDead      a declined statement: no path that executes it yields an
##                 exact verdict (the walk taints or halts it), so it no longer
##                 bans every int param
##   declLive      ... on a path the walk can take (the clean path's hit)
##   castDead      an unsafe cast: the walk halts the path at it
##   castLive      ... on a path the walk can take
## Each has a refuting twin that is exactly `sxUnsat` where the walk can give
## one (a live declined statement taints its path and an unsafe cast is
## recorded for the run, so `declLiveTwin` and `castDeadTwin` stay
## `sxUnknown`, by name, as before), and a declining twin where the interval must NOT be claimed: the
## callee keeps the pointer (`addrEscape`), or stores a value that wraps
## natively (`addrWide`). Every `sxSat` is replayed natively by `pinFind`.
##
## Kept by name: `q.len + a` over a seq (`seqLenPlus`: under `-d:danger` a
## `seq[int]` reaches `len == high(int)` natively, HRV-24e's probe pin). A
## callee returning its `ptr` formal promotes since HRV-24e (`addrEscape`);
## one storing it where no name follows it stays declined (HRV-24f).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

static:
  doAssert defined(danger), "tsymex_0016_hrv24d_interval builds with -d:danger"

type RS = object
  ## The declined statement is `r.a[^1] += 2`, an array element by `^k`
  ## (HRV-64d). Until HRV-64c it was `r.s[^1] += 2`, a seq's, now exact.
  a: array[2, int]

proc setP(p: ptr int) = p[] = -1000
proc setPIf(p: ptr int, c: bool) =
  if c: p[] = 7
proc setPP(p: ptr int) = setP(p)
proc retP(p: ptr int): ptr int = p
proc setMaxIf(p: ptr int, c: bool) =
  if c: p[] = high(int)

# ---- (1) a local whose address reaches a call --------------------------------

proc addrCall(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  setP(addr n)
  if a - n == 1005: symexTarget("hit")
proc addrCallTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  setP(addr n)
  if a - n == 1101: symexTarget("hit")          ## n == -1000 here
proc addrCond(s: string, a: range[0'i64..100'i64], c: bool) =
  var n = s.len
  setPIf(addr n, c)
  if a - n == 93 and c: symexTarget("hit")
proc addrCondTwin(s: string, a: range[0'i64..100'i64], c: bool) =
  var n = s.len
  setPIf(addr n, c)
  if a - n == 101: symexTarget("hit")           ## n >= 0 either way
proc addrChain(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  setPP(addr n)
  if a - n == 1005: symexTarget("hit")
proc addrChainTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  setPP(addr n)
  if a - n == 1101: symexTarget("hit")
proc addrEscape(s: string, a: range[0'i64..100'i64]) =
  ## The callee returns the pointer: a later store through it reaches `n`.
  ## HRV-24e: the result is one more name for `n`'s cell (the callee
  ## returns its formal bare), so its store is `n`'s value: promotes 1.
  var n = s.len
  let q = retP(addr n)
  q[] = -1000
  if a - n == 1005: symexTarget("hit")
proc addrEscapeTwin(s: string, a: range[0'i64..100'i64]) =
  var n = s.len
  let q = retP(addr n)
  q[] = -1000
  if a - n == 1101: symexTarget("hit")
proc addrEscapeWide(s: string, a: range[0'i64..100'i64], c: bool) =
  ## RFC-0016 HRV-24f (0). Observes `n`'s interval, not `a`'s range: the
  ## store through the returned pointer may be `high(int)`, so `a + n` may
  ## leave int64 and nothing promotes. Were the returned-formal edge
  ## missed, `n` would keep `s.len`'s hull and `a` would promote (1).
  var n = s.len
  let q = retP(addr n)
  if c: q[] = high(int)
  if a + n == 9 and not c: symexTarget("hit")
proc addrWide(s: string, a: range[0'i64..100'i64], c: bool) =
  ## The callee may store `high(int)`: `a + n` may leave int64 (undefined
  ## natively), so `n`'s hull holds no proof and nothing promotes.
  var n = s.len
  setMaxIf(addr n, c)
  if a + n == 9 and not c: symexTarget("hit")

# ---- (2) a declined statement or an unsafe cast ------------------------------

proc declDead(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a > 100:                                   ## dead: `a` is at most 100
    var r = RS(a: [1, 2])
    r.a[^1] += 2
  if a - n == 5: symexTarget("hit")
proc declDeadTwin(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a > 100:
    var r = RS(a: [1, 2])
    r.a[^1] += 2
  if a - n == 101: symexTarget("hit")
proc declLive(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a > 50:
    var r = RS(a: [1, 2])
    r.a[^1] += 2
  if a - n == 5: symexTarget("hit")
proc declLiveTwin(s: string, a: range[0'i64..100'i64]) =
  ## The taint keeps the run from `sxUnsat`: the declined statement's path
  ## carries on tainted, so the refutation is withheld by name.
  let n = s.len
  if a > 50:
    var r = RS(a: [1, 2])
    r.a[^1] += 2
  if a - n == 101: symexTarget("hit")
proc castDead(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a > 100:
    let p = cast[ptr int](a)
    p[] = 3
  if a - n == 5: symexTarget("hit")
proc castDeadTwin(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a > 100:
    let p = cast[ptr int](a)
    p[] = 3
  if a - n == 101: symexTarget("hit")
proc castLive(s: string, a: range[0'i64..100'i64]) =
  let n = s.len
  if a > 50:
    let p = cast[ptr int](a)
    p[] = 3
  if a - n == 5: symexTarget("hit")

# ---- (3) a seq length plus a value -------------------------------------------

proc seqLenPlus(q: seq[int], a: range[0'i64..100'i64]) =
  if q.len + a == 5: symexTarget("hit")        ## [0, high(int)]: unprovable

template sat(fn: untyped): untyped =
  let r = pinFind(fn, tLabel("hit"))
  check r.status == sxSat
  check r.trusted
  r

template unsat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"))
  checkpoint astToStr(fn)
  check r.status == sxUnsat

template declined(fn: untyped; k: SymexErrorKind) =
  let r = pinFind(fn, tLabel("hit"))
  checkpoint astToStr(fn)
  check r.status == sxUnknown
  check r.errors.named(k)

template promotes(fn: untyped; n: int) =
  let r = sat(fn)
  checkpoint astToStr(fn)
  for e in r.abstractions: checkpoint e.name & ": " & e.derivation
  check r.abstractions.len == n

suite "HRV-24d: a local whose address reaches a call":
  test "version floor":
    check parseInt(symexWalkerVersion) >= 701

  test "the build is unchecked, so the wrap scan runs":
    check buildSemantics.danger

  test "the callee only stores through its pointer":
    promotes(addrCall, 1)
    unsat(addrCallTwin)
    promotes(addrCond, 1)
    unsat(addrCondTwin)

  test "the callee hands the pointer on":
    promotes(addrChain, 1)
    unsat(addrChainTwin)

  test "the callee returns the pointer (HRV-24e), or stores what wraps":
    promotes(addrEscape, 1)
    unsat(addrEscapeTwin)
    promotes(addrEscapeWide, 0)   ## RFC-0016 HRV-24f (0): sees `n`
    promotes(addrWide, 0)

suite "HRV-24d: a declined statement or an unsafe cast bans nothing more":
  test "a declined statement":
    promotes(declDead, 1)
    unsat(declDeadTwin)
    promotes(declLive, 1)
    declined(declLiveTwin, feUnsupportedStmtKind)

  test "an unsafe cast":
    promotes(castDead, 1)
    promotes(castLive, 1)
    ## The parse records `heUnsafeCast` for the run, so no refutation of a
    ## body holding one is exact, dead path or not (as at walker 699).
    declined(castDeadTwin, heUnsafeCast)

suite "HRV-24d: kept declined by name (HRV-24e)":
  test "a seq length has only the type's window":
    promotes(seqLenPlus, 0)
