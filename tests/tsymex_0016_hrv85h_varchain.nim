## RFC-0016 HRV-85h, the chain through a `var` formal into a by-value call.
##
## `tsymex_rfc0005_s8cq_byvalue9`'s `chain` shape (`vchain(gs)` with
## `vchain(v: var seq[int]) = gw(v)` and `gw(a: seq[int]) = (gs[0] = 50; a[0])`)
## is decided since HRV-85h, and exactly: `v` is handed the address of the
## module-level `gs`, which `gw` names, so `varGlobalAliasBinds` specialises
## `vchain` with `v` spelled as `gs`; the inner call is then `gw(gs)`, a
## by-value seq actual whose global `gw` writes elements of, and PRC-05c's
## `globalAliasBinds` specialises `gw` with `a` spelled as `gs`. One location
## by both names, as Nim's (the seq formal shares the payload).
##
## The twins below hold that rule to the cases where spelling the formal as
## the global would be wrong if the rule leaked: the callee writes a different
## element; the callee reads the formal before its write; the type is copied
## by value (an `int`, a one-word object), where the formal must stay the
## old value; and an object over three words, which Nim passes by address.
## Every verdict is compared with Nim's own run on the same inputs.
import std/[unittest, strutils, sets]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers except show

var natHits: HashSet[string]

template nat(call: untyped) =
  block:
    symexCaptureBegin()
    try:
      call
    except CatchableError:
      discard
    for h in symexCaptureEnd(): natHits.incl h

template pin(fn: typed; lbl: static string; nativeHit: bool;
             want: SymexStatusKind) =
  block:
    let r = pinFind(fn, tLabel(lbl))
    var parts: seq[string]
    for e in r.errors: parts.add $e.kind & ": " & e.msg
    checkpoint lbl & " " & $r.status & " [" & parts.join(", ") & "]"
    check (lbl in natHits) == nativeHit
    check r.status == want
    check not (nativeHit and r.status == sxUnsat)
    check not (not nativeHit and r.status == sxSat)

type
  Sm = object
    x: int
  Bg = object
    a, b, c, d: int

var gs1, gs2: seq[int]
var gI: int
var gSm: Sm
var gBg: Bg

proc gwElem(a: seq[int]): int = (gs1[1] = 50; a[0])
proc vchElem(v: var seq[int]): int = gwElem(v)
proc gwFirst(a: seq[int]): int =
  let t = a[0]
  gs2[0] = 50
  t
proc vchFirst(v: var seq[int]): int = gwFirst(v)
proc wI(a: int): int = (gI = 50; a)
proc vchI(v: var int): int = wI(v)
proc wSm(a: Sm): int = (gSm.x = 50; a.x)
proc vchSm(v: var Sm): int = wSm(v)
proc wBg(a: Bg): int = (gBg.a = 50; a.a)
proc vchBg(v: var Bg): int = wBg(v)

proc pElem(x: int) =
  if x == 50: return
  gs1 = @[x, 0]
  let r = vchElem(gs1)
  if r == 50: symexTarget("elem_r50")
  if r == x: symexTarget("elem_rx")
proc pFirst(x: int) =
  if x == 50: return
  gs2 = @[x]
  let r = vchFirst(gs2)
  if r == 50: symexTarget("first_r50")
  if r == x: symexTarget("first_rx")
proc pInt(x: int) =
  if x == 50: return
  gI = x
  let r = vchI(gI)
  if r == 50: symexTarget("int_r50")
  if r == x: symexTarget("int_rx")
proc pSm(x: int) =
  if x == 50: return
  gSm.x = x
  let r = vchSm(gSm)
  if r == 50: symexTarget("sm_r50")
  if r == x: symexTarget("sm_rx")
proc pBg(x: int) =
  if x == 50: return
  gBg.a = x
  let r = vchBg(gBg)
  if r == 50: symexTarget("bg_r50")
  if r == x: symexTarget("bg_rx")

for x in [1, 2, -3, 49, 51]:
  nat(pElem(x))
  nat(pFirst(x))
  nat(pInt(x))
  nat(pSm(x))
  nat(pBg(x))

suite "tsymex_0016_hrv85h_varchain":
  test "walker version floor":
    # RFC-0016 HRV-85h: a var formal over a global its callee names.
    check parseInt(symexWalkerVersion) >= 903
  test "a different element, a read before the write":
    pin(pElem, "elem_r50", false, sxUnsat)
    pin(pElem, "elem_rx", true, sxSat)
    pin(pFirst, "first_r50", false, sxUnsat)
    pin(pFirst, "first_rx", true, sxSat)
  test "a type copied by value stays the old value":
    pin(pInt, "int_r50", false, sxUnsat)
    pin(pInt, "int_rx", true, sxSat)
    pin(pSm, "sm_r50", false, sxUnsat)
    pin(pSm, "sm_rx", true, sxSat)
  test "an object over three words is the global's memory":
    pin(pBg, "bg_r50", true, sxSat)
    pin(pBg, "bg_rx", false, sxUnsat)
