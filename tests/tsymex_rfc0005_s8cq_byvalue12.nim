## RFC-0005 slice S8cq, item 1 -- a by-value formal and the memory Nim shares.
##
## Nim passes a formal by address when its type is over three words, a seq, a
## string, a set or an inheritable or `{.byref.}` object, and the walk binds it to
## a copy, so a write the callee makes through another name is read back through
## the formal natively and not in the walk: a false `sxUnsat` on the value it
## wrote and a false `sxSat` on the old one. The rule is inverted: a call is
## decided only when the type is on the allowlist (`typeCopiedByValue`, pinned on
## nine settings in `tsymex_rfc0005_s8cq_native`), or the callee with everything
## it reaches is proved to write nothing the actual could be (`byValueWritten`).
## Everything else declines; the exact model belongs to RFC-0016.
##
## A local's memory has no other name but a pointer to it, and S8bs keeps that cell
## and the formal one location, so a local actual stays decided; a formal whose
## address the callee takes, a routine actual, and a `var` of the same local decline.
##
## `l08` and `l09` (`wp(addr s, s)`, the pointer written as a seq element) are
## exact since RFC-0016 PRC-05e (walker 742): native reads 50 through the formal
## on c and cpp, orc and arc, default, `-d:release` and `-d:danger`. The four
## that still decline are deterministic natively on all twelve builds (each hits
## its first label), so each is a designable gap, not a hazard: `l01`/`l02` the
## address of a by-address formal (the caller's live local, not freed memory),
## `l06` a proc value bound to a known closure literal, `l07` the `var` and the
## by-value formal of one seq (the payload is shared; the write precedes the read).
##
## `l07` is exact since RFC-0016 PRC-05e-c (this row): `wv(s, s)` passes the
## `var` formal by address, so the by-value formal is read through it
## (`ptrAliasBinds`); `l10` reads before and after the write (x, then 50).
## `l11` (a whole assignment through the `var` formal) frees the payload the
## by-value formal names and stays declined; it is not run natively (a read
## of freed memory).
##
## `l01` and `l02` are exact since this row too: `O4` is over three words, so
## Nim passes the formal by address (`cgPassedByAddress`) and `unsafeAddr
## a.x` is the caller's `o.x`, live with the caller's frame (measured on the
## twelve builds: each hits its first label). The walk passes such a formal
## as the actual's location (`addrTakenArrayFormal`, S8ch's). `l12`/`l13` are
## the same shapes over `O1`, which Nim copies at the call: the address is
## the callee's copy, dead after the return, and stays declined; not run
## natively (a read or write of a returned frame).
##
## `l06` is exact since this row too: `c` can only hold one lambda, which
## captures `s` (`closureLetLambda`), so the callee is specialised with the
## lambda's body where it calls `cb` (`procActualBinds`) and its by-value
## formal spelled as `s` (`ptrAliasBinds`): Nim passes the seq by address and
## the lambda writes one of its elements. `l14` reads before and after the
## call (x, then 50). `l15` (the lambda assigns `s` whole) frees the payload
## the formal names and stays declined; it is not run natively.
## `l16` hands the by-address `O4` formal on to `keepP` (`midP(a) =
## keepP(a)`): natively the caller's field, hit on the twelve builds, but
## declined (a gap of this row: only the callee that takes the address passes
## its formal as the actual's location).
##
## `l16` is exact since RFC-0016 PRC-05e-d: a by-address formal handed on
## unchanged to a formal that is itself the actual's location is one too
## (`addrTakenArrayFormal`, transitively; the call site admits the formal,
## `handedOnFormalIsActual`). `l17` is a two-hop chain (`midP2`), `l20` a
## recursive one (`midR`): each hits `_w` natively. `l18` (`midP1` over `O1`,
## copied at each hop) keeps its decline: the address is a dead copy; not run
## natively. `l19` (`pa(a)[] = 7` in the middle) and `l21` (`(unsafeAddr
## a.x)[] = 7` in the middle) read 7 then 50 natively but stay declined: a
## pointer into the middle routine's formal, now a `var` the walk copies in
## and out, is S8bh's unknown-origin pointer (and S8bs's element cell for
## `l21`), row PRC-05e-e.
##
## Since RFC-0016 PRC-05e-e `l24` (`midRd`: `pa(a)[] = 7; a.x`) and `l19` are
## exact: `pa(a)` is the field cell `pa` took, carried to the middle routine
## and equal to it in the path condition (`framePartCellIs`). `l22` and `l23`
## were already exact. `l25` (`O1`, copied; natively `_n`) and `l26`/`l27` (a
## nested closure taking `unsafeAddr a.x`; natively `l26_n`, `l27_w`) stay
## declined. Since PRC-05e-f `l21` and `l29` (a plain local: `addr o.x`, then
## `keepP(o)`) are exact: a whole variable whose only cells are field cells,
## handed to a by-address formal, carries them under the formal's name.
import std/[unittest, strutils, sets]
from ./s8cu_helpers import pinFind
import nelli
import nelli/symex
import nelli/smt/canonicalize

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
  ## Nim's own answer on the input loop above, then the walker's. Neither may
  ## contradict the other: `sxUnknown` is the decline RFC-0016 inherits.
  block:
    let r = symexFind(fn, tLabel(lbl))
    var parts: seq[string]
    for e in r.errors: parts.add $e.kind & ": " & e.msg
    checkpoint lbl & " " & $r.status & " [" & parts.join(", ") & "]"
    check (lbl in natHits) == nativeHit
    check r.status == want
    check not (nativeHit and r.status == sxUnsat)
    check not (not nativeHit and r.status == sxSat)

template pinFree(fn: typed; lbl: static string; want: SymexStatusKind) =
  ## As `pin`, for a shape Nim gives no one answer on: only the decline holds.
  block:
    let r = symexFind(fn, tLabel(lbl))
    checkpoint lbl & " " & $r.status
    check r.status == want
type
  O4 = object
    x, b, c, d: int
  O1 = object
    x: int
var gs: seq[int]
var gO4: O4
var gPi: ptr int
var gPs: ptr seq[int]
var gR: ref seq[int]
proc pa(a: O4): ptr int = unsafeAddr a.x
proc keepP(a: O4) = gPi = unsafeAddr a.x
proc pa1(a: O1): ptr int = unsafeAddr a.x
proc keepP1(a: O1) = gPi = unsafeAddr a.x
proc midP(a: O4) = keepP(a)
proc midP2(a: O4) = midP(a)
proc midP1(a: O1) = keepP1(a)
proc midW(a: O4) =
  pa(a)[] = 7
  keepP(a)
proc midU(a: O4) =
  (unsafeAddr a.x)[] = 7
  keepP(a)
proc midE(a: O4) = gPi = pa(a)
proc midEU(a: O4) =
  let p = unsafeAddr a.x
  gPi = p
proc midRd(a: O4): int =
  pa(a)[] = 7
  a.x
proc midW1(a: O1) =
  pa1(a)[] = 7
proc midN(a: O4) =
  let f = proc () = (unsafeAddr a.x)[] = 7
  f()
proc midN2(a: O4): int =
  let f = proc () = (unsafeAddr a.x)[] = 7
  f()
  a.x
proc midR(a: O4; n: int) =
  if n > 0: midR(a, n - 1)
  else: keepP(a)
proc wg(a: seq[int]): int = (gs[0] = 50; a[0])
proc wvia(a: seq[int]): int = (gPs[][0] = 50; a[0])
proc wcell(a: seq[int]): int = (gPi[] = 50; a[0])
proc wcb(cb: proc (); a: seq[int]): int = (cb(); a[0])
proc wcbr(cb: proc (); a: seq[int]): int =
  let r = a[0]
  cb()
  r + a[0]
proc wv(v: var seq[int]; a: seq[int]): int = (v[0] = 50; a[0])
proc wvr(v: var seq[int]; a: seq[int]): int =
  let r = a[0]
  v[0] = 50
  r + a[0]
proc wvw(v: var seq[int]; a: seq[int]): int = (v = @[50]; a[0])
proc wp(p: ptr seq[int]; a: seq[int]): int = (p[][0] = 50; a[0])
proc inner(a: seq[int]): int = (gPi[] = 50; a[0])
proc mid(a: seq[int]): int = inner(a)
proc wrR(a: seq[int]): int = (gR[][0] = 50; a[0])
proc l01(x: int) =
  if x == 50: return
  var o = O4(x: x)
  pa(o)[] = 50
  if o.x == 50: symexTarget("l01_w")
  else: symexTarget("l01_n")
proc l02(x: int) =
  if x == 50: return
  var o = O4(x: x)
  keepP(o)
  o.x = 50
  if gPi[] == 50: symexTarget("l02_w")
  else: symexTarget("l02_n")
proc l03(x: int) =
  if x == 50: return
  var s = @[x]
  gs = @[1]
  let r = wg(s)
  if r == x: symexTarget("l03_x")
  else: symexTarget("l03_n")
proc l04(x: int) =
  if x == 50: return
  var s = @[x]
  gPs = addr s
  let r = wvia(s)
  if r == 50: symexTarget("l04_50")
  else: symexTarget("l04_n")
proc l05(x: int) =
  if x == 50: return
  var s = @[x]
  gPi = addr s[0]
  let r = wcell(s)
  if r == 50: symexTarget("l05_50")
  else: symexTarget("l05_n")
proc l06(x: int) =
  if x == 50: return
  var s = @[x]
  let c = proc () = s[0] = 50
  let r = wcb(c, s)
  if r == 50: symexTarget("l06_50")
  else: symexTarget("l06_n")
proc l07(x: int) =
  if x == 50: return
  var s = @[x]
  let r = wv(s, s)
  if r == 50: symexTarget("l07_50")
  else: symexTarget("l07_n")
proc l08(x: int) =
  if x == 50: return
  var s = @[x]
  let r = wp(addr s, s)
  if r == 50: symexTarget("l08_50")
  else: symexTarget("l08_n")
proc l09(x: int) =
  if x == 50: return
  var s = @[x]
  let p = addr s
  let r = wp(p, s)
  if r == 50: symexTarget("l09_50")
  else: symexTarget("l09_n")
proc l10(x: int) =
  if x == 50 or x > 1000 or x < -1000: return
  var s = @[x]
  let r = wvr(s, s)
  if r == x + 50: symexTarget("l10_x50")
  else: symexTarget("l10_n")
proc l11(x: int) =
  if x == 50: return
  var s = @[x]
  let r = wvw(s, s)
  if r == 50: symexTarget("l11_50")
  else: symexTarget("l11_n")
proc l12(x: int) =
  if x == 50: return
  var o = O1(x: x)
  pa1(o)[] = 50
  if o.x == 50: symexTarget("l12_w")
  else: symexTarget("l12_n")
proc l13(x: int) =
  if x == 50: return
  var o = O1(x: x)
  keepP1(o)
  o.x = 50
  if gPi[] == 50: symexTarget("l13_w")
  else: symexTarget("l13_n")
proc l14(x: int) =
  if x == 50 or x > 1000 or x < -1000: return
  var s = @[x]
  let c = proc () = s[0] = 50
  let r = wcbr(c, s)
  if r == x + 50: symexTarget("l14_x50")
  else: symexTarget("l14_n")
proc l15(x: int) =
  if x == 50: return
  var s = @[x]
  let c = proc () = s = @[50]
  let r = wcb(c, s)
  if r == 50: symexTarget("l15_50")
  else: symexTarget("l15_n")
proc l16(x: int) =
  if x == 50: return
  var o = O4(x: x)
  midP(o)
  o.x = 50
  if gPi[] == 50: symexTarget("l16_w")
  else: symexTarget("l16_n")
proc l17(x: int) =
  if x == 50: return
  var o = O4(x: x)
  midP2(o)
  o.x = 50
  if gPi[] == 50: symexTarget("l17_w")
  else: symexTarget("l17_n")
proc l18(x: int) =
  if x == 50: return
  var o = O1(x: x)
  midP1(o)
  o.x = 50
  if gPi[] == 50: symexTarget("l18_w")
  else: symexTarget("l18_n")
proc l19(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  midW(o)
  let r = o.x
  o.x = 50
  if r == 7 and gPi[] == 50: symexTarget("l19_w")
  else: symexTarget("l19_n")
proc l21(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  midU(o)
  let r = o.x
  o.x = 50
  if r == 7 and gPi[] == 50: symexTarget("l21_w")
  else: symexTarget("l21_n")
proc l20(x: int) =
  if x == 50: return
  var o = O4(x: x)
  midR(o, 2)
  o.x = 50
  if gPi[] == 50: symexTarget("l20_w")
  else: symexTarget("l20_n")
proc l22(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  midE(o)
  gPi[] = 7
  let r = o.x
  o.x = 50
  if r == 7 and gPi[] == 50: symexTarget("l22_w")
  else: symexTarget("l22_n")
proc l23(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  midEU(o)
  gPi[] = 7
  if o.x == 7: symexTarget("l23_w")
  else: symexTarget("l23_n")
proc l24(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  let r = midRd(o)
  if r == 7 and o.x == 7: symexTarget("l24_w")
  else: symexTarget("l24_n")
proc l25(x: int) =
  if x == 50 or x == 7: return
  var o = O1(x: x)
  midW1(o)
  if o.x == 7: symexTarget("l25_w")
  else: symexTarget("l25_n")
proc l26(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  midN(o)
  if o.x == 7: symexTarget("l26_w")
  else: symexTarget("l26_n")
proc l27(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  let r = midN2(o)
  if r == 7 and o.x == x: symexTarget("l27_w")
  else: symexTarget("l27_n")
proc l29(x: int) =
  if x == 50 or x == 7: return
  var o = O4(x: x)
  let p = addr o.x
  p[] = 7
  keepP(o)
  let r = o.x
  o.x = 50
  if r == 7 and gPi[] == 50: symexTarget("l29_w")
  else: symexTarget("l29_n")
var gPR: ptr ref int
proc wPR(a: ref int): int =
  new gPR[]
  gPR[][] = 50
  a[]

for x in [1, 2]:
  nat(l01(x))
  nat(l02(x))
  nat(l03(x))
  nat(l04(x))
  nat(l05(x))
  nat(l06(x))
  nat(l07(x))
  nat(l08(x))
  nat(l09(x))
  nat(l10(x))
  nat(l14(x))
  nat(l16(x))
  nat(l17(x))
  nat(l19(x))
  nat(l20(x))
  nat(l21(x))
  nat(l22(x))
  nat(l23(x))
  nat(l24(x))
  nat(l25(x))
  nat(l26(x))
  nat(l27(x))
  nat(l29(x))

suite "tsymex_rfc0005_s8cq_byvalue12":
  test "verdicts against Nim":
    pin(l01, "l01_w", true, sxSat)
    pin(l01, "l01_n", false, sxUnsat)
    pin(l02, "l02_w", true, sxSat)
    pin(l02, "l02_n", false, sxUnsat)
    pin(l03, "l03_x", true, sxSat)
    pin(l03, "l03_n", false, sxUnsat)
    pin(l04, "l04_50", true, sxSat)
    pin(l04, "l04_n", false, sxUnsat)
    pin(l05, "l05_50", true, sxSat)
    pin(l05, "l05_n", false, sxUnsat)
    pin(l06, "l06_50", true, sxSat)
    pin(l06, "l06_n", false, sxUnsat)
    pin(l14, "l14_x50", true, sxSat)
    pin(l14, "l14_n", false, sxUnsat)
    pinFree(l15, "l15_50", sxUnknown)
    pinFree(l15, "l15_n", sxUnknown)
    check parseInt(symexWalkerVersion) >= 751  # RFC-0016 PRC-05e-d
    pin(l16, "l16_w", true, sxSat)
    pin(l16, "l16_n", false, sxUnsat)
    pin(l17, "l17_w", true, sxSat)
    pin(l17, "l17_n", false, sxUnsat)
    pinFree(l18, "l18_w", sxUnknown)
    pinFree(l18, "l18_n", sxUnknown)
    pin(l19, "l19_w", true, sxSat)
    pin(l19, "l19_n", false, sxUnsat)
    pin(l20, "l20_w", true, sxSat)
    pin(l20, "l20_n", false, sxUnsat)
    pin(l21, "l21_w", true, sxSat)
    pin(l21, "l21_n", false, sxUnsat)
    pin(l22, "l22_w", true, sxSat)
    pin(l22, "l22_n", false, sxUnsat)
    pin(l23, "l23_w", true, sxSat)
    pin(l23, "l23_n", false, sxUnsat)
    pin(l24, "l24_w", true, sxSat)
    pin(l24, "l24_n", false, sxUnsat)
    pin(l25, "l25_w", false, sxUnknown)
    pin(l25, "l25_n", true, sxUnknown)
    pin(l26, "l26_w", false, sxUnknown)
    pin(l26, "l26_n", true, sxUnknown)
    pin(l27, "l27_w", true, sxUnknown)
    pin(l27, "l27_n", false, sxUnknown)
    pin(l29, "l29_w", true, sxSat)
    pin(l29, "l29_n", false, sxUnsat)
    pin(l07, "l07_50", true, sxSat)
    pin(l07, "l07_n", false, sxUnsat)
    pin(l08, "l08_50", true, sxSat)
    pin(l08, "l08_n", false, sxUnsat)
    pin(l09, "l09_50", true, sxSat)
    pin(l09, "l09_n", false, sxUnsat)
    pin(l10, "l10_x50", true, sxSat)
    pin(l10, "l10_n", false, sxUnsat)
    pinFree(l11, "l11_50", sxUnknown)
    pinFree(l11, "l11_n", sxUnknown)
    pinFree(l12, "l12_w", sxUnknown)
    pinFree(l12, "l12_n", sxUnknown)
    pinFree(l13, "l13_w", sxUnknown)
    pinFree(l13, "l13_n", sxUnknown)

  test "K9 records: PRC-05e-d/e/f verdicts judged natively (pinFind)":
    ## The closed rows PRC-05e-d, -e and -f pin this file; `pinFind` runs
    ## each definite verdict natively and writes its K9 record.
    check pinFind(l16, tLabel("l16_w")).status == sxSat
    check pinFind(l16, tLabel("l16_n")).status == sxUnsat
    check pinFind(l17, tLabel("l17_w")).status == sxSat
    check pinFind(l17, tLabel("l17_n")).status == sxUnsat
    check pinFind(l19, tLabel("l19_w")).status == sxSat
    check pinFind(l19, tLabel("l19_n")).status == sxUnsat
    check pinFind(l20, tLabel("l20_w")).status == sxSat
    check pinFind(l20, tLabel("l20_n")).status == sxUnsat
    check pinFind(l21, tLabel("l21_w")).status == sxSat
    check pinFind(l21, tLabel("l21_n")).status == sxUnsat
    check pinFind(l22, tLabel("l22_w")).status == sxSat
    check pinFind(l22, tLabel("l22_n")).status == sxUnsat
    check pinFind(l23, tLabel("l23_w")).status == sxSat
    check pinFind(l23, tLabel("l23_n")).status == sxUnsat
    check pinFind(l24, tLabel("l24_w")).status == sxSat
    check pinFind(l24, tLabel("l24_n")).status == sxUnsat
    check pinFind(l29, tLabel("l29_w")).status == sxSat
    check pinFind(l29, tLabel("l29_n")).status == sxUnsat
