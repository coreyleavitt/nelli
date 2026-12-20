## RFC-0016 HRV-85g, a builtin bit set: an unwritten module-level
## `set[uint8]` (Nim's bit set, one bit-vector) mutated by `incl`/`excl`
## (and rebuilt by `gs = gs + {x}`), bare, through an object field, and
## through a positional tuple element. Its entry value lowered as an
## integer (the global's read carried no declared type), so the walk ended
## `weInternalWalkerFault` at the first `incl`.
##
## The HRV-85g observation rule (tsymex_0016_hrv85g_mutations): a bit
## set's `incl`/`excl` is non-observing (the old value flows only back into
## the set; no branch or raise depends on it), so a hit that only writes
## the set stays trusted, and a later read of it stays `rsAmbient`,
## untrusted, `feGlobalHavoc`. A local and a parameter bit set are the
## controls.
##
## A bit-set part of a global whose entry value is not modelled (an object
## or tuple holding a `ref` beside it, so `globalInitValue` takes it) is
## `phHavoc` like a scalar part (992): its read settles `rsAmbient`,
## untrusted, `feGlobalHavoc` naming the part, where it declined
## `feGlobalReadUnmodelled`.
import std/[unittest, strutils]
import nelli/symex
import nelli/smt/soundness
import ./s8cu_helpers

type
  BsObj = object
    s: set[uint8]
    k: int
  BsPair = (int, set[uint8])
  BrObj = object
    r: ref int
    s: set[uint8]
  BrPair = (ref int, set[uint8])

var gs: set[uint8]
var gob: BsObj
var gtp: BsPair
var gro: BrObj
var grt: BrPair

# ---- the controls: a local and a parameter bit set ----
proc localIncl(n: uint8) =
  var s: set[uint8]
  s.incl n
  if n == 4 and n in s: symexTarget("hit")
proc localInclNo(n: uint8) =
  var s: set[uint8]
  s.incl n
  if n == 4 and n notin s: symexTarget("hit")
proc addTo(s: var set[uint8]; n: uint8) = s.incl n
proc paramIncl(n: uint8) =
  var s: set[uint8]
  addTo(s, n)
  if n == 4 and n in s: symexTarget("hit")
proc paramInclNo(n: uint8) =
  var s: set[uint8]
  addTo(s, n)
  if n == 4 and n notin s: symexTarget("hit")

# ---- a bare global: write-only (non-observing) ----
proc gInclOnly(n: uint8) =
  gs.incl n
  if n == 4: symexTarget("hit")
proc gInclOnlyNo(n: uint8) =
  gs.incl n
  if n == 4 and n != 4: symexTarget("hit")
proc gInclCallOnly(n: uint8) =
  incl(gs, n)
  if n == 4: symexTarget("hit")
proc gInclCallOnlyNo(n: uint8) =
  incl(gs, n)
  if n == 4 and n != 4: symexTarget("hit")
proc gExclOnly(n: uint8) =
  gs.excl n
  if n == 4: symexTarget("hit")
proc gExclOnlyNo(n: uint8) =
  gs.excl n
  if n == 4 and n != 4: symexTarget("hit")

# ---- a bare global: a later read ----
proc gInclRead(n: uint8) =
  gs.incl n
  if n == 4 and 9'u8 in gs: symexTarget("hit")
proc gInclReadNo(n: uint8) =
  gs.incl n
  if n == 4 and n notin gs: symexTarget("hit")
proc gExclRead(n: uint8) =
  gs.excl n
  if n == 4 and 9'u8 in gs: symexTarget("hit")
proc gExclReadNo(n: uint8) =
  gs.excl n
  if n == 4 and n in gs: symexTarget("hit")
proc gUnion(n: uint8) =
  gs = gs + {n}
  if n == 4 and 9'u8 in gs: symexTarget("hit")
proc gUnionNo(n: uint8) =
  gs = gs + {n}
  if n == 4 and n notin gs: symexTarget("hit")

# ---- a field-only chain: an object field, a tuple element ----
proc obInclOnly(n: uint8) =
  gob.s.incl n
  if n == 4: symexTarget("hit")
proc obInclOnlyNo(n: uint8) =
  gob.s.incl n
  if n == 4 and n != 4: symexTarget("hit")
proc obExclOnly(n: uint8) =
  gob.s.excl n
  if n == 4: symexTarget("hit")
proc obExclOnlyNo(n: uint8) =
  gob.s.excl n
  if n == 4 and n != 4: symexTarget("hit")
proc obInclRead(n: uint8) =
  gob.s.incl n
  if n == 4 and 9'u8 in gob.s: symexTarget("hit")
proc obInclReadNo(n: uint8) =
  gob.s.incl n
  if n == 4 and n notin gob.s: symexTarget("hit")
proc tpInclOnly(n: uint8) =
  gtp[1].incl n
  if n == 4: symexTarget("hit")
proc tpInclOnlyNo(n: uint8) =
  gtp[1].incl n
  if n == 4 and n != 4: symexTarget("hit")
proc tpExclOnly(n: uint8) =
  gtp[1].excl n
  if n == 4: symexTarget("hit")
proc tpExclOnlyNo(n: uint8) =
  gtp[1].excl n
  if n == 4 and n != 4: symexTarget("hit")
proc tpInclRead(n: uint8) =
  gtp[1].incl n
  if n == 4 and 9'u8 in gtp[1]: symexTarget("hit")
proc tpInclReadNo(n: uint8) =
  gtp[1].incl n
  if n == 4 and n notin gtp[1]: symexTarget("hit")

# ---- a bit-set part of a global holding a ref (entry value not modelled) ----
proc roRead(n: uint8) =
  if n in gro.s and n == 9: symexTarget("hit")
proc roReadNo(n: uint8) =
  if n in gro.s and n notin gro.s: symexTarget("hit")
proc roInclOnly(n: uint8) =
  gro.s.incl n
  if n == 4: symexTarget("hit")
proc roInclOnlyNo(n: uint8) =
  gro.s.incl n
  if n == 4 and n != 4: symexTarget("hit")
proc rtRead(n: uint8) =
  if n in grt[1] and n == 9: symexTarget("hit")
proc rtReadNo(n: uint8) =
  if n in grt[1] and n notin grt[1]: symexTarget("hit")

proc havocNames(errs: seq[SymexErrorInfo]; part: string): bool =
  ## Some path-tainting `feGlobalHavoc` names `part` exactly.
  for e in errs:
    if e.kind == feGlobalHavoc and taintsRun(e) and
       ("module-level variable '" & part & "' is read") in e.msg:
      return true

template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-85g: a local and a parameter bit set (controls)":
  test "a local incl":
    let r = pinFind(localIncl, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat localInclNo
  test "a var parameter incl":
    let r = pinFind(paramIncl, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat paramInclNo

suite "RFC-0016 HRV-85g: a non-observing mutation of a bit-set global":
  test "an incl":
    let r = pinFind(gInclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    check not r.errors.named(weInternalWalkerFault)
    unsat gInclOnlyNo
  test "an incl in call form":
    let r = pinFind(gInclCallOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat gInclCallOnlyNo
  test "an excl":
    let r = pinFind(gExclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat gExclOnlyNo

suite "RFC-0016 HRV-85g: a bit-set global read after its mutation":
  test "an incl then a read":
    gs = {9'u8}   # the host's value is what the replay child holds
    let r = pinFind(gInclRead, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)
    check not r.errors.named(weInternalWalkerFault)
    unsat gInclReadNo
  test "an excl then a read":
    gs = {9'u8}
    let r = pinFind(gExclRead, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)
    unsat gExclReadNo
  test "a union assigned back, then a read":
    gs = {9'u8}
    let r = pinFind(gUnion, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)
    unsat gUnionNo

suite "RFC-0016 HRV-85g: a bit set in a global's field or tuple element":
  test "an object field's incl":
    let r = pinFind(obInclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat obInclOnlyNo
  test "an object field's excl":
    let r = pinFind(obExclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat obExclOnlyNo
  test "an object field's incl then a read":
    gob = BsObj(s: {9'u8}, k: 0)
    let r = pinFind(obInclRead, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)
    unsat obInclReadNo
  test "a tuple element's incl":
    let r = pinFind(tpInclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tpInclOnlyNo
  test "a tuple element's excl":
    let r = pinFind(tpExclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tpExclOnlyNo
  test "a tuple element's incl then a read":
    gtp = (0, {9'u8})
    let r = pinFind(tpInclRead, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)
    unsat tpInclReadNo

suite "RFC-0016 HRV-85g: a bit-set part of a global holding a ref":
  test "an object field's read is havoc, naming gro.s":
    gro = BrObj(r: nil, s: {9'u8})   # the host's value the replay reads
    let r = pinFind(roRead, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check havocNames(r.errors, "gro.s")
    check not r.errors.named(feGlobalReadUnmodelled)
  test "an object field's infeasible read is a trusted unsat":
    let r = pinFind(roReadNo, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxUnsat
    check r.trusted
  test "an object field's incl stays trusted":
    let r = pinFind(roInclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat roInclOnlyNo
  test "a tuple element's read is havoc, naming grt[1]":
    grt = (nil, {9'u8})
    let r = pinFind(rtRead, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check havocNames(r.errors, "grt[1]")
    check not havocNames(r.errors, "grt.")
    check not r.errors.named(feGlobalReadUnmodelled)
  test "a tuple element's infeasible read is a trusted unsat":
    let r = pinFind(rtReadNo, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxUnsat
    check r.trusted

suite "RFC-0016 HRV-85g, a builtin bit set: the walker version":
  test "a version floor":
    # RFC-0016 HRV-85g, a bit set (990->991): a bit-set global's read is a
    # value of its declared type; its incl/excl is no read of it.
    check parseInt(symexWalkerVersion) >= 991
    # RFC-0016 HRV-85g, a bit-set part (991->992): a bit-set part of a
    # global holding a ref is havoc, not a decline.
    check parseInt(symexWalkerVersion) >= 992
