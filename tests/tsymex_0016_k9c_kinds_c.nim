## RFC-0016 K9c-c. Pins for the fe/ge/he error kinds: each SUT reaches its
## kind through `symexFind`. A kind that halts the run (`sevError`) is pinned by
## `pinDeclineJudge` (not trusted, the kind recorded, no walker fault); a kind
## that is a `sevHint` (the replay kinds, `hePtrFamily`, `heFreshnessCapExceeded`,
## `geDistinctBijectivitySkipped`) never taints the run, so it rides a verdict
## that may well be trusted, and `pinHint` records that it was named there.
## Both write the `pvDeclined` record naming `errorkind:<kind>`.
##
## Not pinned here, no program reaches them through `symexFind`:
##   * feConvDomainExcluded, feConvFloatToIntUndefined, feFloatWidth,
##     feTransparentArgNotInert, feTransparentResultUsed, geUnresolvedGeneric,
##     geVtableDispatch, hePtrArith, heUnsupportedVarRef: no producer
##     (errorkind.nim retires or reserves each and nothing under src/ emits it);
##     their deletion is W-64 (K10d).
##   * geConceptViolation: parse-time, on a stdlib concept whose resolved type
##     does not conform; Nim's own semchecker rejects such a call before the
##     macro sees it (tsymex_phase15_g6_concept_constraint says so).
##   * feEnumOrdinalUnresolved: the arm after `enumBody` is nil for an
##     enum-typed symbol (dsl_parser.nim `enumBody` resolution); no enum shape
##     Nim accepts defeats `getTypeInst` (tsymex_163rev_enum_valueshapes).
##   * heNilDerefMayBeCaught: stays scoped (setjmp builds only).
## Tried, shape not found yet (handoff): feExtractionFailed (crossPtrBoth is
## sxUnsat here), feReplayCrashed (a `quit` after the label records no hint),
## heNewFieldZeroUnsupported (array and distinct fields of a `ref` zero fine).
import std/[unittest, tables, strutils, os]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/runtime
import ./s8cu_helpers except show
import ./helpers/cr1_sharedenv_sut
import ./helpers/r10_closenv_sut

template ck(name: static string): CellKey = cellKey(axConstruct, "k9c/" & name)

proc pinHint[T](res: SymexResult[T]; name: static string; tgt: SymexTarget;
                kind: SymexErrorKind; file: string) =
  ## `kind` (a hint) was recorded on the verdict, and no walker fault was.
  var named = false
  var seen: seq[string]
  for e in res.errors:
    seen.add $e.kind
    if e.kind == weInternalWalkerFault:
      raise newException(PinFailure, "pinHint " & name &
                         ": an internal walker fault: " & e.msg)
    if e.kind == kind: named = true
  if not named:
    raise newException(PinFailure, "pinHint " & name & ": no " & $kind &
                       " was recorded; errors: " & seen.join(","))
  writePinRecord(PinRecord(testFile: file, entry: "symexFind", cell: ck(name),
    target: describeTarget(tgt), domain: "-", verdict: pvDeclined,
    walker: $res.status, declineKind: $kind,
    native: "not run: the kind is a hint on the verdict"))

template pinK(r: untyped; name: static string; tgt: SymexTarget;
              kind: SymexErrorKind; excluding: set[SymexErrorKind] = {}) =
  pinDeclineJudge(r, ck(name), tgt, kind, "tsymex_0016_k9c_kinds_c.nim",
                  "", excluding)

template pinH(r: untyped; name: static string; tgt: SymexTarget;
              kind: SymexErrorKind) =
  pinHint(r, name, tgt, kind, "tsymex_0016_k9c_kinds_c.nim")

const
  excludeAssert = withSymexSettings() do (s: var SymexSettings):
    s.defectExclusions.incl dkAssertionDefect
  lowCap = withSymexSettings() do (s: var SymexSettings):
    s.budget.maxInstantiationsPerProc = 2
  lowFreshCap = withSymexSettings() do (s: var SymexSettings):
    s.budget.maxFreshnessAssertions = 3
  noReplay = withSymexSettings() do (s: var SymexSettings):
    s.replay = false
  shortReplay = withSymexSettings() do (s: var SymexSettings):
    s.replayTimeoutMs = 300

# feDefectExcluded: a defect the settings exclude, on a path to the label.
proc assertF(x: int) =
  assert x > 0, "must be positive"

proc oomF(x: int) =
  if x > 0: raise newException(OutOfMemDefect, "k9c")
  symexTarget("hit")

# feHostUnadmitted: a host whose Z3 no verified row covers.
proc sutHost(v: int) =
  if v == 7: symexTarget("hit")

const hostOld = HostSemantics(pcre: peInterp, pcreVersion: "8.45", pcreJit: false,
                              z3: z3Other, z3Full: "4.12.2.0")

# feReplayTimedOut: an opaque body that runs past the replay bound.
proc spinBody(v: int) {.symexOpaque.} =
  if v > 5: sleep(3000)

proc sutSpin(v: int) =
  symexAssume(v > 5 and v < 100)
  spinBody(v)
  symexTarget("hit")

# geDistinctBarrier: a bodyless non-borrowed op on a distinct type.
type Meters = distinct float64

proc magicScale(a: Meters): bool {.importc: "magic_scale".}

proc useBarrier(m1: Meters): bool =
  if magicScale(m1): symexTarget("hit")
  result = true

# geDistinctBijectivitySkipped: a distinct type over a float base.
proc useMeters(m: Meters): bool =
  if float64(m) > 1.5: symexTarget("hit")
  result = true

# geInstantiationCapped: three instantiations of one generic under a cap of two.
proc szof[T](x: T): int = sizeof(T)

proc threeInsts(a: int8, b: int16, c: int32) =
  if szof(a) == 1 and szof(b) == 2 and szof(c) == 4: symexTarget("hit")

# heFreshnessCapExceeded: five `new int` on one path under a cap of three.
proc manyNews() =
  let a = new int
  let b = new int
  let c = new int
  let d = new int
  let e = new int
  if a[] == 0 or b[] == 0 or c[] == 0 or d[] == 0 or e[] == 0:
    symexTarget("hit")

# hePtrFamily: a `ptr` parameter read.
proc ptrRead(p: ptr int) =
  if p != nil and p[] == 5: symexTarget("hit")

# heUnsafeCast: a non-zero integer cast to a pointer.
proc nonzeroCast(k: int) =
  let p = cast[ptr int](8)
  if p.isNil: symexTarget("hit")

# heUnsupportedPointeeRead: a tuple field of a heap object holding a seq of tables.
type
  PCase = object
    ys: seq[Table[int, int]]
  PHeap = object
    tp: (int, PCase)
    n: int

proc mkHeap(): ref PHeap {.symexOpaque.} =
  discard

var heapSink: int

proc heapRead() =
  let p = mkHeap()
  if p != nil:
    heapSink = p.tp[0]
    symexTarget("hit")

suite "RFC-0016 K9c-c: fe/ge/he kinds":
  test "feDefectExcluded (an excluded AssertionDefect)":
    pinK(symexFind(assertF, tLabel("never_reached"), excludeAssert), "feDefectExcluded", tLabel("never_reached"), feDefectExcluded)
  test "feHostUnadmitted":
    overrideHostForTest(hostOld)
    try:
      pinK(symexFind(sutHost, tLabel("hit"), pinSettingsConst), "feHostUnadmitted", tLabel("hit"), feHostUnadmitted)
    finally:
      clearHostOverride()
  test "feOpaqueEffectHavoc":
    if hostAdmission().isSome: skipUnadmitted()
    else:
      mkShared()
      pinK(symexFind(sutShared, tLabel("t"), pinSettingsConst), "feOpaqueEffectHavoc", tLabel("t"), feOpaqueEffectHavoc)
  test "feReplayRefuted":
    if hostAdmission().isSome: skipUnadmitted()
    else:
      mkShared()
      pinH(symexFind(sutShared, tLabel("t"), pinSettingsConst), "feReplayRefuted", tLabel("t"), feReplayRefuted)
  test "feReplayTimedOut":
    pinH(symexFind(sutSpin, tLabel("hit"), shortReplay), "feReplayTimedOut", tLabel("hit"), feReplayTimedOut)
  test "feReplayDeclined":
    mkStartPtr()
    pinH(symexFind(sutStartPtr, tLabel("t"), pinSettingsConst), "feReplayDeclined", tLabel("t"), feReplayDeclined)
    gStartEnvPtr = nil
  test "geDistinctBarrier":
    pinK(symexFind(useBarrier, tLabel("hit"), noReplay), "geDistinctBarrier", tLabel("hit"), geDistinctBarrier)
  test "geDistinctBijectivitySkipped":
    pinH(symexFind(useMeters, tLabel("hit"), pinSettingsConst), "geDistinctBijectivitySkipped", tLabel("hit"), geDistinctBijectivitySkipped)
  test "geInstantiationCapped":
    pinK(symexFind(threeInsts, tLabel("hit"), lowCap), "geInstantiationCapped", tLabel("hit"), geInstantiationCapped)
  test "heFreshnessCapExceeded":
    pinH(symexFind(manyNews, tLabel("hit"), lowFreshCap), "heFreshnessCapExceeded", tLabel("hit"), heFreshnessCapExceeded)
  test "hePtrFamily":
    pinH(symexFind(ptrRead, tLabel("hit"), pinSettingsConst), "hePtrFamily", tLabel("hit"), hePtrFamily)
  test "heUnsafeCast":
    pinK(symexFind(nonzeroCast, tLabel("hit"), pinSettingsConst), "heUnsafeCast", tLabel("hit"), heUnsafeCast)
  test "heUnsupportedPointeeRead":
    pinK(symexFind(heapRead, tLabel("hit"), pinSettingsConst), "heUnsupportedPointeeRead", tLabel("hit"), heUnsupportedPointeeRead)
