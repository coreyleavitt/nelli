## RFC-0016 K9c-c. Pins for the fe/ge/he error kinds: each SUT reaches its
## kind through `symexFind`. A kind that halts the run (`sevError`) is pinned by
## `pinDeclineJudge` (not trusted, the kind recorded, no walker fault); a kind
## that is a `sevHint` (the replay kinds, `hePtrFamily`, `heFreshnessCapExceeded`,
## `geDistinctBijectivitySkipped`) never taints the run, so it rides a verdict
## that may well be trusted, and `pinHintJudge` records that it was named there.
## Both write the `pvDeclined` record naming `errorkind:<kind>`.
##
## Not pinned here, no program reaches them through `symexFind`:
##   * feConvDomainExcluded, feConvFloatToIntUndefined, feFloatWidth,
##     feTransparentArgNotInert, feTransparentResultUsed, geUnresolvedGeneric,
##     geVtableDispatch, hePtrArith, heUnsupportedVarRef: no producer
##     (errorkind.nim retires or reserves each and nothing under src/ emits it);
##     their deletion is W-64 (K10d).
##   * feEnumOrdinalUnresolved: the arm after `enumBody` (dsl_parser.nim:13915) is
##     reached only when `getTypeInst` of an enum-typed symbol lands on no
##     enum body; seven shapes probed (holey enum through a generic `T: enum`
##     and `T.high`, an alias, a const, a set literal, a generic object field,
##     a call argument) all resolve (tsymex_163rev_enum_valueshapes agrees).
##   * heNilDerefMayBeCaught: stays scoped. It is produced only in an
##     `--exceptions:setjmp` build (walk_expr.nim); its pin is
##     tsymex_rfc0005_s8cu_nil_setjmp on linux-c, and the allowlist entry
##     already applies only to the rows that cannot build it (rows=).
## geConceptViolation is pinned on `Natural`, a `range` that Nim accepts for
## `T: SomeInteger` but whose repr is not in the concept's name table
## (dsl_parser.nim:26389): a valid program declined (a precision gap).
import std/[unittest, tables, strutils, os]
import nelli
import nelli/symex
import nelli/smt/types
import nelli/smt/runtime
import ./s8cu_helpers except show
import ./helpers/cr1_sharedenv_sut
import ./helpers/r10_closenv_sut

template ck(name: static string): CellKey = cellKey(axConstruct, "k9c/" & name)

template pinK(r: untyped; name: static string; tgt: SymexTarget;
              kind: SymexErrorKind; excluding: set[SymexErrorKind] = {}) =
  pinDeclineJudge(r, ck(name), tgt, kind, "tsymex_0016_k9c_kinds_c.nim",
                  "", excluding)

template pinH(r: untyped; name: static string; tgt: SymexTarget;
              kind: SymexErrorKind) =
  pinHintJudge(r, ck(name), tgt, kind, "tsymex_0016_k9c_kinds_c.nim")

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

# feExtractionFailed: one address held at an int and a bool sort, both constrained.
proc extractBoth(a: ptr int; b: ptr bool) =
  if a != nil and b != nil and cast[pointer](a) == cast[pointer](b) and
     a[] == 5 and b[]:
    symexTarget("hit")

# feReplayCrashed: a lossy winner whose real run ends its process off the label.
type R2Stub = object
  kind: int
  a: int
  b: int

proc lossyCrash(v: R2Stub) =
  if v.a == 5:
    symexTarget("hit")
  else:
    quit(9)

# heNewFieldZeroUnsupported: `new` of a ref whose field holds a seq of tables.
type
  ZDist = object
    ys: seq[Table[int, int]]
    x: int
  ZBox = ref object
    items: ZDist
    v: int

proc newZeroField(n: int) =
  let b = ZBox(v: n)
  if b.items.x == 7 and n == 1: symexTarget("hit")

# geConceptViolation: a `Natural` (a range) bound to `T: SomeInteger`.
proc gtInt[T: SomeInteger](x: T): bool = x > T(3)

proc useNatural(v: Natural) =
  if gtInt(v): symexTarget("hit")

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
  test "feExtractionFailed":
    pinK(symexFind(extractBoth, tLabel("hit"), pinSettingsConst), "feExtractionFailed", tLabel("hit"), feExtractionFailed)
  test "feReplayCrashed":
    pinH(symexFind(lossyCrash, tLabel("hit"), pinSettingsConst), "feReplayCrashed", tLabel("hit"), feReplayCrashed)
  test "heNewFieldZeroUnsupported":
    pinK(symexFind(newZeroField, tLabel("hit"), pinSettingsConst), "heNewFieldZeroUnsupported", tLabel("hit"), heNewFieldZeroUnsupported)
  test "geConceptViolation":
    pinK(symexFind(useNatural, tLabel("hit"), pinSettingsConst), "geConceptViolation", tLabel("hit"), geConceptViolation)
