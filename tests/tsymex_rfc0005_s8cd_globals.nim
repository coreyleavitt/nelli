## RFC-0005 S8cd -- globals: a pointer of unknown origin over a global's
## entry cell (item 2), case-object globals (item 3), and a receiver read
## as a receiver (item 5).
##
## Every expectation is Nim's: the "nim" tests run the SUT natively with the
## global set up as the walker's candidate needs it, and the walker's verdict
## must not contradict the labels that run reached.
##
## RFC-0005 S8cm: part 1 of 2 of this suite, with
## `tsymex_rfc0005_s8cd_globals_b`. Split so that each part compiles and runs
## in under 60 s on the Windows legs (the whole file took 68 s).

import std/[unittest, strutils, sets]
import nelli/symex
import nelli/smt/canonicalize
import nelli/smt/soundness
from ./s8cu_helpers import pinFind
import nelli/engine/markers

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs: parts.add $e.kind & "/" & $e.severity & ": " & e.msg
  "[" & parts.join(", ") & "]"

proc hasKind(errs: seq[SymexErrorInfo], k: SymexErrorKind): bool =
  for e in errs:
    if e.kind == k: return true
  false

template candidate(fn: typed, lbl: string) =
  ## Reachable for some entry value: never `sxUnsat`, never a fault. The hit
  ## needs an entry value the replay does not set, so `feGlobalHavoc`.
  block:
    let r = pinFind(fn, tLabel(lbl))
    checkpoint lbl & " " & $r.status & " " & show(r.errors)
    check r.status in {sxSat, sxUnknown, sxRaised}
    check r.errors.hasKind(feGlobalHavoc)
    check not r.errors.hasKind(weInternalWalkerFault)

template dead(fn: typed, lbl: string) =
  ## Unreachable for every entry value.
  block:
    let r = symexFind(fn, tLabel(lbl))
    checkpoint lbl & " " & $r.status & " " & show(r.errors)
    check r.status == sxUnsat

template exact(fn: typed, lbl: string) =
  ## Reached with nothing unwritten observed.
  block:
    let r = pinFind(fn, tLabel(lbl))
    checkpoint lbl & " " & $r.status & " " & show(r.errors)
    check r.status == sxSat
    check not r.errors.hasKind(feGlobalHavoc)

# --- item 2: a ptr of unknown origin over a global's entry cell -------------

var gJ: int
var gK: tuple[a, b: int]
var gL: array[2, int]
var gM: seq[int]
var gN: seq[int]

proc aliasScalar(p: ptr int) =
  # The SOUNDNESS bug: `gJ` is only read, so it was no target of `p`.
  if p == nil: return
  let a = gJ
  p[] = 7
  if gJ != a: symexTarget("p_scalar")

proc aliasTuple(p: ptr int) =
  if p == nil: return
  let a = gK.a
  p[] = 7
  if gK.a != a: symexTarget("p_tuple")

proc aliasArray(p: ptr int) =
  if p == nil: return
  let a = gL[1]
  p[] = 7
  if gL[1] != a: symexTarget("p_array")

proc aliasSeqElem(p: ptr int) =
  if p == nil: return
  if gM.len == 0: return
  let a = gM[0]
  p[] = 7
  if gM[0] != a: symexTarget("p_seq")

proc aliasTwo(p, q: ptr int) =
  if p == nil or q == nil: return
  p[] = 7
  let g = gJ
  q[] = 8
  if gJ != g: symexTarget("p_two")

proc aliasMustHold(p: ptr int) =
  # `p` is not `gJ`'s, then the store leaves `gJ`: a mere read stays exact.
  if p == nil: return
  let a = gJ
  gJ = a
  p[] = 7
  if gJ != a and gJ != 7: symexTarget("p_dead")

proc noStore(p: ptr int) =
  if p == nil: return
  let a = gJ
  if gJ != a: symexTarget("p_nostore_dead")

proc entryAfterElemWrite(p: ptr int; k: int) =
  # The base declined: `ptrTargets` read the seq's entry cell from
  # `globalEntryVals` only, and an S8as global's entry value was absent.
  gN[0] = k
  if p != nil and p[] == 3: symexTarget("p_ini")

var gOwn: int

proc opSetOwn(a: int) {.symexOpaque.} =
  gOwn = a

proc ownedThenRead(v: int) =
  # RFC-0016 K9d-gN: the walk writes `gOwn` before the opaque call reads or
  # sets it, so no entry value of a global is observed: the replay's child
  # carries the whole state from the witness.
  gOwn = 0
  opSetOwn(v)
  if v == 5 and gOwn == 5: symexTarget("k9gn_own")

type GCell = ref object
  v: int

var gCarried: GCell

proc carriedEntryRead(k: int) =
  # RFC-0016 K9d-gN5a: a module-level `var` of a `ref` type is carried by the
  # witness (`entryGlobals`): the replay child sets it, so a hit through its
  # entry value is the witness's own, not the host's, and stays trusted.
  if gCarried != nil and gCarried.v == k and k == 7:
    symexTarget("k9gn5a_carried")

var gScalar: int

proc scalarEntryRead(k: int) =
  # RFC-0016 K9d-gN5b: a scalar module-level `var` is carried too.
  if gScalar == 41 and k == 3: symexTarget("k9gn5b_scalar")

type GDist = distinct int
var gDist: GDist

proc distinctEntryRead(k: int) =
  # A `distinct` global is rendered as its base: not carried, so ambient.
  if int(gDist) == 41 and k == 3: symexTarget("k9gn5b_distinct")

proc popMayDangle(p: ptr int) =
  # A resize may move the buffer: still declines, on this path.
  discard gN.pop()
  if p != nil and p[] == 3: symexTarget("p_dangle")

suite "S8cd item 2: a ptr of unknown origin over a global's entry cell":

  test "nim: every alias is reachable":
    symexCaptureBegin()
    gJ = 0; aliasScalar(addr gJ)
    gK.a = 0; aliasTuple(addr gK.a)
    gL[1] = 0; aliasArray(addr gL[1])
    gM = @[0]; aliasSeqElem(addr gM[0])
    gJ = 0; aliasTwo(addr gJ, addr gJ)
    var z = 3
    gN = @[1]; entryAfterElemWrite(addr z, 1)
    check symexCaptureEnd() ==
      toHashSet(["p_scalar", "p_tuple", "p_array", "p_seq", "p_two", "p_ini"])

  test "a global only read is a target: never sxUnsat":
    candidate(aliasScalar, "p_scalar")
    candidate(aliasTuple, "p_tuple")
    candidate(aliasArray, "p_array")
    candidate(aliasSeqElem, "p_seq")
    candidate(aliasTwo, "p_two")

  test "no store, or a bound global neither value holds: stays dead":
    dead(noStore, "p_nostore_dead")
    dead(aliasMustHold, "p_dead")

  test "the entry cell after a same-length write is a valid target":
    let r = pinFind(entryAfterElemWrite, tLabel("p_ini"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status in {sxSat, sxUnknown, sxRaised}
    check r.errors.hasKind(feGlobalHavoc)   # K9d-gN: strengthened
    check not r.errors.hasKind(feUnsupportedOp)

  test "K9d-gN5b: a seq global's entry value reproduces from the witness, trusted":
    # The original K9d-gN case. The host's `gN = @[1]` is not what the hit
    # needs: the witness carries `gN` (`entryGlobals`) and the replay child
    # assigns it, so the claim is the witness's own, in a fresh process too.
    gN = @[1]
    let r = symexFind(entryAfterElemWrite, tLabel("p_ini"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.trusted
    check r.errors.hasKind(feGlobalHavoc)
    check scAmbient notin r.soundness.pathTaint

  test "K9d-gN5b: a scalar global's entry value is carried, trusted":
    gScalar = 0   # the host's value is not the one the hit needs
    let r = symexFind(scalarEntryRead, tLabel("k9gn5b_scalar"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.trusted
    check scAmbient notin r.soundness.pathTaint
    # The witness carries the global's value: applying it sets the global.
    check r.entryApply.apply != nil
    r.entryApply.apply()
    check gScalar == 41
    r.entryApply.restore()
    check gScalar == 0

  test "K9d-gN5b: a global the witness cannot carry stays ambient, not trusted":
    # `distinct` renders as its base, which `entryValueCarriable` does not
    # carry: the replay child, forked from this process, runs with the host's
    # value and confirms a witness that does not set it.
    gDist = GDist(41)
    let r = symexFind(distinctEntryRead, tLabel("k9gn5b_distinct"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.hasKind(feGlobalHavoc)
    gDist = GDist(0)

  test "K9d-gN: a global the walk owns stays a trusted replay-confirmed hit":
    let r = symexFind(ownedThenRead, tLabel("k9gn_own"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.trusted
    check r.errors.hasKind(feGlobalHavoc)   # the opaque call's havoc

  test "K9d-gN5a: a carried ref global's entry value stays a trusted hit":
    let r = symexFind(carriedEntryRead, tLabel("k9gn5a_carried"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
    check r.trusted
    check scAmbient notin r.soundness.pathTaint

  test "a pop still declines: the pointer may dangle":
    let r = symexFind(popMayDangle, tLabel("p_dangle"))
    checkpoint $r.status & " " & show(r.errors)
    check r.errors.hasKind(feUnsupportedOp)
    check "may dangle" in show(r.errors) or "dangling" in show(r.errors)

# --- item 3: case-object globals ---------------------------------------------

type
  GK = enum gkA, gkB
  GV = object
    case kind: GK
    of gkA: a: int
    of gkB: b: string
  GW = object
    tag: int
    case kind: GK
    of gkA: x: int
    of gkB: ys: seq[int]
  GM = object
    case p: bool
    of true: pa: int
    of false: pb: int
    case q: GK
    of gkA: qa: int
    of gkB: qb: int

type GR = object
  case kind: GK
  of gkA: r: ref int
  of gkB: n: int

# --- item 5: a receiver read as a receiver -----------------------------------

type
  One = enum oA, oB, oC
  GOne = object
    # One branch holds every tag: no reassignment can leave it.
    n: int
    case kind: One
    of oA, oB, oC: v: int

var gOne: GOne
var gS: seq[int]
var gA: array[3, int]

proc oneBranch(k: int) =
  gOne.kind = oB
  if k == 1: symexTarget("r_one")

proc oneBranchSym(k: int) =
  gOne.kind = if k == 0: oA else: oC
  if k == 1: symexTarget("r_ones")

proc oneThenDisc(k: int) =
  gOne.kind = oB
  if gOne.kind == oB and k == 1: symexTarget("r_one_disc")
  if gOne.kind != oB: symexTarget("r_one_dead")

proc oneThenPlain(k: int) =
  gOne.kind = oB
  if gOne.n == k: symexTarget("r_one_plain")

proc popReadsLen(k: int) =
  discard gS.pop()
  if k == 1: symexTarget("r_pop")

proc idxWrite(k: int) =
  if gS.len < 2: return
  gS[1] = k
  if gS[1] == 3: symexTarget("r_idx")

proc arrWrite(k: int) =
  gA[1] = k
  if gA[1] == 3: symexTarget("r_arr")

proc arrUntouched(k: int) =
  gA[1] = k
  if gA[0] == 3: symexTarget("r_arr_other")

suite "S8cd item 5: a receiver is not observed whole":

  test "nim":
    symexCaptureBegin()
    oneBranch(1); oneBranchSym(1)
    gOne = GOne(n: 1, kind: oA); oneThenDisc(1)
    gOne = GOne(n: 1, kind: oA); oneThenPlain(1)
    gS = @[1, 2]; popReadsLen(1)
    gS = @[1, 2]; idxWrite(3)
    arrWrite(3)
    gA[0] = 3; arrUntouched(1)
    check symexCaptureEnd() == toHashSet(["r_one", "r_ones", "r_one_disc",
      "r_one_plain", "r_pop", "r_idx", "r_arr", "r_arr_other"])

  test "a reassignment no tag can fail reads no discriminator":
    exact(oneBranch, "r_one")
    exact(oneBranchSym, "r_ones")
    exact(oneThenDisc, "r_one_disc")
    dead(oneThenDisc, "r_one_dead")

  test "an untouched part is observed only when it is read":
    candidate(oneThenPlain, "r_one_plain")
    exact(arrWrite, "r_arr")
    candidate(arrUntouched, "r_arr_other")

  test "seq length and the popped element are read, once each":
    candidate(idxWrite, "r_idx")
    let r = pinFind(popReadsLen, tLabel("r_pop"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status in {sxSat, sxUnknown, sxRaised}
    check r.errors.hasKind(feGlobalHavoc)

suite "S8cd":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 249
  test "K9d-gN walker floor":
    check parseInt(symexWalkerVersion) >= 977
  test "K9d-gN5a walker floor":
    check parseInt(symexWalkerVersion) >= 978
  test "K9d-gN5b walker floor":
    check parseInt(symexWalkerVersion) >= 979
