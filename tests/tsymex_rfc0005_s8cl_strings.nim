## RFC-0005 (soundness channels) slice S8cl -- S8ca's remainder, item 4: a
## string of unknown provenance.
##
## `newString` was an opaque call, so every path through it was tainted, and a
## by-value copy of its address-taken result declined (`StrBuf`). Its result is
## fresh memory the string owns, so it can be placed: `newString` and
## `newStringOfCap` are modelled. An opaque call's result stays a decline: the
## call may return a literal's memory or memory of its own, and a by-value copy
## shares the one and not the other, so no answer is sound for both.
##
## Every expectation below is Nim's (each "nim" test runs the SUTs natively
## under a capture frame and checks which labels they hit).
from ./s8cu_helpers import named, pinFind
import std/[unittest, strutils, sets, os]
import nelli/symex
import nelli/smt/types
import nelli/smt/canonicalize
import nelli/engine/markers

proc show(errs: seq[SymexErrorInfo]): string =
  var parts: seq[string]
  for e in errs: parts.add $e.kind & "/" & $e.severity & ": " & e.msg
  "[" & parts.join(", ") & "]"

template clean(fn: typed, lbl: string, want: SymexStatusKind): untyped =
  block:
    let r = symexFind(fn, tLabel(lbl))
    checkpoint lbl & " " & $r.status & " " & show(r.errors)
    check r.status == want
    for e in r.errors: check e.severity == sevHint

template declines(fn: typed, lbl, why: string, body: untyped): untyped =
  block:
    let r {.inject.} = symexFind(fn, tLabel(lbl))
    checkpoint lbl & " " & $r.status & " " & show(r.errors)
    var named = false
    for e in r.errors:
      if why in e.msg: named = true
    check named
    body

from ./s8cu_helpers import nativeHits

# pinFind writes a record per definite verdict: keep them out of tests/.pins.
let pinTmp = getTempDir() / ("s8cl_strings_" & $getCurrentProcessId())
createDir(pinTmp)
putEnv("NELLI_PIN_DIR", pinTmp)

const ks = [-3, 0, 1, 2, 3, 4, 5, 7]

var gpstr: ptr string

proc rdStr(t: string): char =
  gpstr[][0] = 'z'
  t[0]

proc sutZeroed(k: int) =
  let s = newString(2)
  if s.len == 2 and s[0] == '\0' and s[1] == '\0' and k == 3: symexTarget("nz")
  if s.len != 2 or s[0] != '\0': symexTarget("nz_dead")

proc sutWrite(k: int) =
  var s = newString(2)
  s[1] = 'q'
  var c = s
  c[0] = 'w'
  if s[1] == 'q' and s[0] == '\0' and c[0] == 'w' and k == 3: symexTarget("nw")
  if s[0] == 'w': symexTarget("nw_dead")

proc sutLength(k: int) =
  ## A symbolic length: `Natural`'s check, then that many NUL bytes.
  var hit = false
  if k < 100:
    try:
      let s = newString(k)
      if s.len == 3 and s[2] == '\0': symexTarget("nl")
      if s.len != k: symexTarget("nl_dead")
    except RangeDefect:
      hit = true
  if hit and k == -3: symexTarget("nr")
  if hit and k >= 0: symexTarget("nr_dead")

proc sutHuge(k: int) =
  if k > 0 and k < 1000:
    let s = newString(k + 100_000_000)
    if s.len > 0: symexTarget("nh")

proc sutCap(k: int) =
  var s = newStringOfCap(8)
  if s.len == 0 and k == 3: symexTarget("nc")
  s.add 'x'
  if s.len != 1: symexTarget("nc_dead")

proc sutFreshView(k: int) =
  ## `newString`'s memory is its own: the copy sees the write.
  var st = newString(2)
  gpstr = addr st
  let r = rdStr(st)
  if r == 'z' and k == 3: symexTarget("bf")
  if r != 'z': symexTarget("bf_dead")

proc opaqueStr(k: int): string {.symexOpaque.} =
  if k == 3: "ab" else: "cd" & "e"

proc sutOpaqueView(k: int) =
  ## An opaque call's memory cannot be placed: declined.
  var st = opaqueStr(k)
  gpstr = addr st
  let r = rdStr(st)
  if r == 'a' and k == 3: symexTarget("bu")

proc sutUninit(k: int) =
  ## Its length is exact, its bytes unspecified: a hit on the length alone is
  ## exact, one on a byte is never trusted.
  let s = newStringUninit(2)
  if s.len == 2 and k == 3: symexTarget("ui")
  if s.len != 2 and k == 3: symexTarget("ui_dead")

proc sutUninitByte(k: int) =
  ## 'q' is not what the allocation holds natively, and nothing says it is
  ## not: the model's fresh byte may be 'q', the replay is what decides.
  let s = newStringUninit(2)
  if s.len == 2 and s[0] == 'q' and k == 3: symexTarget("ub")

proc sutUninitSym(k: int) =
  ## A symbolic length: `Natural`'s check, then exactly that many bytes.
  var hit = false
  if k < 100:
    try:
      let s = newStringUninit(k)
      if s.len == 3: symexTarget("us")
      if s.len != k: symexTarget("us_dead")
    except RangeDefect:
      hit = true
  if hit and k == -3: symexTarget("ur")
  if hit and k >= 0: symexTarget("ur_dead")

proc sutUninitSubstr(k: int) =
  ## `substr` copies through `newStringUninit`: the length is `last - first + 1`.
  let s = "abcdef"
  let t = s.substr(1, 3)
  if t.len == 3 and k == 3: symexTarget("ss")
  if t.len != 3 and k == 3: symexTarget("ss_dead")

proc sutSeqUninitialized(k: int) =
  ## The other stdlib body that stores a length through a cast of `addr
  ## result` (`newSeqImpl`'s twin); PRC-HEAPA's `alloc0` recognition must not
  ## let a walk into it.
  {.push warning[Deprecated]: off.}
  let s = newSeqUninitialized[int](3)
  {.pop.}
  if s.len == 3 and k == 3: symexTarget("su")

proc sutCStrArr(k: int) =
  ## `alloc0` behind a cast in a stdlib body (`allocCStringArray`).
  let a = allocCStringArray(["ab", "c"])
  if a != nil and k == 3: symexTarget("ca")
  deallocCStringArray(a)

suite "S8cl (4): newString is fresh memory":
  test "nim":
    let h = nativeHits(sutZeroed, ks) + nativeHits(sutWrite, ks) +
            nativeHits(sutLength, ks) + nativeHits(sutCap, ks) +
            nativeHits(sutFreshView, ks) + nativeHits(sutOpaqueView, ks) +
            nativeHits(sutUninit, ks) + nativeHits(sutUninitByte, ks) +
            nativeHits(sutUninitSym, ks) + nativeHits(sutUninitSubstr, ks)
    for l in ["nz", "nw", "nl", "nr", "nc", "bf"]:
      checkpoint l
      check l in h
      check (l & "_dead") notin h
    check "bu" in h
    check "ui" in h
    check "ui_dead" notin h
    check "ub" notin h
    for l in ["us", "ur", "ss"]:
      checkpoint l
      check l in h
    for l in ["us_dead", "ur_dead", "ss_dead"]:
      checkpoint l
      check l notin h

  test "its bytes and its writes":
    clean(sutZeroed, "nz", sxSat)
    clean(sutZeroed, "nz_dead", sxUnsat)
    clean(sutWrite, "nw", sxSat)
    clean(sutWrite, "nw_dead", sxUnsat)

  test "its length":
    let r = symexFind(sutLength, tLabel("nl"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxSat
    clean(sutLength, "nl_dead", sxUnsat)
    clean(sutLength, "nr", sxSat)
    clean(sutLength, "nr_dead", sxUnsat)
    declines(sutHuge, "nh", "is not modelled"):
      check r.status == sxUnknown
      check r.errors.named(beSolverUndef)
      check r.errors.named(feUnsupportedOp)

  test "newStringOfCap":
    clean(sutCap, "nc", sxSat)
    clean(sutCap, "nc_dead", sxUnsat)

  test "a by-value copy of its address-taken result":
    clean(sutFreshView, "bf", sxSat)
    clean(sutFreshView, "bf_dead", sxUnsat)

  test "what cannot be placed still declines":
    declines(sutOpaqueView, "bu", "opaqueStr"):
      check r.status == sxUnknown
      check r.errors.named(feOpaqueCallUnmodelled)
      check r.errors.named(feUnsupportedOp)

  test "newStringUninit: the length is exact, a byte is never trusted":
    # judged natively: pinFind reproduces a definite verdict and records it
    let hit = pinFind(sutUninit, tLabel("ui"))
    checkpoint $hit.status & " " & show(hit.errors)
    check hit.status == sxSat
    let dead = pinFind(sutUninit, tLabel("ui_dead"))
    checkpoint $dead.status & " " & show(dead.errors)
    check dead.status == sxUnsat
    let sym = pinFind(sutUninitSym, tLabel("us"))
    checkpoint $sym.status & " " & show(sym.errors)
    check sym.status == sxSat
    let symDead = pinFind(sutUninitSym, tLabel("us_dead"))
    checkpoint $symDead.status & " " & show(symDead.errors)
    check symDead.status == sxUnsat
    let rng = pinFind(sutUninitSym, tLabel("ur"))
    checkpoint $rng.status & " " & show(rng.errors)
    check rng.status == sxSat
    let rngDead = pinFind(sutUninitSym, tLabel("ur_dead"))
    checkpoint $rngDead.status & " " & show(rngDead.errors)
    check rngDead.status == sxUnsat
    let sub = pinFind(sutUninitSubstr, tLabel("ss"))
    checkpoint $sub.status & " " & show(sub.errors)
    check sub.status == sxSat
    let subDead = pinFind(sutUninitSubstr, tLabel("ss_dead"))
    checkpoint $subDead.status & " " & show(subDead.errors)
    check subDead.status == sxUnsat
    # a byte read: natively unreachable, so neither sxSat nor sxUnsat
    let b = symexFind(sutUninitByte, tLabel("ub"))
    checkpoint $b.status & " " & show(b.errors)
    check b.status == sxUnknown
    check b.errors.named(feUnsupportedOpHavoc)

  test "the other stdlib alloc0 / length-cast bodies stay declined by name":
    for r in [symexFind(sutSeqUninitialized, tLabel("su")),
              symexFind(sutCStrArr, tLabel("ca"))]:
      checkpoint $r.status & " " & show(r.errors)
      check r.status == sxUnknown
      check r.errors.named(feUnadmitted)

suite "S8cl: walker version":
  test "symexWalkerVersion >= 248":
    check parseInt(symexWalkerVersion) >= 248

  test "symexWalkerVersion >= 605 (newStringUninit is modelled)":
    check parseInt(symexWalkerVersion) >= 605
