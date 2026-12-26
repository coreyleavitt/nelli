## RFC-0016 WIN-F3f. A bodiless `importcpp` routine (cpp backend) and a
## `dynlib` import are observed like a Nim `symexOpaque` one (WIN-F3e): the
## macro pragma declares the foreign routine, pattern and library included, as
## a nested proc of a wrapper that records the call's arguments (an
## `importcpp` receiver too) and their effect in the replay child. A sat the
## native replay confirms is a verdict; a refuting twin stays a named decline
## (a sample proves no `sxUnsat`). The `importcpp` cases are cpp-only; the
## `dynlib` ones load `msvcrt.dll` on Windows and `libc.so.6` elsewhere (the
## `dynlib` pattern pragma1 uses), and import only routines both export:
## `memmove` (not the POSIX-only `bcopy`) and `memset`, each `discardable`,
## so the pointer they return is never read.
import std/[unittest, strutils, sets]
import nelli
import nelli/symex
import nelli/smt/canonicalize
import ./s8cu_helpers

type Box = ref object
  v: int

const haveCpp = defined(cpp)

when haveCpp:
  {.emit: "static void nelli_f3f_put(void* b) { *(long long*)b = 7; }".}
  {.emit: "struct NelliF3fCell { long long v; void set(long long x) { v = x; } };".}
  proc put(b: Box) {.importcpp: "nelli_f3f_put(@)", nodecl, symexOpaque.}
  proc putm(b: Box) {.importcpp: "(*(long long*)#) = 7", nodecl, symexOpaque.}

proc copyCell(dst, src: Box; n: csize_t): pointer
  {.importc: "memmove", dynlib: "(msvcrt.dll|libc.so.6)", symexOpaque,
    discardable.}
proc setByte(b: Box; c: cint; n: csize_t): pointer
  {.importc: "memset", dynlib: "(msvcrt.dll|libc.so.6)", symexOpaque,
    discardable.}
proc resF(n: int) =
  let b = Box(v: 0)
  discard setByte(b, 3, 1)
  if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
     b.v + n == 1_000_000: symexTarget("hit")

template hitProcs(nm, nmr, call: untyped) =
  proc nm(n: int) =
    let b {.inject.} = Box(v: 5)
    call
    if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
       b.v + n == 1_000_000: symexTarget("hit")
  proc nmr(n: int) =
    let b {.inject.} = Box(v: 5)
    call
    if n >= 0 and n <= 1_000_000 and b.v >= 0 and b.v <= 1_000_000 and
       b.v != 7 and b.v + n == 1_000_000: symexTarget("hit")

when haveCpp:
  hitProcs(cppF, cppFr, put(b))
  hitProcs(cppM, cppMr, putm(b))
proc dynSet(b: Box) = copyCell(b, Box(v: 7), 8)
hitProcs(dynF, dynFr, dynSet(b))

proc hinted(r: SymexResult; k: SymexErrorKind): bool =
  for e in r.errors:
    if e.kind == k: return true

suite "WIN-F3f":
  test "walker floor":
    check parseInt(symexWalkerVersion) >= 1019

  when haveCpp:
    test "importcpp: a hit the foreign effect allows is a confirmed sat":
      let b = Box(v: 0)
      put(b)
      check b.v == 7
      let r = pinFind(cppF, tLabel("hit"))
      checkpoint $r.status & " " & show(r.errors)
      check r.status == sxSat
      check r.soundness.replay == rsConfirmed
    test "importcpp pattern with a receiver (#): same":
      let r = pinFind(cppM, tLabel("hit"))
      checkpoint $r.status & " " & show(r.errors)
      check r.status == sxSat
      check r.soundness.replay == rsConfirmed
    test "importcpp: a hit the foreign effect forbids stays a named decline":
      for r in [pinFind(cppFr, tLabel("hit")), pinFind(cppMr, tLabel("hit"))]:
        checkpoint $r.status & " " & show(r.errors)
        check r.status == sxUnknown
        check hinted(r, feReplayRefuted)

  test "dynlib: a hit the foreign effect allows is a confirmed sat":
    let b = Box(v: 5)
    copyCell(b, Box(v: 7), 8)
    check b.v == 7
    let r = pinFind(dynF, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsConfirmed
  test "dynlib: a hit the foreign effect forbids stays a named decline":
    let r = pinFind(dynFr, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check hinted(r, feReplayRefuted)

  test "dynlib: a foreign RESULT is not observed, so the call stays a named decline":
    # Only arguments are observed (WIN-F3e); a call whose result is read
    # (or discarded) stays an unmodelled opaque call, never a verdict.
    let r = pinFind(resF, tLabel("hit"))
    checkpoint $r.status & " " & show(r.errors)
    check r.status == sxUnknown
    check hinted(r, feOpaqueCallUnmodelled)
