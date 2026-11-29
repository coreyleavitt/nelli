## RFC-0016 PRC-15d. A module-level `ref`/`ptr` global with an initialiser.
## The scalar-global convention (`IRGlobal.init`): only an immutable `let`
## whose initialiser is a literal has a value the property can rely on. A
## `var` may have been written by other code before the property runs, so its
## entry value is free whatever it was initialised to, and the witness sets it
## (PRC-15c). `nil` is a literal, so `let g: ref P = nil` holds nil exactly;
## `let g = new(P)` is one value per run, unknown, so it stays free (a
## named `feGlobalHavoc` decline: the replay cannot set a `let`).
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  P = object
    a, b: int
  N = ref object
    v: int
    next: N

let gLetNil: ref P = nil
let gLetPtrNil: ptr P = nil
let gLetNew: ref P = new(P)
var gVarNil: ref P = nil
var gVarNew: ref P = new(P)
var gVarPtr: ptr P = nil
var gNest: N

proc ln1(a: int) =
  if gLetNil.isNil and a == 3: symexTarget("hit")
proc ln2(a: int) =
  if not gLetNil.isNil and a == 3: symexTarget("hit")
proc lp1(a: int) =
  if gLetPtrNil.isNil and a == 3: symexTarget("hit")
proc lp2(a: int) =
  if not gLetPtrNil.isNil and a == 3: symexTarget("hit")
proc lw1(a: int) =
  if not gLetNew.isNil and a == 3: symexTarget("hit")
proc lw2(a: int) =
  if gLetNew.isNil and a == 3: symexTarget("hit")
proc vn1(a: int) =
  if gVarNil.isNil and a == 3: symexTarget("hit")
proc vn2(a: int) =
  if not gVarNil.isNil and gVarNil.a == a and a == 3: symexTarget("hit")
proc vn3(a: int) =
  if not gVarNil.isNil and gVarNil.isNil: symexTarget("hit")
proc vw1(a: int) =
  if gVarNew.isNil and a == 3: symexTarget("hit")
proc vw2(a: int) =
  if not gVarNew.isNil and gVarNew.b == 4 and a == 3: symexTarget("hit")
proc vp1(a: int) =
  if not gVarPtr.isNil and gVarPtr[].a == 6 and a == 3: symexTarget("hit")
# (b) the nested cell is the outer one
proc cy1(a: int) =
  if not gNest.isNil and gNest.next == gNest and gNest.v == 9:
    symexTarget("hit")
proc cy2(a: int) =
  if not gNest.isNil and gNest.next == gNest and gNest.v == 9 and
     gNest.next.v == 8: symexTarget("hit")
# (c) a ptr to stack memory
proc sk1(a: int) =
  var loc = P(a: a, b: 2)
  let p = addr loc
  if p[].a == 3 and p[].b == 2: symexTarget("hit")
proc sk2(a: int) =
  var loc = P(a: a, b: 2)
  let p = addr loc
  p[].b = 5
  if loc.b == 5 and a == 3: symexTarget("hit")
proc sk3(a: int) =
  var loc = P(a: a, b: 2)
  let p = addr loc
  p[].b = 5
  if loc.b == 2: symexTarget("hit")
proc sk4(a: int) =
  var loc = P(a: a, b: 2)
  let p = addr loc
  if p[].a != a: symexTarget("hit")

proc show(errs: seq[SymexErrorInfo]): string =
  for e in errs: result.add $e.kind & ": " & e.msg[0 ..< min(e.msg.len, 60)] & " | "

template sat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors)
  check r.status == sxSat
  check r.trusted

template unsat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors)
  check r.status == sxUnsat

suite "PRC-15d: a ref/ptr global with an initialiser":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 598
  test "let = nil holds nil: exact":
    sat(ln1)
    unsat(ln2)
    sat(lp1)
    unsat(lp2)
  test "let = new(P) is computed: free, a named decline":
    let r = symexFind(lw2, tLabel("hit"), pinSettingsConst)
    check not r.trusted
    check r.status == sxUnknown
    check r.errors.anyIt(it.kind == feGlobalHavoc)
  test "var with an initialiser is free: the witness sets it":
    sat(vn1)
    sat(vn2)
    unsat(vn3)
    sat(vw1)
    sat(vw2)
    sat(vp1)
  test "never unsat: what the compiled program does with each entry value":
    let saved = (gVarNil, gVarNew)
    var hits: array[4, bool]
    try:
      gVarNil = nil
      hits[0] = "hit" in nativeHits(vn1(3))
      gVarNil = new(P)
      hits[1] = "hit" in nativeHits(vn1(3))
      gVarNil = new(P)
      gVarNil.a = 3
      hits[2] = "hit" in nativeHits(vn2(3))
      gVarNew = nil
      hits[3] = "hit" in nativeHits(vw1(3))
    finally:
      (gVarNil, gVarNew) = saved
    check hits == [true, false, true, true]
    check pinFind(vn3, tLabel("hit"), pinSettingsConst).status != sxSat
  test "(b) a cyclic entry cell: sat is trusted, a contradiction is unsat":
    sat(cy1)
    unsat(cy2)
  test "(c) a ptr to stack memory":
    sat(sk1)
    sat(sk2)
    unsat(sk3)
    unsat(sk4)
