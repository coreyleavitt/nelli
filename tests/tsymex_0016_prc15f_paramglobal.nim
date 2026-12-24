## RFC-0016 PRC-15f. A `ref`/`ptr` parameter that must be the cell a global
## holds. A `let` bound to an allocation (PRC-15e) is a fixed cell the replay
## cannot rebind, so the replay writes the witness cell's fields through it;
## a parameter the model holds at that same cell is handed the global's own
## pointer (`emitWitnessSplat` `fixedEntry`, `entryApply.alias` for the native
## judge), so `p == g` holds natively. A `var` global is set to the witness
## cell (PRC-15c), so the parameter already is it. Only a cell equality the
## model makes definite aims the argument: a parameter on a cell of its own
## stays on it.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers
import ./s8ct_platform

type
  P = object
    a, b: int

type
  Nd = ref object
    next: Nd
    v: int

let gN = new(P)
let gC = Nd(v: 1)
let gPt = create(P)
var gV: ref P = new(P)

proc al1(p: ref P) =     # the PRC-15e `notTrusted` pin
  if p == gN and not p.isNil: symexTarget("hit")
proc ne1(p: ref P) =     # a cell of its own
  if p != gN and not p.isNil: symexTarget("hit")
proc eq2(p: ref P) =
  if p == gN and p.a != gN.a: symexTarget("hit")
proc fld(p: ref P) =     # a field the global's cell must hold
  if p == gN and not p.isNil and p.a == 3 and gN.b == 4: symexTarget("hit")
proc wr1(p: ref P) =     # a write through p seen through g
  if p == gN and not p.isNil:
    p.a = 5
    if gN.a == 5: symexTarget("hit")
proc wr2(p: ref P) =
  if p == gN and not p.isNil:
    p.a = 5
    if gN.a != 5: symexTarget("hit")
proc wr3(p: ref P) =     # a write through g seen through p
  if p == gN and not p.isNil:
    gN.b = 7
    if p.b == 7: symexTarget("hit")
proc va1(p: ref P) =     # the `var` twin
  if p == gV and not p.isNil and p.a == 3: symexTarget("hit")
proc va2(p: ref P) =
  if p == gV and p.a != gV.a and not p.isNil: symexTarget("hit")
proc va3(p: ref P) =
  if p != gV and not p.isNil: symexTarget("hit")
proc pt1(p: ptr P) =     # the `ptr` twin
  if p == gPt and not p.isNil: symexTarget("hit")
proc pt2(p: ptr P) =
  if p == gPt and p.a != gPt[].a: symexTarget("hit")
proc pt3(p: ptr P) =
  if p != gPt and not p.isNil: symexTarget("hit")
proc pt4(p: ptr P) =
  if p == gPt and not p.isNil:
    p[].a = 5
    if gPt[].a == 5: symexTarget("hit")
proc two(p, q: ref P) =  # two parameters on the one cell
  if p == gN and q == gN and not p.isNil:
    p.a = 9
    if q.a == 9: symexTarget("hit")
proc two2(p, q: ref P) = # a parameter on the cell, one not
  if p == gN and q != gN and not p.isNil and not q.isNil:
    p.a = 9
    if q.a == 9: symexTarget("hit")

proc cy1(p: Nd) =        # PRC-15g (closed): a cell reachable from the binding that points back at it
  if p == gC and not p.isNil and gC.next == gC: symexTarget("hit")

proc show(errs: seq[SymexErrorInfo]): string =
  for e in errs: result.add $e.kind & ": " & e.msg[0 ..< min(e.msg.len, 60)] & " | "

template sat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors)
  check r.status == sxSat
  check r.trusted

template satPtr(fn: untyped) =
  ## A non-nil `ptr` global cannot cross to a re-executed replay child
  ## (`replaywire`: a non-nil `ptr` declines), so where replay re-executes
  ## (Windows; Linux under `-d:nelliReplayReexec`) the witness is not
  ## confirmed and the verdict is the named decline, never a trusted sxSat.
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors)
  check decidedOrNotMarshallable(r, sxSat)
  if r.status == sxSat: check r.trusted

template unsat(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors)
  check r.status == sxUnsat

template notTrusted(fn: untyped) =
  let r = pinFind(fn, tLabel("hit"), pinSettingsConst)
  checkpoint $r.status & " " & show(r.errors)
  check r.status != sxUnsat
  check not (r.status == sxSat and r.trusted)

suite "PRC-15f: a parameter that is a global's own cell":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 606
  test "let global: p == g":
    sat(al1)
    sat(fld)
    unsat(eq2)
  test "let global: p != g":
    sat(ne1)
  test "let global: a write is seen through the other name":
    sat(wr1)
    unsat(wr2)
    sat(wr3)
  test "two parameters on one cell, and one of them off it":
    sat(two)
    sat(two2)   # q is a cell of its own: it may hold 9
  test "var global twin":
    sat(va1)
    let r = pinFind(va2, tLabel("hit"), pinSettingsConst)
    check r.status != sxUnsat   # a `var` global read before a write is a havoc (PRC-15c)
    sat(va3)
  test "ptr twin":
    satPtr(pt1)
    unsat(pt2)
    satPtr(pt3)
    satPtr(pt4)
  test "never unsat: what the compiled program does":
    let saved = (gN.a, gN.b, gPt[].a)
    var hits: array[7, bool]
    try:
      hits[0] = "hit" in nativeHits(al1(gN))
      hits[1] = "hit" in nativeHits(eq2(gN))
      gN.a = 3; gN.b = 4
      hits[2] = "hit" in nativeHits(fld(gN))
      gN.a = 0
      hits[3] = "hit" in nativeHits(wr1(gN))
      hits[4] = "hit" in nativeHits(wr2(gN))
      hits[5] = "hit" in nativeHits(pt1(gPt))
      hits[6] = "hit" in nativeHits(two2(gN, gN))
    finally:
      (gN.a, gN.b, gPt[].a) = saved
    check hits[0] == true
    check hits[1] == false
    check hits[2] == true
    check hits[3] == true
    check hits[4] == false
    check hits[5] == true
    check hits[6] == false

suite "PRC-15g: a cell that points back at the global (see tsymex_0016_prc15g_cycle)":
  test "cy1 is trusted":
    sat(cy1)
