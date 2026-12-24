## RFC-0016 PRC-15e. A module-level `let` ref/ptr bound to an allocation
## (`new(P)`, `R(a: 3)`, `create(P)`). The binding is immutable: it points at
## the one cell module init allocated, so it is never nil and the property
## cannot rebind it. The cell's fields are mutable through it and other code
## may have written them, so they are free. The replay therefore writes the
## witness cell's fields through the pointer it already holds
## (`entryGlobals` `fixed`), never the binding. `g.isNil` is `sxUnsat`; a
## field condition is a trusted `sxSat`; a hit that needs a cell the process
## does not hold (two names for one cell, a cycle) stays an untrusted
## candidate.
import std/[unittest, strutils, sequtils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers
import ./s8ct_platform

type
  P = object
    a, b: int
  R = ref object
    a, b: int
  N = ref object
    v: int
    next: N

let gN = new(P)
let gT: ref P = new(P)
let gC = R(a: 3, b: 0)
let gPt = create(P)
let gNs = N(v: 1, next: N(v: 2))
let gNil: ref P = nil
var gV: ref P = new(P)

proc i1(a: int) =
  if gN.isNil and a == 3: symexTarget("hit")
proc i2(a: int) =
  if not gN.isNil and a == 3: symexTarget("hit")
proc i3(a: int) =
  if gT.isNil: symexTarget("hit")
proc f1(a: int) =
  if not gN.isNil and gN.a == 3: symexTarget("hit")
proc f2(a: int) =
  if gN.a == 3 and gN.a == 4: symexTarget("hit")
proc f3(a: int) =
  if gN.a == 3 and gN.b == a and a == 4: symexTarget("hit")
proc f4(a: int) =        # a typed `let`
  if gT.a == 3 and gT.b == 4: symexTarget("hit")
proc w1(a: int) =
  gN.a = 5
  if gN.a == 5: symexTarget("hit")
proc w2(a: int) =
  gN.a = 5
  if gN.a != 5: symexTarget("hit")
proc w3(a: int) =        # a write then a read of the other field
  gN.a = a
  if gN.b == 6 and gN.a == 2 and a == 2: symexTarget("hit")
proc c1(a: int) =
  if gC.isNil: symexTarget("hit")
proc c2(a: int) =        # the constructor's value is not what the property meets
  if gC.a == 7: symexTarget("hit")
proc c3(a: int) =
  if gC.a == 3 and gC.a == 4: symexTarget("hit")
proc pt1(a: int) =
  if gPt.isNil: symexTarget("hit")
proc pt2(a: int) =
  if not gPt.isNil and gPt[].a == 3: symexTarget("hit")
proc pt3(a: int) =
  if gPt[].a == 3 and gPt[].a == 4: symexTarget("hit")
proc d1(a: int) =        # distinct from a cell the property allocates
  let q = new(P)
  if q == gN: symexTarget("hit")
proc d2(a: int) =
  let q = new(P)
  q.a = 1
  if not gN.isNil and q != gN: symexTarget("hit")
proc ns1(a: int) =       # a nested ref field
  if not gNs.next.isNil and gNs.next.v == 7 and gNs.v == a: symexTarget("hit")
proc ns2(a: int) =
  if gNs.isNil: symexTarget("hit")
proc al1(p: ref P) =     # a parameter may be the global cell
  if p == gN and not p.isNil: symexTarget("hit")
proc al2(p: ref P) =
  if p == gN and not p.isNil and p.a == 3 and gN.a == 4: symexTarget("hit")
proc nl1(a: int) =       # the PRC-15d nil `let` is unchanged
  if not gNil.isNil: symexTarget("hit")
proc vv1(a: int) =       # a `var` is free: it may be nil
  if gV.isNil and a == 3: symexTarget("hit")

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

suite "PRC-15e: a let ref/ptr global bound to an allocation":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 601
  test "never nil":
    unsat(i1)
    sat(i2)
    unsat(i3)
    unsat(c1)
    unsat(pt1)
    unsat(ns2)
  test "fields are free":
    sat(f1)
    unsat(f2)
    sat(f3)
    sat(f4)
  test "a write then a read through the binding":
    sat(w1)
    unsat(w2)
    sat(w3)
  test "an object constructor's field values are not the entry value":
    sat(c2)
    unsat(c3)
  test "a ptr from create":
    satPtr(pt2)
    unsat(pt3)
  test "distinct from a cell the property allocates":
    unsat(d1)
    sat(d2)
  test "a nested ref field":
    sat(ns1)
  test "a parameter holding the global cell":
    ## one cell, so a write through either is seen through both (unsat)
    unsat(al2)
    ## the hit that needs the parameter to BE the global's cell: the replay
    ## hands the parameter the global's own pointer (PRC-15f)
    sat(al1)
  test "neighbours unchanged":
    unsat(nl1)
    sat(vv1)
  test "never unsat: what the compiled program does with each entry cell":
    let saved = (gN.a, gN.b, gC.a, gPt[].a)
    var hits: array[6, bool]
    try:
      gN.a = 3
      hits[0] = "hit" in nativeHits(f1(0))
      gN.a = 3; gN.b = 4
      hits[1] = "hit" in nativeHits(f3(4))
      gN.a = 3
      hits[2] = "hit" in nativeHits(f2(0))
      gC.a = 7
      hits[3] = "hit" in nativeHits(c2(0))
      gPt[].a = 3
      hits[4] = "hit" in nativeHits(pt2(0))
      gN.a = 1
      hits[5] = "hit" in nativeHits(w1(0))
    finally:
      (gN.a, gN.b, gC.a, gPt[].a) = saved
    check hits[0] == true
    check hits[1] == true
    check hits[2] == false
    check hits[3] == true
    check hits[4] == true
    check hits[5] == true
    check not gN.isNil and not gC.isNil and not gPt.isNil
