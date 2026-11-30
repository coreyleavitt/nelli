## RFC-0016 PRC-15g. A field a cell holds at the witness cell of a `let`
## allocation global is that global's own pointer (PRC-15f did it for an
## argument). The replay writes a global's fields from its witness cell, so
## `next` held the witness cell and not the global: `gC.next == gC` was a
## candidate the replay refuted. `cellFix` (the replay's splat, the native
## judge's `entryApply.apply`) makes every pointer to a fixed global's witness
## cell, in a global's cell or a parameter's, the global's pointer.
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  Nd = ref object
    next: Nd
    v: int

let gC = Nd(v: 1)       # the self-cycle
let gA = Nd(v: 1)       # a cycle through two globals
let gB = Nd(v: 2)
let gP = Nd(v: 3)       # a parameter's cell points at it

proc cy1(n: int) =
  if gC.next == gC: symexTarget("hit")
proc cy2(n: int) =      # a value read through the cycle
  if gC.next == gC and gC.next.next.v == 5: symexTarget("hit")
proc cy3(n: int) =      # refuting: a cell is its own next, so the values agree
  if gC.next == gC and gC.next.v != gC.v: symexTarget("hit")
proc cy4(n: int) =      # refuting: two hops back are the cell
  if gC.next == gC and gC.next.next != gC: symexTarget("hit")
proc cy5(n: int) =      # a write through the cycle
  if gC.next == gC:
    gC.next.v = 9
    if gC.v == 9: symexTarget("hit")
proc cy6(n: int) =
  if gC.next == gC:
    gC.next.v = 9
    if gC.v != 9: symexTarget("hit")
proc tw1(n: int) =
  if gA.next == gB and gB.next == gA: symexTarget("hit")
proc tw2(n: int) =      # refuting: a round trip is the start
  if gA.next == gB and gB.next == gA and gA.next.next != gA: symexTarget("hit")
proc tw3(n: int) =
  if gA.next == gB and gB.next == gA and gA.next.next.v == 6: symexTarget("hit")
proc tw4(n: int) =      # one way only: gB is not forced back
  if gA.next == gB and gB.next != gA: symexTarget("hit")
proc pf1(p: Nd) =       # a field of a parameter's cell is the global
  if p != gP and not p.isNil and p.next == gP: symexTarget("hit")
proc pf2(p: Nd) =       # refuting
  if not p.isNil and p.next == gP and p.next.v != gP.v: symexTarget("hit")
proc pf3(p: Nd) =       # the parameter's cell and the global point at each other
  if p != gP and not p.isNil and p.next == gP and gP.next == p:
    symexTarget("hit")
proc pf4(p: Nd) =       # the parameter is the global and it points at itself
  if p == gP and p.next == gP: symexTarget("hit")
proc pf5(p: Nd) =       # a hop through the parameter reads the global
  if not p.isNil and p.next == gP and p.next.v == 4: symexTarget("hit")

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

suite "PRC-15g: a cell that points back at a let allocation global":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 609
  test "self-cycle":
    sat(cy1)
    sat(cy2)
    unsat(cy3)
    unsat(cy4)
    sat(cy5)
    unsat(cy6)
  test "a cycle through two globals":
    sat(tw1)
    unsat(tw2)
    sat(tw3)
    sat(tw4)
  test "a field of a parameter's cell is the global":
    sat(pf1)
    unsat(pf2)
    sat(pf3)
    sat(pf4)
    sat(pf5)
  test "never unsat: what the compiled program does":
    let saved = (gC.next, gC.v, gA.next, gB.next, gP.next)
    var hits: array[8, bool]
    try:
      gC.next = gC
      hits[0] = "hit" in nativeHits(cy1(0))
      hits[1] = "hit" in nativeHits(cy3(0))
      hits[2] = "hit" in nativeHits(cy5(0))
      gA.next = gB; gB.next = gA
      hits[3] = "hit" in nativeHits(tw1(0))
      hits[4] = "hit" in nativeHits(tw2(0))
      let q = Nd(v: 1)
      q.next = gP
      hits[5] = "hit" in nativeHits(pf1(q))
      hits[6] = "hit" in nativeHits(pf2(q))
      gP.next = q
      hits[7] = "hit" in nativeHits(pf3(q))
    finally:
      (gC.next, gC.v, gA.next, gB.next, gP.next) = saved
    check hits[0] == true
    check hits[1] == false
    check hits[2] == true
    check hits[3] == true
    check hits[4] == false
    check hits[5] == true
    check hits[6] == false
    check hits[7] == true
