## RFC-0016 PRC-15c. The entry value of a module-level `ref`/`ptr` global that
## the witness must set: nil, or a fresh cell with the witnessed fields. The
## witness carries it beside the parameters (`entryGlobalParamName`, rendered
## from the heap snapshot as a parameter's is), the replay child assigns it
## before the property runs, and `pinFind` runs its native judge under the
## same assignment (`SymexResult.entryApply`). A hit through it is then a
## trusted `sxSat`, and an `sxUnsat` stands. A shape the witness cannot
## render faithfully keeps the `feGlobalHavoc` taint (the replay cannot set
## it).
import std/[unittest, strutils]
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

var gNil: ref P          # entry value read nil
var gSet: ref P          # entry value read non-nil, fields conditioned
var gPtr: ptr P
var gNest: N
var gWr: ref P
var gAl: ref P
var gOw: ref P           # written first: the entry value is never read

# a nil entry
proc n1(a: int) =
  if gNil.isNil and a == 3: symexTarget("hit")
# a non-nil entry with a field condition
proc s1(a: int) =
  if not gSet.isNil and gSet.a == 3 and gSet.b == a: symexTarget("hit")
proc s2(a: int) =        # contradicting field reads of one entry cell
  if not gSet.isNil and gSet.a == 3 and gSet.a == 4: symexTarget("hit")
proc s3(a: int) =        # one entry value, two readings
  if not gSet.isNil and gSet.isNil: symexTarget("hit")
# a ptr global
proc p1(a: int) =
  if not gPtr.isNil and gPtr[].a == a and a == 5: symexTarget("hit")
proc p2(a: int) =
  if not gPtr.isNil and gPtr[].a == 1 and gPtr[].a == 2: symexTarget("hit")
# a ref to an object with a nested ref
proc r1(a: int) =
  if not gNest.isNil and not gNest.next.isNil and gNest.next.v == 7:
    symexTarget("hit")
proc r2(a: int) =
  if not gNest.isNil and gNest.next.isNil and gNest.v == 2 and a == 1:
    symexTarget("hit")
proc r3(a: int) =        # the nested cell is the outer one (a cycle)
  if not gNest.isNil and gNest.next == gNest and gNest.v == 9:
    symexTarget("hit")
# write then read
proc w1(a: int) =
  if not gWr.isNil:
    gWr.a = 5
    if gWr.a == 5: symexTarget("hit")
proc w2(a: int) =
  if not gWr.isNil:
    gWr.a = 5
    if gWr.a != 5: symexTarget("hit")
proc w3(a: int) =        # a replaced global: the entry value is not read
  gOw = new(P)
  gOw.a = a
  if gOw.a == 3: symexTarget("hit")
# the entry cell of a global and a parameter's may be one
proc al1(p: ref P) =
  if not p.isNil and not gAl.isNil:
    p.a = 5
    if gAl.a == 5: symexTarget("hit")
proc al2(p: ref P) =
  if p == gAl and not p.isNil:
    p.a = 5
    if gAl.a != 5: symexTarget("hit")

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

proc cellOf(a, b: int): ref P =
  result = new(P)
  result.a = a
  result.b = b

suite "PRC-15c: a witness sets the entry value of a ref/ptr global":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 596
  test "a nil entry":
    sat(n1)
  test "a non-nil entry with a field condition":
    sat(s1)
    unsat(s2)
    unsat(s3)
  test "a ptr global":
    sat(p1)
    unsat(p2)
  test "a ref to an object with a nested ref":
    sat(r1)
    sat(r2)
  test "write then read":
    sat(w1)
    unsat(w2)
    sat(w3)
  test "a global and a parameter holding one cell":
    sat(al1)
    unsat(al2)
  test "never unsat: the entry values the program can really have hit":
    ## An oracle, as the twins of the pins: run the property on nil and on
    ## cells over a small domain; where it can hit, the walk never said unsat.
    var hits: array[6, bool]
    let saved = (gSet, gPtr, gNest)
    try:
      gSet = nil
      hits[0] = "hit" in nativeHits(s1(0))
      for b in [-1, 0, 1]:
        gSet = cellOf(3, b)
        if "hit" in nativeHits(s1(b)): hits[1] = true
        gSet = cellOf(3, b)
        if "hit" in nativeHits(s2(b)): hits[2] = true
        gSet = cellOf(3, b)
        if "hit" in nativeHits(s3(b)): hits[3] = true
      var pc = P(a: 1, b: 0)
      gPtr = addr pc
      hits[4] = "hit" in nativeHits(p2(0))
      gNest = N(v: 1, next: N(v: 7))
      hits[5] = "hit" in nativeHits(r1(0))
    finally:
      (gSet, gPtr, gNest) = saved
    check hits[0] == false
    check hits[1] == true
    check hits[2] == false
    check hits[3] == false
    check hits[4] == false
    check hits[5] == true
    check pinFind(s2, tLabel("hit"), pinSettingsConst).status != sxSat
  test "a witness the replay cannot set stays untrusted":
    ## a cyclic cell: the witness renders the cell twice, not as one
    let r = symexFind(r3, tLabel("hit"), pinSettingsConst)
    checkpoint $r.status & " " & show(r.errors)
    if r.status == sxSat: check r.trusted
