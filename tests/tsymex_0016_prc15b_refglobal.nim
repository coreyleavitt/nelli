## RFC-0016 PRC-15b. The entry value of a module-level `ref`/`ptr` global
## (what it holds when the property runs): nil or a cell the property did not
## allocate, as a `ref` parameter is. Stable across reads, a SAT that needs
## the global set is not trusted unless a replay of the compiled program
## confirms it (the replay carries the global as the program holds it).
import std/[unittest, strutils]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

type
  P = object
    a, b: int
  PR = ref P

var gEntryP: ref P
var gEntryPtr: ptr P
var gW: ref P            # written by the walk's own properties: never an entry
let gLNil: ref P = nil
let gLNew: ref P = new(P)

# a nil entry hits natively
proc n1(a: int) =
  if gEntryP.isNil and a == 3: symexTarget("hit")
proc n2(a: int) =
  if gEntryPtr.isNil and a == 3: symexTarget("hit")
# two reads of one entry value agree
proc s1(a: int) =
  let x = gEntryP.isNil
  if x != gEntryP.isNil: symexTarget("hit")
proc s2(a: int) =
  if gEntryP.isNil and not gEntryP.isNil: symexTarget("hit")
# a write replaces it
proc w1(a: int) =
  gW = new(P)
  gW.a = a
  if gW.isNil: symexTarget("hit")
proc w2(a: int) =
  gW = new(P)
  gW.a = a
  if gW.a == 3: symexTarget("hit")
# a `let` global
proc l1(a: int) =
  if gLNil.isNil and a == 3: symexTarget("hit")
proc l2(a: int) =
  if not gLNil.isNil and a == 3: symexTarget("hit")
proc l3(a: int) =
  if not gLNew.isNil and a == 3: symexTarget("hit")
proc l4(a: int) =
  if gLNew.isNil and a == 3: symexTarget("hit")
# a hit that needs the entry value non-nil
proc e1(a: int) =
  if not gEntryP.isNil and gEntryP.a == 3: symexTarget("hit")
# the entry value of a global and of a parameter may be one cell
proc al1(p: ref P) =
  if p == gEntryP and not p.isNil:
    p.a = 5
    if gEntryP.a != 5: symexTarget("hit")
proc al2(p: ref P) =
  if not p.isNil and not gEntryP.isNil:
    p.a = 5
    if gEntryP.a == 5: symexTarget("hit")

let objCell = cellKey(axTypeClass, "object")

proc show(errs: seq[SymexErrorInfo]): string =
  for e in errs: result.add $e.kind & ": " & e.msg[0 ..< min(e.msg.len, 60)] & " | "

suite "PRC-15b: the entry value of a ref/ptr global":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 581
  test "a nil entry value hits natively":
    check pinFind(n1, tLabel("hit"), pinSettingsConst).status == sxSat
    check pinFind(n2, tLabel("hit"), pinSettingsConst).status == sxSat
  test "two reads of one entry value agree":
    check pinFind(s1, tLabel("hit"), pinSettingsConst).status == sxUnsat
    check pinFind(s2, tLabel("hit"), pinSettingsConst).status == sxUnsat
  test "a write replaces the entry value":
    check pinFind(w1, tLabel("hit"), pinSettingsConst).status == sxUnsat
    check pinFind(w2, tLabel("hit"), pinSettingsConst).status == sxSat
  test "a hit that needs the entry value set is exact (PRC-15c)":
    ## The witness sets the global (`tsymex_0016_prc15c_globalentry`).
    let r = pinFind(e1, tLabel("hit"), pinSettingsConst)
    checkpoint show(r.errors)
    check r.status == sxSat
    check r.trusted
  test "a global and a parameter may hold one cell":
    let r1 = symexFind(al1, tLabel("hit"), pinSettingsConst)
    checkpoint show(r1.errors)
    check r1.status == sxUnsat
    let r2 = symexFind(al2, tLabel("hit"), pinSettingsConst)
    checkpoint show(r2.errors)
    check r2.status == sxSat    # PRC-15c: the witness sets the global
    check r2.trusted
  test "a `let` ref global: a hit its value allows is replay-checked":
    check pinFind(l1, tLabel("hit"), pinSettingsConst).status == sxSat
    check pinFind(l3, tLabel("hit"), pinSettingsConst).status == sxSat
  test "a `let` ref global: a hit the program never reaches":
    ## PRC-15d: the `nil` initialiser is a literal, so `gLNil` holds nil
    ## whenever the property runs, and a hit needing it non-nil is unsat.
    ## `new(P)` is computed, but the binding is immutable and module init
    ## allocated its cell, so it is never nil (PRC-15e): unsat too.
    check pinFind(l2, tLabel("hit"), pinSettingsConst).status == sxUnsat
    check pinFind(l4, tLabel("hit"), pinSettingsConst).status == sxUnsat
