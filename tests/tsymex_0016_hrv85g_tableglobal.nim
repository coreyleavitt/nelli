## RFC-0016 HRV-85g, the table-global remainder (989->990).
## An unwritten module-level global whose type is a `Table`, an
## `OrderedTable` or a `HashSet` is not carried by the witness
## (`entryValueCarriable`), so a read of its entry value settles `rsAmbient`.
## That entry value is any value of the type, modelled as the free table a
## parameter of the type gets (free keys, values and length; for an ordered
## one a free iteration order): a hit is `sxSat`, replayed with the host's
## value and not trusted (`feGlobalHavoc` naming the global), and an
## infeasible target is a trusted `sxUnsat`, since the free table holds every
## entry value. Before, such a read declined (`feGlobalReadUnmodelled`).
##
## And a tuple global's parts are named positionally, as Nim prints the
## access (`gv[0]`, `gv[1]`): both elements of an unnamed tuple shared the
## name `gv.`, so the table element's havoc class was the int element's.
import std/[unittest, strutils, tables, sets]
import nelli/symex
import nelli/smt/soundness
import ./s8cu_helpers

type Pair = (OrderedTable[int, int], int)

var go: OrderedTable[int, int]
var gp: Table[int, int]
var gh: HashSet[int]
var gv: Pair
var gi: int

proc ordHasKey(n: int) =
  if go.hasKey(n) and n == 3: symexTarget("hit")
proc ordHasKeyNo(n: int) =
  if go.hasKey(n) and go.len == 0: symexTarget("hit")
proc ordLen(n: int) =
  if go.len == 2 and n == 4: symexTarget("hit")
proc ordLenNo(n: int) =
  if go.len < 0: symexTarget("hit")
proc plainHasKey(n: int) =
  if gp.hasKey(n) and n == 3: symexTarget("hit")
proc plainHasKeyNo(n: int) =
  if gp.hasKey(n) and gp.len == 0: symexTarget("hit")
proc plainLen(n: int) =
  if gp.len == 2 and n == 4: symexTarget("hit")
proc plainLenNo(n: int) =
  if gp.len < 0: symexTarget("hit")
proc setHas(n: int) =
  if gh.contains(n) and n == 3: symexTarget("hit")
proc setHasNo(n: int) =
  if gh.contains(n) and gh.len == 0: symexTarget("hit")
proc readGv1(n: int) =
  if gv[1] == 0 and n == 4: symexTarget("hit")
proc readGv0(n: int) =
  if gv[0].len == 0 and n == 4: symexTarget("hit")
proc readGi(n: int) =
  if gi == 5 and n == 4: symexTarget("hit")

proc havocNames(errs: seq[SymexErrorInfo]; part: string): bool =
  ## Some path-tainting `feGlobalHavoc` names `part` exactly.
  for e in errs:
    if e.kind == feGlobalHavoc and taintsRun(e) and
       ("module-level variable '" & part & "' is read") in e.msg:
      return true

suite "RFC-0016 HRV-85g: an unwritten table global's entry value":
  test "an OrderedTable hasKey":
    go = {3: 4, 5: 6}.toOrderedTable   # the host's value the replay reads
    let r = pinFind(ordHasKey, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check havocNames(r.errors, "go")
    check not r.errors.named(feGlobalReadUnmodelled)
  test "an OrderedTable hasKey, infeasible":
    let r = pinFind(ordHasKeyNo, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxUnsat
    check r.trusted
  test "an OrderedTable len":
    go = {3: 4, 5: 6}.toOrderedTable
    let r = pinFind(ordLen, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check havocNames(r.errors, "go")
  test "an OrderedTable len, infeasible":
    let r = pinFind(ordLenNo, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxUnsat
    check r.trusted
  test "a Table hasKey":
    gp = {3: 4, 5: 6}.toTable
    let r = pinFind(plainHasKey, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check havocNames(r.errors, "gp")
  test "a Table hasKey, infeasible":
    let r = pinFind(plainHasKeyNo, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxUnsat
    check r.trusted
  test "a Table len":
    gp = {3: 4, 5: 6}.toTable
    let r = pinFind(plainLen, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check havocNames(r.errors, "gp")
  test "a Table len, infeasible":
    let r = pinFind(plainLenNo, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxUnsat
    check r.trusted
  test "a HashSet contains":
    gh = [3, 5].toHashSet
    let r = pinFind(setHas, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check havocNames(r.errors, "gh")
  test "a HashSet contains, infeasible":
    let r = pinFind(setHasNo, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxUnsat
    check r.trusted

suite "RFC-0016 HRV-85g: a tuple global's parts are named positionally":
  test "a read of the second element names gv[1]":
    gv = default(Pair)   # the host's value is what the replay child holds
    let r = pinFind(readGv1, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check havocNames(r.errors, "gv[1]")
    check not havocNames(r.errors, "gv.")
  test "a read of the first element names gv[0]":
    gv = default(Pair)
    let r = pinFind(readGv0, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check havocNames(r.errors, "gv[0]")
    check not havocNames(r.errors, "gv.")

suite "RFC-0016 HRV-85g: a carried global is still carried":
  test "an int global's entry value is applied by the witness":
    gi = 0   # the host holds another value; the witness sets it
    let r = pinFind(readGi, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay != rsAmbient
    check r.trusted
    check r.entryApply.apply != nil
    check gi == 0   # restored after the native run

suite "RFC-0016 HRV-85g, the table-global remainder: the walker version":
  test "a version floor":
    # RFC-0016 HRV-85g (989->990): an unwritten table or set global's entry
    # value is the free table a parameter of its type gets.
    check parseInt(symexWalkerVersion) >= 990
