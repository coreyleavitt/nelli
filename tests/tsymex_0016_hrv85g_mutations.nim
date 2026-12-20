## RFC-0016 HRV-85g, the remainder: every mutation of an unwritten
## module-level global, decided by one rule. A mutation observes its
## receiver iff a branch, a raise, or a value that escapes into a location
## other than the receiver depends on the receiver's old value.
##
## Non-observing (the old value flows only back into the receiver, where a
## later read observes it): a Table or OrderedTable `del` (an absent key is
## a no-op, no `KeyError`), a seq `add` of an element or of an `openArray`
## (an append: no bounds check), a HashSet `incl`/`excl`, and a string `add`
## (a tuple element's, an object's field: the old value is a copy). HRV-85g (987) did a table store and an OrderedSet `incl`.
## A hit that writes such a global and never reads it is no read of its
## entry value: trusted, where the witness does not carry the global (a
## table, a set, a seq of tuples, a tuple holding a table).
##
## Observing (each stays `rsAmbient`, untrusted, `feGlobalHavoc`): a seq
## `[]=` and `del` (their `IndexDefect` check reads the length), and an int
## `+=` (its `OverflowDefect` check reads the old value; `inc` of a tuple
## element is not modelled, a decline).
import std/[unittest, strutils, tables, sets]
import nelli/symex
import nelli/smt/soundness
import ./s8cu_helpers

type
  Pair = (OrderedTable[int, int], int)
  SeqPair = (OrderedTable[int, int], seq[int])
  StrPair = (OrderedTable[int, int], string)
  SetPair = (OrderedTable[int, int], HashSet[int])
  Obj = object
    t: Table[int, int]
    s: string
    q: seq[int]

var gtab: Table[int, int]
var gset: HashSet[int]
var gtup: seq[(int, int)]
var gv: Pair
var gsp: SeqPair
var gstp: StrPair
var gsetp: SetPair
var gob: Obj

# ---- non-observing: a bare global ----
proc tabDelOnly(n: int) =
  gtab.del(n)
  if n == 4: symexTarget("hit")
proc tabDelOnlyNo(n: int) =
  gtab.del(n)
  if n == 4 and n != 4: symexTarget("hit")
proc setInclOnly(n: int) =
  gset.incl n
  if n == 4: symexTarget("hit")
proc setInclOnlyNo(n: int) =
  gset.incl n
  if n == 4 and n != 4: symexTarget("hit")
proc setExclOnly(n: int) =
  gset.excl n
  if n == 4: symexTarget("hit")
proc setExclOnlyNo(n: int) =
  gset.excl n
  if n == 4 and n != 4: symexTarget("hit")
proc seqAddOnly(n: int) =
  gtup.add (n, n)
  if n == 4: symexTarget("hit")
proc seqAddOnlyNo(n: int) =
  gtup.add (n, n)
  if n == 4 and n != 4: symexTarget("hit")
proc seqAddAllOnly(n: int) =
  gtup.add @[(n, n)]
  if n == 4: symexTarget("hit")
proc seqAddAllOnlyNo(n: int) =
  gtup.add @[(n, n)]
  if n == 4 and n != 4: symexTarget("hit")

# ---- non-observing: a positional tuple element (`tupleElemTarget`) ----
proc tupTabDel(n: int) =
  gv[0].del n
  if n == 4: symexTarget("hit")
proc tupTabDelNo(n: int) =
  gv[0].del n
  if n == 4 and n != 4: symexTarget("hit")
proc tupSeqAdd(n: int) =
  gsp[1].add n
  if n == 4: symexTarget("hit")
proc tupSeqAddNo(n: int) =
  gsp[1].add n
  if n == 4 and n != 4: symexTarget("hit")
proc tupSeqAddAll(n: int) =
  gsp[1].add @[n, n]
  if n == 4: symexTarget("hit")
proc tupSeqAddAllNo(n: int) =
  gsp[1].add @[n, n]
  if n == 4 and n != 4: symexTarget("hit")
proc tupStrAdd(n: int) =
  gstp[1].add "x"
  if n == 4: symexTarget("hit")
proc tupStrAddNo(n: int) =
  gstp[1].add "x"
  if n == 4 and n != 4: symexTarget("hit")
proc tupSetIncl(n: int) =
  gsetp[1].incl n
  if n == 4: symexTarget("hit")
proc tupSetInclNo(n: int) =
  gsetp[1].incl n
  if n == 4 and n != 4: symexTarget("hit")
proc tupSetExcl(n: int) =
  gsetp[1].excl n
  if n == 4: symexTarget("hit")
proc tupSetExclNo(n: int) =
  gsetp[1].excl n
  if n == 4 and n != 4: symexTarget("hit")

# ---- non-observing: a field of an object global ----
proc obSeqAdd(n: int) =
  gob.q.add n
  if n == 4: symexTarget("hit")
proc obSeqAddNo(n: int) =
  gob.q.add n
  if n == 4 and n != 4: symexTarget("hit")
proc obStrAdd(n: int) =
  gob.s.add "x"
  if n == 4: symexTarget("hit")
proc obStrAddNo(n: int) =
  gob.s.add "x"
  if n == 4 and n != 4: symexTarget("hit")
proc obTabDel(n: int) =
  gob.t.del n
  if n == 4: symexTarget("hit")
proc obTabDelNo(n: int) =
  gob.t.del n
  if n == 4 and n != 4: symexTarget("hit")

# ---- observing: each stays a read of the entry value ----
proc seqSetIdx(n: int) =
  gtup[0] = (n, n)
  if n == 4: symexTarget("hit")
proc seqDelIdx(n: int) =
  gtup.del 0
  if n == 4: symexTarget("hit")
proc tupIntInc(n: int) =
  gv[1] += 1
  if n == 4: symexTarget("hit")

template unsat(f: untyped) = check pinFind(f, tLabel("hit")).status == sxUnsat

suite "RFC-0016 HRV-85g: a non-observing mutation of a bare global":
  test "a Table del":
    let r = pinFind(tabDelOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tabDelOnlyNo
  test "a HashSet incl":
    let r = pinFind(setInclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat setInclOnlyNo
  test "a HashSet excl":
    let r = pinFind(setExclOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat setExclOnlyNo
  test "a seq add":
    let r = pinFind(seqAddOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat seqAddOnlyNo
  test "a seq add of an openArray":
    let r = pinFind(seqAddAllOnly, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat seqAddAllOnlyNo

suite "RFC-0016 HRV-85g: a non-observing mutation of a tuple global's element":
  test "an OrderedTable del":
    let r = pinFind(tupTabDel, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tupTabDelNo
  test "a seq add":
    let r = pinFind(tupSeqAdd, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tupSeqAddNo
  test "a seq add of an openArray":
    let r = pinFind(tupSeqAddAll, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tupSeqAddAllNo
  test "a string add":
    let r = pinFind(tupStrAdd, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tupStrAddNo
  test "a HashSet incl":
    let r = pinFind(tupSetIncl, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tupSetInclNo
  test "a HashSet excl":
    let r = pinFind(tupSetExcl, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat tupSetExclNo

suite "RFC-0016 HRV-85g: a non-observing mutation of an object global's field":
  test "a seq add":
    let r = pinFind(obSeqAdd, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat obSeqAddNo
  test "a Table del":
    let r = pinFind(obTabDel, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat obTabDelNo
  test "a string add":
    let r = pinFind(obStrAdd, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.trusted
    unsat obStrAddNo

suite "RFC-0016 HRV-85g: an observing mutation stays a read":
  test "a seq []= checks the length":
    gtup = @[(0, 0)]   # the host's value is what the replay child holds
    let r = pinFind(seqSetIdx, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)
  test "a seq del checks the length":
    gtup = @[(0, 0)]
    let r = pinFind(seqDelIdx, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)
  test "an int += checks for overflow":
    gv = default(Pair)
    let r = pinFind(tupIntInc, tLabel("hit"))
    checkpoint $r.status & " " & $r.soundness.replay & " " & show(r.errors)
    check r.status == sxSat
    check r.soundness.replay == rsAmbient
    check not r.trusted
    check r.errors.named(feGlobalHavoc)

suite "RFC-0016 HRV-85g, the remainder: the walker version":
  test "a version floor":
    # RFC-0016 HRV-85g (988->989): a non-observing mutation is no read of its
    # receiver.
    check parseInt(symexWalkerVersion) >= 989
