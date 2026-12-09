## RFC-0016 INT-06c: an array access wider than a term walk takes
## (`termWalkMaxDepth`, 256) is exact for every element kind the narrow ite
## chain merges exactly, not only scalars (INT-06b). A read is a fresh value
## of the element's shape tied by one flat conjunct, `idx == k -> r == a[k]`,
## over every component the narrow merge (`iteSV`) carries: a string's
## sequence and ownership, a seq's length, data arrays and per element
## ownership, a ref's address. A write is the per-position ite. A table
## element, whose narrow merge is itself a decline, stays declined by name
## (a variant element was, until INT-06d); a
## read whose element mentions a global the run has not written is recorded
## as the narrow read records it (`globalReadPart`), not declined.
##
## Every exact verdict goes through `pinFind` (native replay on c and cpp) and
## has a refuting twin that is exactly `sxUnsat`.
import std/[unittest, strutils, tables]
import nelli/smt/canonicalize
import nelli/symex
import nelli/smt/errorkind
import ./s8cu_helpers

# --- strings ---------------------------------------------------------------
proc strRd(k: int) =
  var pad: array[300, string]
  pad[290] = "x"
  if k >= 0 and k < 300:
    if pad[k] == "x": symexTarget("t")
proc strRdNo(k: int) =
  var pad: array[300, string]
  pad[290] = "x"
  if k >= 0 and k < 300:
    if pad[k] == "y": symexTarget("t")
proc strWr(k: int) =
  var pad: array[300, string]
  if k >= 0 and k < 300:
    pad[k] = "x"
  if pad[3] == "x" and k == 3: symexTarget("t")
proc strWrNo(k: int) =
  var pad: array[300, string]
  if k >= 0 and k < 300:
    pad[k] = "x"
  if pad[3] == "x" and k != 3: symexTarget("t")

# --- seqs ------------------------------------------------------------------
proc seqRd(k: int) =
  var pad: array[300, seq[int]]
  pad[290] = @[1, 2, 3]
  if k >= 0 and k < 300:
    if pad[k].len == 3: symexTarget("t")
proc seqRdNo(k: int) =
  var pad: array[300, seq[int]]
  pad[290] = @[1, 2, 3]
  if k >= 0 and k < 300:
    if pad[k].len == 4: symexTarget("t")
proc seqRdData(k: int) =
  var pad: array[300, seq[int]]
  pad[290] = @[1, 2, 3]
  pad[17] = @[4, 5, 6]
  if k >= 0 and k < 300:
    let s = pad[k]
    if s.len == 3 and s[2] == 6: symexTarget("t")
proc seqRdDataNo(k: int) =
  var pad: array[300, seq[int]]
  pad[290] = @[1, 2, 3]
  pad[17] = @[4, 5, 6]
  if k >= 0 and k < 300:
    let s = pad[k]
    if s.len == 3 and s[2] == 7: symexTarget("t")
proc seqWr(k: int) =
  var pad: array[300, seq[int]]
  if k >= 0 and k < 300:
    pad[k] = @[1, 2]
  if pad[3].len == 2 and k == 3: symexTarget("t")
proc seqWrNo(k: int) =
  var pad: array[300, seq[int]]
  if k >= 0 and k < 300:
    pad[k] = @[1, 2]
  if pad[3].len == 2 and k != 3: symexTarget("t")

# --- refs ------------------------------------------------------------------
type Box = ref object
  v: int

proc refRd(k: int) =
  var pad: array[300, Box]
  pad[290] = Box(v: 7)
  if k >= 0 and k < 300:
    let b = pad[k]
    if b != nil and b.v == 7: symexTarget("t")
proc refRdNo(k: int) =
  var pad: array[300, Box]
  pad[290] = Box(v: 7)
  if k >= 0 and k < 300:
    let b = pad[k]
    if b != nil and k != 290: symexTarget("t")
proc refWr(k: int) =
  var pad: array[300, Box]
  let b = Box(v: 1)
  if k >= 0 and k < 300:
    pad[k] = b
  if pad[3] != nil and k == 3: symexTarget("t")
proc refWrNo(k: int) =
  var pad: array[300, Box]
  let b = Box(v: 1)
  if k >= 0 and k < 300:
    pad[k] = b
  if pad[3] != nil and k != 3: symexTarget("t")

# --- a global the run has not written --------------------------------------
var gPad: array[300, int]

proc glRd(k: int) =        # written at k first: the read is the write's value
  if k >= 0 and k < 300:
    gPad[k] = 5
    if gPad[k] == 5: symexTarget("t")
proc glRdNo(k: int) =
  if k >= 0 and k < 300:
    gPad[k] = 5
    if gPad[k] == 6: symexTarget("t")
proc glRdUnwritten(k: int) =  # reads what the run never wrote
  if k >= 0 and k < 300:
    if gPad[k] == 0: symexTarget("t")

# --- stays declined: a table element (its narrow merge declines too) -------
# INT-06d made a variant element exact (`tsymex_0016_int06d_variant_elems`).
proc tabRd(k: int) =
  var pad: array[300, Table[int, int]]
  pad[290][1] = 2
  if k >= 0 and k < 300:
    if pad[k].len == 1: symexTarget("t")

template exact(call: untyped; want: SymexStatusKind) =
  let r = call
  for e in r.errors: checkpoint $e.kind & ": " & e.msg
  check r.status == want
  for e in r.errors: check "termWalkMaxDepth" notin e.msg

suite "INT-06c: a wide read of a string, seq or ref element is exact":
  test "a string element":
    exact(pinFind(strRd, tLabel("t")), sxSat)
    exact(pinFind(strRdNo, tLabel("t")), sxUnsat)
  test "a seq element's length":
    exact(pinFind(seqRd, tLabel("t")), sxSat)
    exact(pinFind(seqRdNo, tLabel("t")), sxUnsat)
  test "a seq element's data":
    exact(pinFind(seqRdData, tLabel("t")), sxSat)
    exact(pinFind(seqRdDataNo, tLabel("t")), sxUnsat)
  test "a ref element's identity":
    exact(pinFind(refRd, tLabel("t")), sxSat)
    exact(pinFind(refRdNo, tLabel("t")), sxUnsat)

suite "INT-06c: a wide write of a string, seq or ref element is exact":
  test "a string element":
    exact(pinFind(strWr, tLabel("t")), sxSat)
    exact(pinFind(strWrNo, tLabel("t")), sxUnsat)
  test "a seq element":
    exact(pinFind(seqWr, tLabel("t")), sxSat)
    exact(pinFind(seqWrNo, tLabel("t")), sxUnsat)
  test "a ref element":
    exact(pinFind(refWr, tLabel("t")), sxSat)
    exact(pinFind(refWrNo, tLabel("t")), sxUnsat)

suite "INT-06c: a wide read of a global the run has not written":
  test "the run wrote the position it reads":
    exact(pinFind(glRd, tLabel("t")), sxSat)
    exact(pinFind(glRdNo, tLabel("t")), sxUnsat)
  test "the run never wrote it: recorded as the narrow read records it":
    let r = pinFind(glRdUnwritten, tLabel("t"))
    for e in r.errors: checkpoint $e.kind & ": " & e.msg
    check r.status != sxUnsat
    var recorded = false
    for e in r.errors:
      check "termWalkMaxDepth" notin e.msg
      if "gPad" in e.msg: recorded = true
    check recorded

suite "INT-06c: a table element stays declined, by name":
  test "a table element":
    let r = pinFind(tabRd, tLabel("t"))
    for e in r.errors: checkpoint $e.kind & ": " & e.msg
    check r.status != sxUnsat
    var named = false
    for e in r.errors:
      if "termWalkMaxDepth" in e.msg and "table" in e.msg: named = true
    check named

suite "INT-06c: the walker's version floor":
  test "floor":
    check parseInt(symexWalkerVersion) >= 750
