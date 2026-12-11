## RFC-0016 INT-123: a `sort` the order model does not admit is read by the
## library merge sort, and the walk is exact where its loops close inside
## `maxLoopUnwind`. A length the path BOUNDS (`assume s.len <= 3`) without
## fixing it is such a length, so the verdict there is decided, not
## declined; only a length the path leaves free (or bounds past the loops'
## reach) declines by `algorithm.sort/symbolicLength`.
import std/[unittest, algorithm]
import nelli/symex
import nelli/smt/errorkind
import nelli/smt/admission
import nelli/smt/stdlib_rows
import ./s8cu_helpers

proc sortSat(s: seq[int]) =
  symexAssume(s.len <= 3)
  var t = s
  t.sort(proc (x, y: int): int = cmp(x mod 10, y))
  if t.len > 1 and t[0] == 3: symexTarget("hit")
proc sortUnsat(s: seq[int]) =
  symexAssume(s.len <= 3)
  var t = s
  t.sort(proc (x, y: int): int = cmp(x mod 10, y))
  if t.len > 3: symexTarget("hit")

proc sortAtL(s: seq[int]) =
  symexAssume(s.len <= 4)
  var t = s
  t.sort(proc (x, y: int): int = cmp(x mod 10, y))
  if t.len > 4: symexTarget("hit")
proc sortPastL(s: seq[int]) =
  symexAssume(s.len <= 5)
  var t = s
  t.sort(proc (x, y: int): int = cmp(x mod 10, y))
  if t.len > 5: symexTarget("hit")

suite "INT-123: a sort at a bounded length is walked":
  test "sort, length at most 3: exact where the loops close":
    check pinFind(sortSat, tLabel("hit")).status == sxSat
    check pinFind(sortUnsat, tLabel("hit")).status == sxUnsat
  test "the longest length whose loops close (4 at maxLoopUnwind 5)":
    check pinFind(sortAtL, tLabel("hit")).status == sxUnsat
  test "one past it declines by name, as a free length does":
    pinDecline(sortPastL, cellKey(axStdlibBody, "algorithm.sort/symbolicLength"),
               beBudgetExhausted, needle = "maxLoopUnwind")
