## RFC-0005 S8cf (items 8, 9, 10) -- a call whose Z3 encoding is heavy or past
## its size cap is read at the points the search proposes, with the automaton
## the encoding is verified against (`regex_parser.concreteEntry`): a literal
## subject at walk time, a symbolic one by point lemmas. Native std/re states
## each outcome first.
##
## RFC-0005 S8cm: part 2 of 2 of this suite, with `tsymex_rfc0005_s8cf_point`.
## Split so that each part compiles and runs in under 60 s on the Windows legs
## (the whole file took 62 s).

import std/[unittest, re, strutils]
import nelli/symex
import nelli/smt/runtime
import ./s8cu_helpers

proc units(): int =
  ## The solver's own work, in raw Z3 units. The ceilings below were
  ## sourced on 2026-11-02, before RFC-0016 HANG-1 (dacf81aa) began charging
  ## a sequence search `seqSearchUnitWeight` times its units against the walk
  ## budget; HANG-1 keeps the raw count as `rawDelta` for this reading, as
  ## `tsymex_rfc0005_s8bm_stability` reads it.
  for st in symexQueryStats: result += st.rawDelta

proc lastLiteral() =
  let s = "abcde"
  if s.findBounds(re"(*UTF)(*ANY).+").last == 4:
    symexTarget("cf_last_literal")

proc lastLiteralRefuted() =
  let s = "abcde"
  if s.findBounds(re"(*UTF)(*ANY).+").last == 3:
    symexTarget("cf_last_literal_no")

proc lastPinned(s: string) =
  if s == "abcde" and s.findBounds(re"(*UTF)(*ANY).+").last == 4:
    symexTarget("cf_last_pinned")

proc lastPinnedRefuted(s: string) =
  if s == "abcde" and s.findBounds(re"(*UTF)(*ANY).+").last != 4:
    symexTarget("cf_last_pinned_no")

proc boundsPinned(s: string) =
  if s == "abcde":
    let b = s.findBounds(re"(*UTF)(*ANY).+")
    if b.first == 0 and b.last == 4:
      symexTarget("cf_bounds_pinned")

proc boundsPinnedRefuted(s: string) =
  # The value the query reads of the search half is wrong at this subject: no
  # query that keeps the other call's value may drop what defines this one.
  if s == "abcde":
    let b = s.findBounds(re"(*UTF)(*ANY).+")
    if b.first == 3 and b.last == 4:
      symexTarget("cf_bounds_pinned_no")

proc secondCallRefuted(s: string) =
  if s == "abcde" and s.find(re"c") == 0 and
     s.findBounds(re"(*UTF)(*ANY).+").last == 4:
    symexTarget("cf_second_call_no")

proc separateBranchesRefuted(s: string) =
  # Each condition its own assertion on the path.
  if s == "abcde":
    if s.find(re"c") == 0:
      if s.findBounds(re"(*UTF)(*ANY).+").last == 4:
        symexTarget("cf_branches_no")

proc separateBranchesHit(s: string) =
  if s == "abcde":
    if s.find(re"c") == 2:
      if s.contains(re"d"):
        if s.findBounds(re"(*UTF)(*ANY).+").last == 4:
          symexTarget("cf_branches")

proc matchLenLiteral() =
  let s = "\xc3\xa9b"
  if s.matchLen(re"(*UCP)(*UTF)\w+") == 3:
    symexTarget("cf_len_literal")

proc endsPinned(s: string) =
  if s == "\xc3\xa9b" and s.endsWith(re"(*UCP)(*UTF)\w"):
    symexTarget("cf_ends_pinned")

template measured(f: untyped; l: string): untyped =
  symexQueryStats = @[]
  let res = pinFind(f, tLabel(l))
  echo "  ", l, ": ", res.status, " ", units(), " units"
  check units() < 3_000_000
  res.status

suite "S8cf: the point route":
  test "item 10: the priority route on a concrete subject":
    check measured(lastLiteral, "cf_last_literal") == sxSat
    check measured(lastLiteralRefuted, "cf_last_literal_no") == sxUnsat
    check measured(lastPinned, "cf_last_pinned") == sxSat
    check measured(lastPinnedRefuted, "cf_last_pinned_no") == sxUnsat
    check measured(boundsPinned, "cf_bounds_pinned") == sxSat
    check measured(boundsPinnedRefuted, "cf_bounds_pinned_no") == sxUnsat
    check measured(secondCallRefuted, "cf_second_call_no") == sxUnsat
    check measured(separateBranchesRefuted, "cf_branches_no") == sxUnsat
    check measured(separateBranchesHit, "cf_branches") == sxSat
    check measured(matchLenLiteral, "cf_len_literal") == sxSat
    check measured(endsPinned, "cf_ends_pinned") == sxSat
