## RFC-0016 PRC-STRLIB-c (W-41c): the string-library remainder W-41b left.
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`) and a decline is pinned by its named cell (`pinDecline`). The
## before/after of each routine is in the W-41c row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-c: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 563

# ---- binarySearch over a seq[string] ------------------------------------------
proc bsFound(s: string) =
  if binarySearch(@["a", "c"], s) == 1 and s.len == 1: symexTarget("hit")
proc bsMissDead(s: string) =
  if binarySearch(@["a", "c"], s) == 1 and s == "b": symexTarget("hit")
proc bsNotFound(s: string) =
  if binarySearch(@["a", "c"], s) == -1 and s == "b": symexTarget("hit")
proc bsNotFoundDead(s: string) =
  if binarySearch(@["a", "c"], s) == -1 and s == "a": symexTarget("hit")
proc bsThree(s: string) =
  if binarySearch(@["a", "c", "e"], s) == 2 and s.len == 1: symexTarget("hit")
proc bsThreeDead(s: string) =
  if binarySearch(@["a", "c", "e"], s) == 2 and s != "e": symexTarget("hit")
proc bsPrefix(s: string) =
  if binarySearch(@["a", "ab", "b"], s) == 1 and s.len == 2: symexTarget("hit")
proc bsExplicit(s: string) =
  if binarySearch(@["a", "c"], s, cmp[string]) == 1: symexTarget("hit")
proc bsHigh(s: string) =
  if binarySearch(@["a", "\xe9"], s) == 1: symexTarget("hit")
proc bsHighDead(s: string) =
  if binarySearch(@["a", "\xe9"], s) == 1 and s != "\xe9": symexTarget("hit")
# `cmp(string, string)` as a value keeps its magnitude facet
let cmpCell = cellKey(axStdlibBody, "system.cmp/string")
proc cmpMag(s: string) =
  if cmp(s, "m") == 1 and s == "z": symexTarget("hit")

suite "PRC-STRLIB-c: binarySearch over a seq[string]":
  test "a string key is exact":
    check pinFind(bsFound, tLabel("hit")).status == sxSat
    check pinFind(bsMissDead, tLabel("hit")).status == sxUnsat
    check pinFind(bsNotFound, tLabel("hit")).status == sxSat
    check pinFind(bsNotFoundDead, tLabel("hit")).status == sxUnsat
    check pinFind(bsThree, tLabel("hit")).status == sxSat
    check pinFind(bsThreeDead, tLabel("hit")).status == sxUnsat
    check pinFind(bsPrefix, tLabel("hit")).status == sxSat
    check pinFind(bsExplicit, tLabel("hit")).status == sxSat
    check pinFind(bsHigh, tLabel("hit")).status == sxSat
    check pinFind(bsHighDead, tLabel("hit")).status == sxUnsat
  test "the overload's magnitude still declines by its facet":
    pinDecline(cmpMag, cmpCell, feUnsupportedOp, needle = render(cmpCell))

# ---- split of a symbolic receiver ---------------------------------------------
let splitCell = cellKey(axStdlibBody, "strutils.split/symbolicReceiver")
proc spLen(s: string) =
  if s.split(',').len == 2 and s.len == 3: symexTarget("hit")
proc spLenDead(s: string) =
  if s.split(',').len == 2 and s == "a,b,c": symexTarget("hit")
proc spParts(s: string) =
  let p = s.split(',')
  if p.len == 3 and p[1] == "b": symexTarget("hit")
proc spStr(s: string) =
  let p = s.split(", ")
  if p.len == 2 and p[0] == "a": symexTarget("hit")
proc spMax(s: string) =
  let p = s.split(',', 1)
  if p.len == 2 and p[1] == "b,c": symexTarget("hit")
proc spMaxDead(s: string) =
  let p = s.split(',', 1)
  if p.len == 3: symexTarget("hit")
proc spEmpty(s: string) =
  if s.split(',') == @[""] and s.len == 0: symexTarget("hit")
proc spEmptyDead(s: string) =
  if s.split(',') == @[""] and s.len == 1: symexTarget("hit")
proc spEdges(s: string) =
  if s.split(',') == @["", ""] and s.len == 1: symexTarget("hit")
proc spAdj(s: string) =
  if s.split(',') == @["a", "", "b"] and s.len == 4: symexTarget("hit")
# past the 6 parts the model unrolls: the path is tainted, not wrong
proc spMany(s: string) =
  if s.split(',').len == 9 and s.len == 17: symexTarget("hit")
proc spManyImpossible(s: string) =
  if s.split(',').len > 7 and s.len == 3: symexTarget("hit")
proc spSet(s: string) =
  if s.split({',', ';'}).len == 3 and s.len == 5: symexTarget("hit")
proc spSymSep(s, sep: string) =
  if s.split(sep).len == 2: symexTarget("hit")

suite "PRC-STRLIB-c: split of a symbolic receiver":
  test "a char or string separator, up to 6 parts, is exact":
    check pinFind(spLen, tLabel("hit")).status == sxSat
    check pinFind(spLenDead, tLabel("hit")).status == sxUnsat
    check pinFind(spParts, tLabel("hit")).status == sxSat
    check pinFind(spStr, tLabel("hit")).status == sxSat
    check pinFind(spMax, tLabel("hit")).status == sxSat
    check pinFind(spMaxDead, tLabel("hit")).status == sxUnsat
    check pinFind(spEmpty, tLabel("hit")).status == sxSat
    check pinFind(spEmptyDead, tLabel("hit")).status == sxUnsat
    check pinFind(spEdges, tLabel("hit")).status == sxSat
    check pinFind(spAdj, tLabel("hit")).status == sxSat
  test "past 6 parts the path is tainted: never an UNSAT, a replayed SAT":
    # natively `s = "a,a,a,a,a,a,a,a,a"` holds; the fresh seq's candidate
    # is replayed, and a refuted one is `sxUnknown`, never `sxUnsat`
    check symexFind(spMany, tLabel("hit")).status != sxUnsat
    # 7 or more parts need 6 separators: infeasible in 3 bytes
    check pinFind(spManyImpossible, tLabel("hit")).status == sxUnsat
  test "a set or a symbolic separator declines by the facet":
    pinDecline(spSet, splitCell, seZ3StringIncomplete,
               needle = render(splitCell))
    pinDecline(spSymSep, splitCell, seZ3StringIncomplete,
               needle = render(splitCell))
