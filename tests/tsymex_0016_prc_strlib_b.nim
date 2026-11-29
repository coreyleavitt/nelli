## RFC-0016 PRC-STRLIB-b (W-41b): the string-library remainder W-41 left.
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`) and a decline is pinned by its named cell (`pinDecline`). The
## before/after of each routine is in the W-41b row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-b: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 551

# ---- toSeq(a .. b) ------------------------------------------------------------
proc tsLit(x: int) =
  if toSeq(0 .. 2) == @[0, 1, 2] and x == 1: symexTarget("hit")
proc tsLitDead(x: int) =
  if toSeq(0 .. 2) != @[0, 1, 2] and x == 1: symexTarget("hit")
proc tsExcl(x: int) =
  if toSeq(1 ..< 4) == @[1, 2, 3] and x == 1: symexTarget("hit")
proc tsExclDead(x: int) =
  if toSeq(1 ..< 4) != @[1, 2, 3] and x == 1: symexTarget("hit")
proc tsEmpty(x: int) =
  if toSeq(3 .. 1).len == 0 and x == 1: symexTarget("hit")
proc tsEmptyDead(x: int) =
  if toSeq(3 .. 1).len != 0 and x == 1: symexTarget("hit")
proc tsSym(x: int) =
  if x in 0 .. 4 and toSeq(0 .. x).len == 3: symexTarget("hit")
proc tsSymDead(x: int) =
  if x in 0 .. 3 and toSeq(0 .. x).len == 3 and x != 2: symexTarget("hit")

suite "PRC-STRLIB-b: toSeq(a .. b)":
  test "a literal range":
    check pinFind(tsLit, tLabel("hit")).status == sxSat
    check pinFind(tsLitDead, tLabel("hit")).status == sxUnsat
    check pinFind(tsExcl, tLabel("hit")).status == sxSat
    check pinFind(tsExclDead, tLabel("hit")).status == sxUnsat
    check pinFind(tsEmpty, tLabel("hit")).status == sxSat
    check pinFind(tsEmptyDead, tLabel("hit")).status == sxUnsat
  test "a symbolic upper bound":
    check pinFind(tsSym, tLabel("hit")).status == sxSat
    check pinFind(tsSymDead, tLabel("hit")).status == sxUnsat

# ---- splitWhitespace ----------------------------------------------------------
let swCell = cellKey(axStdlibBody, "strutils.splitWhitespace/symbolicReceiver")
proc swLit(x: int) =
  if "a  b\tc\n".splitWhitespace() == @["a", "b", "c"] and x == 1:
    symexTarget("hit")
proc swLitDead(x: int) =
  if "a  b\tc\n".splitWhitespace() != @["a", "b", "c"] and x == 1:
    symexTarget("hit")
proc swEmpty(x: int) =
  if "  ".splitWhitespace().len == 0 and x == 1: symexTarget("hit")
proc swEmptyDead(x: int) =
  if "  ".splitWhitespace().len != 0 and x == 1: symexTarget("hit")
proc swMax(x: int) =
  if "a b  c d".splitWhitespace(1) == @["a", "b  c d"] and x == 1:
    symexTarget("hit")
proc swMaxDead(x: int) =
  if "a b  c d".splitWhitespace(1) != @["a", "b  c d"] and x == 1:
    symexTarget("hit")
proc swSym(s: string) =
  if s.splitWhitespace(1).len == 2 and s.len == 3: symexTarget("hit")

suite "PRC-STRLIB-b: splitWhitespace":
  test "a literal receiver is exact":
    check pinFind(swLit, tLabel("hit")).status == sxSat
    check pinFind(swLitDead, tLabel("hit")).status == sxUnsat
    check pinFind(swEmpty, tLabel("hit")).status == sxSat
    check pinFind(swEmptyDead, tLabel("hit")).status == sxUnsat
    check pinFind(swMax, tLabel("hit")).status == sxSat
    check pinFind(swMaxDead, tLabel("hit")).status == sxUnsat
  test "a symbolic receiver with a maxsplit declines by the facet":
    # without a `maxsplit` it is exact to 4 parts since W-41d (`_strlib_d`)
    pinDecline(swSym, swCell, seZ3StringIncomplete, needle = render(swCell))
