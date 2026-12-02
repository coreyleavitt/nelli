## RFC-0016 PRC-STRLIB-f (W-41f): a string precision, and what stays declined
## Each shape goes through `symexFind`; a definite verdict is pinned natively
## (`pinFind`) and a decline is pinned by its named cell (`pinDecline`). The
## before/after of each routine is in the W-41f row.
import std/[unittest, strutils, parseutils, sequtils, algorithm, strformat]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "PRC-STRLIB-f prec: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 577

let specCell = cellKey(axStdlibBody, "strformat.formatValue/specifier")

# ---- a string precision --------------------------------------------------------
proc spCut(s: string) =
  if fmt"{s:.2}" == "ab" and s.len == 4: symexTarget("hit")
proc spCutDead(s: string) =
  if fmt"{s:.2}" == "ab" and s.len == 4 and s[1] != 'b': symexTarget("hit")
proc spShort(s: string) =
  if fmt"{s:.3}" == "ab": symexTarget("hit")
proc spShortDead(s: string) =
  if fmt"{s:.3}" == "ab" and s.len != 2: symexTarget("hit")
proc spZero(s: string) =
  if fmt"{s:.0}|" == "|" and s.len == 3: symexTarget("hit")
proc spAligned(s: string) =
  if fmt"{s:>5.2}" == "   ab" and s.len == 3: symexTarget("hit")
proc spAlignedDead(s: string) =
  if fmt"{s:>5.2}" == "   abc": symexTarget("hit")
proc spBool(b: bool) =
  if fmt"{b:.1}" == "t": symexTarget("hit")
proc spBoolDead(b: bool) =
  if fmt"{b:.1}" == "t" and not b: symexTarget("hit")
# a byte above 0x7f: the rune count is not the byte count; natively
# `fmt"{u:.1}"` of "\xc3\xa9b" is "\xc3\xa9".
proc spHigh(s: string) =
  if fmt"{s:.1}" == "\xc3\xa9" and s.len == 3: symexTarget("hit")

suite "PRC-STRLIB-f: fmt of a string with a precision":
  test "ASCII is exact":
    check pinFind(spCut, tLabel("hit")).status == sxSat
    check pinFind(spCutDead, tLabel("hit")).status == sxUnsat
    check pinFind(spShort, tLabel("hit")).status == sxSat
    check pinFind(spShortDead, tLabel("hit")).status == sxUnsat
    check pinFind(spZero, tLabel("hit")).status == sxSat
    check pinFind(spAligned, tLabel("hit")).status == sxSat
    check pinFind(spBool, tLabel("hit")).status == sxSat
    check pinFind(spBoolDead, tLabel("hit")).status == sxUnsat
  test "a cut text aligned is refuted (W-41g)":
    # the cut count and the alignment's rune count are read exactly past a
    # byte above 0x7f (walker 654); before, both were fresh and this ended
    # `sxUnknown` at the bound
    check pinFind(spAlignedDead, tLabel("hit")).status == sxUnsat
  test "a byte above 0x7f is cut by runes (W-41g)":
    check pinFind(spHigh, tLabel("hit")).status == sxSat

# ---- still declined by the facet: a refutation over an unconstrained float of type e (W-41i: exact in [2^-100, 2^63), the decline outside is reachable), a width above 64 --------------------
proc dfFloat(x: float) =
  if fmt"{x:e}" == "1.5e+00": symexTarget("hit")
proc dfWide(x: int) =
  if fmt"{x:65}".len == 65: symexTarget("hit")

suite "PRC-STRLIB-f: a float and a width above 64 decline by the facet":
  test "declines (W-41h)":
    # W-41k: every finite magnitude of `e` is exact, the refutation decides
    check pinFind(dfFloat, tLabel("hit")).status == sxUnsat
    pinDecline(dfWide, specCell, feUnsupportedOp, needle = render(specCell))
