## RFC-0016 W-41h (item 1): a concatenation of renderings against a string
## the path pins to a literal, and the budget an uncapped string query runs
## under. `fmt"{x}:{y}" == s and s == "1234567890:-5"` compares two symbolic
## strings (the pin comes after), so the walker's `catLitCmp` never saw the
## literal, and every string leaf of the target query is pinned to a literal
## (S8cd: no cap), so `checkExact` searched it in its uncapped step under
## `queryRLimit` alone (62.5M units after the walk's weighting, at the
## sequence solver's 40-55k units/s): killed at the 900 s bound. Now the
## pinned string is read as its literal where `catLitCmp` reads the
## comparison (`foldLiteralStrings`), and the uncapped step of a query that
## names a string runs under `seqQueryRLimit` as the capped steps do. Each
## verdict is pinned natively (`pinFind`) with a wall-clock bound well under
## the suite's.
import std/[unittest, strutils, strformat, monotimes]
import nelli
import nelli/symex
import nelli/smt/admission
import nelli/smt/canonicalize
import ./s8cu_helpers

suite "W-41h: walker version":
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 656

proc secondsSince(t0: MonoTime): float =
  float(getMonoTime().ticks - t0.ticks) / 1e9

# ---- a rendering against a string pinned to a literal ---------------------------
# natively x = 1234567890, y = -5 (and s that text) hits
proc renderPinned(x, y: int32; s: string) =
  if fmt"{x}:{y}" == s and s == "1234567890:-5": symexTarget("hit")
# the same text admits only y = -5
proc renderPinnedDead(x, y: int32; s: string) =
  if fmt"{x}:{y}" == s and s == "1234567890:-5" and y != -5:
    symexTarget("hit")
# the pin first, then the comparison
proc pinThenRender(x, y: int; s: string) =
  if s == "12:-5" and fmt"{x}:{y}" == s: symexTarget("hit")
proc pinThenRenderDead(x, y: int; s: string) =
  if s == "12:-5" and fmt"{x}:{y}" == s and x != 12: symexTarget("hit")

suite "W-41h: a rendering against a string pinned to a literal is decided":
  test "the render compared before the pin":
    let t0 = getMonoTime()
    let r = pinFind(renderPinned, tLabel("hit"))
    checkpoint show(r.errors)
    check r.status == sxSat
    check pinFind(renderPinnedDead, tLabel("hit")).status == sxUnsat
    check secondsSince(t0) < 120.0
  test "the pin before the render":
    let t0 = getMonoTime()
    check pinFind(pinThenRender, tLabel("hit")).status == sxSat
    check pinFind(pinThenRenderDead, tLabel("hit")).status == sxUnsat
    check secondsSince(t0) < 120.0

# ---- an uncapped string query runs under seqQueryRLimit -------------------------
# Two renderings against each other: no string leaf, so no cap, and no
# literal for `catLitCmp`. Natively never a hit (`a:b == b:a` over digit
# strings without a colon needs `a == b`).
proc swapEq(x, y: int32) =
  if fmt"{x}:{y}" == fmt"{y}:{x}" and x != y: symexTarget("hit")
# its twin: equal values make the texts equal (natively a hit)
proc swapEqLive(x, y: int32) =
  if fmt"{x}:{y}" == fmt"{y}:{x}" and x == y: symexTarget("hit")

const tightSeq = block:
  var s = pinSettingsConst
  s.budget.seqQueryRLimit = 500_000
  s

suite "W-41h: an uncapped string query ends at seqQueryRLimit":
  test "undecided within it: sxUnknown naming it, never sxUnsat or a hang":
    let t0 = getMonoTime()
    let r = symexFind(swapEq, tLabel("hit"), tightSeq)
    checkpoint show(r.errors)
    check r.status != sxSat
    if r.status == sxUnknown:
      var named = false
      for e in r.errors:
        if e.kind == beSolverUndef and "seqQueryRLimit" in e.msg: named = true
      check named
    check secondsSince(t0) < 120.0
  test "twin: equal values are found":
    let t0 = getMonoTime()
    check pinFind(swapEqLive, tLabel("hit")).status == sxSat
    check secondsSince(t0) < 120.0
