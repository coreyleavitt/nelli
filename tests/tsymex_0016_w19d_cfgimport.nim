## RFC-0016 W-19d item 2 -- an importer the project file does not name at all:
## `--import:` in this file's `.nim.cfg` compiles `w19d_z11` before the project
## module, and it imports `w19d_x11` under `{.push overflowChecks: off.}`.
## RFC-0016 W-19f: the compile order is replayed with the configured module
## first (Nim imports it at the start of every user module, the project file
## first), so `plusOne11` is read as compiled under that push: unchecked, its
## `+` at `high(int)` is the C signed overflow (undefined; native wraps on
## this build), not an OverflowDefect. Before, every user routine declined
## (`feCheckOption`).
import std/[unittest, strutils]
import nelli
import nelli/symex
import ./s8cu_helpers

proc viaCfg(v: int) =
  if v == high(int):
    let w = plusOne11(v)
    if w < 0: symexTarget("hit")
proc viaCfgUb(v: int) =            # the label, then the unchecked `+`
  if v == high(int):
    symexTarget("hit")
    discard plusOne11(v)
proc viaCfgSmall(v: int) =         # no overflow: the routine is walked
  if v == 5:
    if plusOne11(v) == 6: symexTarget("hit")
proc viaCfgSmallT(v: int) =
  if v == 5:
    if plusOne11(v) != 6: symexTarget("hit")

suite "W-19d: a `--import:` importer":
  test "natively the configured module's push reaches `plusOne11`":
    check native(viaCfg(high(int))) == "hit"
  test "the configured import is replayed first: exact (W-19f)":
    # Read as compiled under `w19d_z11`'s push: unchecked, so the C `+` at
    # `high(int)` is signed overflow (undefined; native wraps on this
    # build), never an OverflowDefect. Before, every user routine declined
    # `feCheckOption`.
    pinUndefined(viaCfgUb, cellKey(faGeneric, "w19d_cfgimport"),
                 UbKind(ubSignedOverflow))
    check pinFind(viaCfgSmall, tLabel("hit")).status == sxSat
    check pinFind(viaCfgSmallT, tLabel("hit")).status == sxUnsat
  test "walker version floor":
    check parseInt(symexWalkerVersion) >= 734
