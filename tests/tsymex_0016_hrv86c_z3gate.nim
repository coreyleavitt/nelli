## RFC-0016 HRV-86c -- the opt-in native `replace` (`-d:z3WithSeqReplaceAll`,
## this file's `.nim.cfg`). Every other build models strutils' loop
## (`tsymex_0016_hrv86c_replace`); this one asks for Z3's
## `Z3_mk_seq_replace_all`, which Z3 4.13.4 (the Windows legs' and the
## `z3-4.13.4` row's Z3) does not export. There nim-z3 raises
## `Z3FeatureUnavailableError` and `lower` records `seZ3VersionMissing` (a
## fresh string, `dcFreshSymbol`): an environment-bound decline, by name.
## On a Z3 with the symbol (5.1.0) the native op is exact.
import std/[unittest, strutils]
import z3
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

template ck(name: static string): CellKey = cellKey(axConstruct, "hrv86c/" & name)

proc gateSat(s: string, n: int) =
  if n == 5 and s.replace("a", "b") == "bb": symexTarget("hit")
proc gateRef(s: string, n: int) =
  if n == 5 and s == "aa" and s.replace("a", "b") == "ab": symexTarget("hit")

suite "HRV-86c: replace under -d:z3WithSeqReplaceAll":
  test "exact on a Z3 with str.replace_all, declined by name without":
    let r = symexFind(gateSat, tLabel("hit"), pinSettingsConst)
    if Z3_mk_seq_replace_allAvailable():
      check pinFind(gateSat, tLabel("hit")).status == sxSat
      check pinFind(gateRef, tLabel("hit")).status == sxUnsat
    else:
      pinDeclineJudge(r, ck("z3gate_replace"), tLabel("hit"),
                      seZ3VersionMissing, "tsymex_0016_hrv86c_z3gate.nim")

suite "HRV-86c z3gate: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 726
