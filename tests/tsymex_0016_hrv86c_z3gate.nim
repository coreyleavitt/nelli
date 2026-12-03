## RFC-0016 HRV-86c -- `replace` under the opt-in native op
## (`-d:z3WithSeqReplaceAll`, this file's `.nim.cfg`). Every other build
## models strutils' loop (`tsymex_0016_hrv86c_replace`); this one asks for
## Z3's `Z3_mk_seq_replace_all`. On a Z3 that exports it (5.1.0) the native
## op is used; on one that does not (4.13.4, the Windows legs' and the
## `z3-4.13.4` row's Z3) the `iekStrReplaceAll` arm checks
## `Z3_mk_seq_replace_allAvailable()` and takes the same recursive
## definition, so both give the exact verdicts. It declined
## `seZ3VersionMissing` there (nim-z3's `Z3FeatureUnavailableError`).
import std/[unittest, strutils]
import z3
import nelli
import nelli/symex
import nelli/smt/types
import ./s8cu_helpers

proc gateSat(s: string, n: int) =
  if n == 5 and s.replace("a", "b") == "bb": symexTarget("hit")
proc gateRef(s: string, n: int) =
  if n == 5 and s == "aa" and s.replace("a", "b") == "ab": symexTarget("hit")
proc gateMulti(s: string) =
  if s.len == 6 and s.replace("foo", "bar") == "barbar": symexTarget("hit")
proc gateMultiRef(s: string) =
  if s == "foofoo" and s.replace("foo", "bar") == "barfoo": symexTarget("hit")

suite "HRV-86c: replace under -d:z3WithSeqReplaceAll":
  test "exact whether or not the loaded Z3 has str.replace_all":
    checkpoint("Z3_mk_seq_replace_allAvailable: " &
               $Z3_mk_seq_replace_allAvailable())
    let a = pinFind(gateSat, tLabel("hit"))
    checkpoint(show(a.errors))
    check a.status == sxSat
    let b = pinFind(gateRef, tLabel("hit"))
    checkpoint(show(b.errors))
    check b.status == sxUnsat
    check pinFind(gateMulti, tLabel("hit")).status == sxSat
    check pinFind(gateMultiRef, tLabel("hit")).status == sxUnsat

suite "HRV-86c z3gate: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 726
