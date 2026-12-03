## RFC-0016 HRV-86c -- `replace` under the opt-in native op
## (`-d:z3WithSeqReplaceAll`, this file's `.nim.cfg`). Every other build
## models strutils' loop (`tsymex_0016_hrv86c_replace`); this one asks for
## Z3's `Z3_mk_seq_replace_all`. The value is the same recursive definition
## on every build; on a Z3 that exports the op (5.1.0) the native term is one
## more fact of the value, and on one that does not (4.13.4, the Windows
## legs' and the `z3-4.13.4` row's Z3) the `iekStrReplaceAll` arm checks
## `Z3_mk_seq_replace_allAvailable()` and adds none, so both give the exact
## verdicts. It declined `seZ3VersionMissing` there (nim-z3's
## `Z3FeatureUnavailableError`). `gateMulti` was `sxUnknown` on 5.1.0 while
## the native term was the value (incomplete theory seq); the recursive
## definition decides it. `Available()` reads `false` until the first
## context loads Z3, so it is reported after the first query.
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
    let a = pinFind(gateSat, tLabel("hit"))
    checkpoint("Z3_mk_seq_replace_allAvailable: " &
               $Z3_mk_seq_replace_allAvailable())
    checkpoint(show(a.errors))
    check a.status == sxSat
    let b = pinFind(gateRef, tLabel("hit"))
    checkpoint(show(b.errors))
    check b.status == sxUnsat
    let m = pinFind(gateMulti, tLabel("hit"))
    checkpoint(show(m.errors))
    check m.status == sxSat
    check pinFind(gateMultiRef, tLabel("hit")).status == sxUnsat

suite "HRV-86c z3gate: the walker version":
  test "a version floor":
    check parseInt(symexWalkerVersion) >= 726
