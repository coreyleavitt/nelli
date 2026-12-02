## RFC-0016 W-19d item 2 -- an importer the project file does not name at all:
## `--import:` in this file's `.nim.cfg` compiles `w19d_z11` before the project
## module, and it imports `w19d_x11` under `{.push overflowChecks: off.}`. The
## scan reads the configuration (`configuredImport`), so the compile order is not
## replayed and `plusOne11` declines rather than being read as checked.
import std/unittest
import nelli
import nelli/symex
import ./s8cu_helpers

proc viaCfg(v: int) =
  if v == high(int):
    let w = plusOne11(v)
    if w < 0: symexTarget("hit")

suite "W-19d: a `--import:` importer":
  test "the configured importer is seen: declines, never a trusted raise":
    check native(viaCfg(high(int))) == "hit"
    let r = symexFind(viaCfg, tLabel("hit"))
    checkpoint $r.status & " trusted=" & $r.trusted & " " & show(r.errors)
    check r.status == sxUnknown
    check not r.trusted
