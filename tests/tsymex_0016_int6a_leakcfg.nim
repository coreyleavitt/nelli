## RFC-0016 int6-a, leaked scopes, a fallback: `--import:` in this file's
## `.nim.cfg`. The module it names is imported into every module the program
## compiles, ahead of the program's own imports. Natively `s0016_int6a_leaked`
## is still first compiled under the push, and `leakConv(300)` keeps 300.
## Since RFC-0016 W-19f the compile order is replayed with the configured
## import first (it imports nothing), so the push is seen and the routine is
## exact: sat at 300, and refuted where the range conversion would have to
## change the value.

import std/unittest
import nelli/symex
import nelli/smt/check_options

{.push rangeChecks: off.}
import ./s0016_int6a_leaked
{.pop.}

import ./s8cu_helpers

proc callsLeaked(v: int) =
  if leakConv(v) == 300: symexTarget("hit")

proc callsLeakedT(v: int) =
  # refuting twin: with rangeChecks off the conversion keeps every value
  if leakConv(v) != v: symexTarget("hit")

suite "int6-a leaked scopes: a configured import is replayed first (W-19f)":
  test "the leaked routine is exact (W-19f)":
    check native(callsLeaked(300)) == "hit"
    check pinFind(callsLeaked, tLabel("hit")).status == sxSat
    check pinFind(callsLeakedT, tLabel("hit")).status == sxUnsat
  test "what reads as a configured import":
    check namesImportSwitch("--import:\"x\"")
    check namesImportSwitch("--include:x.nim")
    check namesImportSwitch("import = \"x\"")
    check namesImportSwitch("switch(\"import\", \"x\")")
    check not namesImportSwitch("cincludes: \"/usr/local/include\"")
    check not namesImportSwitch("include \"nimble.paths\"")
    check not namesImportSwitch("import std/os")
    check not namesImportSwitch("{.importc: \"f\".}")
    check not namesImportSwitch("# --import:x")
